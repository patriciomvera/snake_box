import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s32537 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424567) (lf 7010609509406131847194) (lf 286725)) (node (lf 8412526037914533249156) (lf 1135043454599921784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584145481) (lf 675616916093714444) (lf 7584145481) (lf 7584145481))) (node (node (lf 7379454317793767374980) (lf 3457381) (lf 999889283538714660) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1035923578652573742) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 9298240002412830916708) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 7010456380421731205134) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 12080701492) (lf 8191327249606954909756) (lf 10403094675)) (node (lf 1466419) (lf 17046683702) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1022418280549646358) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549813) (lf 7010438369321756573716) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684845205) (lf 16912449541) (lf 12684845205) (lf 12684845205)) (node (lf 1531963) (lf 131955086458956) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 1022420481854636088) (lf 68725718556749) (lf 68725718556749)) (node (lf 2089201) (lf 738672808435154966) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1204359) (lf 3547567) (lf 6789149504627947126816) (lf 1204359)) (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 127007083520195) (lf 1144034160575987790) (lf 127007083520195) (lf 127007083520195)) (node (lf 892971) (lf 8191102043237306908684) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3506547) (lf 8191327237512327004198) (lf 1155085)) (node (lf 26941189349391) (lf 112162266251316) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784527) (lf 1022413881831981068) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194289) (lf 6789140487533087719438) (lf 16175194289) (lf 16175194289))) (node (node (lf 810731505810817156) (lf 8926167094) (lf 7969930296323065118788) (lf 810731505810817156)) (node (lf 93089501971846011145191444) (lf 1135026961187029046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 1022420479841370138) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 8191075026037589147668) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128791) (lf 117653516173319) (lf 4228128791) (lf 4228128791)) (node (lf 9224227824150620029082) (lf 15435874388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587351) (lf 1022431477239513148) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 7674674279463350894614) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3457359) (lf 846764697050382368) (lf 1351813)) (node (lf 1400875) (lf 1026915279751987244) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 1117010363385823316) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 855760901188861964) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 7305757431078695960632) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 1144013269854961716) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948557) (lf 1022413881966198798) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 7305739393590442262542) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 13690830853) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 126456320278586) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691760790363645214744) (lf 1022425977802244128) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007707) (lf 846758099980615700) (lf 1007707) (lf 1007707))) (node (node (lf 10551960982613441822734) (lf 126452763508820) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12685058221) (lf 138553095848026) (lf 12685058221) (lf 12685058221)) (node (lf 811075) (lf 124807858061382) (lf 811075) (lf 811075)) (node (lf 3211543) (lf 7674728322658879438870) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598057) (lf 3211609) (lf 972865486616985632) (lf 598057)) (node (lf 6862972516324592599178) (lf 11677581358) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 9150611998930776129622) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 5682272792713718054926) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 981879285692973100) (lf 936849883737489464) (lf 9731956877)) (node (lf 62125695688721) (lf 9372080995515052818484) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569875) (lf 1022413882368851988) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 7674728318260832927758) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 14630838362) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 9150548933142830039098) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 1022413883576811558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 7305604289999667413014) (lf 2089087) (lf 2089087))) (node (node (lf 55528894308389) (lf 1080983766262743130) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866543) (lf 139654889193596) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 7010402336126691033100) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 7674566195271317061658) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 7969849208440028119066) (lf 155659)) (node (lf 56628540203047) (lf 9371729710346070769708) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 9150666036628746534988) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584129065) (lf 6789122472035066576908) (lf 7584129065) (lf 7584129065))) (node (node (lf 2885787659) (lf 3228009) (lf 792724800056721446) (lf 2885787659)) (node (lf 103915460010125) (lf 1144009971320078382) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 9372081023002843512934) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 693632414114856974) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1026919680013271092) (lf 882809986743828542) (lf 12013723795)) (node (lf 12550840499) (lf 1144026463994478646) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 1022421579084578838) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 675621314140225556) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894349) (lf 17046683653) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550665754) (lf 688206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938767) (lf 1022424879901212728) (lf 52232909938767) (lf 52232909938767)) (node (lf 2040049) (lf 7674593214670058078230) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1335435) (lf 3260741) (lf 7231916398394055458848) (lf 1335435)) (node (lf 335911) (lf 119858310889516) (lf 335911) (lf 335911)) (node (lf 1035937878814244998) (lf 1135032458745249870) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811083) (lf 7674638245168773726220) (lf 811083) (lf 811083))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 8191183127821809025072) (lf 9887797121270128132100)) (node (lf 34637904994319) (lf 119858847760436) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 1022424876948422668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057660081) (lf 7305658328797149446158) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838921751) (lf 126452763508790) (lf 7969930297422576746566) (lf 5838921751)) (node (lf 93091568025198314593222676) (lf 1117019159478976566) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976533143) (lf 1022431474957811738) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147481) (lf 7010555462912068419604) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375858209) (lf 126452897726542) (lf 6375858209) (lf 6375858209)) (node (lf 1548349) (lf 17046683732) (lf 1548349) (lf 1548349)) (node (lf 1827033) (lf 1022424880303865918) (lf 1827033) (lf 1827033)) (node (lf 3260685) (lf 7010609507207108591638) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3244369) (lf 7969849211738563002400) (lf 188423)) (node (lf 3959808043) (lf 9298140892434703007788) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 1117018059967332436) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 8191246158425383026700) (lf 1663147) (lf 1663147))) (node (node (lf 95667109314694) (lf 3473791) (lf 8191201146618365050936) (lf 95667109314694)) (node (lf 105015105904783) (lf 1035926877187506228) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080978823225868432) (lf 1022421578547707918) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007267) (lf 8191183109130111352846) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 1089614) (lf 5972959257) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 139650460008506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 124805307924512) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 8191210134026410508308) (lf 2056411) (lf 2056411))) (node (node (lf 1335331) (lf 136348502523988) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 136354743648356) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 124808529150032) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 7674737329858134196246) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384583) (lf 3359067) (lf 7010555471708161441828) (lf 1384583)) (node (lf 33538393350181) (lf 125356003328046) (lf 33538393350181) (lf 33538393350181)) (node (lf 981896882577490058) (lf 9150666042126304673878) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175177901) (lf 6789077437138304417806) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 1135001673023848492) (lf 999900278654992440) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 1135009369000722486) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369429) (lf 1022421578950361108) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131093) (lf 891790797719519246) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738707979) (lf 15301927012) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511025036863824265240) (lf 8855464078357723643962) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245066955) (lf 1022425978204897318) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544365527102) (lf 6493974572352735019030) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414891845003001860) (lf 1035953267547095140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044462) (lf 1135019264605536332) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 8190993956846249820172) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 6789194537325686030362) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 882790195534528538) (lf 548883)) (node (lf 88859811120685952419553286) (lf 810742496564248620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026930679425286276) (lf 117653516222542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098281) (lf 8191075021639542636556) (lf 8121098281) (lf 8121098281))) (node (node (lf 11476770955) (lf 3457387) (lf 7674674288259443916838) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 9371909855430677545006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 124807724097604) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 6936696425724523053070) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 1144013269854748679) (lf 7969930293024530235454) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 139646433083446) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1022435872735952918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 7010456383720266088468) (lf 8523800679) (lf 8523800679))) (node (node (lf 103364831690892) (lf 112159112151116) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559987) (lf 15435874382) (lf 105016045559987) (lf 105016045559987)) (node (lf 6376087631) (lf 101161714286648) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 7010555464011580047382) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3211591) (lf 6936804522011184791584) (lf 1597603)) (node (lf 401449) (lf 136350985551916) (lf 401449) (lf 401449)) (node (lf 1646665) (lf 1135039055815114830) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 7231952416195958210572) (lf 1958125) (lf 1958125))) (node (node (lf 11611021453) (lf 3219847) (lf 8191210149419573297200) (lf 11611021453)) (node (lf 91277957943849737030778894) (lf 136351522422836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434569) (lf 124803965747212) (lf 62127843434569) (lf 62127843434569)) (node (lf 958563) (lf 6789194530728616263694) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 12482723845) (lf 999907975236386886) (lf 963853893275631750)) (node (lf 103915996995749) (lf 1144050653250650166) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571222) (lf 1022407286104293408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130777) (lf 7231952420594004721684) (lf 16712130777) (lf 16712130777))) (node (node (lf 4228079631) (lf 138547525812302) (lf 4228079631) (lf 4228079631)) (node (lf 68723570810925) (lf 131955757547606) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826977) (lf 1022439173955239998) (lf 1826977) (lf 1826977)) (node (lf 3211535) (lf 7969840199041750106134) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3424597) (lf 7674728328156437577760) (lf 1237127)) (node (lf 11611234467) (lf 98967723868206) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 1117024657037197396) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 5534689832924518449166) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 8926117895) (lf 855785090444673080) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 8855401024664405458996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704933395) (lf 1022431474152505358) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 8191201123528620867598) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 688135) (lf 12416393367) (lf 12416393367)) (node (lf 65425170178103) (lf 9371864826031473524794) (lf 65425170178103) (lf 65425170178103)) (node (lf 16711885001) (lf 1022420480512458788) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347548) (lf 8191291198819703324692) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11476967587) (lf 1035945571099918422) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 136354877866086) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778560549) (lf 1022439175700070488) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 8191291199919214952470) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384581) (lf 3490139) (lf 7231952429390097743908) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 138550143057966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 9372081014206750490710) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 7305586271203111387150) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027202705) (lf 11678048302) (lf 855787289467928636) (lf 14027202705)) (node (lf 132503030849705) (lf 688182) (lf 132503030849705) (lf 132503030849705)) (node (lf 64327672078421) (lf 1022435872601735188) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389566517) (lf 8191291195521168441358) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111115) (lf 16107044869) (lf 14698111115) (lf 14698111115)) (node (lf 136901614280873) (lf 9372062984415078187066) (lf 136901614280873) (lf 136901614280873)) (node (lf 1126021967331868874) (lf 124805710577702) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114783935) (lf 7231844335302459260950) (lf 17114783935) (lf 17114783935))) (node (node (lf 125905692565667) (lf 1135032459483644004) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 1035940071327039564) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 7674512144379207122956) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260721) (lf 8191147086930162090010) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 999883785980575770) (lf 1204357)) (node (lf 8486285992611741450374) (lf 102266124582956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1135024762163740750) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 7674584201973245181964) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 3482023) (lf 855775194840023078) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1116991671687888948) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027648652) (lf 1022401787203895308) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194609) (lf 7674566188674247294990) (lf 7584194609) (lf 7584194609))) (node (node (lf 10182981044251920580612) (lf 1105974) (lf 8191327250706466537534) (lf 10182981044251920580612)) (node (lf 33538930286613) (lf 1035945568885194806) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 1130525562327777302) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 6789122476433113088020) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813711) (lf 1026932874287022156) (lf 2214813711) (lf 2214813711)) (node (lf 103916399583387) (lf 17046683726) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523604055) (lf 1022439173552586808) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 6936804516513626652694) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3375437) (lf 7969822190140798730272) (lf 303109)) (node (lf 12416524455) (lf 918828887621337132) (lf 12416524455) (lf 12416524455)) (node (lf 598087) (lf 981902372551442516) (lf 598087) (lf 598087)) (node (lf 1941675) (lf 828739303424589836) (lf 1941675) (lf 1941675))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 936845485690978352) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 8043699249423435006004) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901283135817486237712) (lf 1022401787338113038) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 792711605917188110) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1026922978548154426) (lf 999917870841036888) (lf 1677910037)) (node (lf 103916265447573) (lf 12482936890) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1022418281220735008) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 7010609506107596963860) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375530511) (lf 117656804573268) (lf 6375530511) (lf 6375530511)) (node (lf 139100906021045) (lf 125358956118106) (lf 139100906021045) (lf 139100906021045)) (node (lf 1712289) (lf 124807723843652) (lf 1712289) (lf 1712289)) (node (lf 3227925) (lf 7674701301061115166742) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204817) (lf 3424599) (lf 8191246169420499304480) (lf 204817)) (node (lf 12550791339) (lf 837765193437495342) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 9298140915524447191126) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 7010429358823966933006) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 810742499986800684) (lf 882806688208945208) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 9371972909123995729972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 1022399588717477908) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 7969849201842958352398) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 14362402902) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 963872580610719802) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52233044189211) (lf 1022431475628900388) (lf 52233044189211) (lf 52233044189211)) (node (lf 114852565098911132447113276) (lf 6789095455934860443670) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8338730055520019054755) (lf 1135024762902249558) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228309039) (lf 138554572243056) (lf 4228309039) (lf 4228309039)) (node (lf 1099008066820260036) (lf 5903597691702104670220) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162407) (lf 6789122479731647971354) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646737) (lf 3318163) (lf 7674701308757696561188) (lf 1646737)) (node (lf 103915460059301) (lf 95663149400110) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 9372026973210245202010) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 8191029986742780477454) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 98965106638900) (lf 7969885255928744820796) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 15435874358) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51132995510293) (lf 1022405086409916438) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 5682272796012252938260) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805797013) (lf 16643981317) (lf 10805797013) (lf 10805797013)) (node (lf 136351858458776) (lf 117661435084876) (lf 136351858458776) (lf 136351858458776)) (node (lf 9224371956382669815962) (lf 1022431476434206768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114833137) (lf 720658409925640214) (lf 17114833137) (lf 17114833137))) (node (node (lf 125906229469349) (lf 1144040757645852679) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161600707) (lf 8486466156383682871372) (lf 14161600707) (lf 14161600707)) (node (lf 8121016421) (lf 6936651388628737638412) (lf 8121016421) (lf 8121016421)) (node (lf 3473717) (lf 7674674281662374150170) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 8191201130125690634266) (lf 90119)) (node (lf 8412526040113556504708) (lf 1144052852273938439) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 8855473095452583051340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121016393) (lf 8191029985643268849676) (lf 8121016393) (lf 8121016393))) (node (node (lf 1138699) (lf 3506533) (lf 6789194543922755797030) (lf 1138699)) (node (lf 103915728511117) (lf 1080959575597367342) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 9298276031209849946212) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 7231817309306648477710) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 98964972666932) (lf 999902477678247996) (lf 12013707411)) (node (lf 3691421747) (lf 112155421147190) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1022420479572934678) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 7231799298206673846292) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684845197) (lf 16912523388) (lf 12684845197) (lf 12684845197)) (node (lf 34638710399003) (lf 136353133035596) (lf 34638710399003) (lf 34638710399003)) (node (lf 1567303803656110156) (lf 855785090914435128) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 16980582641) (lf 8191093041535610290198) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1335431) (lf 3178821) (lf 7674593220167616217120) (lf 1335431)) (node (lf 2751782949) (lf 11543363628) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 1035953265466703950) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 6789194529629104635916) (lf 909411) (lf 909411))) (node (node (lf 9887652990688889487364) (lf 3539315) (lf 999890383050342438) (lf 9887652990688889487364)) (node (lf 34637904994343) (lf 12080234548) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 1022418279878557708) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507191877809) (lf 7674584203072756809742) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 9060384822) (lf 936856480807256132) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1035953265466703926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631495) (lf 1022421579353014298) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783959) (lf 7010501419716539875348) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612439) (lf 117656804573262) (lf 6375612439) (lf 6375612439)) (node (lf 9224227824150619963546) (lf 16107044948) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612375) (lf 1022435875286089788) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 7969822184643240591382) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3490127) (lf 8191201133424225517600) (lf 1613957)) (node (lf 3154485291) (lf 1035922479140945964) (lf 3154485291) (lf 3154485291)) (node (lf 663625) (lf 1135024762163740756) (lf 663625) (lf 663625)) (node (lf 1859787) (lf 8191210129628363997196) (lf 1859787) (lf 1859787))) (node (node (lf 783705509597364358) (lf 3383707) (lf 7674692312553558081592) (lf 783705509597364358)) (node (lf 131403519221903) (lf 963869282075836468) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 1022418280012775438) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395718072385586) (lf 7674674275065304383502) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 13691297868) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 131953878499386) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048106303450790821912) (lf 1022431475360464928) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 7231979442191768993812) (lf 1007675) (lf 1007675))) (node (node (lf 158331889188880) (lf 126452897726548) (lf 158331889188880) (lf 158331889188880)) (node (lf 139100905971885) (lf 139652607492186) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 1022439174492110918) (lf 811043) (lf 811043)) (node (lf 3490079) (lf 7969876227838769135638) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 8191327234213792120864) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 11677630510) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8855473100950141190230) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 5903633721598635327502) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715087) (lf 1026915279751708679) (lf 8191291218610912624696) (lf 10805715087)) (node (lf 62125695672337) (lf 12482723894) (lf 62125695672337) (lf 62125695672337)) (node (lf 981902380672499858) (lf 1022418280415428628) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 7969876223440722624526) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 15301640197) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 9298122885732774887482) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 1022418281623388198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529118) (lf 7674539171474529533974) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894341157) (lf 1117012563281772634) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819316910) (lf 1026932871938031692) (lf 12819316910) (lf 12819316910)) (node (lf 1892455) (lf 7305550241306580729868) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 720660608948895770) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3309881) (lf 855768597770256410) (lf 286731)) (node (lf 88858040197222780681601030) (lf 98967589650476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 9298239989218691383372) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121000009) (lf 7231844329804901122060) (lf 8121000009) (lf 8121000009))) (node (node (lf 1812062219) (lf 3309929) (lf 8191147093527231856678) (lf 1812062219)) (node (lf 130304812884133) (lf 1035923578652622894) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 9298276037806919712880) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734831) (lf 8191048001141289992206) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161207443) (lf 1026919680147488820) (lf 8191237178713918963774) (lf 14161207443)) (node (lf 12148170915) (lf 117653516173366) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1022424877619511318) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 8191029990041315360788) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684796045) (lf 17046741118) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550600218) (lf 14362001486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451415) (lf 936849884207251512) (lf 69825364451415) (lf 69825364451415)) (node (lf 139654890193136) (lf 8191102048734865047574) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1597579) (lf 3293509) (lf 7674638256163890004000) (lf 1597579)) (node (lf 3825541157) (lf 125355869110316) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1117019159478976590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 792710506405560332) (lf 811051) (lf 811051))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 7010609521500759752752) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 125356405981236) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 1022425976460066828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16174948529) (lf 7674593210272011567118) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517546404981246148614) (lf 131950321729590) (lf 936857580318883910) (lf 84023517546404981246148614)) (node (lf 103916265447603) (lf 1135033558256894006) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653068439) (lf 1022435873004388378) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147449) (lf 7674638249566820237332) (lf 8121147449) (lf 8121147449))) (node (node (lf 1812127759) (lf 131950321729614) (lf 1812127759) (lf 1812127759)) (node (lf 33539064504365) (lf 119861129461846) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967054497) (lf 1022431477373730878) (lf 14967054497) (lf 14967054497)) (node (lf 3293453) (lf 7231970436092025864214) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3293521) (lf 855771896305139744) (lf 319495)) (node (lf 3959775267) (lf 8855464070661142249516) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 1080990361923141716) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 8191291194421656813580) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 3506559) (lf 7305766438277950718008) (lf 1187857)) (node (lf 105015105872015) (lf 1116991671688134708) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 1022424877082640398) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7010609502809062080526) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 1105998) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 918836583800078394) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885015) (lf 1022439171941974048) (lf 16711885015) (lf 16711885015)) (node (lf 2056379) (lf 7674728321559367811092) (lf 2056379) (lf 2056379))) (node (node (lf 2617548835) (lf 138547525812308) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 138553766936676) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1022439175163199568) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 8191246163922941165590) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646727) (lf 3391835) (lf 7674638258362913259556) (lf 1646727)) (node (lf 26941055082509) (lf 126455514972206) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 9298239994716249522262) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 6936651389728249266190) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940557) (lf 95666437537838) (lf 7231979464182001549372) (lf 14026940557)) (node (lf 97318524526761) (lf 1144016568389681206) (lf 97318524526761) (lf 97318524526761)) (node (lf 51132995625029) (lf 1022424877485293588) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131061) (lf 8191246159524894654478) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627475) (lf 15435874309) (lf 12550627475) (lf 12550627475)) (node (lf 94300641405253634983526424) (lf 9298194943326812946490) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610245066907) (lf 936839988602601510) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457101795695841518534718) (lf 6789122477532624715798) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517145063587) (lf 1035953267681312868) (lf 99517145063587) (lf 99517145063587)) (node (lf 17047216302) (lf 1144026463994495052) (lf 17047216302) (lf 17047216302)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 7010555466210603302938) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 8191246166121964421146) (lf 548899)) (node (lf 96218610196643) (lf 8043591158634331406380) (lf 96218610196643) (lf 96218610196643)) (node (lf 1026932878448541828) (lf 126450682986574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160192310947151912) (lf 6789140486433576091660) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 13624254603) (lf 3285391) (lf 8191183122324250886182) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 9298140893534214635566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1022395190134030348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 7010483402019495477262) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 102263507337270) (lf 936853182272372798) (lf 1220629)) (node (lf 837768498751226002) (lf 117653516222518) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511405016791359471638) (lf 82470016614422) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800663) (lf 7231817312605183361044) (lf 8523800663) (lf 8523800663))) (node (node (lf 103364428988556) (lf 963882479503720524) (lf 103364428988556) (lf 103364428988556)) (node (lf 105016045559979) (lf 16107044942) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523604059) (lf 124806918537272) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 7674638250666331865110) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7010591498306157215776) (lf 7158066364012550996100)) (node (lf 466985) (lf 138550008840236) (lf 466985) (lf 466985)) (node (lf 4899528773) (lf 1144046255204073550) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 7305739392490930634764) (lf 1941731) (lf 1941731))) (node (node (lf 13758505101) (lf 3375485) (lf 7674728336952530599984) (lf 13758505101)) (node (lf 97318524510375) (lf 138550545711156) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418185) (lf 1022439170599796748) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 6936768483318561112078) (lf 958547) (lf 958547))) (node (node (lf 117657945956486) (lf 12483338298) (lf 972891874896052304) (lf 117657945956486)) (node (lf 103915996995733) (lf 1144052852273938486) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 1022408385615937568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130745) (lf 7674674278363839266836) (lf 16712130745) (lf 16712130745))) (node (node (lf 6375563279) (lf 139646433083399) (lf 6375563279) (lf 6375563279)) (node (lf 1423205656064065580) (lf 136353804124246) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1777873) (lf 1022425980218163268) (lf 1777873) (lf 1777873)) (node (lf 3244303) (lf 846759199492243478) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3473749) (lf 882793494069411872) (lf 1368199)) (node (lf 12550774955) (lf 11677384750) (lf 12550774955) (lf 12550774955)) (node (lf 972891882211819716) (lf 1144046255204073556) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7584194637) (lf 5682263785514463297550) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 9060384773) (lf 8191210153817619808312) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 8486529193584326639668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1022435872199081998) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7231979438893234110478) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 1106004) (lf 14563877015) (lf 14563877015)) (node (lf 31339772698647) (lf 1026922976333381690) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711884953) (lf 1022421580024102948) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 999880487445692436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013838499) (lf 1080981567239487574) (lf 12013838499) (lf 12013838499)) (node (lf 4228341807) (lf 138553901154406) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 122052435230812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 8191327228716233981974) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646725) (lf 3539291) (lf 7674674287159932289060) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 139649654702126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59929625501773) (lf 9298194960918998990938) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484269) (lf 7674521152677973508110) (lf 16980484269) (lf 16980484269))) (node (node (lf 7674638256168252850316) (lf 95666437783598) (lf 8191210156016643063868) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 14362001462) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133264076821) (lf 124804502618132) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564565) (lf 972855591012335630) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698373275) (lf 16107217008) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280857) (lf 9372080998813587701818) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126021967331868826) (lf 1022424879364341808) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114718399) (lf 7305631311597431685142) (lf 17114718399) (lf 17114718399))) (node (node (lf 125906229436579) (lf 1080990363466727526) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 1117004865827668044) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 8191020978444014092300) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309873) (lf 6936804518712649908250) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 6125057710773940551712) (lf 1335429)) (node (lf 1035920284480454790) (lf 837764094328520748) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 1144031961552699470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 8191093036038052151308) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 3359091) (lf 8191210143922015158310) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 102266661453876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 1022405085738827788) (lf 52232238784583) (lf 52232238784583)) (node (lf 7583965233) (lf 7969714093854136991758) (lf 7583965233) (lf 7583965233))) (node (node (lf 10182981059645284720644) (lf 112159112134710) (lf 999903577189875774) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 1117010363385823286) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 1022405086678351898) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 7010483405318030360596) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128795) (lf 1035940073541779532) (lf 4228128795) (lf 4228128795)) (node (lf 105015911276699) (lf 14362001492) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 1022421581634715708) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 7010591492808599076886) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3457357) (lf 828750298540867616) (lf 565253)) (node (lf 11879653541) (lf 8412634126500250615852) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1026938369496236116) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 8191183108030599725068) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 3473789) (lf 8191291214212866113584) (lf 1171471)) (node (lf 97318524477583) (lf 9371864822732938641460) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226540187664) (lf 1022405085873045518) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 8191147080333092323342) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1080966174076698682) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 117660227125306) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 1022420480244023328) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 7231970434992514236436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375858199) (lf 119855827861588) (lf 6375858199) (lf 6375858199)) (node (lf 12685107373) (lf 126458467762266) (lf 12685107373) (lf 12685107373)) (node (lf 122060287901856) (lf 1022439174357893188) (lf 122060287901856) (lf 122060287901856)) (node (lf 3277077) (lf 7969849206241004863510) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335889) (lf 3490135) (lf 7969930276531855818784) (lf 335889)) (node (lf 11745452171) (lf 8412553062806469427246) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 9371927891819419615318) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 7231790287708884205582) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 11543085061) (lf 7674737348549831868472) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 8855473082258443518004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 1022401787740766228) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 855762000700489742) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 14630469637) (lf 12416458905) (lf 12416458905)) (node (lf 93696104703966975552176150) (lf 1080966172667183162) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909905947) (lf 1022435873675477028) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020088509751603462204) (lf 6936669408524805292054) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1351717) (lf 1144031962157006934) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 139654083887216) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099008066820260004) (lf 6124958620587021942796) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211559) (lf 7010483408616565243930) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384601) (lf 3514795) (lf 855774095328395300) (lf 1384601)) (node (lf 95119232770189) (lf 963865983540903982) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 9372081016405773746266) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 5903651735997144842254) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 12080021509) (lf 8191246184813662093372) (lf 3422773267)) (node (lf 1080961229026328720) (lf 16107044918) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632900) (lf 1022407285433204758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114405) (lf 5903633724897170210836) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797005) (lf 16644087928) (lf 10805797005) (lf 10805797005)) (node (lf 1116994424494424216) (lf 119860458373196) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 51133398294605) (lf 936845487771353136) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089213) (lf 8191075027137100775446) (lf 2089213) (lf 2089213))) (node (node (lf 125906229502117) (lf 1135039056419192944) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 8412697194487219961932) (lf 14161633475) (lf 14161633475)) (node (lf 6913040457) (lf 7010438364923710062604) (lf 6913040457) (lf 6913040457)) (node (lf 3522869) (lf 7969822186842263846938) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 7231979445490303877146) (lf 155655)) (node (lf 8412526040113757855876) (lf 1144052852877934716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681079912863791333380) (lf 9150621000632472748108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121098341) (lf 6789095450437302304780) (lf 8121098341) (lf 8121098341))) (node (node (lf 1006739467) (lf 3408231) (lf 6936768496512700645414) (lf 1006739467)) (node (lf 130304812916909) (lf 1116988373153202222) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 9298240003512342544486) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 7305604285601620901902) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 98965106884660) (lf 7674728344649111994430) (lf 14161191059)) (node (lf 3959857203) (lf 1026932871938015286) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 1130506870629826582) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982748852) (lf 7674521155976508391444) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805747853) (lf 16912449543) (lf 10805747853) (lf 10805747853)) (node (lf 33539064422427) (lf 138552156323916) (lf 33539064422427) (lf 33539064422427)) (node (lf 1567320846287716428) (lf 1022421581366280248) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2072825) (lf 6936723451720333836310) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1597575) (lf 3195205) (lf 6789194540624220913696) (lf 1597575)) (node (lf 3288670247) (lf 11543412780) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 1080989262411497550) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 7010555458514021908492) (lf 909387) (lf 909387))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 7010591507102250238000) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 12080283700) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 1022420478901846028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177937) (lf 6789149494732342476814) (lf 16175177937) (lf 16175177937))) (node (node (lf 3691175955) (lf 119855693643830) (lf 8191291225207982391364) (lf 3691175955)) (node (lf 93091568025198314593337364) (lf 1080989262411497526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631447) (lf 1022424877887946778) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 7231862348601457147924) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128783) (lf 119855827861582) (lf 4228128783) (lf 4228128783)) (node (lf 9224218816401005428890) (lf 16643981396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943790294) (lf 124807186972732) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195149) (lf 828744800982728726) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3178833) (lf 7231979448788838760480) (lf 1105927)) (node (lf 3959791659) (lf 1080958476085788716) (lf 3959791659) (lf 3959791659)) (node (lf 729161) (lf 1035953265466703956) (lf 729161) (lf 729161)) (node (lf 1859755) (lf 7674728317161321299980) (lf 1859755) (lf 1859755))) (node (node (lf 79174434898054) (lf 3408255) (lf 7969840217733447778360) (lf 79174434898054)) (node (lf 105015105904807) (lf 981883680853753908) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948553) (lf 1022420479036063758) (lf 16174948553) (lf 16174948553)) (node (lf 2023669) (lf 7969822180245194080270) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 13691314252) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 136351925076026) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900403601495359512) (lf 1022435873407041568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072827) (lf 7969849205141493235732) (lf 2072827) (lf 2072827))) (node (node (lf 1319065) (lf 131950321729620) (lf 1319065) (lf 1319065)) (node (lf 16980091061) (lf 126459138850916) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 1022435876628267088) (lf 1876195) (lf 1876195)) (node (lf 3522847) (lf 882787996511272982) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1187975) (lf 3277145) (lf 999887084515459104) (lf 1187975)) (node (lf 33538124898341) (lf 117659421818926) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698504387) (lf 9150621006130030886998) (lf 14698504387) (lf 14698504387)) (node (lf 16980517101) (lf 6124994650483552600078) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456911) (lf 1080958477495304236) (lf 972878680756518968) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 918836583665713206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076883) (lf 1022420479438716948) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389599349) (lf 882783598464761870) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107127819) (lf 15301910628) (lf 6107127819) (lf 6107127819)) (node (lf 66524279136297) (lf 9371909862027747311674) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584816600607743361050) (lf 1022421580158320678) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529086) (lf 693636812161368086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88253503491431971867082756) (lf 1135026961791287386) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 1035940071326990412) (lf 139650796044462) (lf 139650796044462)) (node (lf 7449927719) (lf 7674485122781442850828) (lf 7449927719) (lf 7449927719)) (node (lf 3440941) (lf 8191075029336124031002) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 8191210137324945391642) (lf 548875)) (node (lf 88859811084653856798556166) (lf 7527082324569524437036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 9372062994310682837068) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8120999977) (lf 7674566187574735667212) (lf 8120999977) (lf 8120999977))) (node (node (lf 9597722763) (lf 3359083) (lf 6936804525309719674918) (lf 9597722763)) (node (lf 130303739076749) (lf 1080959575597416494) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 9372081028500401651824) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 6493974567954688507918) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 1080962875541815348) (lf 7674737351848366751806) (lf 12013756563)) (node (lf 12148170899) (lf 126450682937398) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 1022425977131155478) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 5903651739295679725588) (lf 8121147479) (lf 8121147479))) (node (node (lf 87971266199692) (lf 17046683655) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178115550791936065562) (lf 14630469710) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087639) (lf 1022431476971077688) (lf 6376087639) (lf 6376087639)) (node (lf 3162371) (lf 6789194535126662774806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3342661) (lf 792721501521838112) (lf 1335443)) (node (lf 335909) (lf 126455380754476) (lf 335909) (lf 335909)) (node (lf 1035945575462789254) (lf 1135033558256894030) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 614443) (lf 6936804511016068513804) (lf 614443) (lf 614443))) (node (node (lf 11610988683) (lf 3449251) (lf 7969849220534656024624) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 126455917625396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1022431474018287628) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 747675609643401230) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 83573018345606) (lf 138547525812278) (lf 8191291226307494019142) (lf 83573018345606)) (node (lf 101716973740197) (lf 1135039055815114806) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 124804905271322) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8120901689) (lf 6936804515414115024916) (lf 8120901689) (lf 8120901689))) (node (node (lf 4228079639) (lf 131948912164871) (lf 4228079639) (lf 4228079639)) (node (lf 68723570860085) (lf 125358687682646) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827025) (lf 1022435875420307518) (lf 1827025) (lf 1827025)) (node (lf 3326221) (lf 7305757412386998288406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3342673) (lf 8191210140623480274976) (lf 581639)) (node (lf 3959775243) (lf 8855473077860397006892) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 1117019159478976596) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 8191327223218675843084) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3539327) (lf 7674701319752812838968) (lf 1140973581)) (node (lf 131403384938639) (lf 1135006070466052148) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1022425976594284558) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 7674692289463813898254) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 688133) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930791) (lf 8412634134196832010298) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 1022408385884373028) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 8191246162823429537812) (lf 2072701) (lf 2072701))) (node (node (lf 2885984291) (lf 139647037456468) (lf 2885984291) (lf 2885984291)) (node (lf 34638576148527) (lf 139653278580836) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 118753900331096) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 7969930271034297679894) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187973) (lf 3440987) (lf 6936804524210208047140) (lf 1187973)) (node (lf 33538393350157) (lf 131953073193006) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921869) (lf 9372026971011221946454) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 7010438366023221690382) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 837765197128482862) (lf 7674701321951836094524) (lf 11879587985)) (node (lf 97318524526737) (lf 13690830902) (lf 97318524526737) (lf 97318524526737)) (node (lf 46734814781461) (lf 1022425976996937748) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 7969930266636251168782) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 15436128358) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289750265880) (lf 9298239979323086733370) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610245001371) (lf 1022431475763118118) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783983) (lf 6936696430122569564182) (lf 17114783983) (lf 17114783983))) (node (node (lf 125905424130211) (lf 1080989263955099748) (lf 125905424130211) (lf 125905424130211)) (node (lf 139650796044462) (lf 963882476215369804) (lf 139650796044462) (lf 139650796044462)) (node (lf 1108016365720846534) (lf 6789068428839538032652) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211569) (lf 7674638252865355120666) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 8191291202118238208026) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 11543167020) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878649892996) (lf 1035945568885194830) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282196221107966115880) (lf 7010501415318493364236) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 10403045515) (lf 3408241) (lf 7010609516003201613862) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 9371927869829187059758) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697804) (lf 1022398488668962828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1974385) (lf 7231844330904412749838) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 442373) (lf 8191291221909447508030) (lf 46732801155093)) (node (lf 1482805) (lf 126450682986550) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 124804636835862) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800631) (lf 8191048004439824875540) (lf 8523800631) (lf 8523800631))) (node (node (lf 103364831641740) (lf 1026932874152804428) (lf 103364831641740) (lf 103364831641740)) (node (lf 105016045559963) (lf 16643981390) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418639) (lf 101163324899384) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 792716003963699222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3293511) (lf 7231952427191074488352) (lf 106501)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 1135043453861691470) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 7674674273965792755724) (lf 2056429) (lf 2056429))) (node (node (lf 112711552868493) (lf 3391869) (lf 882802290162434096) (lf 112711552868493)) (node (lf 105015240155307) (lf 139650057355316) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843418129) (lf 1022398488803180558) (lf 62127843418129) (lf 62127843418129)) (node (lf 958515) (lf 7010555459613533536270) (lf 958515) (lf 958515))) (node (node (lf 117657878806662) (lf 12483354682) (lf 8191327260602071187536) (lf 117657878806662)) (node (lf 99517816152213) (lf 112162668904506) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 1022413883174158368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114393) (lf 7969822183543728963604) (lf 16712114393) (lf 16712114393))) (node (node (lf 6375858203) (lf 139647037456462) (lf 6375858203) (lf 6375858203)) (node (lf 103916399665325) (lf 138552827412566) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564335777) (lf 1022431477776384068) (lf 14564335777) (lf 14564335777)) (node (lf 3178773) (lf 8191201127926667378710) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3490133) (lf 7674737335355692335136) (lf 1630343)) (node (lf 11611234443) (lf 95662746550318) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1144052852273938516) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 5903624714399380570126) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 783720902088310828) (lf 7674728341350577111096) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 8855464075059188760628) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 124804099964942) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 7305766415188206534670) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 14362001413) (lf 10805780629) (lf 10805780629)) (node (lf 34638307581975) (lf 1135009369000886330) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962432152) (lf 1022424878559035428) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675216444) (lf 5903651740395191353366) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11476983971) (lf 1080981567373705302) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 139653412798566) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 124809468690524) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260709) (lf 999881586957320214) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253521) (lf 3244381) (lf 7010609514903689986084) (lf 1253521)) (node (lf 103915728511147) (lf 918829986730311726) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140365) (lf 9371981937213971415130) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 7969669057857863204878) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 981880385204600878) (lf 7969876248729490063420) (lf 1204243)) (node (lf 797232803100295312) (lf 14630469686) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972254741) (lf 1022439171136667668) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 8191327224318187470862) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073868939) (lf 16107044871) (lf 120409073868939) (lf 120409073868939)) (node (lf 101716906541208) (lf 13690847308) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126021967331803290) (lf 1022425978875985968) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17114587327) (lf 7674566193072293806102) (lf 17114587327) (lf 17114587327))) (node (node (lf 99517413531813) (lf 1117019160485757030) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 1144026463994544204) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 5903633720499123699724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 7010591495007622332442) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3326269) (lf 6789140497428692369440) (lf 1597573)) (node (lf 1035923583082487942) (lf 7896044227642150830124) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 1080983764853276750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007725) (lf 7010510422517748121612) (lf 1007725) (lf 1007725))) (node (node (lf 13624369291) (lf 3391859) (lf 8191246172719034187814) (lf 13624369291)) (node (lf 1433647) (lf 837768491972378676) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1022407284762116108) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 720654011879129102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147925139) (lf 112159246352438) (lf 7674737355146901635140) (lf 12147925139)) (node (lf 33538661720085) (lf 1135024762163740726) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 1022407285701640218) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 7674566191972782178324) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612443) (lf 1080976068271767559) (lf 6375612443) (lf 6375612443)) (node (lf 105015911211163) (lf 14630469716) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070935) (lf 1022424880169648188) (lf 14967070935) (lf 14967070935)) (node (lf 3227913) (lf 7231952421693516349462) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3490125) (lf 8191183119025716002848) (lf 1155205)) (node (lf 12416524453) (lf 8855355984270085161004) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 1035945568885194836) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 7010609501709550452748) (lf 2056431) (lf 2056431))) (node (node (lf 3154255887) (lf 3506557) (lf 999895880608481328) (lf 3154255887)) (node (lf 131403519221927) (lf 1035926877187457076) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396716465226405969936) (lf 1022407284896333838) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811091) (lf 6936804512115580141582) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 1135009369605242938) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025317) (lf 119859250413626) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882073) (lf 1022421579755667488) (lf 66526426882073) (lf 66526426882073)) (node (lf 1024123) (lf 7674692292762348781588) (lf 1024123) (lf 1024123))) (node (node (lf 6375858191) (lf 125353251864660) (lf 6375858191) (lf 6375858191)) (node (lf 139100906021037) (lf 131956025983066) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 1022431477910601798) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 855766398747000854) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598033) (lf 3539287) (lf 936836689597956128) (lf 598033)) (node (lf 12550758563) (lf 9297996778346138517550) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 8486529212276024311894) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 7674512145478718750734) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436088337) (lf 11543814188) (lf 7969885253729721565240) (lf 5436088337)) (node (lf 1450033) (lf 9298239976024551850036) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1022405086275698708) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8191210130727875624974) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 14630821978) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407757334) (lf 8412679170193105797178) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 124805576359972) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549821) (lf 7010456384819777716246) (lf 16980549821) (lf 16980549821))) (node (node (lf 29140078338083) (lf 1026940570734198874) (lf 29140078338083) (lf 29140078338083)) (node (lf 8523341879) (lf 138555109113976) (lf 8523341879) (lf 8523341879)) (node (lf 1062975421309026468) (lf 6493893502061884063756) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227943) (lf 7231844337501482516506) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646745) (lf 3375461) (lf 7674728330355460833316) (lf 1646745)) (node (lf 103915460059277) (lf 981880382318821422) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 9150621013826612281444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 6493947546356924235790) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570256915) (lf 12080685108) (lf 936852082760745020) (lf 5570256915)) (node (lf 1080961229026295952) (lf 16643981366) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974708232082422267924) (lf 1022408384944848918) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114357) (lf 6789077440436839301140) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684894363) (lf 16643981319) (lf 12684894363) (lf 12684894363)) (node (lf 136351858360472) (lf 125358016593996) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725718605909) (lf 1022435874480783408) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114800369) (lf 6936714444521079078934) (lf 17114800369) (lf 17114800369))) (node (node (lf 6641602578041397330052) (lf 1135039056553410672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 9371927886321861476428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040425) (lf 7231799293808627335180) (lf 6913040425) (lf 6913040425)) (node (lf 3359031) (lf 828747000005984282) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548871) (lf 3227961) (lf 7674701303260138422298) (lf 548871)) (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 9371981929517390020684) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584129097) (lf 6493974566855176880140) (lf 7584129097) (lf 7584129097))) (node (node (lf 1812045835) (lf 3211625) (lf 7969786164642314584102) (lf 1812045835)) (node (lf 130304007577741) (lf 1135002771931119662) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 9298276032309361573990) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449731119) (lf 7674539167076483022862) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403111059) (lf 981883683739484212) (lf 7969876249829001691198) (lf 10403111059)) (node (lf 3959873587) (lf 1135019264605519926) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 855766399216762902) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 7969669061156398088212) (lf 2023543) (lf 2023543))) (node (node (lf 12684894357) (lf 16912539772) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550665770) (lf 139651667968076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 882806688678707256) (lf 1826911) (lf 1826911)) (node (lf 2072817) (lf 7305658333195195957270) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1204363) (lf 3227973) (lf 7010555469509138186272) (lf 1204363)) (node (lf 3825541159) (lf 117659287601196) (lf 3825541159) (lf 3825541159)) (node (lf 963880284776317062) (lf 1117018059967332430) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909355) (lf 7231916387398939181068) (lf 909355) (lf 909355))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 7231952435987167510576) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 117659824472116) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364581849158054887438) (lf 1022421578413490188) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175177905) (lf 6936723447322287325198) (lf 16175177905) (lf 16175177905))) (node (node (lf 5838659603) (lf 125353251864630) (lf 999906875724759108) (lf 5838659603)) (node (lf 93091568025196665124454420) (lf 1117018059967332406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 1022425977399590938) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 7674584206371291693076) (lf 2039929) (lf 2039929))) (node (node (lf 6375612431) (lf 126450682937351) (lf 6375612431) (lf 6375612431)) (node (lf 9224227823600260169882) (lf 16912449620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967054545) (lf 1022439173821022268) (lf 14967054545) (lf 14967054545)) (node (lf 3244301) (lf 8191183113528157863958) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3211601) (lf 7674701306558673305632) (lf 122887)) (node (lf 3020251147) (lf 1135001672419541036) (lf 3020251147) (lf 3020251147)) (node (lf 13490512069) (lf 1080989262411497556) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 8191237151226128269324) (lf 2056363) (lf 2056363))) (node (node (lf 95667176464518) (lf 3441023) (lf 846777891189915704) (lf 95667176464518)) (node (lf 96218744414351) (lf 1026919677798547508) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 855762001170251790) (lf 16174948497) (lf 16174948497)) (node (lf 2056437) (lf 828740402936217614) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 638981) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 138550948364346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601361141784) (lf 87967574753312) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2089211) (lf 855765299235373076) (lf 2089211) (lf 2089211))) (node (node (lf 1319057) (lf 131950455947348) (lf 1319057) (lf 1319057)) (node (lf 16980091053) (lf 131956697071716) (lf 16980091053) (lf 16980091053)) (node (lf 1892579) (lf 114355853819984) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 8191237156723686408214) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253511) (lf 3342681) (lf 6789194542823244169252) (lf 1253511)) (node (lf 24741897609229) (lf 119858445107246) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504331) (lf 9371981935014948159574) (lf 14698504331) (lf 14698504331)) (node (lf 16175177933) (lf 6493929531958414721038) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940559) (lf 1080958476085460999) (lf 8191327247407931654200) (lf 14026940559)) (node (lf 91882494582086001678942224) (lf 1116994970222805046) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972369477) (lf 855765299705135124) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131109) (lf 8191237152325639897102) (lf 8121131109) (lf 8121131109))) (node (node (lf 6107389979) (lf 15301640199) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136281) (lf 9298140900131284402234) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825607806998102042) (lf 1022424878693253158) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 8191048005539336503318) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 1135026961925505114) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17047216314) (lf 1117004865827618892) (lf 17047216314) (lf 17047216314)) (node (lf 6912794663) (lf 639588119074684940) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 6789140494130157486106) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 7969876230037792391194) (lf 286739)) (node (lf 88859811120682653817520134) (lf 810742496161595436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 9372081008709192351820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121098313) (lf 720652912367501324) (lf 8121098313) (lf 8121098313))) (node (node (lf 10403029131) (lf 3391851) (lf 7010591501604692099110) (lf 10403029131)) (node (lf 130304812884109) (lf 1116988373153251374) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697860) (lf 9372081032898448162936) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718439) (lf 6789122473134578204686) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 1144013269854748677) (lf 8191246185913173721150) (lf 14161240211)) (node (lf 12550824099) (lf 138546787237942) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1022431474689376278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 6789095454835348815892) (lf 8121147447) (lf 8121147447))) (node (node (lf 103364831690900) (lf 17046757502) (lf 103364831690900) (lf 103364831690900)) (node (lf 94905178124557991190806554) (lf 15301640270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451407) (lf 1022435875017654328) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260675) (lf 6936768487716607623190) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3162439) (lf 8191147090228696973344) (lf 1597587)) (node (lf 3825606697) (lf 131952938975276) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575395639430) (lf 1144040757645852750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133264657432618) (lf 7010591487311040937996) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758472331) (lf 3187075) (lf 855780692398161968) (lf 13758472331)) (node (lf 91277957943850287122169870) (lf 131953475846196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1022435872064864268) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 8191102044336818536462) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 139646432886791) (lf 8191327255104513048646) (lf 963853893275631750)) (node (lf 101716973740181) (lf 1144046255204073526) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1022439171539320858) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466033208) (lf 7010591491709087449108) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375563287) (lf 131950455947342) (lf 6375563287) (lf 6375563287)) (node (lf 68723570860077) (lf 126458199326806) (lf 68723570860077) (lf 68723570860077)) (node (lf 14966988961) (lf 104460249169982) (lf 14966988961) (lf 14966988961)) (node (lf 3162383) (lf 7674692293861860409366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171591) (lf 3375445) (lf 7305793446681575456800) (lf 1171591)) (node (lf 11745468587) (lf 9298239971626505338924) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1144040757645852756) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 999876089399181324) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 1105925) (lf 7969849224932702535736) (lf 2214731791)) (node (lf 131404458745999) (lf 1144013269855010868) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 936826794463068174) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 846754801445732366) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 1089620) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930775) (lf 9298077849736501100602) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043081) (lf 1022418281489170468) (lf 136903762043081) (lf 136903762043081)) (node (lf 68726792364093) (lf 936830092528189460) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11208532131) (lf 1026938371845161046) (lf 11208532131) (lf 11208532131)) (node (lf 4228341815) (lf 131956831289446) (lf 4228341815) (lf 4228341815)) (node (lf 7315693605) (lf 124809066020952) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 936831192039817238) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253509) (lf 3473755) (lf 7010591500505180471332) (lf 1253509)) (node (lf 33538124849165) (lf 136351119769646) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 9372062999808240975958) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676909) (lf 7231799294908138962958) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 11678031918) (lf 7969849227131725791292) (lf 14027071633)) (node (lf 132503030849709) (lf 639030) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076869) (lf 1022431474555158548) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 936826793993306126) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627467) (lf 15436144742) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 9372026955618059157562) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 120410684874907) (lf 1022435873809694758) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783967) (lf 7010483406417541988374) (lf 17114783967) (lf 17114783967))) (node (node (lf 99517413499043) (lf 1117018060974129252) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 1026932871938080844) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 7231790286609372577804) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244337) (lf 792718202986954778) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 8191327230915257237530) (lf 1138821)) (node (lf 783718705347707014) (lf 1116987273641377836) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 1080981565829988430) (lf 1630279) (lf 1630279)) (node (lf 13282196226605524254760) (lf 7231862344203410636812) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 11476787339) (lf 3457393) (lf 7674701309857208188966) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 12080037940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 1022399588180606988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211025) (lf 7305631307199385174030) (lf 7584211025) (lf 7584211025))) (node (node (lf 10182836929063844724740) (lf 1089590) (lf 972881979291402302) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 131948912214070) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 1022439171270885398) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 6493974571253223391252) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 1026932871938015239) (lf 2214813719) (lf 2214813719)) (node (lf 103916399648923) (lf 16912449614) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376054863) (lf 999900278990553144) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 8191147084731138834454) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3342663) (lf 7674674284960909033504) (lf 172037)) (node (lf 11879653543) (lf 918828887218683948) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1144052852273938510) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 7969822179145682452492) (lf 1941707) (lf 1941707))) (node (node (lf 13758734477) (lf 3416479) (lf 8191246178216592326704) (lf 13758734477)) (node (lf 97318524510351) (lf 918833285667848244) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396576851988690042896) (lf 1022399588314824718) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 7674638246268285353998) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 102263641767994) (lf 999913472794525776) (lf 1253401)) (node (lf 103916265447589) (lf 12482887738) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 828750299010629664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 828743701471100948) (lf 16712114361) (lf 16712114361))) (node (node (lf 4228046863) (lf 117656670355540) (lf 4228046863) (lf 4228046863)) (node (lf 12685107381) (lf 139652339056726) (lf 12685107381) (lf 12685107381)) (node (lf 1777825) (lf 1022435875822960708) (lf 1777825) (lf 1777825)) (node (lf 3195157) (lf 7231979443291280621590) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335879) (lf 3408215) (lf 7969885240535582031904) (lf 335879)) (node (lf 11745452195) (lf 102266258800686) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 8855419057754612645974) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 6789068429939049660430) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 810742499852582956) (lf 7969876246530466807864) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 9150611980239078457396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586579) (lf 1022439170734014478) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 7674701296663068655630) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 14362386518) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 1144016568389845050) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 1022425978070679588) (lf 1794139) (lf 1794139)) (node (lf 14020088513050138345532) (lf 6493947550754970746902) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013854883) (lf 1117010364392734806) (lf 12013854883) (lf 12013854883)) (node (lf 8523341883) (lf 136355548954736) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 5682236762817187397644) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309861) (lf 6493974574551758274586) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384593) (lf 3342685) (lf 7674692301558441803812) (lf 1384593)) (node (lf 97318390292621) (lf 8412634127599762243630) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458639373) (lf 9298239996915272777818) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 675618015605342222) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 98964972421172) (lf 882808887232200764) (lf 1543675923)) (node (lf 1080961229026328744) (lf 15301640246) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 64327672045637) (lf 1022401787874983958) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 999877188910809102) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983751221386) (lf 16107233392) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136351858458792) (lf 13690896460) (lf 136351858458792) (lf 136351858458792)) (node (lf 1126020317460381850) (lf 936845486160740400) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9408965512754617893054) (lf 7969714098252183502870) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 1144040757645852677) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 8412679180088710447180) (lf 13624729795) (lf 13624729795)) (node (lf 7584145509) (lf 6789077436038792790028) (lf 7584145509) (lf 7584145509)) (node (lf 3424565) (lf 7305739400187512029210) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 738678305993293856) (lf 1138823)) (node (lf 1035923583015338118) (lf 8412553061706957799468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 1135026961187029070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 7674593209172499939340) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 8191291208715307974694) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 837768492375031860) (lf 26941189349415) (lf 26941189349415)) (node (lf 61029271347279) (lf 1022408384273760268) (lf 61029271347279) (lf 61029271347279)) (node (lf 16175194321) (lf 8191075022739054264334) (lf 16175194321) (lf 16175194321))) (node (node (lf 12147957909) (lf 8926117942) (lf 8191246189211708604484) (lf 12147957909)) (node (lf 64324987297813) (lf 1144031961552699446) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 1022418280818081818) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 7969714097152671875092) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214780943) (lf 1117004866834595916) (lf 2214780943) (lf 2214780943)) (node (lf 9224227824150620029098) (lf 15301640276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587355) (lf 1022425979681292348) (lf 17114587355) (lf 17114587355)) (node (lf 3260681) (lf 7305739397988488773654) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3408207) (lf 7010609512704666730528) (lf 1220741)) (node (lf 12416589993) (lf 9298077842039919706156) (lf 12416589993) (lf 12416589993)) (node (lf 598085) (lf 1080981565829988436) (lf 598085) (lf 598085)) (node (lf 1958091) (lf 7674701295563557027852) (lf 1958091) (lf 1958091))) (node (node (lf 5301985295) (lf 3539325) (lf 7010609525898806263864) (lf 5301985295)) (node (lf 105015240155279) (lf 1135006070466002996) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 1022408384407977998) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 7010591488410552565774) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 1135009369739460666) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025301) (lf 125356808634426) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865689) (lf 1022424878290599968) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040507) (lf 7969840197942238478356) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613844508694) (lf 125353386082388) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 16980091067) (lf 136354072559706) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 1022435875957178438) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 8191210135125922136086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598041) (lf 3178841) (lf 8191291205416773091360) (lf 598041)) (node (lf 12550758539) (lf 112161863598126) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 8855464093750886432854) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 8191020979543525720078) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 11543830572) (lf 8191246182614638837816) (lf 5436219409)) (node (lf 62125695688749) (lf 9372026952319524274228) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 1022407285298987028) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7305793436785970806798) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 14630469639) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 8855401027962940342330) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961290) (lf 1022439172210409508) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548161054703804) (lf 7231817313704694988822) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 29140078370853) (lf 1026940570868416602) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 139654620758136) (lf 8523341871) (lf 8523341871)) (node (lf 1099004218327990436) (lf 6789041407241773760524) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260711) (lf 7305631313796454940698) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646761) (lf 3424613) (lf 8191291207615796346916) (lf 1646761)) (node (lf 103915728511141) (lf 1026916379263615022) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 9298194966416557129828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 6789095451536813932558) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 12080021511) (lf 972880879779774524) (lf 10134659219)) (node (lf 1080961228892078224) (lf 16912449590) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974726246480931749908) (lf 1022413882503069718) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549861) (lf 6936651393026784149524) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094669) (lf 16644104312) (lf 10403094669) (lf 10403094669)) (node (lf 1116994424494424216) (lf 126457528238156) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725718605901) (lf 124806381666352) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089209) (lf 7010501420816051503126) (lf 2089209) (lf 2089209))) (node (node (lf 8412490009117514285188) (lf 1144046255204073479) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8486529206778466173004) (lf 1613893) (lf 1613893)) (node (lf 8121098343) (lf 7674521151578461880332) (lf 8121098343) (lf 8121098343)) (node (lf 3408183) (lf 8191183115727181119514) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p32537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82484747558e7a1d528a9c24922a549be13a864a855b081c16e82aca37b166c4a448c18ea646f4460484191322102875c5d121d520362c587628f2f1e5c406525789ea495a936c3130dc149ae01e804105de093c14a489f915a132c44f5269888249428b7d16f0d8549469288062a4cf0adc15f83a6a4cb018c92880aaa4c71a242f745d98b8a1bec2ec488191322202930c3dd15c51e76452879d00c5497e25d9239a472018a43fc87f115a22e292ec2b904311efe45787bea4b7154c040524382b6490a44ec8b7113a1b0a92cd25914320eb45055259875e0ec454d479f8f3e018a92bd2530232495643087b791621eda929c43d0a8d49463d2879aa49f1f2c0e1524d82a604b2925c4c7010149265f083d514e120064568800a46b1bd463dc8ad113f227c3614863914a218a3d7c8af0f5d31c61f382d2986f48d463d8c370b1231c2923c8470f4b22c43d25235a48e162c91a524798b2165460f524586a646ca921c0ed010149060778080a47f018c0f387d10f351e7e3cf811911261eea91ec5472363018c8d88864a47348e43ce523b90c648e645288488fa722943e9523782be020291ac58f183148ce32f8a2aa46309141d7838aa45f0bbc916c68d05ad187e8a486ef0c3e1d42915c38b102e159a914c4d907f2109a90bc7490aea15cc31f9216a44f484c2bb864b09c2137c12a922584a200ca447c3bb111d488e0be904aa4430c4418791e0902f205c4108872a43f1d0c1e891f286bf1c6c1af424b848a092c0f24859915a216290ec821102d471e3a183d1238d486e3a18307079e0e1a460c8c1101a1d9639f87650d760e1a29ac4ad0a6948668b688b2a42f1b443bb47118e2219fc3b1521581ca0312909c6430db615da1afc12906bd484611f837ea3cb1d2c8a083a522860c3c18891e4a41f46c403151418e96192412e825f2281201e4528806901721e440548918cf21d8a317c8910c5d483634682d2a3c71d2c36f830f0622478c2bc520b89e64462903c74b240e15ca904c74b02e615d42b98649240f1b7c1d348b58dde2b2a3c9c79311694816257869ca40719a42608494a3ab1d0422c865d23a91e5e3cb88b30ea5480612c864aa3ff1d2c12c83e10d261ddc36983a6a3df47bc42c51fd8e9609641f08693073e1b4c3bb51f98cea47e28fdc253077647e605b829690d3230c43447698e7e1da28fbc6830ed147d60948fbea3e71c543b346b38e7a230446287970f2622cc43585630ac2187c359875085f7041c09a42f785f601dc17b453585ba1a72297c5350da214ba8f8c6850e7e1c541ed8764a3df22b446345e98b7e17a23adc65d0dde1d6a8f6c2350bb547ae2e385cb043122363cb888d0c5d21c631788b3118622323cac79510e147a632e857f22bf163c39f91e90ea222cc3cb88691182457a8f4c58f08b61a0c39f86af0d661d8c8b4855ea3cf22dc43551e588ce478e2328032a3c3118c22f8032a2d345a443551df877a19cc14951dd8b92172c01951db8e2616543b151d9917620ee44c883aa3af133c2bd855ea3ab23143c9886b11821e5c459857f0ea21acc2af51d38cf2474639f8764a39f17143379192a39b46f4460437986f218ba8e5c0e905f9472605b8298a38f0c1c1c351c5899a143a3b1c73f0ec5470e43488c3107147060af837ea37f21a48dec8c311651fae44c87eaa3771cfc12483d505621dac8dcc7eb11322322097c0c9018e009c03a812ea36f085c348821aa36b03fc09051b386da018c40491b191261e7a8d7c3f108510d2e0208235039e08021a0c3410d9a0d2a8d6c053046e0ae410b51ab89b215ca8d4c10502061b828d1c309073d416e22484c8a0af468c82b843520b5469e118823320494696222844320b5468e21b844120a9468601f81570101467e2e385eb0c9546760e781fe858b0154162519b875e203a8ccd1930c961d240bb504f887210fc82742c587ee109a130c2c5073a07541305197888610fc8285195888e112424751938e96094c325518b849e462a80dc229045a406a8c8c053047202028c7c56d0c95463612786750a4f118432545238a4e148c370518b8d220b528c4c28305fd461e1be83750dfa0d228c2c17902fa0d228c1c18503120d223e8c8b10fa145ee029917aa30308d402981cf043545fe8be8ff302f638b28bec18902fa38128bcc2b922f145ee10d801b010145e60298237043920be457882ea2ef12fc04051758e7e1c541ee876aa2e745c43ac88b30f2e203444d83870c561b0a8b8c61b0c421b0c1c3916f913e22b4408516d918620328b5c73f060e1c541c791590ec945a63c988c4a27f44fc2bc5167a1d638f423890eca2a316f437a865b22a145961848348a2c717142ec51618e9211842bb515f8e7e1a0c22d87630d72157a8aec167071d06fe09481bea2b7102401951558de2197c1d88752a29f1cfc8ad480f8e7e45543cb88b3229e203c3c988c522b71d9c3b486af0c321d4a8a7c3890d6a453a8acc8c522af22dc40751558e7e203446083890d761d9a8a9c305070d45460f185d2a29f0e2c3108752a29b1cfc434886b0f2e1e4c45988c50ea218643b1488f84a60e8a1bcc8b7111d0dde1bc807b06ed452e372865d0ea545263a084cf0afa157a8a3c8c3118145163ca88caa28715dc36f83a4a28315dc89fc4df09c200ca89ec3f7085d44ee03a807b05fd) (ReplayFast.packedGroup 6 0xfaa25cd23909714bfe46287930ea14bf632b86ed0ea14bee04b80c8a5f3094c8d152f783de0a4a97ac4cf22994bce2308570a5e31c748f652ef87ea1032976c675016e1252974c6f718f54536377857d0c3e45342af88c525d147be8f78510a5d7208442452e98c4a1d8a970d2db0a1d47b62f685f30c621a448f692e1042d4b9e8e68752a5cb1a442f652e390aa22f2970c1cf0bb54b7e1f88426a5bb1d4c90c8388a5b7105c2f652d98d1e1c8422585eca5af1a3c39085eca5ab15f4969c65722bd4b46096802701914b3e45e8750a59b100c4168062a59714ec28752c98e7e0f5c182876b113a2312953c66b254d47ce20091f2a58f025406152c58f2622a2961c1072583054409652bf84a60e9295ec3b707494aee11f8374a5731e6c3f0820aa56f0b5c16c825704354ad6114879ca56709641cf52b1a552158a957c09501914ab63cd87f305d147ce2bd91f311114aae46291e711114aa68df87588c3f479c3c9861e8f7f04ac3df878ea54f1bfc8b152a5812a4852951c09501894a86182838ea53f19743a8529b8dca499e32e857f248649968df8750a4bb039c063524389a615fc918c4590abd48ae267922788b6157a8f9c4fb10a221b28ebc10702591376297852d09ba04b28e4c59d09b215c28ddc249071d462607280c6a2e7090c317488988b222228b8c03524c945ae3a49226a2bb1d0c91551538e7a45ca8a1c04f2535187e39e861ea27f1d2489f461d8c3a45c2461c685237522c63a59142915f1d0c8ae48ad87a245aa455c74b24cd22963a191529147014c92e48a1847e490a125c0390495226e3a19230913305441ba412f80a204ba44bc6752391224e39f91f291131d048eb487b81d2462208bc037022d079e01c81e683d300e40f441e580720792202c03b0809100e01d8402814f00d405340a9806a02a2051c0350145029601a80a4815700d4055412b809204aa060c04701810836025820c841f012c107420b8096082a08dc037023508460258210823300dc08c441d809a107220fc04d083d106e026841a8ecf1cfc3b347a191861e823fec8c30ff9005644980149053224c41447df91261f7a3eac8930fa91ea644987a88fe3224c3f84833914a2222413c8a5104d1f7645287dc8f7322943dc4821914a20ca401c82110051fee41087fa8fd320843f447c590421f1242dc87b10b5215643d8854907b21ec41e47c390f61f0a317c8990c5d222e44c889690ef22b445547f7915a1fda428c8ad10a1207e40f8876905b207c4164867903e219a426c81f109920de40f883690f321e444547f390f21fca3f0c8790fc11f5e43c87d6904b22c4412478d915e1e323ecc8af0fb11b0e45186c28f47228436147a191361b0a031c7a300c51e6e3d080628f331e6c031478f8f32018a00ac78f00291e463c88014a53b100432c86f308fe028414c88b783b6174a1c5c59307ae059c1c486c10e7e0e2c31686bb0c4e1dac435c8c5116e21ac2b351f78e7e47da1c3c743070d0e3e3a1838e87131d0c1c4438d8e860e323a8c73d0ea11d6639e87588eaf1cf43ab514b8e7a452a3b5c73f0ed5158e3a085628acf1d042b3455f8e82157a2b0c7410ac115963a085648ba716f42e9528b80aa4a2a944c04f251149fe2e4927ea49b01449265215809e4852931c5c724c547ee33a91faa4eb199c93a522980aa48a2447c74b111d48be127922ea36f014c8db51ed8b8a47b28dac03f236946be02a91aea3bf094c8ef42fb80a20bea8edc68323b546ae3a491aaa3471d2c8d1519d846a4672130c09b04c1085e02982168433014c10c421b80a6086a10fc053043d10ae02a842a885f0154217442980aa10a2213c055084d10b602a842ca27b015489e47778e8e1dda10ec053043907fe02081fe8aeb1d242ba45738e9215ca1d3c74b074d15e63a485788ae31d242b845778e9215da0ecc5cb03b10ff62e483fc8193013c06445f58b8e17d2098c051026104d602881348267014409940c7809e031a061c04f0185031602780c4817300f405c4121807e0482096c0510259176e2e285da8bbf17142ef45f38b8e17ca2f8c5c70be117be2e385ee8bdb171c2f641fd808207f2102c04104090806020820084070104101440f8086103a206c0430819104e02184128823010c2084415808610521cfc74b073d0e863a583a087471d2c1d143a58e960e928aac73d22a917762e285dc8bc317142f0475f8e8a1d7a946c04f251949ae334926aa4271d2490951eb80a647aa3c6c78d00294a6e061809725330264325529780c6045c3db879aa52b2f6453882df14654a4e21585c907f21b82948c64504be097437084db89b613740195257828a00ec92b528f805e009c2345145832a063c04780b890871cfc34184a90ed64514421528d81ce4a22945c3f708514a2604c80c4a50f013c02982d4a50b196c0f18270a50701542975281a1021744893501fa0a6174480f527f8896113c1fe525b8aa2496a887cbd308322ed27eecf511cbe12747a64f719dba445424e910e9d2b3a547b881ab1fb949f67f18f7903563a723cbc73d0f2d49ee1ea868511831cf446051b3828646ca93cc6ed0cae16f439e887d0fea22cc2e9832709f21d6293bc6ed0cae1d4e39e87528ff31fe43f3c8990fcd49d601e8043098212628a4c45b229149ce1db9271807e010437e9164a11f)) (q (ReplayFast.packedGroup 6 0x17e456d54bb954a2aac2008aa0a97310d43cc54958b8a172ca4a54b7a2da1fd2a5acd1f1a3a0c6c66d54b38ba234faa58c04d00923432a57c5c50b8e30f42fc8c3aa95b1b3c36d85c70b9210a429954ab89f22b1aa54c62d0ac9529e69f84f51a8952962e285c90821528e152879aa9430d4c67c549f8aee2efaa48c03f292152766a785d11b11526e10d82d2a92f057c040823f292d52661a582d2a92f08f414a5495847a0802a49cd391a620c6c66e4dd19b8637442858d16a923040404791dca91f0f2c3bb548d878e522e37f875ea91305c40b68032a90f19e438491d0a67f1c0c99f51b1a3621502a42c1d70625520e3379162a903112c2aa547f87e21042414c82910c951f63e4947b8f6e045aa3cc10b026951de11c821aa36b05348da5475839e07f2842c2ab210951ce1a585eea8e30c3c12e839ea8df19b420485e0a66319d414c417582ea4cc2a36c7330e6e1b82a35c0e3258d51a635486a30c95519e2308574a3c71b7c8f1513f8c92097412f913ea29b133c2c7914ca8cb1c548e85463805a08029a2c8a70e5d490e921857f2689518632f945fa5ce1d8aa2ec14f0261516e36f856b22820e9aa2cd1bf0ac9515e3a891bf244d4b3e3ca8651259d48fe116923ea8ab168c3bb5453889210b2a28c1510265478e2bc846723c5513e26c852c901b1c4c406544d8ad64792927c79d249d512e3378296a893487446691d0a88f16748d554458b3a4bcaa21c0d705ca028c3d287eca8834744313838689d31fdc43b8c7b064a13a4397543f8e4a17b2a1ed2ef081a0fc42964883910221ba41ec47f107a220aa1dc3030f4150e620c91db0b2a232442084a4a86f0ffc23c5435848a0e1aa19c1cf042d06fe1ee81bea8631b4c1a1542f8b3a14b2a16c1fb0cde0a4aa15d14723a150a6368873aa84f1bc41d68752a84b0ffc45b533f8cde4cfa9b3c74b26cd508e3778750a84304c4085c10b02121b82a0fc257042a1a44169541da7ce1e3a24cc4990c6e1242a0dc30b06e95066187825d0749505e08b836910161ef2a0ac5e70419504e33785daa823000c05253e78fb24f9c105540f8c72192424a540d86760482a05c04d00923f2a3f9c68f0eed1e6e3cd87f305cd48fe0258039039648fc10687d90f9e1e3c30381e6905b100c41687aca73b01ec9ce54098c6218fc24a54078bee319291fc0390c0217dc91f540588721e72a01c07f05f9500631b864905254ffe33993fd8e021d7a245c4830916192a9fdc14501ee142c09553d381c24f4a086c10d0dc14fe607b8118a7ef074c100451d8a3a4b7a9f9c1170012028a005c05f00ba002c00793f28f571f5c3d553f58fa61e9c05153f381464e7e9cf8118a7e3017403082a5010a083405387a50fb54fbe2948426a7db1edc08c53eb8f4a1ec29f4c66f0c9609ec2ed53e7853a030a9f2c08501811d9604680e101891afe3a186b70c5e204c46487648d6f1adc35f93e3a3a24f868ac8386a7bf094c95f83bb06120c3c14b829927bb08ec10053db868a0d249ecc23d03fd4f5e3a5874527ab49645598a3307562d1a9e9c08d01714f4626c8530a79f1bcc37a86e715954f3651883af16894f2e30c91d0a2a70c1c8a946bb8d760e1a9e4c0d1019e40aa9e3c0dd01a63a32792c037007600e4792484b90f2212a9e2c157069135be6df85e71add4f0e2798118a78305441be53bf8cbe1bbc3a952c5a58a1d529dec4db0a614eee36986df0a614ee60e581e4a76f0a040ff53b5857e039417a53b384a60e8a9d8c6cd07494ebe0a78132a75b038c06353ab83563a4a9d4c7f706494e9e1819336a74b09649b553a38dca1d529a4c4cd26914e8632c936ea73f1ea43dd539d80ea0bf29cdc259074d4e6622c847ea72f1c243b347578cba1d5a9cac1070261157e312855ea7270c0c1ac539184860aba9c7c25307760e7a9c6c12906b14e2e384935ea70321cc3ca921d11964e029c4c3dd11254e1e1818c7aa70b18b41c7538387be1d9a9c0c3d70ed21d9c31386bb071d4dfe1ef937e914b0eb4452537f8d0a1da29bec6ef0ea91c2e3858c7aa6f7093c14b5379849e0b5a9bbc24f0c954dd606a80aaa6e7059c1c64a3d8cba28f2525c6570cbe292a2b0c4cf0ac14dc634983e10eed4dbe20085d2a6db0edc184923926d14dae1db91a2a6d30edc99a536786124a448d1536584760bf29b1c45b0d0e12aa9b0c3970dc14d7e3a891cd0ecd4d7694883a4a6b7171c9acc7250dc14d5e3819162a5e31bec97853558c52157a99cc6f10cbe4ce29a9c08d00654d4632f8750a69f19fc99b88c722e94d3618186f1266d4d2e3419174a69304a49a3c53b0a214d1632e92a8a68704a420c8514a6830534096533f83f6176a99ec71510da1e5463d88cb0c4645d251ec65f14794cee39285eea6730ec43ac53378b7e1c6463d533586120e82999c3cf16dd45ce3439172a663097c1d1532f848a0ebc90d42af817e1a1c157532d8dca1bbc628532b8f4222ca994c30706bd4c9e3248296a64b054c09947fb8ff61b0a991c6230ec54c868df8562a63f056c1be531d86120d1295fc3bb257d4c6e7e9819f1de94c66145864aa62f053c09652cb899a4b2a98ac66f0bc14c4e3368410a62305cc8f2530f88c24bb2986c17322c14c2e3399309878e1d7a983c4cd09f54c161ca83e6a607094c1cf530186121b8291cc3a504b2) (ReplayFast.packedGroup 6 0xbbc9bd53f1a2da0e1a9e1c70303f6225ca37825504a200cc186811d0691205e40b838ca6af186431093e2856302fc34383df0b361dac46487eb10820ac431684aaa46f08fc91b52df8d2217c294cc23b05020bfa7d5c40d2a6a10427c7c6710ebd3e1639285f29efb012409f879c9dff07f49ab81fe9bf308a42e881cb03cd341637d85da904f003406047f184b60b3494c47dd81ce4a8a2fdc54b0a5d175607c81452785147625084b68a3319a43564517829654b2003c03b104e1e74003840282bb0394963400b80163eac21e8fb1087616cc7d7400b801605747d643358c621904149415d886a3ebc21b85b31f6101863f887cc80bf1c7c29b400b88620fc4aae800b081a3ecc0308f5b00be3bfc2798fb10a323ed426185b50baa3db2030c4312aba058c03083f1081a12242da8190801755741f8805d00163d6c2228fb10a323ed428b8df9010e54842358fb30ab202943d6881f0b05002e005805f1dfd020e04e809b0c95017e218955d066a017c030c4451f61017e08083f102b21034a3f8121090e1c0c2ed400baabe37e42228fb10a3a0cd47be80550086017c02e806108621f747b6815d1a0a1f6ca90846b01061e9c3dc81190236003c18d8f99114246447c78f8504d6002c2fd93f1041a39ac14e92c6810754e40528e6b01060312682c05f00ba10c43d287b70232046c004831b01463e6413588a11f1d1f762228fb10a3a0fc4aae85191f6a17560d392a31cd514761f8955d0a323ed407780e71eda069c73545178912548219ec30b00650cd6aae955f07e2015402184311a0a340c2ea9521090251fc2eb84451f62147496f91af0a2e1b840e98335006646a40868192866b341468183351cd6025c325869124b90cd604180271a0634142228fb10a2e1b840e985e308d637e421880bb2ac2026c325919f0d121a447c287dd066a0a5c078854d06791f7603d81f90b6a04840ca433583a6017c03081fd062a0cd477f95370f4e1ee43ee8117001e08341528f8f01e20be2ab0c09f0c82096c2f78235042d175624385d5081d557e1f88431081a1224aaec4431f5d490632e84590afe11e20a7c14f2481556e21d84ef08de20a64148402a6031d2c9805193a57e464caacc16f02d64772983c581260d316e22b8478984317242e386db0d9e14b460dc44908510b6616c8c1b0b22316a16cc5970b1a3082168c2d90c820b42a45c66b2915555e9c786730d9a1d7aaaad1a30e02554e31c875e8f8b3bd42858eea837f06fc3e288cd22e94c4e98984948923124424a866d28fd554645d88810ba5553e07192a2aa9b13642d18570aa97187496e55498ca2509aaa3c6e528bd482e9058f48aa8b0924456512f9dea44d424e912eaa871a242f653f982724fe2291c52325bd04c629481308a8b483c4328544aa830374927553f8cc6176aa9ec5d118750436087810caa7711d4a9cc0852a6f033405255358cda176aa99c27b0c9554c624d841aaa5f112c040552d8e5a151aa95c44d09121032a94c46b0149549e01380c4a7db039c062429b822e1ef4405836e85230a4431c829a82c307140b045438a864fb4430547da8fa070a414c8290a8154962248426aa4707f4a418200aa430fc4223840caa3f036423880a4aa3b036423a951b810e029220dc4350835546611c8374aa2f038c0624825904a544aa8ac44b084d544e3e481c2aa2303fc09848258f4a209423b8403001a0292a02c04d2809543e00c8021010154360e98312867b005c00f8080865b0cf419686e0a7e71e949f9488588ee02922f4c89d110a17a228cc4510a32109a19fc04d07de4b32005c06104d6002c0f387d30faa1e9c3dd80a300120462197c32d0401024e090832f067e1b82048c0910126192aa85c51b2771542601b81c30f921f2c3db879d000a0462a3ac23528e91e7e01b879ea7ff00dc0a284410f3d029e0428471014d4ee60a9939487870f0c9ff47ab87ea104a15bc2b70586192a241c0eb0906024c05c40a981521eac9dc550781f20c6c08b5505806200b4208807d0241540e0188200aa0303e4a7fc14509e653f608c92550a8153ee083924ca9ef088c0e581e8a9b7025c15b80c2a48b111c96f4d85812a47726b2c64529ed34266538d851aca3424119803501aa051c92252619b022d241e78b009b030f5c9304ce3a9b6353c6c0831d19c553e60678cd0a9ef0a64a038296a9eb1a6c6a154f399ba05146a253098ce61b249844c458bfe3112a77c0d9015531362ff8bc49813171ca778c4d08023024a78c5f7180953be30285f91806100462554ed82224772a75c31d277153a60a4814119e1539e07094c6a9cb010401e8298a9c7483c396880906dd538606a94df810e028aa03c5c50b964f72634c0df01a23342630c5c50b8e31a4a038c60a9bb0c7456354dba9b6339418b8cdea9b70c6418d8d50a78b0ddc9e2837ca9b308b41148d4ca9af00ec01c8d54a9ab110c21f8db4a9a353443cc54d381aa037465653f38f6e4fcaa68c7b70235533e01b803b19d5533607282bf05f9532e19d9494a993012c0238cbea98f023406154a38d36528a6b0c23104523582a62cced0a163362a61c0f924ad530603e807f06fd31966e4869b1afd318e2e285c718ba31943028c62a97f126c2838c10989b17142e38c5117e331242fb8c4c97df2fcc5f885f917dd52f62fb8bd095b7))) (q (q (ReplayFast.packedGroup 6 0x58b622c847cac570c0c274562982e6558ab13d247096d58961dd9310ac470edc98856218cde1772b0fc21507c558760b99446ac3705cc645560986065822b0cc66d22c5585e01b803b09fd585633685dcac27059cad856118b5a12fcab98410ac1f1f843c8526d805e00c4936425b84b6095c019560d895e316a34bc4010b7a11642bd8653107618bc34b8478ac171ccc0494855878202dca0791f88f4713ec42a87a2ac131ba43fb887709d20c9439784f31b21581e26c86e0a89f1674a2753998af64e62accc6e92b3158162088498ac07058c2ba46718ce24ff2b00ce3508de38c240bc8172b4d57fe9e9818ca68b20442b2862918f544ee89d95a09b2b36549a255ed816e3cdcaf655678616559aafec68f0e4217baafdc2410c5d57e6080812090e71d0c436887318f64874315838e89d31ba427455f7889e1032afac1f1052557ce87495f183663b1aad3c57b2b4d57be2cf9576a1af0f0433a80b7112e53940c8819303f607bc2dc811d25da126422f91e100d6104279bc3c1038a047cadc4f31a1ae3cc479b55ed8cea1904a04933129ca07d48bb556784a2559aaf5c6370c920a62af4c3ff0931579e3b28190abcb08540ec44918932111c2485583ab0605daaf1c041007a0a42af0c17702020652aefc2070bdd57762cf9466abb7069c75a53478e1a4d1aaecc4bf0821575e0178176abab0854ae84e39a1c211c471c45278cce149a9c3c70f270d574e0d39032aba31c9493155cf817e164476455cd80f601d417a55cb88ae11faae4c0e90171571e8178fd7035e3da2ae2c6610c5d570e11f82f4ab8307bc14c504382fe0cec1484f6d9eee06e474d4e919d223db40dc9042a1af3cdc27984f921ad31e663c8ffaab7f3a747bc81b920c956f60d1819f1da156ee97f95ba9e633cc42778f34ab7740f47b581b91d1d4bfe97f8fa7034e39a2adcc0b7032956de7ec903d035e3daa7f3cfe703323a82adacefb1e4206e472a4df59c2237640dc8df4a5f30ed497c55b3832e3e6aad8c4cf0b22116c2b352058cf64812ad7c591111156b60d38e66ab5701dc03a837ca2b742a40d18f8c9e8b09641d14c8b8ae615d436f864907493216381915a9903322c64085f91909321e3028c86891b13e47a24485890a1234325539b87c24e6aad3c4cf2b4d56a6440883b2539569e22c8564a7d74fac9f247fd86b21ff445355a5a58204b408f8344ab470fcc20955a1847e0df2aa9d5530749451638e85eea083065407491449d9f3b3c820819f1f65456e336916322b6176aacfc1f3006556761f9840ca47348e41d0559b8df64bc42ed85df088e0fc4336840c9e5342bc79484f321595666386853b0e5d565e0ac8120884b01542128032ab2b01fc2aa5593a90217b2ac8c4ad0931563e95182d09b2b36546c887a0a1bb439c7d1850d21b9563604e808f09293cde8728f3709ea4362ac5c4cf0ac9562607882fea40f481c324857498f33ff42798f0e986730cc63c858918d90e5e36f83970aed561e169921505b556169268536ab0700ac27155818e82133c44e485b86fa0d1a2f4c71b0b7e10642f487a306aa216c28a515b83e6456a156c6890d5a0ab493154318d8a50c297bc25125ed55fe34885eeaafb4abc0648097074955ee31391d0aaf319a426080b7112e12540f791e0aabf55dc128830b03de076415c82132802557c2b886cb278955deab994890ae615d4270957588ce00caab9c4df08ca15c2ab8c461016e19d424b556f808201c401f806f230e0d02990c4590afe4c8497e556da78a0d0aab5c0332ad3015496b556783de0762ab2c5c713864772ab1c309257d509626080b7281e1264a128896a2ef130c8bb556188ca119ca448033023a063aaafd55f0dbe15c2aafc5750ae21b2c26f834303de522290dc7532432486aaaec6692aaf094c14953f1a49622cc31393f0aaab093c334864aa2bb164c0b387690ece189c31286b922b951163a991cd27114f768aa91cd26fd4b9e26c9444a56319d499893dd052d4a1622c857f256122fe1d8824305be455494287e98fd222fa925d2e723a11316262924a914b509c90c88a4a86b0c141d59434988b181462245e98b7e17a2a84c1412a114d763a5935c867b194419e546f8ca251ba414c43d1051148e22385228a8705142a1433f88660cfa054c2230151024e0ab8092a82f050ca0b53e98b8a4fa299ec73f26794d3e39f934ea5231d2c948529380aa4a4aa24c71528914f0e1e093c28a3b110428e53078dde4c1aaa3c7092a8d06fe2cc81bea8731a0ca1c46b78c461ada9a4c71b269147ce37991f2a8cb19e4a324517888a145a0a7c051029d54de1e39556aa0f050ca8340a781a6029aa75c22329d504660a08118a82b08a4a0a461f8afa187a94cc0e925314ff61e293fcaa230ee4aaa432f847a0cba0a6c14d2a215236335948c9acb18cc6b2540d82ae50329f7c44927dd4f9606693e4a76f08ec9db53c981a64f229e3c0df278d28f63288a3c94971944525534b8b364d2a451c237114521ee11f887aa86708d4a1954db81ca536aa3fc44728fd1fce39087f2aa5b112494551af888e46ba8cec041233951261e89449238d4bfe0cf81a31d910cf697f9464861b0c3419e54fda3c248840b583a4a8df4b9ca3251b9a3720aba912c14529f945ae05b85c508c245ac24b864b02da05c42049224a6f7) (ReplayFast.packedGroup 6 0xc1c387944110021fdc9f186b706c61bac192832306b20d5c11481e70f7a4fe20f3c1cb03cd0e2e1c5915922b948761d494490a0a4d5a466d21d119a20543ca84d30b161dac3128566ae530f0451954498e1e1b948e34505878a512428286eb2e51512628286eb07520914a248683078a2a8ab94c3c714151416282972883cf1f843eb820d0bf2079ab94c3c50d6e2a92282c3a90e1e0f4418386c3288221dc40087f70d6e0d8c192872f06b203dc222850524494d5e12294490d7f1a0c5cb46b7ae5e0ea437497290e1e0c1c1e886c3099e2f0426686b715660f045da92e7170a0ea418383d126ae28cc12286bf172d5cbe1e283a90d6e0f1c1d48a0b048a51243418aa2ae5b16545d5572b8d06163c3b557298e1e471ab93c6830b2a1daab92c0df0f31471e18383d126ae1d4c8e39712a417482c88d5703849e0b52abfc7252afd55eeabd838e98d70404acb4add8d1217c2568c3d1060e1cfc38786e915a22b746358363099a566445488a7113a451c31191d095a30f44b818ad08f4716f420087a2ade70d84b79563f86c658faaa2c6852a89224e1ee8892a7230b7c9c85723815e118c24a571d8cda4784b8e80328ffb1c3c1b183030ff9512e129944aae431c942984ad191262b42b8fc0bf0b363b72b8ec409091d596e374965aa6c702fc9b1539386c64e4ab8dc25305e95c6633197178e06567ab8ac377286a58244085713a6ae492aa15c4cf2855471e459862722da471aa1fc691287d5bf63628530a9530c1c1c7534580425bf2439c3070e82059c439934529515c460848134ae1f5c2c1c3570d875e4cbcb85d2190eb1584e4399612adcf1634b73542b8afa4f2e9e5861b0c4650ac3a847fd8ffa5662b79c20706ad224eb79859910b2224ab84c4170be558ae39e86e906c60eb4a13921b117218acb1556cfad9e45aab83c67928dd577e34787212bbd59b609a82fb2cd95c163fb8322ae070eb435b57018d124b82b04c70f06c65822b7fc6510ea15bf60338120a65716f499592fcadf7010c01e8496a7534ea445c56f987b65a5ab24c53b0dd25922b6ed6dd290d4d6626c9358adef1b2c2b846b786c60f4418387090e86510435b962aadd70f4418385710aee161c0b196eb0ecd5bd61229448ade716649a452db88ae4b6c2525355917222cc63d886926a917a634085e8ade34a7c8e691daaddf139463d42d3a3020b4aa54d4a9071d5bb612283af2d9648641c355c588ae5712b75d159071d5ba62c996e7879e0c1c3a184cf02ce21cc2b3862d0c5245bc45753cb8e7a227463d88c511724f2a439c3cf060e059c43956e58e122242b71d1691019596e266965aadc30c1419356498f42213cb2456df87be4742a5bc305048a078c1c694b7064d4f8e1ea868504924f8aa2ad4550c7e5532b6ec8c522ae50d2b6dc68708ae223212dc68d0e92199c12d563d88b658f2b6cc641052d5b5e3348294a7974f2c3a85575aae655d42b856d582e2119c2bc56d38d06166c3b156d18cd20a5ab67c64123f149ee1d782450cbe49ea9f8c3ad060a4d5c9f89426ad9b1fcc2c392e18e1a14ec266885925c15b2e1d793bead930c149959426ad8f193c31756c58826114a9b9d16d26e55b0e0c78195011e05da1e9c3d311495b0611b82f8ad7f1a3c32556bd82e64afab5dc581253d5ae63b282d49127231c44956b7849e0bbc9178765052d5ad6324846508ce5394019489ba432226aacfd6732b3d0cc619886e0ad67161c9af56b18c9215dab57c041007e0d2235fc68308ae1afab56c75f0c6e5532b55c69328ab1c8ca2a56a9a5561d9ab53d0271f22067c75a56a5874e5a8e3698776ad4322f494f569f8e4a4d72afdc83b110216f432c95fb25395a760b99238ad37163c91546c38e7e1b0ab4cc58b25e95a5e34291d0ad2b05cca33542ba85622caa20c81128811b0e35b86c318f64874a20c8c728811ade31586b6a703059c9c09612ad271a3490056918b264bd2aaac68d2aa95a3e230954ca80701e4a01568d8e8e1a4c8c6568b89d222e2932c57d24ca58dab44c17322815a1e1e0968284b711848b0921309be138412d864aacf30c241db9678ad0b3b6c7de819f20955a0e1779681849e47e28c9c3c10612094c8c9889703de53f2b3fc1672b4d59f60138075017159ee1278896acf30f84959543b8e1e50eab3bc68f0bd94dde339930926ed59d62278414ace7010c02085e0ab3f567c2ed51f3899e47cab38c1b91eb159bea7d95baacdb13848b0566b89824c3a9a3c4cd268d59a626096678cce59962308494a6df21fc9b7565facbe22e2b31c157024159860b982592579597e43b9598acbb05cc1db8190a1af02dca0790d68e1716fc385565b8a765926b2484fa8e532144377873d0b7a100463d872909f5596634683eaacaf1ee442456558b0215f45fe55d9abb2125ab29c6430dc14a4638f86fd06124a4495e5651861a1b82b27c5ad25d959362a5871f27a110162e88404ac9709641d383a3061e0c441cb863f08ce1194ac380530065562e2be958aa8531b2ca1452bd86124af262dc40118b559261ff9162ac8f1c742f656458d9a1b4c39d564388ae18bab20c1ab1ded58fe272872eac7b1a1c317563b80a601542fa56398c920a528a9c70f22a558de2be962eac6b01fc10c5633ac5622e43aa56318e4616849b8562f8b2248aab15c70f2c55)) (q (ReplayFast.packedGroup 6 0xd8c5c2954d21d22e5c25790e10b724a3481d81a71d8d4a763bd86be915b139c35f88ad0f021afa456c5a30e4613643a488ad1306261c5ec95770b960c2c37087030c0a2f2a456c701078a5ab235fd29d03ce139c35f8be125ce22b2a24c3cf2dd950b6af187492d9d4f2ea3f85eca53b1afc27386e903ce0c1c5f083cf25ce4724a2396ed170e18dc22a864902c628d4b5d865d25ba22ecb1583a9110220ec55a929d270b4cfc5e644eba9160f3c275536f8c6e1d7a9acc7490e060c2c9ac4d9580ea1322456c581170d21ce3028bcc89d70ea445644e79b2a1e046ca84e710e616842c084eb0e460c1c1c08961177a2dec328936f14ce0f3445296ed155228a41e095ed07c61dda9b7c8731b2a13ac5de865109ce16045bd895d12c2168439183070d261ddc1e5962b2dda2aa451493c3266f18145dc5153a092067c76c48739b2a13ac5e0877b1b29139e8a98d9509d62ef437485a10ef62f043029357117622e441d880109ce17fc5dd44e79b2a13ac18386051772194439186e90fe60f2cb768a2909ce487c43944e7899625744b0870f0a72139c2988b8d024658341ac8b7b06c64f0c55451539b2a13ac374870f060e1d0c2d0877b17824cac5dc935711724cdc5dd87f307965bb48a98a29075a21ce99f8aa889d71ba438784cf09d615f443953578ea21d5494f93510ca20eb44bb8973178e2abc51793c3170113ae374870f0ef613ac5cb52c586c6294290fc70f06c60eb4962872e9b2b079c35f8bc303ce365426786e90e1e21ca8b5c98b131e2f345c38ab5278628d2439c3cf10e5457623e8231288536562be8be08f472f343d18b868e9f0d8c6ca46bf8f0e0f3c3a786bf115b079c3938743078e0f1455a971514691d3e1d486be8e17522c35b46bfa916079c35bcbcd0c0a2f6a358c6532409156ead584c889d7133cb0941e783ce1e1c1e8870f09d6474434194871725079e1e8870f09d6474430c96f9290e079c18386b10dd2156c35f9449115a0eb4a158a2914ce2ef4554824f2d0e19a41778b7b052650b4b5d81db26de2ee22adc6b10dd213ac90f858707a21c3c8e886270d6e1afc45684eb243e161c1e8870f23a21a0cb7c948703ce18dc5118b9312962524530855b05de4bdcabb46b7ac061ada35fc70f09d60f4435f91d08d6313ac1e8870f23a21a0c5c4466585de14622adc3d10e1e13ac8e88683172e2a8c1d6944889d7199437386b10dc6156c27588c903ce1d0c7c7948b14562df41229643171d19963a7915d0ab613ac4629157118e079c1e8870f060e522c9fe86310c6e19948b58245071e058c38593570b7a1814ac08bbca6af5ba45dc470b8e1e0c1c3a191c92dd6132c368857518f61c2c2c385bd178a4b845d6516b945e1814515474f89d645740f3948b27fa19943a7515d8ab613ac462915703ce0f44a45915d0c0a1e1c5179435155d4576515943515552b462ce84d92dfa1d7a2adc4eb078613ac33981e70ab61b8c3af455b89d6231c43b81e70e1e0c1c3a1948b0ab61e1c3a78ad10b7a181463d963f155d2b463b0838107ce1c9c1bb83d10e1e2aac5e38b8f06c619e42cd872f1b061394964474f973e19de3028ba28ab713ac0f3948b0e4e0ddc1e8876107021e1c1f390d106c62aac3028aae89d723143c983d10e1e0c1c9ab86e5115a13ac512942b2d7628a451092e71126289a275d3570dca0c1c38783d1119222040f38677267e13ac2ad942b16ee2e7c32b8605284a2e8a275d33f0dca23143c988c91102079c2758bb9173a195c30296bb177a50945bd44eba67e512437288c9111622040f3870f0e9213ac2309571261e4f2c1ff84ad089a1d3ca52841109be5bac1208627112e47e40ed82dd28d2174c34e8bc689d72b441b0933f0dca23143c988c91102231c0f3870f060e1d0c8ae8b7d16ee16f432b92fd18f613ac26685d316f2076caf58340a2bb1b94183870f118e23143c988c903ce1d843a183810cba5aec5cf85bd0c0a31ec5d184cb0cd245741f396b714c52b4699f86e5118a1e4c463887710020f4438783070e860d641ab872f040e559c5688b7d16ee16f4b7792fc95a35aec4a9894f2aee16740948b9a8cef4d5ca2483ad0dca23143c988c91116079c1e8870f060e23f44808aa528565aec5548aa10e9211849878675270a4f2c256916b0e9e190433b91f925ce130416e869d15a157aea2391c902fe57aaaa2c3f1081d4aae8ab91e725554d5e9ab870f174e1ba4b745357a6ae2ed44498ba6a6af2f049ab9545288d4d5e26c88c522ae231c40081e707a21d843878727060e0e042ce91ab2daa15c4ab983e702c605b431b86490c7e0e3cac38245040e014c1ab8363130628cc559878b05de4d5aaa2c1632a8a29c251fc653147d590e34195c4aaf71d242e386912319510634486aca7970f4418393cb09965bac2b886212d654e1605b8461261e55c4226841100620fd495882412dd54d5e149829703de00ccb5a808f0aed4aae9c28566a43b1974b21478d8b7a196441144038f1a100a2adc65d0afe4d7c94f93cb0ab622cc8a3916d2af54576124882308aa5baa456c3af2891227e31f849690471d0c34282490c5d20463a182450caa18ba125c60d04951ade1e883070e860e3c45696eb1022188c44f4505a5561daa201c8230c16100a0f3c3a90a0a512490e81e72e522aca0f3c3a907a2) (q (ReplayFast.packedGroup 6 0x28d48b985bd0b7e1af45e68bd50e0645ac4c7898b244e15942c481632d3e2eda9b7d203170e15fc37288bb253d4d5e53983eb019202fc1ec8ebea407480c51a865f0dca263c4c5870b16924dbc5e1931126ae0ea445c8752a6df4dbc2be8ba8a6df2ea45cc9203146a1b949a888b926ae2f0c45988692c6d4d5e39e898f13161c2c5a487272622588c1d48ba906ee582455a5203931e262c3858b490776094c44b80b70e9a1c9c9ab81f129fa480c3c55357931e262c35b80b70cea4f7c0b583bb04a647e444b823b2af25a0c9fb921ea6574ce41d881e32e0a22e290fc3eb271d48160b192bca31b1634933516b8f2a5a826e6c2ef0529371e92894e09b2b03dc3cf4d9188b218ba6a3c3c52915344e1d68ab487170f5c1c54a2d8e965a4a202c43f080926163a4918c8a4f1d24293451d81a614724abc663288122c63899726915b1bcc9d048a98dde5aea42bc59d2c991ff63a29376865f074c19747a3877e05cc1d286cd26de22c23a7c04b2839199634686648e17079c1b28ba88ce30d8c55a44eb8b3e4bca273c61b284d0d9627383650e1613ac3d186710f02215c2c08aa10e9e2e023d1cb790b0222b2385c4eb0e8e19c41838781115211842cf85710db61ff43d183cf0e165bb448088fd155e282caf785ff0cea0944b5f8aac8f471ff433884e7096a1e8c55348a989d61e04338836509ce215c2be8aa917561d3c5de485789d61ff63bd867109ce22b43858ab28f471944b15474f86c6597caa4470b879e04a43fe44eb8ce2139c37481e70e1e0c1c3a18bb7156a13341b1959911521e4c44e85bd0c362f34a1384eb17c119c61b287a30b0215f433883070f021c2c5bd8b810b3e17fc3028b7f16fa4cfc3f98a2107965bb2385c6710f020d943d184e70dd21c3c18388570b3e5774979816309961c2c1d483cf2a951c2e27386710f460c1c1b2878110ae57742cf957302e205b497986df070255bc1e796ed12ae17fc302870b004655ac4b7470b8b3e4bcc36f956f0db657740b6817108c257bc3858a2b0e9e28b24abc59f25e61b6caee816d02e211843c08977145e1c2caf7474f8d1e1d3c3f948578afa25744b08bab177a17fc3028bbb17721a3c39093c314525b2cb7688b907965b323d1c67109ce1ba43878381115a1e043bd8983130e2f642ff860517a62f2c38196e71782167caf787f32ae600a4016830b03e6567c31c961f03b11d3e3a384610cda192c12b83e28e1757b433a8251233119c60f3867106ca1c9c183870b17c21e2c2c08b8709821184976944914691c2e1e286bf8f0e1c2a338c1e706ca2f0c2be857b17c219c45c344b380fa36521b2c4b306ca133427386bf154d12ce25983650d7a1ba43a18363075a58ca35fc365099a133c2738bab09961e8c4ac8957096a167c30296d52aee55cc2b88bad005a18dcb8b44b389ce1e8c1b284cd11590d9e3bd878117b10d9637484b30e1e1d0c183932b0f460d9445c878126ad0d9637484b30d7e487c3878743060e4cac273885110b221dc63d961709f61cbc30d843f06ce0d943a796031b9a16cc2db8dc72a82351a3a7cbad154e4cfcb868a268d7f1ba425983070e1e139c29d874f0c361d0c9958727175a5c34513933f06ee1afc553474f8e864cac63d88b9253e1d549a883ad175a255c4ac8aa716f24f0c51344b58f022ec2259c7a30f0248143d186e90e1e1c9c183877b09660ddc3a78ab289671e8c902877b17b245ac2ff8bd3130a26042738d13170a215c3938dcd0b6616dc96c8dc71a8e155425a84b3026e057c92783651b21215e3d187210dd21c3c1838743113a215cb3b84170252144a689c7a3240a1dec3a183070e1e2f643028bcb0e0645ac2ff8bd309ce1c9c33696491b9a4b642aa81530252344a902c53b22d71e8c27388ad8ef62ed23d1c1e709ce1e8c2668bb68f4745ac27386e903ce1c3c1838743176e2e1c29d87a3240a22b45f05205a40a198c0f384e7176e14ec374921f2d7657ac55a516bacb6079c27392052c7e0c1cb09866708d61ba4387874317c24cac90f8bcd156a45ac38196cb2abe22e2b2dc1e709ce2edab1fc53b176d584e374870f0e4e19c45db8377156a14ec3a75603809a012428955eb91721c0caafc8512cb548160f38bdb0c0a2f34393878b115b079c2738bb7099a1c3c39383070e861bfc335964927fa0ddc55a86bf86c63642273c6bf0f02139c35f83812c261afc27385a30ef622b49028983130e55dcaa6c2152afd22b635f84e7115a515439385a32a9a46ac0b1846107961ba418385812dda57ac4a2894314421944b1592dd15420ea4aaf520597b217fc5e948ad8d7e1e0427386bf0702584c35f8307115a139c2d196030fe60f2cb7687270d1e1c8cb1d86e92bd618143288751116645b445d888b10760a7497383cb0b461364b6a954d235618dc22a816302da4b741c783a9075a0934b1f8aa1154612bc8aed15d240958feab9971714562594aaf56038d7e139c1c096032c270f8ca2a5603860e22b427386bf2d560f2cb7695eb0c0a580cb098163288d584e32886e9060e4b741d685ff1559580e2ff8a2d267e2f12af5c30709ce1afcb5583cb2dda4b9c2d1872712ee25cc5c08a2f0cba58ac55783c12abd51a63359672a53b01c4020803f00de0df41a048ad8d7e1e0439388ad06ee139c35f85a309b24a745ec8ab325e6) (ReplayFast.packedGroup 6 0x23148f3879324ee253c4a99311173a15fc5bb956f144a58ac0b1961f0cee09645bb895312a2253c4a68881076e230c32b873f09d616f437186c90cce28b422a94fd1712159c0e4868309aa135c3178265048e100c2e9561f9186195c39f85bd14c6090cb0f562b8ec21b3491c561fac7a2e22afdd38915e14e3e1e583df274a298a969c4eb0e12230c371865726be0f74578521ba236069477b42b1882e0ac28e3c701174d37368e6876889d7587c37e84eb17bd29de2c8914889d729dc2758dcc97ef0ebc8e344eb97ee1bf427588b117664b9c5df972b16bb1c5457e44eb96ba1bf4275921b2c564b4a275c4eb0cce1bf4364846107ae0f7c5a28a2d14dd4b4e46192d316b9373637e8ba51b9a22ec37e8b5d11522e0a6e6c6fd17062d7427588c30dfa4e3c44088ad03b610042c0883b0cae1cf42de8b9514621a0c22b8669243a11fcafd82410142373453755fb8d0a16f4b2695faa71f230c5ae86570b02100444088ad0b7a1cf49c78bf6ac9b0ed44118b44a71f20ec22b938f2c85592e316938eac7f090c1bc4a7796ba230c462879325fa13ac37e86e32c7e29dc4628793115249dc1d488c91102195c5df897f12f62e0cb119425168a5b2c51846bb8ed21d9c31386baac930924b1e563f8dfa2d74b15c57d1749587e3c084eaa29345242be92a8ab3f115c2cd878d2b0b23249bf5579899e10042bd84fea1d743ac83a555f8b1e47daaa0c7d51011515e36586c52b0a14b290dc6fd177d29a63278581080229a445444eb89d61d8437e87010f154796389969897ef1bf45ca4be38b1e4e025b4c6790ed113ae37e84eb1729296e267857d28ad28ee12283af243513ae4618b5d0cae296c51d86fd0dc629dc93286cb09d52d7637e870117b92d360b1856694b71c0437e8bdd14b629de37e8ba494b7230c37e86e314b6195c5c18b950b02100494f8a69a3b2583252dc6fd17ad28ee37e8bde89d713ac5df48c38dfa1c0c4618bc8943f23149bf49df8e2a5a424eec715238d230e4618703173d265634685269187230c45991472abe55e4384870314d225a634296de91875504abc88a92abe25a438186c513ba277c4ca83c1118526564ef89dd2abe55e4384954112d21c0c362899525ce28ec52d8b5316ba287cb69964907be232434487eb27222da251dd5410e0658fa4cac8a9169a5b2c51d48c38e12479453b8be3017e166c9bf88c710b226544618b4c932b26544cc95672aee16745fb84cd0a765c2428751e5a61e55c425f947f08220094af685ec93bf5504abc87090e0658ac3818bb893bb5504abc88a90e121c0c36683b723ca5af4b1589dd13be2fecab7c6752c3d479637187032a8255e41db88a90e121b2cab78bb9261a05cc4cc899523c955be2be914d26a22902aafd5790e1255044b487030d9a1b14348963b2abe0edcab793112b3d59268ed859525c2231aaafc7032abd58feb658a2aaaf3550437195790e061e045e386512c7e2ee42be8751116621a4b1b8b8eac7f1c0caaf87032af225a44b286c50d1e58ecb1156338b465842af5d5a7237f46fc454489b91365b2a4b4c70312ca25a4af595412c662ee4b11955e9187081c46156338e1258ae8a68b8eabd757acabc561fabda464ab09c6410eed584636686cb076e05cc1d286490af1580e3338a2cabd71c0c3c08bc50bfe2f1aaafd55f167d567eb488bb8aaf31c0c5e6556b86ca2d02aafc36515ed552e07180c2aa931a0c2c78762aa831c0c3808bcaa8930f7457353378d2a1e2a628d337177d312e3c083670afa2ef2623cc4718a217e46254bf1988a2fc2a20cba3283b2e7c9efc60517494e863c58aed09d62bd2641c5ff0bee320a9c7c26708fd220e444888311594e369879571278658429bbc6790b321c4c3b15357889610aa9aac0ed05fd4a162cd91f6a4cf08cc92752278e262242901c58924cd45ce3848762a2d70c0c37b889c931b1da430f88c48f47473445442b3846e075415982168f2304cc096871f02151afe2278043009e039491b4671835e3e921cbc311074d0d6607482fe83bf199c26086ac83bb58bc5cc4015802a2f843858b49077e1afa0bac78717b503f6b4487a2802b1c2c5a48015178605cc393936d06ee19c400a8bc317321c2c5a4817501fa29ca0bac70b169200545e1817313161c3cb308ab50606077445c88012c96511c0ba41dd802a2f0c3858b492cc22ad44c7898b2c4a455451a4175976e0f2c9c640fd82e60a7405f83d926ae0fac75f825f013205d41cb83a6802b2e649018b8708ae197439e870b16921c9c2bf916b06ee19c455a801514e60f649ab83eb02de223c6c18a3522e622ec99c4015a2d62ad4181867124062e1c2bf865d17321b944c689890e162d2414e922707520eec3ac8a3511721fdc192832303be0774372865d0afe1d6445988691172200445d884108ae1cf438785912b5e4a149aa80fd02ca135400a87910f761f849fc835906b606c410685e5282a12aa913cb990b221c2c5a4825922d62ad4338872706ee480c5c3857f218e43a41d88a3526ee19a417782972aba489c34691812d71489e177955d0cd2096414b92270eca0d2c8c553778e9a4dbe393878aa44f19bc34882ef0b5a1ab28b5d203170e15fc5cc84570dca1c2c5a4936f244e096495e81630b2245ac2b1522786120edc2bf84570cba1b9439e8a73243e))))) (q (q (q (ReplayFast.packedGroup 6 0x1004235865709d60c5437192fd0c0a19dc45d88b9110220ec42888ad0bf211fc62d81db01b2135428985390b6e13ec280901f09a20504a3e4513824e2edc2ce846b09aa230c62d84ad0802449c2dd94470942071c9518ee489ab049c38186cb28fe568c209841524fe1b1426a8c6d2a86319a157c59717310ab60938b87055a13ac37e87010d962ddc1578781166a0d949d042af96ee0abc3808b84855b1c045c282ad09fa2ddc2be8b7a855b049c5c382ad16ee0abe46186570dc649945ba42ad96ee13ac46182ad16f22bb409484cd0e1a14ec97e88b910b2144c20b92d6855b58cc5bd41278d96049c2c388190b364bcc29f82ad07ae092c5a542ad855a14fc093858710321b2c979859b055e2f92156c53f107a0ab4093858710321b2c31292f30b361b3436286912c7626441259577169615cc12b95e502c607bc44d8a368a7f1b8c27587090c4a0ab446184010b0222a445c885110ee14fc45d8881115a183430585f91076181441e8657024e161c40c86cb0b361664317803908fe11e406c925f008a269c46889ad13425754abb453f8a7e1cbc0a18500907b13ac1568625024e166c384883d115222cc8a3896914c120f640c883d08aa13ac15688c30cae049c2c386cb25e6166c38485bd14ea25a446488232c222d2a156c1270b360ab241ec1271032161cb7b43d587aa0f6c571481f87ae0ebc925481d8b362e3240dc3dd15e92066093859b0b262e3233bc53b0ced1b1e2be92fc8cef100445492e3260d18be22a85708c4b049c2cd8b88856709cc06b827084cb2d540f38b0e848f079c5864127824e09941238819118a479c91582b3055b1c045cb426585661c045e084fd0d8d049e46184eb048e181415981270e121c0436282650af60ab43128b67127a24fc574889316aa2d8c2ce85f92aee2dacaea82b114b9189638084eb048e049c15988c30c0a09942bd82ad056613ac123870911861c0436586c504962c844f2889318b217e43128c7302de05ac34485ed183e109415895d515250ab65b689fb13fa588c63b4265918613ac12386050566049c39f85bd0e0219dc1568b6d15f627ec4fe8c0b27120edc46488c52ade479c527865b18621a0c22d95b104ca18ba156c2470cee0acc0938701055a2d3c5839389118a479c31281632b622fa2312c76126d90ab61238677099e13ac15987090ec21c0436382ad161e552422d88c523ce206a156c8c309d61c0415984c10d8e4e2446485f90fd60f7433386c90d8a207431684550c4a116c5168a87055a30b240ec2470d8e4e2446291e7099e1d8440dc56702c64db2363c2b3024e1c045a3467789d6091c15981270e0219dc5b38ae9169e4b9c4498b628cef0acc38084fd17810ace27588c30bf20aca27ec6cb04950ace09386cb056619dc15988c309d61c2436387670dc6091c32b935f118e18142c0812709f90ace40d829d118613ac38486c70ece23143c9927707521b8c123865726be18142c092f5024e1d8436686c517762cf45de8b7b07d61a2493181df05660e7a40dc24709d61c2436392f5024e1b2c40d8b4104962eea40dc8c309d61c243b388c50f2649dc1d486e3048e195c9af88c70c0a160497a812710361b343628b3d177a299c5bd868924c6077c15c92b29037160427e46c789d61c2436388c70ec61a0c1ee8aee8d8f091c275870925ea049c46186c5103223143c988a90c0a1b1c40d83dd15ea4b9ca23817315c9206e1ee8afb0d124b84579481989d61c243e9c7630d064e2457746c787ba2be233bc24b16810ac634495d10bda081c15845858d061a1452c44fd89d61b2c362824b16862cd434492e725c22cea125c1732d624af2093c4eb0e12230c0938951024e13ac0f38381048e1d8446187030dfa1c0436283d704960f9c1c58b2109fa2c7430285f915f65c0459544fda5ce167458384010bf21e2c8858b2b0d124f2a26ac6cb0d8a50ba157c4eb0bf2230a125c3d7118e4e5a093c4eb03ce091c38488c3062a1b8c12582af0cae4bd41d78a2907ae4d7c3b385811192231c3028a211102214442c8877145e199c260846125ce123c51383ff0a764d1c26695990ba613f4093822b282d0abe38084eb03ce2bfa125c4eb11861c04157824b076718145ec424b855e098c1d484eb048e1c2439f88c30b7a1c0418a83d70766206440d881d0fa61ea440f867709aa2e1432c8b970d06115c3b588c9110218bc12588ac89ab11ac26a85848cef1c041eb826307021d8433b8b8509825a0c05b83e9222653bc720467791861c0433b8a712b3e2e5a33bc4010cb219a436486c72aaa0bbc127845528020a5c0ed80a1107a22b226acbe3172d0abe1d484eb048e1c2446186e30cae0abc1eb935f0ece1604464888109d6230c32b81e70dc6509457642af89d6230c0f3860515f5091e27587091186471c12389510cee1b8c46184eb238e091c15784d51102481432b87090e7e16f436486c7075228944a789530cd250941eb92f716ee1d9c8ea8b9d2aee2e24341921d0492298caaa85b12ac1135638484d4855f091c2758709055e135646484d4855f481451282dd048e0bbc3f58a6307ae09241578b88a5a719d42475205848e13ac8e388c30e120ebc4a8d2771166451c26ac3d70ecd091e1238b38880747549c442478e022e9c12392d284cb0904902424789d6230c1db95fb1192) (ReplayFast.packedGroup 6 0xd0a14dc361100a0da41a98d0b2a1e0a6c69f8361100a0da41a68da919d6355418d86dd0d920d1c0a194cf044e012c2e285c714a22aac55682bf1996033c90788090bf20dbaa87c43124fe10e4215c42b1b650a6e1b0880506d233ac6aa831b0286089ca5380f529ea0a6a402c6dd0d9231b41a2940686d333ac0a182271aaa072c18d820b0fb220141b4478f844e501c6aa81cb04161f64402878f1a7e5284a878ceb02860da2a87d4071aaa1e3c69f94a1044e072c10587d9100a46d4685813d29ea0daa3c7cdb501ba051c6aa81cb29ae089c025820b0fb253543c7529781ee4a5aa50c315280e355418d94a0a9eb1cb4a77c5b71b6d0006113804b06d6201440487d904160004a59d4d5241d529e1a993171a15528618b8ceb030e3672a3ec1891b39510e3218633285f123c9e95425a52636caa0bc22706a6082a9f0c5c70b960a74155821f1acd4f2e06780db198143d6322863321e94ec62fc85f717ad4dee9bd8197033232da9d4c26b28854e862e385cb046e086a994d3291a714dee67c81ab19754d9e01f85cb0b9202540808032a68f0914b8753418a9604ca994d4a11a6531561f382da89ab135462a530780fa01fc1be52fd80fa01fc1ba52e3a5c636f2970d2e11a814bde22284431b894ba622694a4a5c7179c6b652e18bce34ca965c6570dda554497e527f887e11146db52659aaa53dc6b34b6d82ae2db2931c15f0e720df2920c5c70b9210a2902c5c70b9651da8e3c4291b6546ee6d985d11aad32566548caf09ea32528b9c23f2b113cfea538cdc8e531ca45ef4e359c6a35f2606c6450dba3cfa5a8c1512a1e4b021e6cb49079a2c02584cb0917ea30341b28b5098cf17142e58c66a2c732a423a8db4a2b334d41348d3aa2272f846cccd131691357e64d8d3504d634c267accf51b320c6c6af50ff99ee32e40cf8d1aa1eb02b414c508f846e47aa80fc0b903253d0692c8be08ac7116c2b1451f8c7618cc2dc86ac8857171c2e4851f085535366a685d11acd31ce63985c5179a171c5ea85f917bd31ce3c48c729e7f55641d24e9ba96634c24fbc6430c6627da6e3c5cb0b92371a720cbd508322e6271acce109ea35ca70fc6330d9206243af4dc7a912484a6c2c44f294931de53982df146931d62a5873a98e72f6c2e285c7179a17dc5ea4c6d8b8a172c13f8c67847607fa62cd4f51a691ade35b8bde989f35742e88db89863190c2e286330b921134617c4950825307e69f8ca91a4a03540a08dc68233002408c4c0b820e3612603c30306ad2f9607d96af26cd2f8e53382df1451253e4a789832bd6250a5b9d3a90eb12db619c837496d71b1436589ae96cf44dc77b849d22612d8e341917296af197cb1f4b559c3e38d411c8216935f014402a8536935726bc4d5803296670c0c1b184e896572d0c5c985972c3a2ec2590c3d7270645648dd4b1d929e254c0404b1181fe4d02587c0552a5d2c1e32486392df52ba6339875e95cb05cc4474827a1ee3d0427a90fe8f67018c3ce88370f66209c20e4a938ce60ef412993b10ebd23362bf929e8ed70f3c994462783323b721c7c58b09a62334955838f118a189c3b54a87889210aa53ac7130b321daa52ec6b50ea5296607d87490c86119cb284a4f8e92594c2bc4a3b8cbe28ea37ec4df09c218dc37e4a37899e4ba22b1c5910ac527f62de96c693f3039417e49f7815e125a4f2c5bd0cae21c493b47978f2e0e324d9c65d0afe58b24d6c8a910fe22b2460c8c1135a1ad49f049ada3a21abc46049a787a251924d0c6510ea526462bf875892d30c3c12e83a692a33b2c81f819f1f5124f63318a2d25660fcc366916291a303ec1a48345047a4c7a461cebd033e3e6244dc3d9211d216e44088ac907b023c01948198e92581a3d4c3d70b361daa394c01516011c0e07d8071008200fc037885a8dfb119cb8b44ebaad62be2268cf3f09f243d223fce9b036e3dda1d9c365166d092e2ff8b4081f7092c07d878108fe13ac46186050ced092e07d878108fe230c36586fd07664bf4459886909a22e4cb1b824b17791c0630285f9179d1bf607d847f09d6230c365824b0c0a312a33bc67715f518963128b3a8cef0d945a1462586ca2bca306cb4706ca2bfa1d9c0fb09d6230c3808781076513f622d8b8888ff11fc268c4eb0c0a230a23fcba30f0203ea156c3af1469099e334937a83bb195c52d412788c2123a07dc47f03ba1b8c46184eb024e134431282ad062a2ea42bf86570e7a183430585bd099e100445495eb117622e445988811076214443488ad0e5249049cc957909f6585c44480fb01b2021c0a284fd022e1eec3d489b30146127c13395c48c4b18342fc860b062a301c4fc89f7189e13f620084cf0af6195c45495eb117622e441d88510e5249049cc957909f603ec06c8145252d11fe46184eb0bf2049c27e8c2f09a2230c27585f9024e077427e8c07189e11fc63a44fd8c4a13f40938bc289fb13f426881dd055a049c275847f16ae0d945884625824e2ea2289c649091d077628988c309a2049c5d48bc30afa1b1c459886903b9144e27588c30bf2049c5ea812709d61b1428985ed0d121c0c35b451389d6230c30281270d96144c3128c528c5f1c349654625a61a14fe5b78365165d144e381947f0a03118433384c1091d13565b9836516651346093870117c111fe2c084571186)) (q (ReplayFast.packedGroup 6 0x53a174c5cb0b8a4edc6aa831d28f903be69f8d250eca066466540bd80321f4401b92051ace012c07480bd1ae608940778d3f02820ba414e82a51996539c17980ef240a359c05e8d73044a012ca6a8037195203b460f42f3817a35cc9028d67006e012c00c87d101d208940778d3f02820ba41528ccb053a4aba174cdb50d365354956412b88ea02aa077c0bd1ae600643e892051ace03a43db87a501de32a40bd8d251b721754a7740ef814203b410580aa81db17142e5826304d64f646aa40bd80321f449028d6701d21e9405e8ccb01de32a4042812b1a7e028c1318c6701da3552095c0bd199606946d48a170332342c9618d2481df02f466580ef030634940c481991a7d03be2e585c5276e355411f92051ace00643e887b702261b743648d9d06920c74a75826301de023c69280f9022e04e444c8d0a81df190c319848f2b9102f600c87d1240a359c07487b7009e03bc6aa80bd1a7e0504095803d011a477407a82111b3a088e18e81168423190c3198283285d04ae9028d6700321f4407480ef29aa02f469f81410f4a32a4095826326ea082e8b18db88257355411180e5047e0bd49da82ff053a36a43c783551a160544ad0877d07ba31ca077c04f047e00643d285c50b960104a4a81ff276e0c541318ca927e6537c09c8d251816342a05ec0190fa248146b38d55017a32a4076c0ed1b3a09bca7540ed995200643e892051ace03a43d2817d1a4a36e48b1951a817b0624a2180bd1b3903a66da85c50b96037c06980d901ba35cc6658ca91a7e06249db94431b3a355405ec26329d5006690280191ace03a46858139045200dc02580ed0f320a7406580bd018e332a00ccd6701d2342c09c8229006e012c076879902260064654812b01de36d2095c6dd0b8a172c06f80dd1ae634fc11f93b70312056c8c340ef803232a407480ed1a16359c3ed883101de11442248db71b66142c009d4150bce004c20f40ef807a359c0748d0b027208a401b804b0f8203b43cc81130d9e1b6c36e86d50b8e1b240778db7295a4a4c6d993fb06aa36a450b8d7301b6034469f8ccb009e02340bd94ec81df359c0748d0b027208a401b804b0f8203b43cc80ef161e169c6dd40ef81ee04e409583551b52285c6b980db0b6a34fa076c5c70b9210c421c91c68033359c0748d0b027208a402580370d9e1b7436a85c70d9203b400c807d02be056c6db8d3f01aa1e6421b94ad284903b6065879929aa039c07792b88033359c0748d0b027208a40258037003235cc06b8799153236ec0d18d3f0b72535200cc0e91a1600641798cca803300640768da88033359c0748d0b027208a402587db006e0d5410581cb035a3554692804100321f74528879881db08fc15f8375276a0f8c963956281d31ec40a882111b520ba41ea8d7301d2153c65480ed19960afc06180270259153e3d882e907aa35cc3f68431047e05441ba8d6700961f6c01b85c50b964edc6aa81cb044608342f38db3089611246db8db5028a52843cc40ed8f620ba41ea8d730fda10c40a895a11ace012c01b80cd0266153c6db814501d91fb6074823f16a103a62e385c900f2039407880e9199636d465493e5093a471a1eac1511ace012c01b863b0c8a171c2e482dd044a0f5416a812d004e1fb4593807901c6039c2148d3f1b6a36cc0a094b8964f0544322863b05ba0f5416a952702591fb606580c487ab0f5406580d701a232a4a638cca87ab359c1128151009600dc1ea950f0f3205149a08db687ab08446d48d67009600dc5938645028a36dca7d83e3257a0dda174c1511ace012c01b829d05d235cc11282a5199604b401380c30196038c0738d3f028253543cc42e9853a08446d482e9047e4f046b380370efa543c93182fd1b6e032c0a2829a85d30a741f5421182a2359c108829d27c20a8c6658d7301ca0ba4639823f053a0f2cae1837525f20f52174c23f2b421df417e42119ace1fb41088d73044a535c6da80df0d360ba2a6bcd67042235cc112804b006e543ca6b879901b6533aa6bc141299f16e469f421182a208fc1088c730efe0df2108c23f079605446b3804b0fb600dc2e3950f06ea498c1148db7028a1e64a508db50d5645cca5392f91b66179c10883d11681529e2e385c91835528636e85c50b961b2406e80d91a7e32a49db9182a80f14a42174b27aa1e1e6254ccb2715324ae6665819f1a7d2c9e54c8d3f032e4a8c6924b0f8a06171c2e485090a1a36dc9ab8db2953316ac2d78db71b6a1104b924a1785e6332c15f918885e7067c0dc8d3f0b6236ea14dc04b01db08a43cc4019847a49fca6a843901e22c3c6d9400180020a74076834d294e36a400c802107c60fac60683bb0f020bda076d4f505360d8436786c901da0bcc1b5c5b70e750bce6aa83610dba17142e386c916522c9c95c93b105e6285c0f18a99030e0d0a076c29b1aaa072c0768001053a089c17a826329420dacaa081e4a57335541b086dd0d9233ac1a3831b15310a6e000829d044e012c2e285cb04764edca038ca9062a0dac14d880894a303646da429b806a03b417e86ab1b6a535406c920e800300040a3814b29de34fa000c29b0b8a171c57b8af90bf217dc00086ab15f51e3e0258d5529ae072c95c429b85360d4c1b4cb111a1500066da83610dba17142e586c90f1e0c5400080dd01b234fc65493b70312) (ReplayFast.packedGroup 6 0x33cc1b692ed27b617142e582030c163572045c643082e12b421a80d3008e0004319808b06de10ac0bd818519b60db4b9192ed08da5292305c31d0a9f2a7455f83af141d11b602185c50b961724035807f089e00cc0ff8d2b01ea34740a284f3045a1e7a215c6430b8a18cc2e48c2e86df346c1b780d31936021423a962701490dbe02186330b96172436480f9030633e43af836f136252240dc81b71a9634f41eac6cf0db61dd42d285a90a650dbe07c8cf902fe337406985cb0b920dbca448b8d0afa15fc9fc9657096d0dbe2e3805325c226a21b6c5c50b92104a045c5c50b92022c1b4c46b0825022e36d864302c615dc21a86450dba06c404583a9074a2cdc0b38b8c8117034c04584b7108a1ebc060829d036606ac42487b902c612b432286dd1b0a0da41d28da71a06366c6d183e90baa16840a68ce486d3190c2e286330b9230bc0c48d450baa062c66e42e98b8e46ba153c4f3297d08ae6e5849d1b85082e6e8820b0a0e1424686420b9b7e143468840f980a2041c07c40e98942128c6de4001841634fc0008ceb01d20da2105cdb9000233ac32186db0c6606140bc8577092e34942dc91630b6236ec2ac8b7a82271b3c36d805100aa14ca077c04f26a503a60008ceb032e067c692800f199502f607f91dc803304f41a9941706da1f7c404400f809e4d9a002c5c70b922a1a000c00100323624089822f045635cc4028d54800302f46da80191b12050c0008d0b01ee003c65480ef022e1eec00287d501d103be00c8d890b8a172c18a831b063235546ce82890405003e0008d0b01ee012405e8db5003236240a18113006e324431d85c50c66172c06c8005022e0c5418d83191aaa20141a582031ae6359ca6a86ad04c64c241a9869b22e22c943cd8b2d08da0a9c14f89e4800b012400c8d89028600dca5987ba800302f46da80191b12050c01b805101de0ba43dd8001000a332c02387990f4a003c6aa831b2a0e045c69280f5041603e62e585c9007a20f2007c0bd1b6a000401b80ef003236240a180051996011c3cc87a505d21eec02885cb0b9201040078315022e03d407c80331a4a023c105cca9041654e2007c019022620146b980471b12050c01b85c50b960d2c1018d6704c6528a002c0bd1b6a000417487bb01de014400c8d89028600dc2e285cb06de35cc0028d550082302c69280f9022e0c5418c834b040636746b3826305120a6c65487a5029d001617487bb06de35cc05e8db5000203bc02880191b12050c01b831b2a0e045c6928005001e302c3cc803d0fa232a413581e486df014400c8d890286044c4028d550636541c08b8d2501ea1ec46054001803236240a180cb01be034c06c80dd1ae6332c6548d3f000202346b382bb01850ba605e8db50faa0ba4074c0df01a603a46b98ccb1ace0bd611b82bb23d50ba601b80bd1b6a03bc00c8d890286483c0258d67003236242e282e90696355418d88fe85d3044c36e85c70d9246041a340ef8862110421a842b1b6d02f6a6780bd1a4a03e400c8d8901de0c5408986dd0d920d1c0a181170f6e1f244028d7303d3036c0e140ef817a349407c80191b1208cc0a180370b9203bc08b87bb0b7234fc0f48d7301b606740cb8dbb1a164fbc6d98201809a10e490741e98032044c40280bd1a4a03e46c4814301de045c3de880b0f761f5411985c706de4e8493286ab0c0a2b6a0a7c08701ae028a077c0bd1a4a00646c482330286044c01b85c50b8e172c2e4831b063235546ce88050402080c1448d7300fe098c65480d729be053c3d340bd8032362405e8d3f01de0c640be8d9c81df006408986430dba18cc2e585c90d9203bc65482e91aaa0d1c0f48d9d1aca09bc46c88d7291236e424b8a13142215ec50642e9817a34fc0778019022619142e286330b962014174820302fa0a5a174c0190dba044c364834503d302f42a740ef817a05ec69f40bd817a033c17a40bd803236240a181c3003236243e580bd1aaa07a418a80ee83d300646c48113100a35cc1178143006e17142e385cb0b92080403f814fa80a471a077c0191b12044c05e8d55100a35cc11787cb0f921edc0a18037022e001407b879d2a1e342a05ec7cb100e1f243e887b7028600dc115831b022e0dbc002800f0f3a182c0f4401981de35cc00c8d3f01b6050417480bd006e16cc118927f249d03b614a83c8803303bc6b980ed017a00643d2817d02f63674654826d01ae0f52077c0ed00321edc2e285cb01de32a401e808f276e060c6aa8d9d063a05ec69f8141022e03d407b91dd00a2342a077c0bd00321e943c7814f1996021407780a2829f053c05e80ed00321edc02780950b7234fc0a0811701ea03dc8ee8d0b0f6301bc096478f817a03c407680cd2546332a0a7c0ed062a52546aa831d1b3a053c06a854f82fa34fa0a7c0bd01da00643d2814f07ab028c04282f58fba332a179c2bf258d053e05e80ef84c6053a076c0ed1a7e02f469280190f6e36e42da85d51b6d03b669280ef195202f400c87a529c2098c0768d73029f08fc07886ab05fd03be692814f01dd0ba602592051acd053e1748d73029e51f407c80190f6e045c18a831d292a35520a7c15b017a03ac01e80190fa2051409c8db71a1611448c8814f1ace08f46aa81891b3a09a4a7542e9817a00f407c80190f6e08fc1748117028a04e46db8d0b08a2))) (q (q (ReplayFast.packedGroup 6 0x394179436da40a17f21b4c46b054d0ba62e285c7187a30eca578c410bee1e2461f42e58b8a171c30285ff13d502f602880bc854f110425b923b0a8101860e1806105c9018e00092e900c503fe06d80d5194103a60a4813b1a21022e28591b080c7018c00092f706da0da4045842b01d2334c65e82e90a9d03a603180010086171431985cb0b9203a40a494e90276344407f805100665c8c20940e980c600041b68369011610ac07492f708da0a9c90294d8854f00041b68369054e011c927806289734db41f342a780720a9c25c817f1a39153e0a480390a9d17f6026804b1ad1103e3c78dc081d300041b68369011603a21b6c07f29490da632185c50b9617240ff92ed082503a6031842b06d24bdc00080e9198632f41198039249e0ba602682e9199903a61b6806308560da497b80010c86171431985c908da03a420785fd1a3a0c5c690818b185d17f697b806306d210ac1b6846d081e011c0bf84b924cd103e0238d8d1b26347c6a7822d02fe00e43cc8ca306df1e94a9d43698292051c6c740e9808e0db4031842b0d924bdc00080430c8619142e286330b9211b41b7818102fe1d7c14c80e9092a103c03584472ab212e41b4854f845a493a1b4cd591aae0da46a844b9807200d464e446d8332018a1b7c19f162233da1b6c06308564bdc00086430b8a18cc2e5836d29d212549769723294a51fc035807f03fe12e402381990a9e0dbc696846d19b50dbe36e86c9068e18cc000836d2e46010c8ee80f50c864bb424a8063085655640c1875f2a2651ec1b7454f99c6060ca5a44b98dba1b241a386cf0e76334c66a8cc3196a32f4279872d06362b2a215c0dd29f10dbe65a8ced19ca33bc1b4c49d0a9d0a9e01b803919bd022e04580008457171411593b116f908ae2e285c7180630143028bfe80c70004045806281d31b742e285cb0d920d0ca52807f03fd022e04594a48177023404a81928153318463185ff0bf2317a031c0a900c6000466a80bb196a1b3c36d85b90b6e16c466882e919a6335c29682a7199902ee97480ba8153018c0008cbb25d203a4698822d0072013c021863b0c8a18cc2e385cb1a86110c1b78d851a8a02a469a8c590d5a08ac06f83691efa33e407f91dd011a357c14a8a4d28ee171431985c925c2111cb91840e86d3037c42485c50b920da425e40a986de36146a28d43009e010c36785c70b96172436482f51a6602a406c8c9b011a00cc07f8cf9085634e439d872d06a62ca48d792e088570dbc02785c90b96010c6a180a901b2326c046803301fe33e46c28d4505ea039436786db0b8e08fc8d084471a824b84299850b175d02a60748d3105ea34cc0e580e506de36146a2800f1a86110c1168039009e010c2e585c90152326c046803301fe33e409f874f06aa0dfe69e82bf29cd02a6699804b1a36350c2218d31045a00e42e285c9010e02a43cc87a52a52104a054cd1b010e34cc6c28d45029604fc69c8cf9047e468422392e106fe11ac8da8315067202a41378d3a86ff171c6a4847516fd0dbe6a1844319ba0dbc64d80d906fe10ac0a181451a721afc6a2442b81d234c417a8d330396012c1168039008617142e487990f4a10ac68d83692a3510ae17a8d3301ca013c04a8c0b19f21d3c1aa82f31a790dfe6a1836f1936036466e844301d234c4116804f008618ec322863318b21ab46af829511ce06346058cf9027217142e4836922e10dbe66e836f028a10aa1b7c04f0b92172c021808d006603d466e8d4301d234c411686dd0b8a12e406f8d3505ea34cc0e594e7053a0afc28b8c0b11560dfc08b87b50fb250541b7437f99ba34c418a831d292634ec11f887b02a20a0c1bf87830791145e69e8d3105ea34cc0e580f5011a038466e86db0dba33e4088835503064f9c69d87b5044512e62e485c5082603a4698822d0072350c22184b9241e21943ce884908d636146a48cdd088617142e38d4509e612f4622854689731714026836fa8fe3502074d2e901d20dbc402822b085736146a2422b9a721b3c36485390e5a1cec115436f81d234e497486cf0b8a172c3648d85001e351439d872d04564edc6368190845718ec3198c590d5a2f5a074d2e90b8a172c11e81ff0c864bb41b6408b8eca30c2031c0010b8e018c8d7808b294a113407485b10455022e2e391af1a8212741b740638002171c031808b235e3502045c00125d2000405d808b0c8a1b742e285c705d233b4215836d08d605ec05b81891c3e349c6cf83a50a2e12e46168b41075e290a28bcc2914820ebc5a944b9806e110c06980470bee17f425c81451b7e06cc2d58dc28117171c8d78dbc80c70004045836f25d2018c05dc1850855018e9748439082e18ec05d86450b8e018c6d5851727424b8c6b682db05562a0228bcdab017618ec32285c50c66171c3568d7905ae0aa453f8a810bee2a0a031ccef0dba171c2e586c900c6228c97185171b1a20146ac834706362af228bc5c7135233bc02188a1089e371428b8c1280c7011c05d8d7918d208c40318d851b8a051428b87bd0f3e343c07a92c08a2f13cc6e44063846200dc6c6814300c6219c2db8dc91b8a13cc28b47bd827236523d8c1b30b5e32ca1b7d2e91a85022e0458d4901160dbc000478f9b9e142c68a460b899a13fa1b7c4ad0856190c32286dd0b8a172c364817b1c3e06240c283a51b4a) (ReplayFast.packedGroup 6 0x2d3c1c1837e819734ec06583ad1669032e55c857d156d017607f8059030a02340bf8d1b00b64dec2e585c5276e00041ff81851d361b740bf864503160e9469d86330d921d7c2e382f501de529c970811d16822b4c1d68c7e80b703fc02c817f011a061436e864503160e9431986c90ebe35240008d3501a2037c65d8d4301de529c08e805b09de16cc6a2405b9a761914319805b052634c48ac8a11148e0eb450d405b8b8a171ca65834b26524b8458a405981fe0234000805902f6060c66e8d4909f2016c69a80d10eca32ea02dc08d1a76337407f800107fe1b742e285cb0d924edc698834900b5016607f808d0db61b7408880ef080a1b6c36e811100b203fc02e80d30b6a124a02ec6dd0c8a06241d286db0c8615dc07785c50b9632d402e93b7198216d4634405d800203bc66a84f90312331470f803d0dba172c2e486c92306125c65e405981fe00f400086430db6191436e85c50b961724364805d276e01640658111083e062470f91830aee0e941748cd3196a33546628cbd09ea125e18e8905153e2b145668033075e15fc05680af14710ba636e80ff00ba0164065841f03121b242e585c5276e460c00080d309260ba46788d5b1b46373c2e8831d2955124e0d58d2885d3172c07f85c5276e0004108800505d233cc66f94c509de54f2174c00107fe171427a82e91b3e355c8dd94dc85d303dc174441f811a10169bd8d1a8197172c2e293b700020ffc364808d0dba05ec0c18d4519ba34c469d834909ea016e18e8e9b158d01662e580ff0b8a4edc046805900b6032c36d86dd01de04440bd92c7057e145a02ec08d00ba34d46a28cdd01be03dc6a194a71a820ba6285841e80bb03fc36d86dd02f60444077805d080a334c28582e8880b140c06980d11af235f4002850b1ae90ba66608ccd080a31a202ec05d05d2034465a80f7083e334a077c03d0b961724077441f80ba000427a922485d300041ff8d7d19c238d4111c0f72449084636786db044614ca0e5c00107fe17446a6949d06a633ea07fc0ff01ae033406c808d00020ffc32186330b8e072c17482110b6a00142d38cf9197634d46a08d491a960bd4286847725c2125c5fc421181b2023410842e984221b3c36d85a7294e14da108c5b71a85072e07f80d9011a1b3c36d81cb0a6614c4a5385b11a85072e07f80d7019a0234000821105d2124c25b841f19f216bc10581cb1a2912de00085c71a8a334c6be85af05ea082c6e78d6f08ee2fe2249c00107fe10ae3218633092d107e06b80cd011a016402e80010b8a171c2dc8cbb1a6a350417a83ef0a164b8420f8bf918ba20bc200885f0a810ba610880ff01b200041ff86430c66124c6878dbd1b8a142c6e280011b92072e23b84ef17d903fe0468c9b01fe32ac1748cad01a6072c64942e98b6a10120e5cc9701fe32ac0e5808d193616dc00083ff1966325c36786db195e14c428481af1932003c64a82e88397023464d80cb0b5e32b40698c932546072c64c4405800a088e22494ac8423171c2e4842e841f112c21441cb819606b40d58ca71926529c65680c701be0afc65040ff992e03fc06581af037232649518c9281ff03fc00083ef192e023464d805907fe32cc0e58cad0b5632c464a8caf08de142c41441cb996602342d78c9a81ff325c0468c9b01fe143428581cb196503fe00083ef192e03fc65680d31926003c64c820f035e32ca107c08d193601640008cb12ab6072e2d58cae81ff023464d80ff192605e43d88c9881ff023464d84170d9e1b6c36e86c9001e32642d78cb30a6e293c0008cb10b6a156465784ef1871023606a80cf011a534c64980ff192e1f740cb8c9881ff035404680ff29a6033c64982f5193e529c65585e7041e013c60581ca841f00042e285c7008208444f441cb811a035407f80cf19260bd464f94d3294e32ac2f386450dba171c64c820f194a0e945a083830396329a108c5d11939083e04680d501fe033c64982f5193e534ca538cab0bce00042e285c718da32742e88bc483970afc92e408d81fe0374065800107fe083c2158211009e023417a8da11ada072c1118d290a9e066c6d542238b9617149db8d5900020ffc3218633292233bca758263091e02e20e5c0dd041e00042e580ff0b8a4edc6ac842b05ea35b40e5804f007a02348ee80f507fe084402c80cb0f9e1f543dd82231a1e101425b42239b4200f405e822319dd101602d80cb06aa4f9a107c5cb01fe033c2e386bf041e228c664840501f2066c65c44059992068465b420f819e1afc10794a7199a000407f85cb0b8a4edc65e85d100ba016c65f85e7080a1d3c30a88870d561f448b982631bf11d3e11f85cb0b8a4edc36e86c90e4e1aac43d93c4880b334c36785c50b8e1b2439d8cc30e5a31f2107c0cf0d7e529c666800101fe172c2e293b7197a174401e80cb0b8e11441078cb7274232fc2f389eb246e330c1a98b22841f114400080cf0d7e529c66683ef01fe172c2e293b7197a174401e805d0196171c0288153246e02046618237197e179c611820f1056101423584c90b4e1e0441a8cd718e6165420f420f8396017402d87e10fae21e410794f706c6185235fc08d242a03fa2a7c2bf018503fe07f8765279504663d287b70232029225bc0c3057e36aa031c11b0f6e544a000c0011b0a018a236c5c50b9635849db94d885e7)) (q (ReplayFast.packedGroup 6 0x24cc4c189a7239a178401e8041134222a41d4933112850d6e02e8497080a153c46e89170bc213a44c1835b0c9b1c545fb45e18de61bbc4b284b7130513b602080430cda178224bc05d0082010c47e849709da2594293c6fb0bbd13b627684e9130513b646e81e30b7a10142a783b124ee22ec45c88b311021fdc8a889170dee1cfc38a83030f4213b419344e98f0a017224bc05d0a9e00f400d8041049e49ac4b9852712ca13a44a1867525620a541d482dd092e193c33c803d008649dc45d85619116564434e45278082010c32644e9a4d625cc2748497892e260a274c40514d225221bdd33910fe45421add27312650d0602487bc80bb10141ad83410ac2153c4bd837b09d2244c12296cb1176149c48d805d0c0a24aa293c5bd0e7e590c48f405d8dca010c48f805d0a022492274c37b06b615842a7834112f61c2412c870311ee078c4d6891b0bf224a430285c70d2224ac2938925229a247a1bdc54f12f6079c3c7834112f6153c384835b0b7a1cfc2b088fd22aa0ec41b183032d150d6e2b0854f068225ec37287090e7e01bc02180710f6a22e443b87bf06f60d6c4de892712120d8c1d884e90e5d0d6e3df87b51166451c45c887710021ec42a7834112f61b9402080430bbe177436286cb0c62198c1ad88fd0f6a22e443b854f068225ec37287090f821e0c39747c1868215841d8807100de1efc1bd87b51172153c4bd86e50e121cfc021891709d31fdc1b1830309d20c9427a8d8686b71c2449089c1120627142f7836306065b94103872f0b0e0d6c29c81230a1214c44db47bf92f6010402180fb0e06177c4de892706ca24e23dac3410ac2197c4bd86e50f691ec61a085610cbe25ec37287b10f6b1d4c1d4929d068215848aa88fc8f63153c1a0897b0ac21c2439f88b912ca16fc02080430bfe17742ef866301f624ac4e2890d07622cca2b0c8dd24d625cc4bd80410086158430285dd12c915864bd866f078b18144b243bd8cf21944a2f434193060d044a1856112f649d41bec60512e50d064c184b712ca25ec202840100e201bc1be806d0682245c1b283bd04c60bfc1e2836311fa1e3e3818932878b00f4020804320e238c413590a6877b0d94302893b077a23921a0d26b11ba1014038806f06fa00fc020878f078a0d023c7c40100e201bc1be88fd0082010c0f190710f070d8c48b477980921efa381c3090e051d3e2de92348e9b06cc0d58f7a8d7f3a7c0d78e628d533f6c9d58f6e8a9f153c3bf898a8c9b1bec98a4615828e3cd22f5c72327a1153e2a7897a8b5710648e2454f8a9e10144998365122d158625b89648a9f153c202c07300de01c40368b1c877b0ef4202454f8b560efc4c185ab13161a4c1f082590ac25a942cf898b0b56158412c869307c25a941d386cd0776153a2b0c3bb07520f849d2817302c601c4037837d0d260f8412c806d002e01cc2f5857d26fa22cc43485610b0e1fcc8bd95868bd71cf4492890713c62384b0488b9277d16ae4c583e104b20e7c1d191fd0d9a058c0b985ab0e9a17ac2a7c7810dde161c2a7894914b625722f5c0412cf6253c4ae45ab8b5610144c145ab93061a4c03680710ef20bfc95182d68a9f0104021864d0bc2292a29bc3b524e1145e32f934687130c1437b85810cba0eb4b858388896f1bfca344497878e1012249c3d7060a0eb4b894405849e19cca7242cd8b32166c4d142bb8b26166c4d240e1aa721274b1340578096011c7c58e7901c2015c2498e0305760b34333866d233a3e0c24b8f9704d6239c47184050ba23f442438fc6892f0394b6042cd81c2502c24b8663059a12dc7e8804b1f160aec07084970cc646747c184931c0611c42e88996896f012c7c582bb01c2125c331919d1f06124c701940b08921aa4aa28f971f8e09ac2e888e2892f011c73c940b092e3f44073905a892f10142498e03133a11d47ea42bb8926380c070940b0cea19a424b844905763f44202899c892f038433786690cea011c73c940b2a8a3f1c24b8fd101ce132224bc0e10cd219d42498e03080a11c44ce449380ae011ca738e78857711242238fd108e23f1a02bc04b1f16011c73c82bb1f2e038431b940b1a32345c02b95550cce198c8ce93d31f06380c13588e30ba20b367e382c7888e551202bd40b00963e2c0238e7905763e5c14e80e10c7218c400180571a32345c4ba869b1fa2039c22484c9091619d43368e03233a4ea47c140e1808e39e40258f8b2816346468b849300f203940738fd101c20b1c16582cd1f7e192c94586ad0fe6101457d83dd13fd03860238e790926039c7e880e11c0603947cb807700963e2ca058217043a50cc0ea85eb1f060a54356826b080a239a249c0471cf2012c7c5940b1a32124c24b4405880a1a6c7cb4497818600ac01480970132467cb1a84288927011c73c804b1f16346468b87f10189107e15d82fc880b1a540258f8b008e39e41bfc2bb046e27e2174d1b726f2085a0eeca7301ff0f5c52b40cb8cbe207a02ec58f03b9016e02d9125093a447a02dc4a30942447202cc08d00021b6c36e85c50b961b2407f805919f206140bd81891a2a33640888d0309f203bc65b80d119fe4edc67d91830ba2537202cc0ff011a00041ff86430db6191436e86330d9201640c2817f0316346c6a4875f0aee34ec1d2805b00ba350c24780d308de32ec077811d0196) (q (ReplayFast.packedGroup 6 0x253e00b8c0a9293005caac4943802e303249dc0171b8d24e600b8a589267005c9c6492b802e55ba07ec01701f924a600b971c924f005caba425b802e096a492c0172c49248600b9290923f005cb11491b802e464a48bc0172bdd109600b84249227005c642490d802e4102484c01722ed241e00b9576920b005cab24903802e5582262c017098923fe00b94fc91fb005c9e1430d802e0c3247bc017262123d600b913e91e7005ca4448ef802e525a476c01728b523ae00b91e291d3005ca2648e7802e4d72472c0172779136e00b84da91c7005c92d48a1802e2282470c0172441237600b914091b3005c8f048d7802e4772019c0170065020600b8080811704fc045470391ae1c0c85c847121691c0e23b870291af38ac714846f1c4d23562388e008d171a2cb2c48b5813a11a23efc7df114d22ae1db8342913b16f437a830311391b5e36d86d10dae1b2ca3c48a59b9a2682347c6930d1e0862153c13f0a16127415348a38e8228da2b0c1a70ac1046606a81188033089c00c489986122f92443c73d16ad0e3e389838e90ff196462d48798dde29da433c6212c95217e3a09648908b1bc4995483d8dde296a41ac6ef22910be606c82f880df12bc03740ff87be03fa418c63f0bdd1ea634187a890571bccabc47e187561f822f5c0fb2309006e09c801a8b47168c2f5482981f64c7240fc0fb26010d0e07d8342869303ec1a4434581f60d12382c0fb0e09015e0248056901703ecad248098cda50b2403c0fb23051fc639e921c8fdb0f7cb8f47e18dea52da3efc6eb28751f6e1e090428faf1bac9c346978e821a5a3e7c3c12bd90cfe01d833e8f83302400047bf8ca6583208bc5cb26b1006e07b8116800711c400387a7014a000c006801a8f7b1e4c8ab8305284e18841c347b58df21d7a3cdc1991ced1e3e1df948a8efb06940db8f748ea31b1436585328db3383c82e847120a519861dc948a8bc337f423a8fc080bf015402884d900bd158602a8051033e14de7e5849d1fa1146e0d281a11cf113b602a804f20be3a7c24e9058896f4bcca3392e7248a48a4224844b093205ec2dd434781f60d1a253c51b2649101639b80fb06ed0f160a8812d026614ac085437d844a012409f8445247e1e6a106c04b2c1e08321bcc5d109ea2b1a1abc23d0676518ca06431f887600ec06e81470f310be623a826f01550a8637286f111690a7e3998737021901ce33d8841095e4b6a038c8010e1e0d8caef835680df115c33d84a480db0aa4152909880bb3ae475682a31db5010e00b86d924424802020c01722ee4bb201fc691228a51d4acd403d8dde15f4954958a803b00ac23195d92e45006e01d847108764b3200bc01b12f6005c3c7837c8037005c1e2805d003601c410b801d131617dcafe896c803b0f144c5877d12e5005e00b80fb0082010c2ef8964802f10144c180171286007446e805d11de23f427687b5117e259200ec05d00da01c43c782fd007a010433a8b070529005e4a485e1053e1e3c00b84af12e5005e036878f00ba01c400e82f900e611ac2648017018623f401e803f094e09ac0378de4807f1984121806d0f1e0174038801d05f21a1c22b807308d6132447e8405007e01046bd8f2b20d635dc18f831d06f2571444a88bb0d3a1d4c4fd429f803a1e3c20288e5053e23a2037c05d007e00f400d80411be23864714831b054a2d5200ec4b711fa1e3c20282a113f61bc40378537079602fc00e85a10b3e274c90189e0803b01b4039878f08d6132425b801700ba030c01e801d00861fcc214805b08e237a424d8de28a6f0a843c7840513f6197447e88a5127601b402e878f00e20bf429b406f8f1e23f4036807308d6132400b805d018601bc01f8071094e02fc72e831b06ea3b0a253c78f00da01cc23584c9002e01740618041017e3a8a150c561053f12bc329806d00e61e3c23584c911fa00fc02080430e7a1bc414f87530ea20a8423b907d063a3d2a150c03f007a01046f8831d1c310a7e25786530d0e115c03680730f1e11ac26484b7002e0174061801b00e222ec459884111161a7415084a7199e105cb6d92d7053e086475542a1895e194c02e801b00e20a8415296db042e35aa3dac78f12e51ec60d281b71ed11e3e1e28781131515862028982896f0f144c5405b80b63b84773849b1dbd10161e2877b13150f162b0878512f610142b084b7078a25ca3c1d06704de388a381c4752165193607d9164880b10143c389828ac310144c144ed8082010cb0a44058e0613b420287830f1e193493d82df0ac2244a326c78f0f061c0c276805d11da1934475478f8f061c0c276805d00861e3c47988ed11d62354183871507a250acab888f48f1f245c38184ed080a19e401e804107b61584a3782dd07520a4446e47838e06101434a87830f1e2372276c6e30dde1bb427689bc8f1f10142f082df122e158638184050ca219e401e804323e21584464478380ba01b401e804100e219d412982fd05291c0e2f083df128601bc036807100e61c0c462879311522c72381c405237a2da22a7c3af11811016202891712e601742a788ee8bc30174477454fa3e223143c988a924ea250a29bc3bb2bc513a6181874e892f46fc444437b8afa1bbc32e92a911110cf633c83dd06790d6e200858106f50176274805d092e0d6c29b926b049e10142a7891712e6) (ReplayFast.packedGroup 6 0x69c7304bf7a34e30245fb477d9ce61df47dc4c3b81ba110c9274c39a02a068c7b14c13807603746094bed80922fb2618c4a321b5297e06d8a5e941f03745074a138fe61a4c95b46a98d52284c73d81b71ea9302e6058f1c801b003452f400b8632002ca844c2f81ba033c7614c2d9eae06747cb4c29832e06840d1900c82ef0e6c483817696a73e9c0ce8f5880c3036c0304b1d82822c7254fcb530962069c7cb400d81be2a7a003c00718520032442c69b1c89003601d879d0f4e11dc442800d259930a63d39410965312b406c8b28983f172c3704c138876493a606c2691455302e34d8f16981312b434d8b28980b1a6c8124c03862e49645594bf982de00ca5fbd19706823dd25f6c04d00963e1a5f2c04b008e39925e2c233045a40725d7cebf034239a25abc77504664bfa583cb0716a7399c25881a10eea3ad2526c3e3149a05da55bcb53156d2d5601b94d094a308cc52846158fb2185258ac143028204e47b5431f833e069418f8f9a95b32b643ba8b1496a72d4c0cc81971ca12d4e77d81ab1ca9285e5098a17034a06847304b5183563e4a5a7c1a903423e5a599cb3301aa03747144b339c0e03648154adb95b63a340668e06965b2cb45a78b3296472c8c74c4b4f81b2034c6ec4b339c1a033474c4b2d81aa03740678de483d707ac1a340138872004a594d02b1ed2110c1a04b279eea06e482f4b2594fe56d2591c77d208d12c60cf81a31d75030673981a31de102160238085034e067c11980c11fa212c49074a7f94fe39440d18e5e963b051c09d8efc962b1d344f44a5fa7924f1c75b4a4f94be293c7284b0f9d1a3da40dc902e960f1ec40cf8f9095b703540678ddc95b3284c4f44ad7838a071c0404ad3a162409c0d18f90926324c45104ac585be29ba55fcf1d1e0a067c72e4abd91e20b7c46f4ab98b6e065253bc14114ed2ade7298f0d033e3be254fc0d11d3125064a08a21095e288a4a0c69505be25044984a9d80aa111c0404a99833e3d8a540c05315012a1e0238e709507034406b8dd8811701240454a81861a00cc0e7834894ff069c0cf8f0a810b02140d3819f1c0529de0a281391eed298609d81491e0d297e0cf81a51e0129762ff897e94b7065c7d04a5984d628aa031c14100c5294622294e2949f068472c4a4d81360b52525c5290269291e33785d8948708c41198229210529061148233204120b6042882c94730c6418e906e863f011c6fd8fb71f720214119951f0f4a0c7a51bc48b0171149629286d6943742a434d90e292e71c4c4b94a179eba3f6c0cf8e809427284c0d8819b035a398a509c6a90332065c736474d8d7e1d340cb819d1cf11afe509874d0d7d284e73d8f5503723f92004d25709ea0024008882c8cfb11d42388ee4800710ec0014249849219f2508d1cd26a1283e0678ecc941b0ebc122865f14ba0e1a4ffc24f106f1714337864a80871b74021455f8b2620dc2be84cf0c3e4df446288b30ed221a42af48378b2615f41ee937d116621a49158aee8a9f09142a7433181f60cc23fec6910ff920be13d81d103f91f660a2814902963c62009c7d9105e004a053c43307de1274053841d106e1eb24fdc50b01ee150a4fcc73d2d9127d634891448e9b06643a649eb8fd64e424f4ce7d1fae067c7ab49e5a0f6434418d8f4693c7133438d9342862700a418941d783ae086a4f0c12324fa065c0cf8e8893bb414423b8e0c93a73a6481182a5205527062208546937b26f44e089c506363d4423a8f52938b43a423a90e2938341fc23a9080937b37cc71d831b1c350c4e0138312936f0914a5449b18de61bdc56c49a9817e210a457c307048a22ba4d2c26f0ba228aa1bcc31d06f1268e01d8039006a385a15dc2bb05b126767b3819f1d15265e164928d0c95262607d83090772554a4c1c6f1075a27724b8d075217e0c6c79c496d845e493a49cc4651271259603a8374911b0d8c387872e8cfb19f4446495dac7627d23a7c3050e9d25569e78ad70dee31224a6c94d173a15fc5bb494d8afa16045bd41058aee04140904947847e08f414847bd875a1ef24a0c4af14c120b6a8f8471105924c65c082df14bd245602981cf120d23ee2e286fb0dc1236e8b588c4919f1164466857f28b1024604880b88ff71d046c84489891202bc49440cb930625e4065894d0dde15f44b2885111721e24b7f89708fab195c3ea4681889a132233fc4b30b75182e11e8374819725e44c1896b0196233c4a6895b0dde182c47d867f126223dc4a383a912ba1a044a0467f8dde0eb44b687f711724df2305c8cf123e24c430589550e3e13642ce91c92ae624e2305c6ef0e7a16fc01d80370e2e1334305884f0f420c1c48a40cb92d616fc4cb88cf129a256c377858112824b9c4aa8717099a1a0449887fb11f61dfc499898911b619fc06547fb8e7a25b418287fa8d034b9c4aa8717119e05cc49289472bba236c340859728c226224cbc3a9119e25344ad858111ee250449883ad075e23ec49988da92bb19744ae898ba3b21d624c1c9810f0a25e24b9c599025247bc4b9497ba352565a4bac71f289d25ce2cc917492cb15f44b2496d807200dc1d696e08ba700e401d86f50ba5259626796168ff30c9c3fc827292bb00d401d95ca8fab1bb42e947bb966a0eb4550414f81ae0894928814e817b53ac18e87d50f76006a00bc0170179)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc2d4827f010a1d1c34a866f267e09dc2eb827b163a08641e94277a53209dcb108cc3106d086622593b90b8a09fc04785a90eca0fcc04287470bae0a340f88219122e47f423445d78cde588414995f704a632ea10cc5a90b6e56ec2d9897b010a07c410c827d153e1a6c55f831916510f4e55685ff15610a162db828485a71dfc2d4897b0fe60b4c14791c085a709fc3b2877f0b521fcc22586950b6e16cc4bd827f010a063c9dc811b05a60f4c34991ca87a72c543f98a13043a325c5218be504fa293c52f8355838600dc3e6860f241d09f652195bb162a302c00687b308863a4401b831904f90b4e3a387770d8a0b4ca41431fa26e068c7e742d3acea330c9f44285810a063a13fc77f04fe05642aa92d9010a0a140808121051f4cfc08d42858b6e064213fc085157109f66058c5b00924a5a13ac2b905f907ee6848d3c810b02142e385c50efe046a0a9c5c71a9634e46a08cf91a664b8428683531631021613e8181030616a434a877f0b6616dc665827d07e625ec13a8499089e503c33a88ef0aaa04dc0a981fb197a0a7413f8c7d1932117c2089245281211ac1318c9d28261b143bb82f322f22cb45f695bb050a2d5c61d81c30f8e1f243e687af0f4a02149ba8de4850b2fb4596901b1bea2c9c221917083f7126464c845f082219d4922958d281e1dfc3bd82630e8e035c14a85d703f607c464e88d9021a1dc4169821d0186290c5f683bb04f22c1c52780610d3200dc927860f07a509e65218c630f6509d63bf85a90d2a09e465e82752bfa0ae43f942758efe09e413f8695197a0a143a382750d26192c6619621023509e63bf897b078247041dd827d199616a42db85b301ae0a3c13c8ad3197658841aa93b9162a29fc655831e86ab545496b431fa772112c9518355249e0a2e0248a8684f309f49dc8cd1051e0f043bf897b07e6332c2d485b70b661d1c145827919361a3c3498773258e334c5f280d7162a29fc5218bf7063e32e2669d4c111dd33463248637163a09f41dd8c830efe0fcc2d48cd1120e07c408d4cd1813a11a25fbcad3187529fe6058a7f17ee13e4814869b20a1330e227959c92f701fc66143f380d6019c2aa428f84fa16a422792ef081a56742b883bb18c109f64bd80b712f60a3c13e82890efe0fcc6688721023533461f9877f19a21dcc669807d0efe327408d4cd3ab26046a668c77f0b521fcc08d43f38efe16dc3a385dd089e10342aa83f302a620dc3b98ccf8eca1aa2665c07900ea15524bdc77f0ef616dc2d9897b19961c14337940f0932102c2eb8555052a05641414ccb8ef61dfc4bd87050cde16a4365857301f616dc3a3818d02b246d40908555004e01e422785dd04f2332c3b9928f0c95221601d80351109332e2db80c50d51330e03d855492f71dfc4bd87210b6e06340ac8555089e520c08d497b8b6e1d1c4bd4cc182be5654931497b878225ec0c64cbf93c23d9261ccc39185932f6a01939d0aa932eeab98c60997328fc7784cb7a5b24b5cafe84270062085a347c1cf0d1d32d68279170985b30b40d181971fe132ce142926e995708cc118822d20cd29fe53f905c866318c4320863b06620a52631c69b18c532a67bc904b035a3f8a036c06d00b9329611b81d6994718cc3228298850f09dc143864a994318dc9934c9f8c625b625ffc6050bfe2ffa58ed2d919392c5658e8b148897112c2164c9b84f24c62169c7f30d260b4a053c00125c232ec6a18d41014e326a64ec7472bfa4b5c162919e993319d424a40998132032250cca31142a1c2c50c4c97992e0d3457e4ac5958a28c264bcb95095e2e0a64ac029012e526a5a8cfed16a23ada649ca9719230ec450a428d851a54ca641c6372c71307e8548fe903663ac21e9cbdd15620f4c5a249d3a21e2e5a3d9cb331816274c81b90551d32321c0069023006e050c21c85e70f650c6e6418c1f1e7a0c6c83b4283831a0a0c0c74c87a0be3a6425190549907307c18c83171e4d28fe0d481a71dad19563288655147d31fe6418c8718fd307e8398f33063a430a599c04d0096011c7544ad995b21afa569c037007600d46f74a17aa464fdc60f40c195a6285c060496b987617fc4b540d79666035a626c1a1033e3b5a543c04d150d2c5658a8efb027a3c6208dc11b189a2f2250bc69b142d300e601813b028e1a6c7c64885910a389a003c477000d2cce06d8b32990b01dc95140d79666037c06b8e0c88d331842344c7d806e00e401a8dea98d306847a44c63a04e40bc0dd8f6898c300acaeb4c5f835e3dd256ccad918731a6c61c4b4f9d36357c5154b29ab7a3eba50bcb4f142d2b4e5948ad298bb1f243db87cb006e4fe4a028fc896532ca434d911503463ee2594c69b208d285e8d38c0b20562ca47034601953e2c3a1aac6070c1e180463e434f83423e821a6c34d219a3ee41a99096869b0d3c7d0834d1f110d3e1a7835521211aa650b86a881832c9c060819f034e3f42593cb271d31144e31c8512980704ec0a38fa085c71724936411b8c0a52f2005cb1d2b76002c52f811a80174a641ac823705ee3c941108be523fa0b8c005924f08862afa171c0dd019e283c6018ea285c30b8c1708a06987330e40cb819d1fa1316e34d8f6894ff1a6c816411b953e08bc53f800b83861f243db93f90016046a5fbcbf718152f960248be4988b3a0c0cf8f5e9813) (ReplayFast.packedGroup 6 0x150e28485428e9f1d0c3a74c0b833e3bb2604ca25075e2ce2602c2571329283646291570f262832601c251006530060cf8fba97ff4e7495d409181d602425fbc45b10d65caa5f6caa9076228a25b9ce9f036e3dea29fc53f18a52d5e0f3836518a52ca633b8bd683d70c2c0f54b2797ae2bec1b18aae963b1ca459e8af503ce2efa44fc89f05460aa46ed489f913e378258cc00108ee11bc6564b0f80020ffc05b842a8cef19dc5d14b0d9faa590480c4a3781d628da4abc2c712ae46ba583cf591cfe067c7ec4adb95b632a2582cb050342067c76d4b059f7a069473b4adb95b606840cb900a95b73d940cd8fbc95b33f440d0911485a331a4785421385a21a3410a8213256d113e10982d487a7113c1e94ad3887e0002566cb430e162bea55fcaef06c62a8a55cc6eb0dd22b3254fcba3178e10045c04769918a1da254cc65710f12a1e1eb8b469507502435649dd86a62c1215bc0e525120ada22fc45f0929189e31381a513b9189e313900c85070a0caff42c38586462222fc45f2c0929fe250849b1d2d27760cd8e8a856b0ad4160864a933b56fc4ee8fd5033e3bda452c1b31d251ebe3d78e971ee606ac7ef47af8f5e3a140cf8f608f5f06640cb8e708d7f1d3435f899d034630223cdc79b0f5e1a6c62f400381b2000a057c67911490076057801c81c310d4070492b878224aa095c0d9025509d611b82748c2b050430a474d82c61d32530c59126c522be1e788ae94bf163cb964a4d828229824bac54b12e9253e027894e86fb00e41be493d8b8a24f2158c7250561038606c80e089271bc42494a138de22dca48dc675123523fe32488fe869f0d3c86649e99f7a402c0d7911a93c3069c0d48eda8f635a9c3d88e6703423a324eec1a3034e39da4cbd21b20c90f36328883483bb077407f83cc92d742c4aed9026929b0f1c9e949418e964d82477cfcb0bce3e2a44fc2a51c39221694485748f671ecc89b8e4f08e2449a258cbff096120de0a3813b1f4d1b6688a869b21610d561aa86d8905f580423a847721a91ece3d98e4708de392a3d9c47508ee44923d7d02f0d36417a1aac35513b91e6e7eb869b1fc11a66602903685d70bb417580808d1f034c0668e4a8c1b03740678ef08c030e6c1f345dd96fa17dc5bf45d7806e46ca0acc5d702b206740d18f648baf3f8c7bc81af20c913ae07392c6896353c4600445188a244aa234c9972285118e2318b0e85c30b8456d4463896256b47cb445189463bba117c22f1825112e61695c687a7114424c435588ea11bc705434d8cfa379a199c30d06910cc62b59582863f190431882950662543210bc14d0d5107560ea821686374dec87f42e181b62a0a147c675052d09fe318889e801b297c006415f82be09fc0cc8a9884ff3a1c0cb8e7284fb3ae47ca81ab1fdd09e63b2818c84c325345d38b850af62f020f4ce95188a06640cb8e6e83af333c0c6417793d205dc0cc81971ccd05de74681ab1ed1057e7ba8e9903563f82036ccbf13c21e6c93e405d80da017413f90ae82b340640cb8fd4810b3de40db8e9c8017021434a85a90b6616dc3bf83f312f6332c17f800b02b20204a40843125b2113c0a68177020205fc951812101ae221414580fb0c02075c0af833b03d1057e30095bb045e057a0ebc69b164d05de0a6869505fe05dc0a6869505fe1dec3a3819115b230e40639289018a31648ff86930aea00ac0138c950792138c3b880fb06661b820afcc03249d002e992877f199611a4951800a81832a6c5528a9706ca2ac2005c4690efe25ec2d4800b25ae4b643f984272ae631841f08cb680171dfc66084690182060c042877f1996023c225869512f60bfc1f985b70b6616a4005877f0e8e1b1436986cf0eda0d1408d866d0bb6586441784848017060c0af8b150e8e060c3b982610efe56ec300822f00164dc40eb83d304f2460434d831a84f3060c5f282d5105e13ac18d400b83061dcc3bd87470d2a0f8c94a88f712920e744148be3090a002c34d857d063d057e509821d14862f9458a877f0c0209f45278ac505c20d52060c77f199625ec1f985b7032a03048e0815f066e03ec040844f03d3177c08d40c18b6e06541d485b3010a1dfc665869512f60bfc225846907e61dec2d480c128120a3c368877125e6284c10e8a4317ca2c5406b86950c0209e45279295158a1a640f48be309d617fc62e8879069a2c32147c7470eee0e5414780fb079103063bd84630ee20302231c1950ef61d1c2eb8773072a0f240ebc0fb03ae118a2ebc77b0183284c10e86950c0209e494a8941126203042c0831e89d730ec4b580ca88d316dc0c685b70b521a543bf8765010a332c4bd82ff0b662b62231c3e308c60b5412b890684c331640068a7f090a4914130827c88c70f8c16a8a4d0c8a0432147c3950792126465d8d85089e1044086828f1225023e04780b885a73614140428f893200ac2319312850b118c04f41d7a302075c1a342818c66190c247427f85564222042c27f016e021213dc60d174d09de1868344843313ac5d040858efe16cc13f808502b2155496c844f023605fc2d485b70cde4cfc2ee91b5050205de3b28ad8810b1dfc4bd82d30ee61dc4042815f2382564c147408584fe1dfc142808f05a61dc43bd85a907e61d1c04287050236171c96b810d2a2a00c41fc81770dc1021614282d30ee6)) (q (ReplayFast.packedGroup 6 0x19c8c34d238012063a67cc6dd06921914319829327a931c631d86450b8a171c2e593b728ee31c467e4ce9926a24041d6898690cb34e439380010076483c92788651a8a348c929400999a233a4004815706724aec6c740e981d233e26c7c339236a0164a65800107fe19142e286330b8e172c14a8b4f01d22db4a3b822113ba4bdc6b4c0010076493a674c18b001300246684ce184c234ca666c04d008e3332247c00107fe190c319848f19d1002600083ff0c8618cc247877f0f0a171c2e594d51ad20634699947712920024130863b0c8a05c49829586801331cc393800119c203fc0044949876e2524034806706e933a649d8260801336b46748dab0012329a6b4c00107fe190c319848f0f0a1c9c0c18d692426098267ec3e903ba33f269cd4e929e534ce39380011b9e372467980091961348e00083ff1e7d33f639380011b5a33a4a618d2299f3351409f8cf893bb012c0248cfc93a3179c4e843558c66190c00083ff091e171469c8cf91d360d544ee8d329a03340469c813d19f1340609d81471a010ece1d98b949b1b1d248c74d898d362c8a04cc0990c95361e6c381ad03423f626c3cf6b03363d626c2d2fb0d512c1e5838d851d1e06ac7b54d858332065c7344ced8e9633b4353864a883b10d420e8d7da5d612ea6b3c06d03d211bc0af46a18d4232ca461c8c3206131be3669483065d3116219843d1b7d052e0a58c6f188a40e2214d195085132064ff947486fb359c64042018452080202ec05d215e426483d8fbd1db6445c068837c96bb2d743944d5b9ab62a826bdc3db14c535e65ee8ab306c62bfa6bbc233045a41b2470c5311ada1b7c4734495a81e125447083a69aeb00dc01a8dec96bb1c245ae4d678546359a53bd09521560a9476542a9808e0aa2526ca4d14ed0aa615492ac9ae72d5c5954ac5958a2f5a472c52f00aa23926b6c6c50d9614c25e3cb8916ee2ea45ce91e9174d29be8998f4f09ea448a529ca53258a29ba208c0552a42111c1f88a9d08222f1c4944c87990e34c26b4c00119e634b4a618dce978f07b4a9a487b90f61cea228cbc708a1321e55f858f0e512f1e24d84a11dd129fe53f8c8694ef29dc5e3813f1df510fe2218445087e44823ecc69b0979185630a87d91ad1052e0a4814a9ad72cdc5ca870b15dd35a681c8143028e3c7a51cc2290462421a18bca391e460c5c7974d6785523a9a503ca071469355e9848d569acb08e48db4d61968a0d8c5714d5f809a011c7604d5b97060d8c5764d59888246c255fcabf1729355e1298673193e32843254d55a202142c7da4c81a10a3aca4b2c07712c91c5e640969a8b571c5c2d54d2f9a5e2f82446c6eb11192f8e5f18bbc8a1b141c2868fb09827134c6094d4f89a6133c5cd4d4d954a2e941b18af09a972e342578b7a940f28541ed8a0698af0b7c5314c1d909a12f260bcc1d0b1e162c60b4c1d983a165462b4d4389a621aa6a0cd3b0b1e34fe2c58b8a9a775cb45c64d3586ce2f4c2ff8bdc9a632aa457a8363177d2c6e3898b1a919f058c4674d2f94e20f6c57f4d298982199c24a4d258cba288268fc56722d247da68ec6912c8d2c6e38a8b1a8a0b19e42824625973618945d94d1b95ea2e741b28bbe94cb0b7c5324ccb999616ea640c79511962d8a5f3cbe703ce2c0a282c7130b16141213ac2752bf931fe63f8c809a332ddc1b28aec96371c2458d4d1787a22bd213dc27b17b909961328c34950b1c24b4b4a5595122a140f38a54985743ec87c85091f5917a626683030dee17a2123c247185533ee67d92f09a171a4410a85f49a131bbc3788aa4916b0fdc45a4071860601c21c7c305071d33fe93b92330ea527e637889f899f749145234cf78e3a1bec39d4ced84b25c6a425c6e509a6233a38dc71b060e31ea30bc4430c2e212c25e4ceb8de25c1a670c39507c9337e12e830f03b10aae15482ab2115296652c90aa98d3326c916482798d2209c8264cdd99323f6c0dd8f5499b734bc0cb8d16978f293453b8f1e866323b42bb410f821e0cc2380c11b178e1c045eb4cd997b24b2c5e34cd7a2e61cea18ccf4f21c20c6487e4cd3976a2cec1d68aa6981330245d34c619052318413b4cbd997a32dc0d68e7893ff27fc127949899a31b24367873a999f077465b4a59a1d641d452c8e3c992f325c7474cc1889a4bba65fc44d2b3932f60d88cb6997318dc31f86ac98d3209c6344cb79dba40340d58fbe98bf44647e981ad202d2a0e3338a82934b41e48768e3f134a441262dcc5b222d11fe62f847e995b0ad41f44caba7da00aca924ca98d564e7264ec923025226e2413c82718523d9c0d48f5c993718e432086ac993306bc0da8f6e992f3f640d89032992b1ccc39b8b0582a25082081d60b020651b2413c19b032e3efa268cedd1f7e067c826422589a2209a042cb05010a5a12030c22500c1134626884ef09e63cea03fc415082601fca814c8f8de20c143cb448d891a441a0a5c13f029531f601681208297052c7b54c6f828e04ec7d14c699fca06b47bd4c63a1d21cb489c453f8a7e2f5a62ecc5d26662bea21cc4392251317e0d081a51ce931761ee8afa98b73bcc0d29060963f2c7c1b28c6e94a3052c5284c5981d6023a622c13d1eed30b637786ed0de22b1a3b5c2070ed5075611c81d489ab1354647444f8dca4e2a12bc257089d304e33c96e30acd) (ReplayFast.packedGroup 6 0x3e600785a901f2190c36d857100020ffc140826081f3003c046c5c70b92352404685a9041e37540008dc9087637041f7849b01f21a543c084bb18e6212441085992a6103e66e4849b00020ffc14080090b8a171c07c84b117e2100461385ff184503e600083ef001217145eb841d0bf23092007c6430db6072c00780f90b5a13040ac420b801217142e38bee826311bc6e240f9891e003e0e5878118e6190c36d800f0b5a15c46ea8c211a81003e6a4800103960ffc31d86330b8e172414085bb01f2490403c807d0d5a04c400794071a29003e0cb8d2d001e067c66a41319a9208449518cd5033e3454083813081f316ec0e5878101f22c4449d86cf0db614cc2d240f9800237041f78dc907fe0a046e7843d039618ec3198cf309ea1ab41058211129e03e466a882d196108466a48d2d0506066466a420b9b9e000427a843d1a2a103c11141fb801217142e38c7f00361f042c0857d17f502a66ea80090b8a373c36786db0a5a370428380a8839700242e285c70e01054e0008dcf19e613d400d40ef8012171407682e50f8227ba076c0090b8a171c4f693b113e5006e00485c50b8e2fc400485c50b8e311a004c0090b6e006a053c3af0a2d006e00d811300aa0144004800107fe16e42d882810416044200dc01b0b72002200dc0090b6e006c668409f80021b742e285cb276e06144038d5d06f233ca00dc0a7128624ec00d823f001200041ff82810c661ed497b878926aa027c65194cb19c1027e11f8009014e056c36e85c50b964edc0c29186803718cc004800107fe0a043da86450efe16c407682970036098404f40ed8c661ed400486450dba06140bd8c7106920a4c9ea93d31b4e34840d98cc481d313bc04540a7814e16dc00440a7801216e400481870012062400083ff05024bdc00486430db61e142d881591a65005e0748000801300242d9821105a61b7400b81530686319c13185c50b964edc076805301de015456980010076011402880591a021e743e5804f0386029a0a9c01704220b4c076934500a6014436e85c5100a0d1c67188f90396242a077c2330452358a076c00905a6084400b872700020ffc2e285c70b9617242a585530aa216cc3bf85a926ae535463980ed128603bc0a993b718ce0bac847814d07d203fc0fd41538b8e17249ab86dd0686565c8da810100b234049d094d9052a054a077c6430db615c4639800107fe0a0440280ee85a71ce4004409f8c8a18cc149800107fe17146d28d7f1aba313c60640178b8e1724004854b26ae08442d9873905a6062c6368181002e0bd4a6c814d1a020d540468ad301da35a200bc6430c8a027c00b831a85a7002419b85b305a50cde10880090e72152c63686430db61dfc2d4857101de31ca17cc18b08550a56a5880010076493c2198d0d032e349a108c00900020ffc32186db0b8a16cc3c287890b520a042b8826118ca2a7a0acc57104c103be36e834700021714a5d8d4119e903b666682f50bf903a627784f919e1006e00083ff0c66172c11e8efe8013334407780090d9e1b2400d8181299603a40bf8ca30f12335a074c0090036055c07791d70422001417c80e9001e171c2e594772992532c0c0800100760ffc32285c50c660a4c0bf82e129b2493c5a7401b8f12002400d917301de1e142d680f1161e03b40ca83c107a903b611f86dd0b8a172c07c8183276e08441a48d45000a2b4c1058cd319c9006e00487851a7200041ff80ef0b8a171c2e5801b032a2524076837307820cdca3b8b4f29b2475c000803b00b20844002836d15a6493a076c6450c665254076401b801216b43c487851a7203bc393800100760ffc36786db0daa17142e385cb0d9203e402c8211000a0db4569820b02b208f450b831528ee11b43cc85450f6e33c400d8d1082b303bc07c8009042200141058ad3030618ec32286330526339467c89430eca4a1c4ea8abd08c5044600085c5132626e420089ce81df3344088815701de064419c8121236a009c0ac92150635056600485ad022203bc0c88339236a0844002820b15a60db407480590db6190c2bc94cb0e4e000401d83ff0c8a17143198295169e0f9411085451756056466d85591a550f9608880ef16da0642077c0090b5a1dfc3c487850222532c322818b01de45cc44b90f5002e21944ee811d11ad03be32286dd03160e9463994cb0c7618cc2e385cb0526269408e947701de0b5407f83e5199236c40d38d3c934b191436e83a5236a4f546908d03035e369a432c04f06350446668818d0b8e172c088947706e20dcc00486cf0c76191436492bd031e0f043c4877f10f633f494382d512124f4a088c18d0012529c36d86dd0f1200242d6886502221b3c296945090cb002400083ff0b961724077886513ee00cc028831a90cb03ac1ead2fd09910be662280008013334400492f7000200ec1ff85c50b8e172c43294cb1a46328c6c7800f165a16ec3bf8c7328ee2c44a6c94c901d21e643d283d51b020f9c4d28ca71aa6366c17c808487ab191436e817312860e7c02a83d49b1f00240c88d238012219400083ff050205fc4ee811d01de2c4418d49dda996055c32286330242009c4b292bb052602e2432c86500120652432d2f70b8e172c69180f900b251dc23689dd10c93546130808499cb016400083ff19ca35446818225045a0d026a2c6dd1286))) (q (q (ReplayFast.packedGroup 6 0x66279801a800b1c9c2d885fb05b2235c47c8645000a428400c90e68c8b427400c90de800b274c285800517562eb45db92d51715102631f83bb008251c497691fb05820eec1298897047603c435182fc84ff0c440b592be808302dc1dd825325620eec47f91cf04a6225c8fd823b016e01040e2827f0322102432249418f022ad2485caaf12162a9249dc17d23f9242e377857d2dfe22cc434962f15451d6e2c0875a80db01b41ca8ece920b16345bc48fb8cba30b43ac405b80b63f7427a912e91f339e47018fcb01c23f4246bcf4d1be63d440708e5e8af30f742bc48cf821649323f4c5a1084d09c632f88190fd209c2452c051250521fe9609644895312a4420958490cb470c43f486182ce133c2c992aa905b1e143b08b8315da1c2c59a878717021e3c3028b7c904f0fac1d1482187ba46e49a54717826a042438b4099a5f6026240fc191031e539c588806c9033197c3a9480587ae5b72243cc171865095612a8c0289033bdc2798ef487ab121c24083d48a13142c28490de8fb3027c96881588f972cf41d78a288f83197c69242ad855a2d223dbc3b114691e6e6298b6f007a2b7a3c8c8010c8515e61e78b4882eb4bbc47d409f904e05d404f42af8af20aba16cc2d91a760b6452f8d3e8eaf03ecab64717962251441a244038b26100a376cd7b15e11b861eb94488dbb446488584f51e911b6e68b8b3c8dab2d141258b428d9f346c59e46c99b1630ec69b46a1876e20a2325c58d0b223042322c16b17f118ce1db86328c871c3c9c9463d8b2618f4444403d82ce1bbc18283ad0eb200f4459862d26e518f63ca88cb16d118ee38f84db083918ce07d8309083a239c26588ce8c4f19e44c645fd8bfa2cd2141c28317ad17f668c8b828b970c0c99e450d985614346aa405980b2327a2e4c12915fd171e37786ed189117165f38b4a8b4f0f7c4d445798b32166c5c542af855e2eda08cc11910c100060008d8c8133000404c456380021a822a8c00119d9153e0008b048a8f0004656454580023252299c001180914b60008994850f0004143409180020242291c00128d9040e0008102856b000415a451f800228da28bc0011281123e000942088d30004234448b800232ca146c00105190f1600083c4853f000414f448580021212238c0012c0511b60008818889700043c8443d800228b2041c001010510ee000898488670004b46442b8002555220ec001103d0436000810c881f0004291432d80020cb2049c0010125042e000810a87e7000424543ef8002450a1f2c00123510f6e000919887ab000432543b380021b821bcc3d916010db62c8883c86ab163c38b433787662bba198c4410a8e49549fc431f80ea031218dc1bb1ed50be66c283a685eb299c1ed8af485cb0f74a3242d3834a3e6a168d3a326fa1d5c5f942bb97ba2bfc3858b46856f4b3c2b142a79502559a14ad18900020ada141cb1716ae2d6a140c0c50d7d09d613a8f6d034e068c73a4275a636418a11fc8a9170108ae2318d890d3628fc56c42118d7e53342258c390f35082e1ee8afe83f72994513409f904e027c66e8c291eb9072e1688f2082eb06a466e415982b205d40da81a9037a39ea0bac1590c4e3f940d88e9e82b305640ba88a51fb505d60ce81a71d010566313904c82a70f5c59c414f88861f62098c58714fd044e03b82748223162c60940f9875a323a077c163197903b6198920681531dec0ba409f833a3262046c6e51571022e2408cbe80b318f418f403b806a053a00dc0d3054d005e21b808a801f197c2a740098b2e278a002c43713f5000600285b70002006c01d4001800a16dc00080a91276001431986c90012003c00b81870ebe0982007c0a9000a003c1054009800a071405480090dba17142e385cb1c3e06140c481fb002e147c9db88072422338c5648ac70bf22b2a007c5b91631000604680a9000a00046e7843d03961a5428f809f196201640bc8d2d010e003c23880d92a3e03a692384bc813f00140c4809f1b4902a6002800107fe16e4140408d8b6e001202ccdcf000a000467984f5041611c4007c5b91b91001600486cf0db60014007801b0b4e26bc1f9401b8002171402c801b098202a4046858108021e1c4f8408d8042007c00485c5120a27242fc89be80370164004805500a60004367863b01da006c17284ef1ade257202cc11300aa014c02885c71ae2370420789d0801f001400083ff0d9e190c36d8281001e1e0401d808d0b5215c44d7805908de0aec6e54059801217142e3899f133617e44cc403b80020ffc140805515a6014402c80530076044c088840f01522c64237846d1b8a36f40748d0e8153015400481130222014c2e3899f1336082c29d8d6e801f001400083ff050203ba002c00107fe18cc364800f0ebe1e1c07c85ad0b66001400d801701520be40ac40a98036005c00084ef08ee062c65740058d9e1b6c31981530152001429893fd236903e600786c90f0e18cc3af80f90262006c00083ff050205642378b1909f2062c67741318b5200041ff828100121b243c386330ebe37246ea815908e232c44a68cd509421f0400485c50b8e308c61385ff184903e600786c90f0e18cc3af813101f1083e2378b76826300041ff828100360564277813081f300041ff82811b92054c0ac8471031632c2007c00f0b6603e20acc0090455) (ReplayFast.packedGroup 6 0x8c4a58055009e01442c48041004a263a02fc94b00aa013c0288a050b1e01044e584cf00be013c02a80510b1e010422d88a50bf616dc50084ed16c6065c435405f93b200962c7845b00aa013c02891db09a623148f385670e9a06ac2db87c48047004c01189e7140a252c4e58055009e01442cd8041004a2764094892c804b017cb0e8a01127e0d944964023804600944e689bb00be2724b0e893703ce248a012c94b00460092032c3d72509009602a804f00a227344dc8595193a0102011c94b12c2263c02a804f0956160401180510b3601044ac81291231008e02a80510bf658749738935133e079c48e402180a6013c2f38eaf093a427a009c04f00aa019c032805300a201a403587850f0e1dec01085b70aaa140c5b5930b05fe00344c7894b0b3613b4020813b004625dc46f81c305be15843e38eaf00263baa011c055009e11cc85b402180aa01442dd852f00420b344da859713b5008602a80510a5e256401081c91295008602780550042007c011802513562f5c897853b138d0726032805500a60114027805100d212ac8978041027e142c775909d225a12bc0e4948b0d3608a485b80cd05fe0bf472492df016e12c20e4c055225a013c775813f0312061c46b8e4901ee13cc0e444c380aa013c02887ae895711445b344a9832231ac0ca44a5ab6e2d4c0d181971ffd11ce75d849d217503ae07580b88227044c17e444981f60c341d940bb954e2bcc1b18bb28003000405d877f04f502ee00083e70175064e3428a74800300046cc8809075a064c3c08b42832700046cc8ce927aa0ea434a819308921eea0c9c809075a064c59b444988e6094448b41938002366440483ad19d24f541d489170b3e00c40c98cd30016165c3bf8b45089217fc4678b408327472431b877f168a12940c98894894b0944358860505ba57d459f4473886602dc98784c323f24d94998400190120eb423987bb0002064c462400190120eb459b84730f7600045a1859b094a01bc20b922716c6334c4ba8b44894b20241d684730f7620fc0c9c79311522ce205fc59b0d0602fc2544001966e1d8467484a514ae0fa40008192894b0ea49ea876104ce0bbc346876507ce4de2239c809075a4f54239966b168511ce9ea8809075a4c3c2308b370d061d8467483a90ca247240aa8cd326ee2324445810514ae16b40c94105a61e14d4b4040bba7aa2d1c239824f0752261c5f08a8701762e5c917859b17b2041466984d925ce47242ce96d5170a18fc4839587095e085488a82bb2a5a25d2082c0bb245e2f645cb859b0d06093c28188b11192231c46288411002455c0828b8500de274c34882db0ed62bfa082cb9701762acc23080b7261e55ec08284ad13a6058c252862d254111ce4048b4724924f541d49113060a261c5388b970b36064c2ce8cd311621c4c4648b2102c611cc3b284aa88e7261c53881930b3a166c23982170b5e4c3a0c9c9070052208a0aac3e90e92118433a85472d01041610b8105032502ee3a4876504760bb490a92a5251202ec0c8810582aa0412000d3d50752000412782ef04ce1d949164001875200043b292af09574eb40c8400183ba202488993d52cd616742c3800119a622c438984731191000634193d52cd619a42ce858707520eb43dd8a5719a6115c05f88b1198e23243f88841048212ac2d88419042e2d04344800088e72d1c5c28a7108ae02fc239482381921fb210bc217031d11ce76d8843198e11cc4114809901225045518ab327aa1e7c55488092cd61eec32e859b15360f5c3c48ab1089e160455248098f3e2aa454d8ab312024f541d48aaf0ca223e468986791a122a9455183d70b3647dc46488c51102222c3c988a9154255c405b930f07fe12b434e82dd10120a4445b8aaa91f31dfc0604449896e109c3dd94c1089212bc871872d2269225e3908896919f1c843f988979a160f8a3cfcaa30f3e2ad43c0890b15651f2658881928f3f2acc2c88a9b07ae1a0c4c68aa48efb1184b2792f28ef3051c06d896c8d4706d40d78fa88c8b3fcc0d78f988a6f2c8c626877c8a432f24555836315ed042e98b93af0e46042a284c8cf0a424c92240c075254510260ed86fb2a690f6e22c811087a7041c98b4353886e53fa113c22706a61de219fc04b256908ee1488c9f194227fa066c0cd006a49a4a9d41d385ea2f0a0e4d39f2a7504860908ec921c6127486f412182423b0424d8ec28243128461840ab8a124372020c5371cf1006e8718e3b1d92038486f401998163f32002c0410052094c1dd941904fe19d420483db23f64854a388897039e07c401888f7016e11ac00295b9236a04840ab95052b2e1264260807d0032109c99d952c803304dc5f28263273a0f842d6852f05b2006400d80ab0f4a1f240e18a411969006e06a80cd1d3d00666f48e111c8e39347278e211c92033c2778229067d00161dd8253112e01040e9840928e2506401491fb242a073c0f881c9047623dc05b81c7038a05e456b890909322a742f8800507c21e0417e400587760014b41921e800b071c0e283bb04a6225c8fd823b016e126454e8b3307a610c4235827f04c60bf414e92fd025a00147c787850ea216c416c88d711f204e407b801904521204347917100363932240cec90902353200dd1710f3e13cc7274019a146427484f90a100323aba002c0050f15)) (q (ReplayFast.packedGroup 6 0x1fe40b480a4810f0eac043845d0ac907965c38ba90152173451a835b17c21e143c386b6839b0eecaae40a995762b0456780a910de56ba054cacf0cb215ec2008459110220ec4568479273208b406c84430152022443393f5039902a656784010cb220ec9cc84590af611e406c8881115a07942e689b1121e24442de87fb0d2e127c25d925f0152211c57087a5028a213c42888691172562c3ac826f29bd0516267857b080220ac0a284fa83cb1964567857b080211644878911111247cc441886f10da1e5411684451076214445e8479273220ac06c81450f321f440e6869701521b1c57041cd839a219c0f24565899e091418287e1071a204c40a88810f2a454427c856485bb0b743c38ba285bb0b743c78b9e8817315c51243c78df20efc7c742dd8f0a4f7a15ac6e90dd61b9c563424b84be05bc1d1411789b25b5400940718f021dfc03887210da901c63c0877f00e22d1459f8605168501c63c0877f0ef61a4c59c8b4504f62d0c45488bb117222cc434807115360ad43ba83370daa092cad78597167a2cec08b82fe856b2d143bb83370b0e092a038c87715c62d146b095990bfe2cec5a085a1291e01c2125c07304950a6610a8830816710640939665081602cc02042838afa508a128c2512b81019633993fd0ef6019414183c715d21b3490f428380ca001407e83c70ce61d14a468ae92a6e2a4c14c82dd0b6216a41418d57032a0ad48da88b50ea10a0e3398065078e1e14a46953715d21b145498283000a03f43a28677056a0b0415c88b50bea046a329c6530c9e2df233bc0650eca0a0c3c2948d0d390b760328a93078e2ba43c2800504fe03f4141869528ae22d43fe870085330194a9b83cb15261e14141948d0cee001413f80fd105a04d416c85a516d22324445829902f61d9416e869da3be0d2c8c5811a85bb0ddc16e86b1157e56ea14cc06501fa16940028677105a0f1c3c2948d04a619cc14c807f050619e4a9b83cb16364744464888b0ca60f1c07e87451aae0b7434e84ad05b21eca33bc7850e51019633b877b00ca0f1c33987b517bd19de3bd80650506523443943c3abc20642032c3c70ce61ed41e18b4507862ac41828065050619e41eb8bbf174a164c430876880cb0f0c141930b0d8a1b2c37186f90dfe1df45e48b45156219dc8e4863f0d2a2e542cd806511922e0c03987008cef0c142de8bb3174a1cfc38984cd18f6231c1eb91d287874c2c37f83c3167e079c57b43c38c0a0a0e3c3878501520f0c3bd867701fa2f5c57d837707ce0a0c62e8b57164e224c5958b5f0b3a434a33bc7870f0a2f5c054870915f618ec5d18bbd0cee15841ee8689ad522e0231dc593177918ce5788b390e162e92234c0e708d107e60fc8d048ac3158400243ef8c8218e407383ee88930f94b31401380261122002c013000918be009863284ab004c12a460d802618ea24ac0130929180e00988e081db004c07645fb80263182175c01305d509de00982768667004c19945f380262b5a244c0130911010e00980428be3004c48b45e7802624e22d7c0130df9162600989328ac3004c49540fd802603f22a3c013125114d600997188a17004c493425b8026096a276c0131249136e0098920898b004c48f44c38026246a239c013122510660098908861b004c3e742ff8026241a16fc01312050b3600984c4844f004c47f41c9802623f20aac013061904ee00988f68263004c47a4105802623ca066c01311d90206009889880d7004c4754069802623a2033c01311cd017e00984da80ab004c471405180262282027c01311b9011600988d88067004c019404180260202012c1b71ecd008e0d18e92803f1a0c4c64013802616b4028801f009e009435f401f92a6011402a89870082058c01187610026007c2c0857d128a2584260846102e647244bb894b059a24d433c865107ae4a148cd880f1192237c1d4888b020a055441188f080ab004c2d681630046004c02a80510b6614bc3c2878712b225dc02f89610222116c4a5405f804625fc0b9893503ce2462029cd791a9a15f46984041808201162d680128083013c028899d004b16e4009402193d62322009c013004a25dc3c389868027004c010802300822972012c94b0026008401180450b0e1c4401288c4808b010402289610b3a2562022c97f0832161c38888c710b218bc4a940418b621e143c48977130e161c38888c50f262324420802512c216744a58959083201bc261894502e64c3c49a88df2d96254a012c61f12a5008e011877f131d008e010802312fe17fc4bb40238f02263a010c96f00aa014c011802112fd008e011956900aa014c2f985f10c622464362898f03ce4dbc3af83bf1269008e02a805315b9008638e85f28027004cab4896f009e01544a58053008a008c01280211dd642748968229008244bc09f819f035613b4809817b095603347244041809e01544a5802500423bac2db856120b100964a58597009e0154009894b0f021dfc0118025114a16dc0d18130804b27542ff89d680470154029804f00a223bc01184a3093639ca011c055009e01447e484a11ce1004e009802300be252c22d805500a6013c028802512b222942fd85390b6e12ac2be89cd11a627242c786e50e122d8c02084ed118e2314306813b032e21dc8f3872f0ace135c7c289c30c060084113909c804b) (q (ReplayFast.packedGroup 6 0x105205ec24f052e18d411d405784a60a7c1d2804d2ac61b4c0c283110dbe322c131931700ca47ec02b95570cde07341bb815b25fa54642db8531082a16e43bf82d904c24a04193908122063d4c05e90a2839b0a3402b95570cde0cd40e6829f2832094c1d28311009a02b401991fb00ca4c5cab186d3030a1b7c645878b0b6e47f429894e704c21c042f683f105222c32146c29f04a60e9436686d306d507de69881211719015e129829f074a0c4402b95630632506402680ad006647ec36686d30dbe16e41b5828d00fe07dc20385f2851b0ff4a41863f197251cc3804057853e558c12983a506320134a0c8311015a00cc03286d30d9a015c3a583f7051a1a2c3b9836b0f150c660ad860a853f05ec0264291845e3cc4147c64b173908be55f85911a61015e026817b27650136b0d82532896117c14786070c62013402b854b05b1015e3a587390b661cd439885b70a96154c247967500ae098483290e9217a44dc8938147045d0136318829f0e96512c148832f0632094c1d2804d0a46251c2f9816f04fe056c14787ab08a60fe401981ef06e90c66a25829106ae0a7e02685bb053e558c0bc8828853f094c14881db051e117ca25829f154a2aac55989ad15410a7ea25829104a60a3c64f96d10c6201fc1a5804d03b6117c27682612c8a45141d281790632191434d87030bb901362dc8631053e50a4026871f083a14c48da8194809b18c4148944b053e50a4026834b083a1c748c0404d8c621c9c64f91450196094c14f9645074a3284a1496d10ae2512c22f828f0c0e0e7c0b183eb2e0632ac026865b0ce611642bf8be1176a04445ec467396fe2e042fb8b7c8cb72ef45dc85f7177519662c0857f1739013616c913120ca44e485e804d21d10a7e318825328960a443a5832f074a0a7ca06819486af0d5c0ca465784c2267231dcbdb165618ea2e6c5cd120a2ff2327cb2b090d191e8648f9903723af2318c2530c0e5b4422f878a8c0f18c464f87710c0d191654f8cd88c6347f412982912896327cb68877f286617bc38044ab9a622afc2bf84aa8a872ddc6ad8f3085670f4c15940f781ee150a304c6452191181eb5193028baf300482445d382ae57e22e8cb790b2e2faa2e7d43714dd07960f28f9a8b9b16645bc442f885e5b122bdc4530be5159635484fb030213e40fa4541a1de13cc79c451989f613bc25d44ff8e7e1c5446d917489f73edc769819f2089130e0b981dc8977454c7dd42ef85de4604a184019a34a11142218018893f2bd40948baa854b426c85882a51db911e63a1871a822f1d2408b42498e860922059c66d016507ee0fd8bb08157048c055410b8e8e042a0a7c0df029d117e3a58d5687df191c1f7445d856a2552228c4c300090aa61488a5880970344154403b809600ea0a9d38f02a50c5e18b8970878f390c6f081b91bf50eae1d58fb5200606b487943ab8d4640040dd8f5a86b706ec0de8e6a86a3163c36d43279f6658847c08fcf1f2a0a4419a869b0a322b5418e81851e11035606a8824864711d406c96272a3504660a481190a81013602684370ef10c0611880db06810bbe38e87250aa90ace588819485273d2478a81ad1e1509ce8798fa903723b2a0faca4f1e35079686981b91d7d078665b816982d206cc0d78e6c82d33a040dc8f5c828b325c0cd81a51cfd045633c867b173102d6175824f0cea0a3c14980b503ea0102054c41d07cd029e2bd88652d3502962d091aa81131c7c63a408787ae003a01ec089007a2ea43c380a5010d0226044803d0cce173400e84c11752019400280b70932117c5f08b9928fe01e488986570afa20d40628450814b2f843db8ab481470bbc12796d6810f2f8454c8b98807b1ca4043803d078e022201ec03d1691021e01e8b49011200145cc8ab517522f8432b87b710f100f655a8bdb007a021c3c2860517bd021e04483810b9a2ea44d88f41146a0c14267846b0b7a1d04043916d0f4250d45f083050afa21140518351125d021e12281e30c9e0c1443e87e30fea49e42e982b3064e280c3038609022a021a01ec06507022ea4052864f156a2f842be803c814b2ea464686570afa1e6a051c64f0eb222e43fb88bb0fce0c140f18245108a029c30282b3064e181c30480a481132ea439481e5011201945f0408983ca02245c380a9099e15ec05195a702c64afc37a8401028a13ec29c84ff07761734b2292cb25fa0c7420a90f6828b0eec12980650af6100432c8459099e1bd42de874110a6213c4288881107656a443488b9115a4e6431886692b4e076c050816305224afc447941906021b4c3d091ad0bde05142fb8719165d05164548c88811302245a440a388021bd42e6886f10da1e544408851117a22b427f831d11f502260f280a90dea155c13985cf02d222cc0448bf500ca303cb2a83ad0eb102260b488b3109e20e413985d1015207842e78039060a079413186f50b9a11641918ba9099e15ec9cc882b028a13ec23c80d9063a11141ad87990f4a537c0518089102d0d6e0328a0284e705a40f280a910fa09cc4568ba8864715fc1d688fa84e72fd41398065181d09ce18283ad24f105a65c388692cfe2ea2043c24507560c140f1865b099e1bd43ce87a702d2021c13987e50fc61fdc3a7916d064650d439580a586a2175a043c087014905a612283ab060a078c32d86f50fc2) (ReplayFast.packedGroup 6 0xe6412e803300ce0fd40bf833b0a26055c417811392621ec203ed2f926d618e4320839904ba1ddc39182fb00ce0cecadd83ef19964b1a033c16b06121a840ca95ab047a023c77f848903a9015e03a91d6809b4da400dc77507c2013400d805700fa0edc033407d8efe0ddc03e8b11031a539c085c10b1cfe3ffc0d38fd88217042c747819d1d91042e0cc81b3207901f63bf83770949015e00d804d07c21dd402b83bb00cf0644033818e80af0d8400d804d07c21dd402b83b70d420644033cb1129ce1afa02bc01b009a0f843c0877b0efe2c9c6bc865100ae002c0528d4d00a634c440f83a910f22afa02bc77f0ef60d8400d804d07c21dcc3ba83cb0e8e16ec256832b00ae048c588818d031e02841c9851f07e600aca95833480af497435f401b87c24eb400d402f9fd242a40d78f8c803716dc2dc804d07c21dc43ba87810ef61dfc00d802f00ae01f407d8309076e107426292bd02162344033941904be04740c2803307ea1e0417b877b02262e144988b7716a209f4625857d1a95044e17b87030f662f8c2c681fa80fb0bdc1bb8c1f252a24c4193858102b9015e0e383e12ac613b413f83bb262e180c02b9403022610b403e402f8036071c2db85b9009a0f843b887750f021dec3bf802f2ac613b413f83bb1af24c5c30180572806044c21684ab1ab500be1b0801b0b6e16e402687750f021dec3bf802f068a0d2c262813b0aea35e41d48187157e11546a682a11ab62c9c2c086550ea622ec41d84af0b9d0d2e3c083e105ee01343bd8be304c209f21a2c04d07c21e049d7834b014a2f8a017c5b70036071c0e285b9009a0f843b887750f021dec3bf802f252a2b144988a3d0dca11642bf929f231a22ec45981fb107621a426e862f164e0d1498b8b11004e102ca9080b92bd622242e781b306990d16586834506f306bc0d98e76805f0d8400d802f06971e041f082f7038e07142db85b90ee21dd43bf9317275e2c4401384dd0d4202e4a9087030a8500be026878107c20bdc13e855700361dec130401b838a16dc2dc804d07c21dc43b9877507961e043bd877f28ce158400d8123262e4ebc588810b005e00b408484dd0dc603ec202841706960ea40c48499235e0de45938d311af22afc4d088bb10822984529437985ee307c94a8ac517c60de457d870f0dc64cec103835d0ffe1e4c9d188190afa29121a5c0fb0ac20bdca338227074a18e42148357183e4a545628be32676081c1a583798816286c63c857d2be10d2e57d8b930e1e0d742c895cf0ffe187c546432f8ca20d2a00dc56128ce0f8400d8189030a180c1b58377065e0a3a1b5c30911a10a3e17b8c1f17c607ec2c682859ffe3b240d58fa68037158417b946708d6071c0e2940f050a126495e837706d607dc60f929517c615f4147802d11ca49140fd858d00350a3e1bb849908d60a3a1b5d40f257a519c197c22f00a62c32026c3e10eea1e043bd877f02e605bc1ca839b02d601342dc81790b6e05ec0e281c728d60f4c468832f06af2c9c6988d790ca22afc117834b907a35321a2c77f1a9a1dfc3bd8d792bd6356a147c3450a5e0a3c00d434586964912197c77f06ee1dec197846b09320d14297834b9ada10421a2d2450242006c5c5858d17190cbe1bb826103ef3b1c87481b91f4901f61bb81f702422a8c5c58b75172e2e54375918c809b01f43a387810eea1dcc0b7839d072a013419783e1255e0d0e17b846302bb102c5d1407d8e8e1dd43b9816f073a0e54026832f02e60f843bd877f00fa0574a7384eb095216ea197c2b329f6147c2dd415d86ee267402995ba80fb1e041f0804d05ee05ac1cd839502e61dd43bd880b255e267423192950afa2f8a026c16b07360e540b983e10ee61dd43bd845100fa202c32b94e702ba013203ec7710eea0f2c3bd877f00fa53ecacb819529ce0cba03ec77b0efe16ec275832f095a1dfc1bb877b02460bec1598b1123ae028403e943d066b150c1bb8261066a2e9c6bc8f30866b0a8494f88bb117220ec40089b3177e2bd43218aa8865f0ddc4ce95bb1a6235e42bf8d5a865746ac2b9925d0dae1afa193d5f31ff90c667fe867121d108de11b841e85ab01041ba8431062a0a7a166c0fb06560eca155c6911a3a4514210821500650a8e1ef8378820304040494239a00e1a6c7f5423588ce00ca06dc3a703060e7a068c5c91769017e2d685b90d4a1aac3c0805f0f1216cc18a82351052053406395bb04ea118c3968bdf12fa25e45d98a510b32036c06840c7a51a039c21e80c6846b13043c385b90f020c2491c92c30fba08d432b40d181a23a7a11ac3090f025a720ffca4d164a118c13a8231088a2d520eac1ff0ead055e1ce81790109017e3c0874b02ae1a94355869f0612468c02f8469059a08d416a83ea82af09641f5805f059a4cd4184815702f207542f54157a66a017c8eb815683ab08f41a2415784b20fbc3248787098247246a8408385563abc1518eba80bf01d42d9830901f61d2c34f86ab0d4a08e40ab834903aa468c1d2808307d6031416a81cf2302017c9ad41d582a201ec129825d04b2075477f933b235e16b42974239823e20a211ac239046a0d0a14fc049006e4a5a14bc1c9173d0a4644b85f0851b128424d8ed4849f3afc86981b31fe908ee2c88593173105a60b481bb037a06d473041cd9d1206e47b2417582ea))))) (q (q (q (ReplayFast.packedGroup 6 0x44e04191c90c6e511c34a817d0b6e215c2d18ad10f1503e604186950b3a4b9c07c81c70b6a416c29740f98b3a020cab985b301a903be0038b8681ab167426c97210a5e306c2dd40a5866e2e2204ac4af157d020e34a80718b3a4b9ca2383d329f619fc8eb400780e22bc40038b39060e1dec3bf827b0f022ca432880830dca0f3c06a8aa5075a025496e812902c6059c31280a50d9d03563bf80070ef609ec04186e500e22bc459c87811476289499f9440812b1ef43ff8642810701c43bf8ba480e3001c3bf833700e2001c3bd877f04f61e04594808308ae17f404a877f000e1dec13d878116521944038883d0d9e167c04184550aea058c22b85fd0c5a1bbc57e8b45060e03e43cb80c1075e162451840838efe001c3bd827b0f022ca43288071107a1b3c2cf86ef01062bf45a28a3b079e28c406a85fd2d1e5774219862505f60f8c8fa40d58dde28ec33d86510b0222a42578dd3117622cc3f8883b11160924126915c81071dfc003877b04f61e04594865100e220f4367859f012a17f42c084af010644dc983855a812b194441e86cf0b3e12dc2ff821905221fca041c581095e44dc2d98c6280e3001c3bd877f04f60cdc2c385970b221894367872328aa46ac8e492e709b20f2c1f181630bfa179c0388389018101ee5cd8b8b107a2eaa033c37d14ed0136af38216803727844cb400780ce001c00d877b0efe01ec026808315b6014c184939b05f1020e2cf9206809b020c3b787470efe1dec3c0801b000e161c2d685a10b3e035407d810d083a0c2497c816300f6019c1b086a1076e4dacb3c84e302fe55f417b83f5281e044c02687028107001c00d87810ef61dfc041920906ad01360268ac48107006c904801b01064e94957408380364e943c0801b25f20bdc033807b023a053203dc00700361e043bf809523ae0bec03d8075254658c42d094550e460bf43f98777043a19049b5822f14a6020c1524095800e1e043bd877f012a161c3b7859f0a4a107406acb271af22afc1978d30812b001c00d87810ef61dfc9038095074e0e8c18483a9164e35e455f8d31045e0f346a64095a3fe019c00d87470c821ddc36285090b760fbc0ac4067803616c406a801b0b62001c3c0877b0efe019c904812d06ad019e903809526d208bc012c0ef03c2009474540078036019c9b4800700ce1dfc096c3b702f20daa033c0070b62006c03380d5a62e4ebc1e981090e46584c1d34067800e1dfc1bb801b0b6216dc2dc878100ce47fc903809501aa19043b683a70dbe14c4447828e81ab481c8ff87772d4a1c8c129828e812b47fc9d6406780ce24eca35406782f21fcc904816f02f605f4a3891fd043e025406a91af09323cc45ce8b770f66019c32540d58a5e02ac0908c1511362c2a04ac0950a5e02ac0908a7a812b46bc7988a8d151617fc54740678e462392026d29503f62f8c4258930800f055c00380d5009a2c44add404d812a035400381570f0256ec083806701aa025400381572b760134b1882fa80cf0eecadc812d249a19fa026c01b01aa48243bf8781000e055c3f9804d05ee01f45f18ac500ce17fc53595cf172103560038157003602542d080d51d1e40cc0db82fb1ed503562d082fb0135025600381570036002e64b81451fea066475f400782ae006c003800b0b4204bc957815c8017001c00d800b24ba16ec04a854d0fb10256992809e80174abc003d631033a0bec3bf87810036096434980070fe647f49b88707033a58c40ab804d012a002c2dd9453015630f461f85ff188102ae05590dd1f4e141c7cf400bac621e040058ba2812b1fcc3c0877b0efe02540c080d50a72002c5eb8afb179e2f6425a8aaf265a1cbc2df873d099a1f7a06ac5bb1e62039c22680410302058204ac74700ee01ec4bd95f90b763cc41ea8680800f067404a96310d2609640ab804d0036161c2d485ad0ede167c95292a32b0e01d49ca80072bf23cc492287810ef61dfc972827d230234d457d8c4b179e12d45c98aaf0e7a17a44f2400782ae16a4b18819d254601d49ca814b00ee01e42d68765254a035c12c801b0d260254ac3804d0f021d1c10d87e9058a0fc464089a3087e09f457d80d52076469c70480072069035621f819f069e08c406a8049034204a46ac90ce81ab3e946fb80d51f39086e06b827f25ae086a13fd471030209fc7b58f19234e415c1a0427f833e0d3c221823104fe542477e427f83420c04797427d8d32067c34d834e833f3e340d090a4833b58c40ab801b27365c440aecd871fea56cc8194157809a1dfc1bb40678f020d9c5de8a6d17261a1c033414d8f0202146258ba2823b1e043bd87b117c6102c042857d252901f64b5807d037a06a4746407d9d76069481740678e8229b45e78b93145e2abc2df845b0486197c4389154809b006c033804d06121dfc03e88ab2b564e94963407d80fa019c026830900361e043bd877f023a4b0c455411da5f256ec08e920925f20bdc3d89295133a2f8c2be8342823b0964349913b05ad01f6033804d003601f49b5409b975e067c169407d8ede107407d8747021a167c2d085ad0b0e006c97c87810ef61dfc12c809b0732097497d82f7006619341fa814d0a261ec494a8ac512622f8c94d81fa80cf1e0400d804d2cf21dfc03e85ad0ede168495782fb26d603ec3a3810d083a4be417b86390136) (ReplayFast.packedGroup 6 0x151410ac0650a1a2edc6218ac316b2260c58942138886111421c41eb87f6138411a41e780ca2f020e5c06517b9067e7df8e6d034e3dbc0f085b90b6e3ee47dd817b1f7a39b47df83c708ea14741b78846833b02ac2978b78825f04bc957809e821f131453340fd81820c141d684cd0dee043c3868171033e03f40ce419f8c4218ac4fc419d8e7a1e5c1c6861b22dd05c6182873d118e231463d879309cd03f60038729021e03041d683050e1a0d9400380fd02c605c426689f90c4616fc9f1954723b6161c17f85730aea295412386d1053105c630c865d0cbe194450a81710ec6476c2c39467160505c6584966b0a7d03f6003810f0e1a030418283ad0e7a133437b81710c36187463d88b90eaa15f407e4171800e043c38680c1060a0eb4266942713f222cc315916d070e03f48f28728821f001c0608305075a133437b810f16621c4c37086c2821f03044c18728820306440ca810f020101b6036808482af0194604415580ca0ab45f0401f80ca35e4698801f157d053603282ba829701945da40bf88ae02fa0a2c145029638941348e14829709bc1369068828b41d4855826b1c7904b60a8844a823b2c7c5b2411b9c822eda08bcc8b07ce027a089c4cd0de611e207fcf71051a3b5c251910c81fb1b6c5e1403d807a2f0a07cc73f228e4c8c3d0409b81363dac74781b7206500f601e8bcc81ab20bc71c90d8813b55fca1f8215084902662c78a2280cb1e1c00387850e52019404e809901aa2f5c5d880f901f60ee44c495111f1e0f2c5c08163176203f45de848708b2350c9cb40f987022abc31d83dd271204a43c888c681ab01943c7878501f20ddc04c809d00ca001c5ae87290226231c07f89631792259c2908aab175a0ad430880d510ee1cbc29e873f0b16134c3eb8d970b6216b43644113800e1e14394809916ba0f748e940ff81f2026404e8065000e1e143948b5d01fa231439f860515622ecc5df84d3113903e604e80650f0a001c39480fb077226243308f8f02c603e43028b8317660f6c07e8bbe81f3058c5d68b7d07b6035607e8bb881331e143c38afb15fa026406a409d80ca027407c878f15ed03e604e87850f0e2bec3028afc81ab181457b409d800601941c08785000e2d743948787013a03ec1dc95111f1e0f2c07c80d505b903e6032809d2a220f2c07d83b91f1e02640018785000e1ca462880f905b9027603283bf000e1e1439483dd0132000c1c08b5d0f0e0b7422e809d1f1e035462880f98c7a2df43028b8281ab2ef431d8688813b000c1c08b5d0e521b3491c8163013a2ef431d8aaf1726133c2e595b0813b0f748e988c523ce027406a8605156103562de88c7060618144518bbe813b2ee4ad88b8e81331e3c032c785000e2d743948787013219aca4583a9013a2b3403281e701aa231c46287f7100221dc1f3857901f2140c0018b1d27fa0ddc54d86eb06c60c0c4468643064a360c3079581044503e600387850e52019404c878729160ea404e81e71676224c31940d58e52079cb7294871ad6476c1a880031675019604c80651a8e2a5a032c785000e1e1c04c948b07520274566806515c628644028728813b1ca45a28afd17ae19e4b7a80f88133001c3c287290f0e02645a28afd17922f5c1e889a70b7a19e446488c522ae027406a80f980ca28c206ac4cb102226dc22a855d02c6527a04ec0070f0a1ca404c8b450f0e2f5c57e89a7118e2f242de83070e7e2d7463d86f30c65026600380990f0e18145664099967e1c2c57b4095800e1e2a045c6f72591020e1eb8167071d00861ef8021032501c615987c88083430c24e90c08007000c2dc85b323924a342ce957301aa01c435584d9288e041c28580072c3a0f9c10987890e5203fc0458b110c661b742cd8d6a8007000c42b878900e1000e2ce8003008216eca7d91aa808316741e991aa8007000c02080070f1603f41f3404180061e04b0e83e68007000c00a961d1b01005600387288007000c2ce91c9288e55cc04e954f02f20054020817d0b3a192431b827704e6020c9dd8ad1073e0002041c5490be50106a23859d02f2553c8e486372c3a0bfc0be81eb04e600042db8ad0802b4c7c1bb823d02fa0cca001c0410b3a16ec2a680032b4256ac00a91c928aa32e49448afb17ae35cc26840158082001c8e48cb915f62f5c1ee8014800716742dd854d0a924b9c3a491c9288e55cca2a86370c9218fc04e8cc3010658740b6872900060604acb811705de561c04c84c3133a14dc26884fb0b3611bc2e240039986027431f86490c6e5154ab98749162a02540aa8277068e060c48a95870132130cadd823300050256000809501f20b4445991471b024a1455f90d081f336040798abf1a9a166c0e584f9221503ce7cd90330346434a04acd79041609942cd90d281071e1c020961d165101062ce92e70d2a020c42b94472c3a472417f81710c6e192431f80f9022616ec2a68007266e01949fe83e72bf20ddc02092a5121a0bdc3ae9587122a08542ed95bb0a6e025425840418106215c2ce91c90c6e587407c81130b76001c99b93fd07ce0104254876504550106041859d01f2044c2dd854d288e472431b92e710ae587417f8549000e4cdc9fe95f906ee2c541f38cc30c7e1d240c1811b283e02640ee80f300820884001411ba54e046a001c99d078e13ec29b85650005)) (q (ReplayFast.packedGroup 6 0xa41f3926101d60aa2042c7490752045c08687dd010a26740498cc1098a0f9c930851902ad021608b8c590329003602c87390e6e1ccc00c80670e92000c2a78007062a16ec26280a307ce49843b2800d01960ea40ab804d010a14dc3d8817f088608c452681f5053e13cc7dd40cb80321ce403385bb0e66000c39b80a30eca001c262926107ce1d242a780a98d52060c4a840598e721ccc00c806700061e241b880592b120d642dd80a38e9259740808339059a15ac0c640598e721ccc00c806700061e2400383710e92016417e91cb01e216ec03492f90782040202cc0190b12028c00c837305d610c499f87390e6e1ccc03387490006153c3c480070e4e02a41618d6505821a445f292f90196498417f83c1020216b494c842f09be040c52680850a6e07d402c80d30bae13cc91e8331045a3dfa07fc4f309e213946738c7a8153028c00c87390e66019c0018007015203fc2dd40a980d24be43a483c102020b7c143406987ce02a41da806881ff16b417f40a380320bb439b87330e92000c2a780670f12001c01880292ace004cb14823705720af40518287091606442b59261055e1342051c5690ade1afa033c7330032019c2f384610b5e568c2b7856909c21364233874906e61cdc22580ff245244f415584c507c6028a07fc5b906e21ce42bd406780320994262826f0e6e1ccc1b98371283611b401887490052004c0168739000e1e242d885b9038e49842ba817d02f217ac0bd8a8103de07cc9aa958f0186098424880ff1732019c794920b0b3207ea033c15700ce29e2130c7ab03e20982137c019098a083a135c1f102ad09962d882fe84c32ddc0ab916681bf44448568fbb1472037c09c82d481a31cf49a6406580ca0342029c06500a5095e032911280030194000425580ca1e7a126c0651af1082e032820a84930194543424780ca30da11ac065178d08be0328d2e8457019413d422580ca1352111c06527a90236032808c843b01944e9421b80ca098210cc065252902560328094842b01945e541e980ca26020f0c065146507660328b8483af019457f41cf80ca29c20bbc065183105d60328c3482bf01945e9415b80ca2d1a0a8c065172d053e0328be0825b01945ec410580ca0f2207bc065156503260328be880ff0194524406d80ca2e9a019c0650e09006603f87330e6e00cc06480190ad6145a00cc7370e9203241e2803300fe0ea42ab87330e721c9c07b83910a46137c2b484490f1216c42d68a4d025a04140c6887b0eca05dc006806d156e00dc0a892fd003248a421f81e9051613e42c1887504621e7200cc03702be00340bb87490aae103c00c828b1f5651d40ad84f314721e74424814e82b7160c43a88630f3a270451c415185124b4c97e8faa820b04b406487370e6600cc03f80f7072216c43a48449075209e45bb874908920f140368ab709f204140f4412d81921cdc399803300fe03dc1c885ad0b621d2422483c508d606343b28d67020b4bf40ba40f7809e00ca064c03300fe1d2439b80c9072a04b408280f70d7d0416019807f01920e441c9815b01da0bfa07bc57508ce259406240c9a41200ca051d21703ba03240f040599db239b427983308067019439b87330e9201fc22483c9039e016436f84e104aa028c076803281471cdc39980590e9213642a289650892056c051856b041e4a8c39c8727010a09d459284f3088a001c93084d101ee067a051c15b0e92016426c85450e6e1ccc224820f03ad016603f89650e721cdc39987490a460c4c02c815b02a2028c08286a9251215da082c3e70eea0a02051c06502a2056c1e492fd042a55c46378313039e25943a48449021a060ca428255020a028c0ec820f800e0f9a0ecc0c50966561c04285370d2649840f8820f09f50416032818302b63c944b283c907c6030c0828c830ada32a42dd410580ca05445f2815b010a04dc1e4957104c61d240ec8bff09661ec4170843f0a6e08c43ce821a80b3019403f83c90e6e1ccc97e87390e92148c10a9571089231bc79281cf12ca098c225951906ea4aec11082190aee04340c1810502fa095402c8a4d2dae4a8c2648be505c2095c21f83e30f3a02143d8853704371e9c3f7812b113e1a6c17342198c7e320c94497030312060c1f186a8842b073c3a48fab081a5434086916083e307c410a910909e63d0a10ac4f509de3d1a0f8c48d222d07662b196d681db182c0ec403389be138408282ff006602b42d8818c809f013c4b480ed074e119423381eb862200ca03fc00700fd073e3a484df05c501fe39b87330e92112403f81cf031e16c40ad85730aea0bfc36f864903b354640ec41cfa5fa019403f813b00021cdc0e785b1197605ec0288fab0bbe49841f382a8839f174c0ca806500fe04ec00087490e661cdc39c872702fe073c291846d09be15ac2a28fab044a49841f390ef1e7243cc7d4844501ed073e0328739027600043a487370e66043443f87650c0249844a8407f82761d24399873700fe0434a86806500fe001c39987490e6e043409d80010e72148c23684df0ad650342a292fd24c20f9c21390ef21e23ce4279821480ff1ccc39b807f039e1d241f2940c839f16c40c7407f8e6646ac2b9857528ce13840f586370c7e119ca0681cf0bde44f4003807f03e217649778079203d01fe032813b00021d2439c807f044a) (q (ReplayFast.packedGroup 6 0x236003808d0776094c8d183eb012a017c14c408d800e1ca4276808d03962e945df8b5d2d210236002808d03b202343948709041602842c996a900d9028627681e6811b1ca4384808d012a13b41dd82b7014203fc45991470cba0a3c3768b9d0afe099a147c65d0e121604133969103a5099e384935f150a0952050c08d01fe22e443b88bb107619743a5828f04ce1154050801f0e5e0a64256847b136611f416fc4ef17390ade276800516ee001439487092d222dea139c2b71731091e2748214827b04f441b903c828f146c5b94107831e041cb614143848e35042e6857f178504f60a3813d02863dec5888f2084ab09542cd85990b2629f4b0e8a7a84ab2a242cb85911522000c54a424d84e60d6c7da81b71da105c601181a9037a398a07ccf991fe606ac75e40cb88b60542060d3a5049102ee07c88a6815b092ca3880ad0622151a056c66d2e4651c41d0816b0a8d014e5e18b3d13062bd2024c65d1321007e003801f00a635343948abf1562093400180bb163613348ed8171118a1e4c8aa8b4509da28c200fcb5d00a61ca46a6824d05422afc3418003009202ec26691db0a76165446388c510b21e4c28785ab1152105c12a8d5b2af64b9423086d10ae2007c00c897319262682026c3a90099014e3948d4d049a34c45ae8c8725e9007e0038729157e1a0c06085871a9a001c39480ad003e014c69883dd06aa2bf2056c0070e52093400180bb1636476c24988c50f2622a46ad80ad1ac103066a680070e52093455880c10e125a440278d30808b01140654085810a032a16ecc690195006600c80ca85af1a541bf405f80be032a063c0c701950b56b3480ca85a759ac06542d19a52032a108c69504210b36b3380ca858b154406542c1aa86032a15eccb901950aee54180ca8573326c06542b58a66032a159c52d01950ac691680ca855b255c06542ab8d16032a154d53f01950a9e49e80ca84cf099c06542a58562032a14fc5010195077e0ef80ca8533199406542918a6a032a12dc25b01950a3e21580ca84331a5410c428d8f12032a145c6a701950a2635280ca850f1a3406542818cd2032a13fc667019509f633180ca84f71aac06542758982032a137c4c70195098617880ca825f1ab40654049957e294c00180070e520fac09782611a9a01240604261800e0fac027412f825e1fb212acaad15f20d8c5e8414587ba0512087c1cf0ca2298ca11857d021d07ae18781ea847f163c5fb41718de205c211bc59b0b4d08960038b9881e3000407840238376008a0c9c007029d004e0b98012825b05a466740cb9746001c5ed82610e26032c09696911779032e003822501960e043278bdb025a1bbc09d84ed075228bc32f944515f5032e5a1800717b60984389859907ae04b40658a2f141a1d9a065c00717b609843898599032629b40038bdb07ae04b40658767155e23143c988a9046e2e020c9c23f000e2f6c12a8261025a0f7c0c988c7099a0a7411286ef07020fa457d966d04cb04a46838478847f001c5ed826107be064c4628793047e04b2130c225176109560038bdb044a193c0968b43098a13b455793dd145d08de186843a844b001c0968afb00062ef44ef8bda83ff1c7c20e84db09962d320fdd2f1228a33ec92294750a4d04be9d6812e83eb4f340e541f19a0e31ea022c04508e107b61ee83d91411030e07180c3004e4c5a0e6c2cb1e890646a738190833f03dc0f081e3042905368678441219901a60a68068832b16642e840bd817a088a0a6c5e108ee11bc6ff411d8b1e2d8a08bd547075204ea089c65113161efa086c3cb2749040e81b8a5b1ff104060e48675016e00741e140ff915223345ce40fd83c228845149321145503c612a8aa881d703ac74481b51db503ae0de81b32015037e58683790399022e26687130b32022a066c5bd0225032e3de88c5075a1aec90c914e812b1a5404a40b188b61a144438a1e815b0334986404f82e6013a051c00d0e75024e0f68d04810b545c04b920d275901a67e788d51f89019e3d684431839017663e82fe80b3324c0eb404d82760002011c1b90045012618a859f0b0e000c02481dd044a047402680fd15d64d24094885d1006190a026c22501fa2dc2024c59f07da000c02480031636167c0ee8587029a1d9c46388c510ee1e4c3de91551152013450e8b790b5a4c3a026cd612b3101260ee804d00920532026cb1b0e7e161c52b8ae716c216149c1830302521334463897309fe36bc6838b1101fd012658d86f727e100c61f5936a80330f9c23883ea80270edc645400d80b200641b88373001a01241d480130b5a0bfca0d81ef28020d243ed85748027012400c800d04c6016439c87370e66019c3a480030a9e1e24003837106e616ec03492f924c2028c3b280b1015a004c01884df05d20cb4081805d03ea14dc3d880df0d3613cc5d14013800e16ec03483a900061d24009856b0099012600c800d00b21ce439b873300ce1d24001854f000e01242dd806925f249840518765015101262d6804906720cec3ed94010ae901262d6957305fe0f04014802d054d003602c87390e6e1ccc00c80670e92000c2a7800706e20dcc00685ad0832021404985ad2ae6001c18a874905fe131401483e724c203ac009818d19821f740f882e1033e01240ff40938e920ce41f2833b0126330417f84c50bbe) (ReplayFast.packedGroup 6 0x45d4463880110b20d7c28a820713ea0872073c8c7014e052c066806c814f001c0a780a70006164c0f340a7814e0784003814f0cf2075c8ba88c523ce455c00181e7115e056c0738095019607fa073c1d701ee0c0c00181e7000e053c33c9175118e1c54053873f012a01b426786f71146091c9a7862b02be00fc0a881cf0432208206fc3cb15ca0922053c0a70006079a053c007029e164c03680a70ac205449c0815a814f01b4003814f0b26024c444886f1076155c10d809502a206f43df80a707fe291c10a40c98b0e162c00081e6815f20f45d440ab971247945cc40a382ce056a050c59f0001024e04980ee812f1f040114093812e0764049857d16ed024e04b81d901261f048af8b74812f025c0098b7a8127025c0dd8092812f025c1ee8aec812f2ddc0ec86790142161c04b800116f502860ec86ef0126189c05783a902762dea04bc5931319024e5768b3503b2024c4c18aa081272bb4049828d0bf9024e59a83d1060e1c5404981d90ec21cfc8e98651118e23145bb87930dde508c10d800316f20f9c38b84cd025207c2049c3c114422cd457683d103b20ea432f824511821a0c5ba407f82de097c41340618076001c111806128d6552c04b882680c300ec9578190807700ec3b280708077088c01795e702de4fb4111825900760e7c165802f2bce0bcc04a806119be0b3c0498c8504090186111825900760e7c167800706ee007c01795e705e60b2c0b5816f009a0a7402293d300c2161c9f6807f01421e0c13682691c250286101809384fa04ba03fca35142a4e245108a2923aa0782030c04d003e0ddc003806101264094704826d146a164c5f6807e8127068c8ad8df704da1ca42c98a2880c340f409e8e3b212642a413680608077088c1bb801f005e579c0b7839b061e07ac079809504460a9c10193d7000e00bcaf3816b008a058c026876500761ca402c814501f900ee1458294805f088c1bb801f000e553c91c81cd1e8a0c4498b804d28320afc18880950b6216dc2dc804506324eec9e98143005e3ffc87190e71f4e424c71d826d027e110401d4079a07643440d08fa480ef1c74051406ba3ae026a034c00704fe028202ec2b3002500a6166801280470a843a94013802600042ce828d00aa008c14680010b5a004c2ce858700b600a41d4804d027601745c48b7716722e6c0ab91db08ae232499f8b9f0f1a0a64531405d8b0217f202dcb1b1166451c3e9402980522e0c4548ba48053452c0148b768047004c000859d051a161c011805580da052c0e5889303ad008e0118b77170600a65bc889315d9008e32e80230dca113c1ee8af32de22bba011cbb3172a2e9437796f080270a3400a400180060004034802305aa05eca334001804616dc17f802d28ba004c03480070052545cab980010522104c02a805b122a074403583e9025a05f402e406b850e315202ec3e903ba04b4126817904d5016e18585eb0972009202ac30b07820a040f7880704a1000601182ff005a517400980070052545c000805b02fa01da009c05500460bfc0149517005a07140e3961d09da05cc009969500d604c4a2e80b901be01742db85b9003e03b40d59245024202ac0ce81770b023042034c09500ab001c01182ff005a4c5c17f80550276008c03480010052545cab9800d04ee05e403bc3e7004901a602a813b00460bfc014951700b70f9c126405580460bfc0149517005a55cc1d4817d0312061ca3394470ae615d4a2e8637051a16e400680550f5601dc02d819500d206e40d78dd70cfa3a1a03bd515285101560e3809300aa50a202dc0250796037c32987ab0f662de45bb85b701de051c02d86790e2613dc92580c88047000c17f80290472094c01180c500f201dc07385bb0aaa0a341448211013d0a2611c82ff004600a406280e70b76094c03c8555051a001c90a817324c2083c15786d8832b06545bc40238472008a129c2ff005201d406280238d7e05cc00383e7004508e617f802d026906ae79881aa836b11d486141ab81aa2dda0c2c3ad01e1051e0a3818509e63f1480881ab1dc906167e18ee30356403a0a3ce5b1e0606ac78940238046051a019c0330765049e37285c681c7108c97240bd87523d1405e4051804a014480680e30eca049a071c051013e00942db8c5f13d216e488a8441201a036423a951b0f5a213425e80950e4e0a22028c09f0b720144012809f01c6001c44285b90b6e27a47ae8fbb1f7206d42208bc30b32166ca808f01030a0c8c6fd4051835e001c04f802501c6014444282d9004a027c07185b70a5e221404a900913d208e411d8b9c8473038c27984ef1e2240140c282532a41014604f802501c616dc80489e9051e0a34442852f1ada08e40448051088e401411d82de851f038c44282d8851327a462f86d91f7e445480682d7027e110484d828f024e06141448292851f00d406c84752a361e9414d4289a4160cc20dac1b50ab227a2093ce03035a390a061c0c304b2049a133d6711cfd094e94482d0818f0a2406341a7846a0a5c51241719d92434c0d88ffe804705c4011416988fe12ea011c0231cda069c7b7402582d200920dec151095e07620a3c14709a106ee146808c835303fc09381a92ba63afa0d4c1bd03523a3a093c3d3072e4c5a07fc58703ca06f40dd8e6881e7161c07981a90635028624281270b49)))) (q (q (ReplayFast.packedGroup 6 0x1ba4267859310021c2439f83630c8613fc60393a7024a18a42e085c3045208340b2856681a30344002828d003a11ac10d401d800a0a041e080931e6e072400e827501be435c42a81792b4217ea06fc00f07820402068c0cd019f001400940cd800a0b4a03fc6cf0afe08aa003c00700fd03260038254817f001c0f64031800e00c200cc007003102d60038bc28167001c93040af800e0a8a055c0070475029e00386328143001c982409d800e2d7204ac007140d022e00381d28113001c1174087800e0772041c0072471020600382d880f7001c1f54077800e0fa2039c0070b4901be0038ab480cb001c51a4059800e2ea201ec00714e5006e0be801b244500ce588810680431d2c0c783910065003e00281ba801b0c8435a8328801311d40494005801202540328005261a5a5400685a9285100160108005001e00f4003805317862aa457a881b19d5014e0268bec807f5b4c5c6403d8012001c9b6816b02de00f40048007000a13145e18af505ca232c3e188c710b2200440d8b9d26da058c38a867912b6257c5d582d9093e13340df85150a2207040a48437019e070c92787cd046608041ae403d812a0024003800500ca1314306825d006211cc5dc85f7013a2eea007c0090ac20192004c00f000e00240328021000216b4987803d146a00fc459916d265e2c0201fc065001e001c00085ad261e00f451a800900425b2c5d4403d80ca003c00380010b5a4c3c08a80030012008404383d7144e288c94288c7144a1bbc26680032cda28541078264801f001c004800500ca00845e18679012a1b6c57a8053001e1c544d38307155228a446380fb173a07241868801177203342fb8bab17760224b7991448013001459e80a1167200f459d84cd000a2cf403980210ca22d2433c871300022cdc2c391db28be231c026885901f62b8c449800912e62d145a0853900ed00f600280031679001603780050042194459c836d166d001601f80211a120194002803d0ca2164c03d857d0abe0cf402c407b9a122a9451283b1288a2bc201fc021007a01ec1db80950e3e02041e5859316d2189c46291e709fa07fa01ec0950042001c01e8ba90afa1bbc03d84db02c609ca01ec00700ca158451a8021156a45540038ab50106019401087291172155c01e8ab50ac200fc5d48bd5099e03445804083800e01942b08a3500420ec43788a7318ee090c45f8271012a10245e6407b800e01ec5cc855705b2008432880ae80f7001c2ab82d9022a01940108651010601ec8f2880d01562324462845b0ac21fac3c98111144a058c95e936904b20f2c9c8810e8107008404191e5154a00840038115101a23143c991e500ca00148aa8a24810701940028021000e155c16c8a27154e1bc41d883bd0e2a2bca039c0210dde2ce2037c00707020084328808300e62e2414188b3228e01ba039c08307160084041808b0ca2163c41e845b00e6098c08a83810aae019439e83a9030a07240d38f370b7a27f442f8385283a17dc5318111174202d45cd871d01c5022e2c7845b10de22ec46495492abe1ae4357856707062682041c02117322ea4041886f2c6d020e03280730702020c12b81c9179a16f40108f3707522e6422d80b7022a194439e888113fa217c1208a73266202d40ed84bf2bd21f52041cb9901060082039c02100e62e641c0815501072ea4328887880e70084328838b075e288c2c7883d14490196003807300ca08d2039c093004201cc11d849680e7008432880930b02508c0328bc3103a22cc8a3806511221c5457a406f95de269c59b40658126008400180a10002161c0378b890f460192037c021012601bc000858701420454001865108ae12bc05f80831736298c9bb943911922e8434880730e3a2e9408b86328107024c010806f00061bbc2c096f1067a2bca037c0010b0e02840018b99175201bc1d4804d027605540108a69270901be01085810dde2e643ad8113117610044208bcd00de105c08d92f10e5101965cc9227171500860538095010600842de85bf042a057c37d866d0bb21c7492291ec8043020c01081e700ca03dc003814f014e052c06486790166056c045806c81674c3403684cb09fe075a041c151000e053c053814b012606f422b80832872057a041c1bd000e053c053814b0e2605440498457046e073c0328679012a1a44041820b03f629d410a819f1192216c03640838042079c0de8007029e029c0a5871302a2024c22b8237039e1a4404a871d019219e427680df02b629d446488c710822004037841703ae1dac2fa40658042079c0a88007029e029c0a580c90e260254262815b0f522324420806503c2162404981bd08ae01bc11b8417043a34740e740658042079c003814f014e052c3898151098a056c3d488c710b2232403684cd0192025412280650126020c10a80e703ad020e0a5866d03f202cc1b98553023e058467b8123043a1452032c84102a2001c0a780a70296032433c873f012a115c03789fd082e087497882148043001c053802101060edc184814b09a6053c389820b2472058c0324083814e052c2698007029e1c4c0ad824902ce019611f81508043029c0a58007029e03dc041815b00421584049820b0a0a01b2010c007029e029c0a580c901ee0784003814f014e052c26987130cf202540a88021039e075c10580650606) (ReplayFast.packedGroup 6 0xf2c004800d02c6004418a804d0032161c00e805307621acc00a955f1445004618a8009009a007402983b10afa2892006c005062a002411183a904b200ec9eb828700220062004c005050e006400d8315003e0ddc004802105920afc16581df025e290c2d8805d0b52024c9e9827d003a03540c680d7058e025c58888b9020600dc3fb84750b02003471b8e33002e37da010c005062a0ddc00f801b003200241438021004e0e4c3a580118b62006400d8315003e0ddc5838b11094e063401285030a52084c015801120763f6478c9501207100ae76380331cfd00960028133026a01a4b3e4011862a0ddc00d801f185e00642538b11008e06647fe8ff91e1e31e47fd8011005a03d49ff8221045a07f47f34011894e3fec5888f0f149604d47fb8503093a0d4c00880ec80433af47f9820f010603e40cc8311262e40c2004c0a1041e431c861816b00123af4069802102fe05ec79688c32062542c17d91d714960504862850300ea01042798369011d008603885b1118500260028287057e1d940ef80091c590066002801b062a007c1bb8021004a00ac17982bd0142083c03d8019011a024c9e9803b1c5a06d4863402b804a008418a801f06ee00ac01791b5094900be00f8377030e083c03d8b110c120234017402b800a0094010801b062a007c1bb8039038e01ec15582bf0eca077c09785b7035609f4062802b082500e613c8024804f001400d831500ee0a6408240258042006c18a801f06ee0094000810b041e01ec12c80271d863b247638e7f088615640d780b51cd2166458885b70067395ca808ec4804f00140858027262e04241d28189006606cc87190e91c761a3c22189c501d25472019c0051ffa38147fc80d908ea019ca9d4027850a06cc1334025800a008400d8315003e0ddc050820f00f6023414e802702f605e41e981f70c8e00cc01290e31c761a3c22189c501d254ea019c0051aea0c547618ddf1cd2395c22180d908ea04e418e84bd1d422124a3a833f1d4900961e981b91f4212840124027acde16ea012c17b07a607dc6fb93eb2a750086002801b062a007c1bb8021004a0b7401f80390166093a012c005004a006c0108001062a007c1bb87650576024c06a82ad0096545c9d685b7010a009c14c80bd28ea00cc1d5852f030e02044de404b813e2c440c64025800a0084000801b062a007c1bb954f0b7600940b58765249a0aec0798093138a38ea012c00500360c5400f8377004a539c04382bb21a243340048e2e804b001400d8315003e0ddc143829903be0414111809300fe431a010c02100360c5401292a5062a006c0108025000a03943b29289242a0b0c8c4802704c200cc02882c5016500ce588931703190096000801f06ee012c0ac8171004a16dc07581a901022c4405980328097007c1bb803f807e03fc1e994fb0b7500fe76490d3036e06947d383d320790086002800100360c5400f83770572536c00e8021011a0964ae680390732475c32381e519220ec405f4039800205640b880250b6e03ac0648081162202bc019c5031e5e3fd4867814d2a010086a6d80b3003e0ddc86990cd1d7e1284052401b8b5a00140108275062a0ddc00f85b9003631640078183000a000413792a3006656ea00dc5ad000a00040108275012609bc18a801f06ee007413d85b3254656ec8eb8b1100e204dc6ba80a10cb201f462d801b1d8e08c4222804a806f3e9481d81971ff9008600285b9006e0c5400f8377041e0aac0638005011a1d2c13a8b0702162c44292818d0122120c13e8577004214ac03940378b720c5400f8377006e2c440c68765001500de18a801f06ee0572018c105217d003601b8039001900760028193000e0a3407b81cb03ce07a4375870900da133c00e814b03ae0c0c2c9934f0416172c9c4815102be231c34182a501bd007600281e700da133c0c9828d0396001c07b858b0a76075c38486eb060602ec4464007800e079c0188007003a00fc02c401d803a001c0514059832605442c7845b1a3d00760038005076e0c240c9828d0b26007404188c502c6479c0658567007f133c03640318796001c0c980c1011100760c9937f039e04340734007800a0a3400a8005000e0a342c98031011a007424b80a6806300140038593007e0a3404e92f5014e00142c9828d013a4bd41848083144a058c0b58b89000a164c04e92f515e22e94201809302a603ec11f84cb0d7a353c20e80b10e4a298c5d080450bf201645cf4007800a0a345df8005051a001c04686ce800f02d440d80071452197c40e844e800f001405a8007007e03ec018830901062e7432c816b0126011457a8893175655345dd85f9177201660f982a88063001414686ce800f0014372803f051a01ec03280d100b2017c1848083000e00c4a38865902d6192404982d10a8e05fc0ea86a1047a1932032c005016a0a343678af514ce003c8f88a1114510166514865f016a0bd438486e50f96492c3428a66807f0f0401f809900ca197c02c80ab107a089204cc005007e0f0414680ef14621c2404c92f5144903be01f83b7075203bc37288191166451c08e8b3707520e2c01f40ef800a00fc1db83a9051a0e2c5a2403f800a0f0451480b507520a345df87090dca20644599147007e02d2076c005083610d46be40e783264e5c8fb817481c7001424482d481bf)) (q (ReplayFast.packedGroup 5 0x3dc505865f001a0a3455880230e1222cc8a396d315450036004800500de03dc0298593051a2ac438492f51549002e043807721e10026002828d062a0024006808d0022005c125801d00160064235801f06ee006c9e980b90042015c04d401b803e0ddc038809b00f2018423a8e2c803316c400c400b803216c40028093002e00340049471044e0b440468315003602b4101801f06ee009485f831700c205fc0054025800a003404683150012005ca38801b012602b4101801d002200642c3801f06ee0254044865f076241b481884431aee078c06e84bd0c2e2bdc42488330c26178c10f908d04121794aa3803c803b005c0088009001a023400d8315003e0ddc86690c3012a0ec4044401780220024006808d00360c5400f8377002e024c00e818303120086a73800a802f0044004800d009e005c04486f1011a025432f808b075200642c3801b062a007c1bb857f00920dec92190e11166110c43492310d82135c50992250b52439200bc011001a0234004801900360c5400f837721a2433400b8005219a110c8688093003a060c0c581891fea3cbc81980dd097a21243dc85d50b52433a00ec00504fe0aec24a92af2b9a05f40354011800a0024006804f011a1d2c00c801b062a007c1bb828704b20084008801d21a2433400b809304fe010c03985b101b6077c14a809b1c5e3afc29480e12195005e2358475002e38ba010c005001a0964143808d0012006c18a801f06ee0ea41d192b328e2092c01d816b0da607ac15882db008a5724652809301aa0fc4160401d800a003412c82870012013c046874b0032006c18a801f06ee0044010846b04fe5c8c0ef80432b0e01cc14a85b10b52036c1d394750a062cb404d801d030214a401a86151abe084c01280272a7206943d38bc50f39009e7478ec51cae13cc08c4025804a3b1a010c0110126005c00e8021004a3b1c01380791622063424091d6804f0094763817d01863ff40d68fa4804b06c40d28ffd02fa40ea010c47500423b0c0d881a51ff205f481b40218b6240dc0cd81a11ff200847d0401d803a377c0128e09018645fc0d68df6804b066c0d08e051bee00860b7831f23ad00760d881a522fa382200bd3d3030606240054011800a09641d194710496431c861816b008a024c23a8e2d27a65724158400d800a002400d8315003e0ddc00682990446041405990be801b002418a801f06ee021c0068223006100360028315003e0ddc004801b010e433422190d10032098c2d8903301ba003423580b7097a38bc42387a502550036002831506ee007c043800921a2024c009807e8013001400d80090532003c03b400980f6) (q (ReplayFast.packedGroup 3 0xb543b281f50006083cb3686250a7605a2004c005001a0a340048193000e000c02a4009800a003c13a800d000e00a426280010eca16c4004818304b6458404380770a4a02a2004c005001a001c00085b1001e09d4014876500061314004825b00ee085a004c005001a001c0008587001e09d4014829f00060334146816d02fe002415a80e3024e33fc02d801480130014004800d000e00042d485b1001e09d40148765098a021c03b800b207e3ce42a08a0f00c5003e00680cf000d00360028009002e003400780f1153601bc0098010802f0014004800d001e03c454d806f04ea4c3c008c38b15510036002800900de) (ReplayFast.packedGroup 0 0xa0024006828d000e004c26280010b6216a400282d302ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32537 : (runProg 6 (evenMask 217) (s32537,get4 s32537 0) p32537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h32 h52 h64 h78 h79 h91 h96 h103 h106 h110 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32537 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z7353,(R u1 Z6 1)⟩,⟨Z914,Z4724,Z914,Z914⟩,⟨Z1729,Z5695,Z1729,Z1729⟩,⟨(R u52 Z2672 52),(R Z6760 u110 110),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u68 Z174 68),Z3780,(R Z7561 u110 110),(R u68 Z174 68)⟩,⟨Z1114,(R Z5263 u103 103),Z1114,Z1114⟩,⟨Z1951,Z5858,Z1951,Z1951⟩,⟨(R u53 Z2818 53),Z6923,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4264 u32 32) u96 96),Z7760,(R u65 Z418 65)⟩,⟨Z1235,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1235,Z1235⟩,⟨Z2162,Z6190,Z2162,Z2162⟩,⟨(R u121 Z2979 121),Z7044,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4461 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1447,(R (R Z5594 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2365,Z6494,Z2365,Z2365⟩,⟨(R u128 (R u112 Z3298 112) 128),(R Z7211 u110 110),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,Z7412,(R u65 Z25 65)⟩,⟨Z970,(R (R Z5115 u32 32) u96 96),Z970,Z970⟩,⟨Z1794,(R Z5731 u103 103),Z1794,Z1794⟩,⟨(R u53 Z2725 53),Z6815,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3840,Z7624,Z228⟩,⟨Z1132,(R (R Z5340 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1986,Z5982,Z1986,Z1986⟩,⟨(R u128 Z2894 128),Z6948,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4330 u91 91) u106 106),Z7803,(R Z490 u106 106)⟩,⟨Z1309,(R Z5486 u91 91),Z1309,Z1309⟩,⟨Z2225,Z6254,Z2225,Z2225⟩,⟨(R u121 Z3036 121),Z7079,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4519 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1496,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1496,Z1496⟩,⟨(R u112 Z2433 112),Z6546,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,(R Z7449 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z5142 u103 103),Z1023,Z1023⟩,⟨(R u4 Z1836 4),(R Z5758 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R Z6852 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,Z3880,Z7690,Z304⟩,⟨Z1164,(R Z5372 u103 103),Z1164,Z1164⟩,⟨(R u112 Z2070 112),Z6054,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2928 57),Z6985,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4421 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1335,(R (R Z5516 u32 32) u96 96),Z1335,Z1335⟩,⟨(R Z2264 u48 48),Z6322,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7133 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4570 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u78 Z1543 78),(R (R Z5630 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6638 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3424,Z7266,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,(R Z7479 u110 110),(R u4 Z157 4)⟩,⟨Z1070,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1070,Z1070⟩,⟨(R u117 Z1905 117),Z5804,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6901,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4158,(R Z7719 u110 110),(R u68 Z361 68)⟩,⟨Z1192,Z5417,Z1192,Z1192⟩,⟨(R u121 Z2128 121),Z6122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),Z7010,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,(R (R Z4440 u32 32) u96 96),Z595,Z595⟩,⟨Z1394,Z5556,Z1394,Z1394⟩,⟨Z2318,Z6402,Z2318,Z2318⟩,⟨Z3211,Z7181,Z3211,Z3211⟩⟩,⟨⟨Z879,Z4634,Z879,Z879⟩,⟨Z1594,(R (R Z5652 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2611,Z6722,Z2611,Z2611⟩,⟨Z3505,Z7301,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z7365,(R u1 Z12 1)⟩,⟨Z935,Z5072,Z935,Z935⟩,⟨Z1744,Z5702,Z1744,Z1744⟩,⟨(R u52 Z2679 52),Z6782,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u1 Z181 1),Z3795,(R Z7574 u110 110),(R u1 Z181 1)⟩,⟨Z1119,(R Z5267 u103 103),Z1119,Z1119⟩,⟨Z1963,Z5868,Z1963,Z1963⟩,⟨(R u117 Z2833 117),(R Z6928 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4290,(R Z7772 u110 110),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5453 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6198,Z2196,Z2196⟩,⟨(R u57 Z3000 57),(R Z7049 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4465 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1470,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1470,Z1470⟩,⟨Z2412,Z6502,Z2412,Z2412⟩,⟨(R u128 (R u112 Z3307 112) 128),Z7221,(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z7426,(R u65 Z29 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z5119 u32 32) u96 96),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R Z1814 u103 103),(R Z5741 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2731 53),Z6823,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3859,Z7640,(R Z253 u14 14)⟩,⟨Z1137,(R (R Z5344 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2001,Z5998,Z2001,Z2001⟩,⟨Z2901,Z6964,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z512 15),(R Z4350 u91 91),Z7818,(R u15 Z512 15)⟩,⟨Z1314,(R Z5500 u91 91),Z1314,Z1314⟩,⟨Z2233,Z6270,Z2233,Z2233⟩,⟨(R u52 Z3060 52),Z7109,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4536 u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1500,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1500,Z1500⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6570,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3376,Z7248,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3691,Z7456,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z5170,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),(R Z5776 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z6866,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3884,Z7694,(R (R Z333 u79 79) u103 103)⟩,⟨Z1169,(R Z5377 u106 106),Z1169,Z1169⟩,⟨(R Z2079 u103 103),Z6066,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2932 121),Z6989,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1339,(R (R Z5520 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u112 Z2273 112),(R Z6334 u110 110),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7142,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z811,(R Z4580 u106 106),Z811,Z811⟩,⟨(R Z1548 u96 96),(R (R Z5640 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6658 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,Z7272,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,Z7503,(R u68 Z162 68)⟩,⟨Z1087,(R (R Z5241 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1919 u103 103),Z5811,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2783 117),Z6906,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4182,(R Z7727 u110 110),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),(R Z5429 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2140,Z6134,Z2140,Z2140⟩,⟨(R u57 Z2949 57),(R Z7018 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z619,(R (R Z4448 u32 32) u96 96),Z619,Z619⟩,⟨(R Z1415 u32 32),Z5573,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2332,Z6422,Z2332,Z2332⟩,⟨(R Z3235 u64 64),Z7190,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z888,Z4674,Z888,Z888⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5661 u103 103),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2639,Z6728,Z2639,Z2639⟩,⟨Z3534,Z7332,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R Z7373 u110 110),(R u1 Z16 1)⟩,⟨Z942,(R Z5078 u106 106),Z942,Z942⟩,⟨(R Z1762 u106 106),(R (R Z5708 u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2684 52),Z6790,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u65 Z207 65),Z3806,Z7582,(R u65 Z207 65)⟩,⟨Z1123,Z5284,Z1123,Z1123⟩,⟨(R Z1972 u110 110),Z5923,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2845 117),Z6936,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,Z4311,Z7782,Z436⟩,⟨(R u121 Z1280 121),(R (R Z5463 u91 91) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6214,Z2212,Z2212⟩,⟨(R u57 Z3010 57),Z7059,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4470 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1474,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1474,Z1474⟩,⟨(R u15 Z2416 15),(R Z6517 u110 110),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3325,Z7229,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,Z7434,(R u65 Z33 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z5124 u32 32) u96 96),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1818,(R Z5748 u103 103),Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z6831,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3868,Z7657,(R u78 Z268 78)⟩,⟨Z1155,(R (R Z5349 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2036,(R Z6014 u110 110),Z2036,Z2036⟩,⟨(R u57 Z2916 57),Z6971,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4369 u32 32) u96 96),(R Z7827 u110 110),(R Z543 u91 91)⟩,⟨Z1319,(R Z5507 u91 91),Z1319,Z1319⟩,⟨Z2238,Z6294,Z2238,Z2238⟩,⟨(R u128 Z3084 128),Z7120,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4548 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1518,(R (R Z5621 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u128 (R u112 Z2490 112) 128),Z6590,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3384,Z7252,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3710,Z7462,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5195 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R Z5783 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),Z6884,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3931 u103 103),(R Z7701 u110 110),(R u4 Z340 4)⟩,⟨Z1176,Z5386,Z1176,Z1176⟩,⟨(R u57 Z2093 57),Z6078,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2937 121),Z6998,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1348,Z5531,Z1348,Z1348⟩,⟨(R u112 Z2285 112),Z6362,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3179 u64 64),Z7160,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4604,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,(R (R Z5644 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u52 Z2576 52),Z6678,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3489,Z7280,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,Z7514,(R u68 Z166 68)⟩,⟨Z1098,(R (R Z5245 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1937,Z5816,Z1937,Z1937⟩,⟨(R u117 Z2787 117),Z6910,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4204 u32 32) u96 96),(R Z7737 u110 110),(R u68 Z379 68)⟩,⟨Z1215,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1215,Z1215⟩,⟨Z2148,Z6150,Z2148,Z2148⟩,⟨(R u57 Z2953 57),Z7024,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4453 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1435,Z5585,Z1435,Z1435⟩,⟨(R Z2342 u110 110),(R Z6434 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 Z3244 128),Z7194,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z897,Z4688,Z897,Z897⟩,⟨(R u65 Z1689 65),(R Z5667 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),Z6742,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3548,Z7340,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R Z7392 u110 110),(R u65 Z21 65)⟩,⟨Z966,(R (R Z5102 u32 32) u96 96),Z966,Z966⟩,⟨Z1782,(R Z5723 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z6800,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R Z7601 u110 110),(R u65 Z214 65)⟩,⟨Z1127,(R Z5324 u91 91),Z1127,Z1127⟩,⟨(R Z1976 u110 110),Z5966,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u52 Z2872 52),Z6940,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4320 u32 32) u91 91) u96 96),Z7788,(R Z462 u14 14)⟩,⟨Z1300,(R Z5476 u91 91),Z1300,Z1300⟩,⟨Z2220,Z6224,Z2220,Z2220⟩,⟨(R u57 Z3014 57),Z7071,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4492,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1481,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1481,Z1481⟩,⟨(R u15 Z2420 15),Z6522,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3351,Z7238,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,Z7439,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5128 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5753 u106 106),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2741 117),(R Z6835 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z277,Z3876,(R Z7674 u110 110),Z277⟩,⟨Z1160,Z5355,Z1160,Z1160⟩,⟨Z2053,Z6038,Z2053,Z2053⟩,⟨(R u57 Z2921 57),(R Z6978 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4398,(R Z7843 u110 110),(R u4 Z548 4)⟩,⟨Z1326,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1326,Z1326⟩,⟨Z2242,Z6306,Z2242,Z2242⟩,⟨(R u128 Z3097 128),Z7128,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4556 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1533,(R (R Z5626 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6614 u110 110),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3415,Z7259,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,Z7471,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z5224 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z5794,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z6892,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4128,(R Z7708 u110 110),(R u4 Z347 4)⟩,⟨Z1180,Z5407,Z1180,Z1180⟩,⟨(R u121 Z2121 121),Z6102,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),Z7004,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4436 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1364,(R Z5542 u106 106),Z1364,Z1364⟩,⟨Z2299,Z6378,Z2299,Z2299⟩,⟨Z3183,Z7177,Z3183,Z3183⟩⟩,⟨⟨Z859,Z4616,Z859,Z859⟩,⟨(R u15 Z1570 15),(R (R Z5648 u32 32) u96 96),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2607 u116 116),Z6716,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3498,Z7296,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3756,Z7533,(R u68 Z170 68)⟩,⟨Z1107,(R (R Z5258 u103 103) u106 106),Z1107,Z1107⟩,⟨Z1945,Z5834,Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z6914,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4256 u91 91),Z7749,(R u1 Z392 1)⟩,⟨Z1231,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1231,Z1231⟩,⟨Z2154,Z6174,Z2154,Z2154⟩,⟨(R u121 Z2973 121),Z7037,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4457 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5589 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2347,Z6470,Z2347,Z2347⟩,⟨(R u128 Z3292 128),(R Z7198 u110 110),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z905,Z4707,Z905,Z905⟩,⟨(R u65 Z1700 65),Z5675,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2668 52),Z6754,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3568,Z7347,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,Z7359,(R u1 Z8 1)⟩,⟨Z915,Z4731,Z915,Z915⟩,⟨Z1734,Z5698,Z1734,Z1734⟩,⟨(R u52 Z2674 52),Z6761,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z175,Z3782,Z7567,Z175⟩,⟨Z1116,(R Z5264 u103 103),Z1116,Z1116⟩,⟨Z1954,Z5860,Z1954,Z1954⟩,⟨(R u53 Z2820 53),Z6924,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4274 u106 106),(R Z7763 u110 110),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5443 u91 91) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6194,Z2189,Z2189⟩,⟨(R u121 Z2981 121),Z7045,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4462 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1450,(R (R Z5595 u32 32) u96 96),Z1450,Z1450⟩,⟨(R (R Z2370 u14 14) u48 48),Z6497,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R u128 Z3301 128),Z7212,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,Z7417,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z5738 u103 103),Z1799,Z1799⟩,⟨(R u53 Z2726 53),Z6818,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3841,(R Z7627 u110 110),(R Z249 u14 14)⟩,⟨Z1134,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1134,Z1134⟩,⟨Z1995,Z5986,Z1995,Z1995⟩,⟨Z2895,Z6953,Z2895,Z2895⟩⟩,⟨⟨Z493,(R (R Z4332 u91 91) u106 106),(R Z7804 u110 110),Z493⟩,⟨Z1310,(R Z5494 u91 91),Z1310,Z1310⟩,⟨Z2226,Z6258,Z2226,Z2226⟩,⟨(R u121 Z3037 121),Z7086,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4520 u103 103),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1497,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1497,Z1497⟩,⟨Z2439,Z6550,Z2439,Z2439⟩,⟨Z3359,Z7243,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,Z7450,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5143 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5759 u106 106),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2747 117),Z6853,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3881,Z7691,(R Z328 u79 79)⟩,⟨Z1165,(R Z5373 u106 106),Z1165,Z1165⟩,⟨(R u112 Z2071 112),Z6058,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2929 57),Z6986,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4422 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1336,(R (R Z5517 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2266,Z6326,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7137,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4572 u106 106),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1544,(R (R Z5631 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6642,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3465,Z7267,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,Z7480,(R u4 Z158 4)⟩,⟨Z1076,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z5807,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z6902,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4167,Z7720,(R u68 Z365 68)⟩,⟨Z1198,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1198,Z1198⟩,⟨(R Z2131 u106 106),Z6126,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2946,Z7011,Z2946,Z2946⟩⟩,⟨⟨Z599,(R (R Z4445 u32 32) u96 96),Z599,Z599⟩,⟨Z1398,Z5557,Z1398,Z1398⟩,⟨Z2319,Z6406,Z2319,Z2319⟩,⟨(R Z3232 u64 64),Z7182,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z882,Z4638,Z882,Z882⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5657 u103 103),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2613,Z6724,Z2613,Z2613⟩,⟨Z3527,(R Z7303 u110 110),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3586,(R Z7366 u110 110),(R u1 Z13 1)⟩,⟨Z938,(R (R Z5075 u32 32) u96 96),Z938,Z938⟩,⟨Z1750,Z5703,Z1750,Z1750⟩,⟨(R u52 Z2680 52),Z6785,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z186 1),Z3799,Z7575,(R u1 Z186 1)⟩,⟨Z1120,(R Z5272 u106 106),Z1120,Z1120⟩,⟨Z1966,Z5869,Z1966,Z1966⟩,⟨(R u117 Z2834 117),Z6929,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4292,Z7773,(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z5455 u91 91) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z7050,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4466 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1471,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1471,Z1471⟩,⟨Z2413,Z6509,Z2413,Z2413⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7224,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7428,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R Z5121 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R Z5744 u103 103),Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z6825 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3860,Z7643,(R Z254 u14 14)⟩,⟨Z1146,(R (R Z5346 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2003,Z6002,Z2003,Z2003⟩,⟨(R u128 Z2905 128),Z6965,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z517,(R Z4354 u91 91),(R Z7819 u110 110),Z517⟩,⟨Z1315,(R Z5501 u91 91),Z1315,Z1315⟩,⟨Z2234,Z6274,Z2234,Z2234⟩,⟨(R u52 Z3061 52),Z7112,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4538 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1505,(R (R Z5617 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u112 Z2487 112),Z6578,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3378,Z7249,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3694,(R Z7457 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),Z5179,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),(R Z5779 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z6871,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,Z3885,Z7698,Z334⟩,⟨Z1172,(R Z5379 u106 106),Z1172,Z1172⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z6992,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1340,(R Z5521 u103 103),Z1340,Z1340⟩,⟨(R u112 Z2274 112),Z6338,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7146,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4584 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R (R Z5641 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6662,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,Z7275,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7506,(R u68 Z163 68)⟩,⟨Z1088,(R (R Z5242 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1924,Z5812,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6907,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4194 u91 91),Z7733,(R u68 Z373 68)⟩,⟨Z1209,(R Z5430 u91 91),Z1209,Z1209⟩,⟨Z2141,Z6138,Z2141,Z2141⟩,⟨(R u57 Z2950 57),Z7019,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4449 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1418,Z5579,Z1418,Z1418⟩,⟨Z2334,Z6425,Z2334,Z2334⟩,⟨Z3237,Z7191,Z3237,Z3237⟩⟩,⟨⟨Z892,Z4676,Z892,Z892⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5662 u103 103),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2658,Z6734,Z2658,Z2658⟩,⟨Z3540,Z7334,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,Z7380,(R u1 Z17 1)⟩,⟨Z944,Z5080,Z944,Z944⟩,⟨(R Z1763 u106 106),(R (R Z5712 u103 103) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u52 Z2689 52),Z6795,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u65 Z208 65),Z3823,Z7585,(R u65 Z208 65)⟩,⟨Z1124,Z5290,Z1124,Z1124⟩,⟨Z1973,Z5954,Z1973,Z1973⟩,⟨(R u117 Z2847 117),Z6937,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z440,(R Z4314 u91 91),(R Z7783 u110 110),Z440⟩,⟨(R Z1282 u91 91),(R (R Z5464 u91 91) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2213,(R Z6217 u110 110),Z2213,Z2213⟩,⟨(R u57 Z3011 57),Z7060,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4480,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1475,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1475,Z1475⟩,⟨(R u15 Z2417 15),(R Z6518 u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3331,Z7232,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7435,(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z5125 u32 32) u96 96),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u4 Z1822 4),(R Z5749 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6832,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3873,Z7661,(R u78 Z269 78)⟩,⟨Z1156,(R (R Z5350 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2042,Z6018,Z2042,Z2042⟩,⟨(R u57 Z2917 57),Z6972,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4370 u32 32) u96 96),(R Z7833 u110 110),(R (R Z544 u79 79) u91 91)⟩,⟨Z1320,(R Z5508 u91 91),Z1320,Z1320⟩,⟨Z2239,Z6298,Z2239,Z2239⟩,⟨(R u128 Z3085 128),Z7122,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4551 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5622 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6602,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3385,(R Z7253 u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3712,(R Z7464 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1865 u116 116),(R Z5785 u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2756 53),Z6885,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3934 u106 106),Z7702,(R u4 Z341 4)⟩,⟨Z1177,Z5403,Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6082,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),Z7001,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1349,(R Z5536 u103 103),Z1349,Z1349⟩,⟨(R u112 Z2287 112),Z6366,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3180 u64 64),(R Z7167 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4606,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1567 15),(R (R Z5645 u32 32) u96 96),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2585,(R Z6689 u110 110),Z2585,Z2585⟩,⟨Z3491,Z7284,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,Z7516,(R u68 Z167 68)⟩,⟨Z1101,(R (R Z5246 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1938,Z5830,Z1938,Z1938⟩,⟨(R u117 Z2788 117),Z6911,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z384,(R Z4214 u106 106),Z7738,Z384⟩,⟨Z1221,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1221,Z1221⟩,⟨Z2149,(R Z6154 u110 110),Z2149,Z2149⟩,⟨(R u57 Z2954 57),(R Z7027 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4454 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1436,Z5586,Z1436,Z1436⟩,⟨(R Z2344 u110 110),Z6462,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3246 128),Z7195,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z899,Z4696,Z899,Z899⟩,⟨(R u65 Z1692 65),(R Z5669 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z6745,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3550,Z7343,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,Z7398,(R u65 Z22 65)⟩,⟨(R Z967 u91 91),(R Z5105 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R Z5724 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z6803,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3833,Z7602,(R u65 Z218 65)⟩,⟨Z1128,(R (R Z5327 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1982,Z5970,Z1982,Z1982⟩,⟨(R u52 Z2878 52),Z6941,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4322 u91 91),(R Z7791 u110 110),(R Z466 u14 14)⟩,⟨Z1302,(R Z5478 u91 91),Z1302,Z1302⟩,⟨Z2222,Z6234,Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z7073,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4496,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1485,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1485,Z1485⟩,⟨(R u15 Z2421 15),Z6534,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3352,Z7239,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3675,(R Z7440 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z5132,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5755 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6836,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z3877,Z7675,Z281⟩,⟨Z1161,Z5362,Z1161,Z1161⟩,⟨(R Z2055 u48 48),Z6042,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2922 57),Z6979,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4406,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,(R (R Z5512 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2245,Z6310,Z2245,Z2245⟩,⟨(R Z3102 u116 116),Z7129,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4560 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u78 Z1534 78),(R (R Z5627 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6618,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3417,Z7260,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3722,Z7474,(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),Z5229,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z5795,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z6893,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4137 u32 32) u96 96),Z7712,(R u4 Z351 4)⟩,⟨Z1181,Z5408,Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R Z7005 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4437 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1365,(R Z5547 u106 106),Z1365,Z1365⟩,⟨Z2308,Z6382,Z2308,Z2308⟩,⟨(R Z3184 u64 64),Z7178,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z864,Z4620,Z864,Z864⟩,⟨Z1571,(R (R Z5649 u32 32) u96 96),Z1571,Z1571⟩,⟨(R Z2608 u116 116),Z6718,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3500,Z7298,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3763,(R Z7535 u110 110),(R u68 Z171 68)⟩,⟨Z1108,(R Z5259 u103 103),Z1108,Z1108⟩,⟨Z1947,Z5837,Z1947,Z1947⟩,⟨(R u53 Z2809 53),Z6917,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4261 u32 32) u96 96),Z7751,(R u1 Z404 1)⟩,⟨(R Z1232 u96 96),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2157,Z6178,Z2157,Z2157⟩,⟨(R u121 Z2974 121),Z7038,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4458 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1444 u91 91),(R (R Z5590 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2353,Z6471,Z2353,Z2353⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7199,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨Z908,Z4714,Z908,Z908⟩,⟨(R u65 Z1703 65),Z5681,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2669 52),Z6755,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3570,Z7348,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,Z7362,(R u1 Z9 1)⟩,⟨Z916,Z4732,Z916,Z916⟩,⟨Z1735,Z5699,Z1735,Z1735⟩,⟨(R u52 Z2677 52),Z6768,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3786,Z7568,(R u1 Z176 1)⟩,⟨Z1117,(R Z5265 u103 103),Z1117,Z1117⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨(R u53 Z2821 53),Z6925,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4276 u106 106),Z7770,(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5448 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,Z6196,Z2193,Z2193⟩,⟨(R Z2998 u106 106),Z7047,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4463 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1455,(R (R Z5596 u32 32) u96 96),Z1455,Z1455⟩,⟨(R (R Z2372 u14 14) u48 48),Z6498,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u128 (R u112 Z3302 112) 128),Z7217,(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z7423,(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,(R Z5739 u103 103),Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z6820,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3854,Z7634,(R Z250 u14 14)⟩,⟨Z1135,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨Z1998,Z5990,Z1998,Z1998⟩,⟨(R u128 Z2899 128),Z6960,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4338 u91 91),Z7805,(R u15 Z505 15)⟩,⟨Z1311,(R Z5495 u91 91),Z1311,Z1311⟩,⟨Z2228,Z6262,Z2228,Z2228⟩,⟨(R u121 Z3039 121),Z7087,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4524 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1498,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1498,Z1498⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6554 u110 110),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3373,(R Z7244 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z7453,Z88⟩,⟨(R u53 Z1032 53),(R Z5153 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5774 u106 106),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2748 117),Z6857,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3882,Z7692,(R (R Z329 u79 79) u103 103)⟩,⟨Z1166,(R Z5374 u106 106),Z1166,Z1166⟩,⟨(R u112 Z2073 112),Z6062,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2930 121),Z6987,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4424 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1337,(R (R Z5518 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2267 u48 48),Z6330,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7140,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4574 u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u78 Z1545 78),(R (R Z5638 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6654,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3467,(R Z7268 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R Z7483 u110 110),(R u68 Z160 68)⟩,⟨Z1081,(R (R Z5238 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u117 Z1914 117),Z5808,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2781 117),Z6904,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4174,(R Z7723 u110 110),(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),(R Z5419 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2137,Z6130,Z2137,Z2137⟩,⟨(R u57 Z2947 57),(R Z7012 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4446 u32 32) u96 96),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1403,Z5558,Z1403,Z1403⟩,⟨Z2320,Z6414,Z2320,Z2320⟩,⟨(R Z3233 u64 64),(R Z7184 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z885,Z4642,Z885,Z885⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5658 u103 103),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u52 Z2620 52),Z6725,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3530,Z7304,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7367,(R u1 Z14 1)⟩,⟨Z940,Z5076,Z940,Z940⟩,⟨(R Z1760 u106 106),Z5706,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2681 52),Z6787,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u65 Z202 65),Z3801,Z7578,(R u65 Z202 65)⟩,⟨Z1121,(R Z5273 u106 106),Z1121,Z1121⟩,⟨Z1969,Z5871,Z1969,Z1969⟩,⟨(R u117 Z2836 117),Z6934,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4298,Z7776,(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z5459 u91 91) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R u57 Z3002 57),Z7053,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4467 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1472,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1472,Z1472⟩,⟨(R u15 Z2414 15),Z6510,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7430 u110 110),(R u65 Z31 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z5122 u32 32) u96 96),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1816 u103 103),(R Z5745 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2735 53),Z6829,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3861,Z7655,(R u78 Z262 78)⟩,⟨Z1151,(R (R Z5347 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨(R Z2908 u116 116),(R Z6967 u110 110),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4364 u91 91),Z7820,(R (R Z540 u79 79) u91 91)⟩,⟨Z1316,(R Z5504 u91 91),Z1316,Z1316⟩,⟨Z2236,(R Z6278 u110 110),Z2236,Z2236⟩,⟨(R u52 Z3072 52),Z7118,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4539 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1507,(R (R Z5619 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6582,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3380,Z7250,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3696,Z7458,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z5183,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),(R Z5780 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,Z6875,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),Z3886,Z7699,(R u4 Z335 4)⟩,⟨Z1174,(R Z5380 u106 106),Z1174,Z1174⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),Z6995,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1346,Z5526,Z1346,Z1346⟩,⟨(R u112 Z2275 112),Z6350,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,Z7155,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z817 1),(R Z4588 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1564,(R (R Z5642 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2560,(R Z6673 u110 110),Z2560,Z2560⟩,⟨Z3472,Z7278,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7512,(R u68 Z164 68)⟩,⟨Z1090,(R (R Z5243 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1928,Z5813,Z1928,Z1928⟩,⟨(R u117 Z2785 117),Z6908,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4198,Z7735,(R u68 Z377 68)⟩,⟨Z1211,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1211,Z1211⟩,⟨Z2145,Z6142,Z2145,Z2145⟩,⟨(R u57 Z2951 57),Z7022,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4450 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1419 u32 32),Z5582,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2336,Z6426,Z2336,Z2336⟩,⟨(R u128 Z3242 128),Z7192,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z894,Z4680,Z894,Z894⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5663 u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2660 u116 116),Z6737,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3546,Z7337,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7385,(R u1 Z18 1)⟩,⟨Z956,(R (R (R Z5089 u32 32) u91 91) u96 96),Z956,Z956⟩,⟨(R Z1764 u106 106),(R Z5720 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u52 Z2690 52),Z6797,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,Z7588,(R u65 Z212 65)⟩,⟨Z1125,Z5291,Z1125,Z1125⟩,⟨(R Z1974 u110 110),Z5958,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2859,Z6938,Z2859,Z2859⟩⟩,⟨⟨Z456,(R (R (R Z4317 u32 32) u91 91) u96 96),Z7784,Z456⟩,⟨Z1288,(R (R Z5468 u91 91) u106 106),Z1288,Z1288⟩,⟨Z2215,(R Z6218 u110 110),Z2215,Z2215⟩,⟨(R u57 Z3012 57),Z7065,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4490,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1476,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1476,Z1476⟩,⟨Z2418,(R Z6519 u110 110),Z2418,Z2418⟩,⟨Z3337,(R Z7234 u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,Z7436,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5126 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R Z5750 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z6833,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z270,Z3874,(R Z7663 u110 110),Z270⟩,⟨Z1157,(R (R Z5351 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2046,Z6030,Z2046,Z2046⟩,⟨(R u57 Z2918 57),Z6973,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4372 u32 32) u96 96),Z7834,(R (R Z545 u79 79) u91 91)⟩,⟨Z1322,(R (R Z5509 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2240,Z6302,Z2240,Z2240⟩,⟨(R u128 Z3090 128),Z7123,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4552 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1531,(R (R Z5623 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u112 Z2498 112),Z6606,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3412,Z7254,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3713,Z7468,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5211 u91 91) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R Z5788 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2757 53),Z6886,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4122,Z7706,(R u4 Z345 4)⟩,⟨Z1178,Z5404,Z1178,Z1178⟩,⟨(R u57 Z2100 57),(R Z6086 u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2939 121),Z7002,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4433 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1358,(R Z5540 u103 103),Z1358,Z1358⟩,⟨(R Z2292 u106 106),Z6370,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3181 u64 64),Z7173,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4608,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,(R (R Z5646 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2605,(R Z6690 u110 110),Z2605,Z2605⟩,⟨Z3493,(R Z7287 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3745,Z7522,(R u68 Z168 68)⟩,⟨Z1104,(R Z5247 u103 103),Z1104,Z1104⟩,⟨Z1939,Z5831,Z1939,Z1939⟩,⟨(R u117 Z2789 117),Z6912,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,Z4222,Z7743,Z387⟩,⟨(R Z1229 u96 96),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2151,Z6158,Z2151,Z2151⟩,⟨(R u57 Z2955 57),Z7028,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z645,(R (R Z4455 u32 32) u96 96),Z645,Z645⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5587 u32 32) u96 96) u103 103),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2345 u110 110),Z6466,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u128 Z3247 128),Z7196,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z901,Z4700,Z901,Z901⟩,⟨(R u65 Z1694 65),(R Z5671 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6749,Z2665,Z2665⟩,⟨Z3563,Z7344,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3604,Z7400,(R u65 Z23 65)⟩,⟨(R Z968 u91 91),Z5106,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1788,(R Z5728 u103 103),Z1788,Z1788⟩,⟨(R u53 Z2723 53),Z6809,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3835,Z7615,(R u65 Z219 65)⟩,⟨Z1129,(R Z5329 u103 103),Z1129,Z1129⟩,⟨Z1984,Z5974,Z1984,Z1984⟩,⟨(R Z2883 u64 64),(R Z6942 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4324 u91 91),Z7797,(R u78 Z472 78)⟩,⟨Z1305,(R Z5479 u91 91),Z1305,Z1305⟩,⟨Z2223,Z6238,Z2223,Z2223⟩,⟨(R u121 Z3027 121),Z7076,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4499,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1487,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1487,Z1487⟩,⟨(R u112 Z2428 112),Z6538,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3353,Z7240,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3677,Z7441,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z5134,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5756 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z6839,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3878,(R Z7682 u110 110),(R u15 Z289 15)⟩,⟨Z1162,(R Z5368 u103 103),Z1162,Z1162⟩,⟨(R Z2056 u48 48),Z6046,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2926 57),Z6982,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4414,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1329,(R (R Z5513 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2252,Z6314,Z2252,Z2252⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7131,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4566 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1535,(R (R Z5628 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6630,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,(R Z7261 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3724,(R Z7475 u110 110),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z5233,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),Z5802,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),Z6895,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4138 u32 32) u96 96),Z7713,(R u4 Z352 4)⟩,⟨Z1182,Z5413,Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6110,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z7006,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4438 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1366,Z5553,Z1366,Z1366⟩,⟨Z2313,(R Z6386 u110 110),Z2313,Z2313⟩,⟨(R u128 Z3197 128),Z7179,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z869,Z4626,Z869,Z869⟩,⟨(R u15 Z1572 15),(R (R Z5650 u32 32) u96 96),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2609 u116 116),Z6719,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3501,Z7299,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3775,Z7540,(R u68 Z172 68)⟩,⟨Z1110,(R Z5260 u103 103),Z1110,Z1110⟩,⟨Z1948,Z5854,Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z6920,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4262 u32 32) u96 96),(R Z7755 u110 110),(R u1 Z405 1)⟩,⟨(R Z1233 u96 96),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2160,Z6182,Z2160,Z2160⟩,⟨(R u121 Z2976 121),Z7042,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4459 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5592 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2354,Z6474,Z2354,Z2354⟩,⟨(R u128 Z3295 128),Z7205,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z911,Z4716,Z911,Z911⟩,⟨Z1706,Z5686,Z1706,Z1706⟩,⟨(R u52 Z2670 52),Z6756,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3572,(R Z7349 u110 110),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3583,Z7364,(R u1 Z11 1)⟩,⟨Z917,(R (R Z5060 u32 32) u96 96),Z917,Z917⟩,⟨Z1741,Z5701,Z1741,Z1741⟩,⟨(R u52 Z2678 52),Z6781,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u1 Z180 1),Z3794,Z7573,(R u1 Z180 1)⟩,⟨Z1118,(R Z5266 u103 103),Z1118,Z1118⟩,⟨Z1962,Z5866,Z1962,Z1962⟩,⟨(R u53 Z2822 53),Z6926,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4282,Z7771,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5452 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6197,Z2194,Z2194⟩,⟨Z2999,Z7048,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4464 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1469,(R (R Z5597 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2401,Z6501,Z2401,Z2401⟩,⟨(R u128 (R u112 Z3304 112) 128),Z7220,(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z7425,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z5118 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1813 u103 103),(R Z5740 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2729 53),Z6821,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z251,Z3858,Z7635,Z251⟩,⟨Z1136,(R (R Z5343 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2000,Z5994,Z2000,Z2000⟩,⟨(R u128 Z2900 128),Z6961,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4346 u91 91),(R Z7812 u110 110),(R u15 Z506 15)⟩,⟨Z1313,(R Z5496 u91 91),Z1313,Z1313⟩,⟨Z2232,Z6266,Z2232,Z2232⟩,⟨Z3052,Z7089,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z714 15),(R Z4535 u103 103),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1499,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1499,Z1499⟩,⟨(R u112 Z2485 112),Z6558,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3375,Z7245,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3690,Z7455,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5155 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1848 68),(R Z5775 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),Z6860,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3883,(R Z7693 u110 110),(R (R Z332 u79 79) u103 103)⟩,⟨Z1167,(R Z5376 u106 106),Z1167,Z1167⟩,⟨(R u112 Z2076 112),Z6065,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2931 121),(R Z6988 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,(R (R Z5519 u32 32) u96 96),Z1338,Z1338⟩,⟨(R Z2268 u48 48),(R Z6333 u110 110),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7141 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4576 u106 106),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u78 Z1546 78),(R (R Z5639 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6657 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,Z7269,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,Z7501,(R u68 Z161 68)⟩,⟨Z1082,(R (R Z5239 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u117 Z1917 117),Z5810,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2782 117),Z6905,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4175,Z7724,(R u68 Z367 68)⟩,⟨Z1205,(R Z5428 u91 91),Z1205,Z1205⟩,⟨Z2138,Z6133,Z2138,Z2138⟩,⟨(R u57 Z2948 57),Z7013,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4447 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1404,Z5564,Z1404,Z1404⟩,⟨Z2321,Z6418,Z2321,Z2321⟩,⟨(R Z3234 u64 64),Z7185,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z887,Z4644,Z887,Z887⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5660 u103 103),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u52 Z2623 52),(R Z6727 u110 110),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3531,Z7309,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7372,(R u1 Z15 1)⟩,⟨Z941,(R Z5077 u103 103),Z941,Z941⟩,⟨Z1761,Z5707,Z1761,Z1761⟩,⟨(R u52 Z2683 52),(R Z6789 u110 110),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z206 65),Z3803,Z7579,(R u65 Z206 65)⟩,⟨Z1122,(R Z5274 u106 106),Z1122,Z1122⟩,⟨(R Z1971 u110 110),Z5872,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2843 117),Z6935,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4309,Z7779,(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z5462 u91 91) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6210,Z2210,Z2210⟩,⟨(R u57 Z3003 57),Z7057,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4468 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1473,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1473,Z1473⟩,⟨Z2415,Z6514,Z2415,Z2415⟩,⟨Z3323,Z7228,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7431,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R (R Z5123 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1817 u103 103),(R Z5746 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2736 53),Z6830,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3866,(R Z7656 u110 110),(R u78 Z263 78)⟩,⟨Z1153,(R (R Z5348 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2033,Z6010,Z2033,Z2033⟩,⟨(R u57 Z2914 57),Z6968,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4367 u91 91),Z7824,(R Z541 u79 79)⟩,⟨Z1317,(R Z5505 u91 91),Z1317,Z1317⟩,⟨Z2237,Z6282,Z2237,Z2237⟩,⟨(R Z3075 u64 64),Z7119,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4540 u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1509,(R (R Z5620 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u112 Z2489 112),(R Z6585 u110 110),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3382,Z7251,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3707,Z7461,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),Z5188,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R Z5782 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R Z6878 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3922 u32 32) u96 96),Z7700,(R u4 Z339 4)⟩,⟨Z1175,(R Z5381 u106 106),Z1175,Z1175⟩,⟨(R u57 Z2089 57),Z6077,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2936 121),(R Z6997 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1347,Z5530,Z1347,Z1347⟩,⟨Z2276,Z6358,Z2276,Z2276⟩,⟨Z3178,(R Z7159 u110 110),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z840 65),Z4600,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1565 15),(R (R Z5643 u32 32) u96 96),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u52 Z2573 52),(R Z6674 u110 110),(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3488,(R Z7279 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,Z7513,(R u68 Z165 68)⟩,⟨Z1093,(R (R Z5244 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1935,Z5815,Z1935,Z1935⟩,⟨(R u117 Z2786 117),Z6909,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4202 u32 32) u96 96),Z7736,(R u68 Z378 68)⟩,⟨Z1212,(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103),Z1212,Z1212⟩,⟨Z2147,Z6146,Z2147,Z2147⟩,⟨(R u57 Z2952 57),(R Z7023 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4452 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1420 u32 32),Z5583,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2339,Z6430,Z2339,Z2339⟩,⟨(R u128 Z3243 128),Z7193,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z895,Z4684,Z895,Z895⟩,⟨(R u1 Z1663 1),(R Z5666 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),Z6740,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3547,(R Z7339 u110 110),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7389,(R u65 Z20 65)⟩,⟨(R Z964 u91 91),(R Z5099 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,(R Z5721 u103 103),Z1765,Z1765⟩,⟨(R u52 Z2692 52),Z6798,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,Z7599,(R u65 Z213 65)⟩,⟨Z1126,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1126,Z1126⟩,⟨(R Z1975 u110 110),Z5962,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u52 Z2865 52),Z6939,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7787 u110 110),(R Z461 u14 14)⟩,⟨Z1299,(R (R Z5469 u91 91) u106 106),Z1299,Z1299⟩,⟨Z2217,Z6222,Z2217,Z2217⟩,⟨(R u57 Z3013 57),Z7070,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4491,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1479,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1479,Z1479⟩,⟨(R u15 Z2419 15),Z6521,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3341,Z7235,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,Z7438,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5127 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R Z5752 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),Z6834,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3875,Z7670,(R u78 Z274 78)⟩,⟨Z1158,(R Z5353 u106 106),Z1158,Z1158⟩,⟨(R Z2052 u48 48),Z6034,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2920 57),Z6976,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4384 u106 106),(R Z7837 u110 110),Z546⟩,⟨Z1325,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1325,Z1325⟩,⟨Z2241,Z6305,Z2241,Z2241⟩,⟨(R u128 Z3091 128),(R Z7124 u110 110),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4554 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u78 Z1532 78),(R (R Z5624 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6610,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3413,Z7257,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3718,Z7469,(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z5792,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z6890,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4126,Z7707,(R u4 Z346 4)⟩,⟨Z1179,Z5405,Z1179,Z1179⟩,⟨(R u57 Z2102 57),Z6090,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2940 121),Z7003,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4434 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1363,(R Z5541 u103 103),Z1363,Z1363⟩,⟨Z2295,Z6374,Z2295,Z2295⟩,⟨(R Z3182 u64 64),Z7176,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4612,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1569 15),(R (R Z5647 u32 32) u96 96),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2606,Z6715,Z2606,Z2606⟩,⟨Z3495,Z7295,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3749,Z7525,(R u68 Z169 68)⟩,⟨Z1105,Z5252,Z1105,Z1105⟩,⟨Z1942,Z5833,Z1942,Z1942⟩,⟨Z2806,(R Z6913 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u91 91),(R Z7744 u110 110),(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2153,Z6170,Z2153,Z2153⟩,⟨(R u57 Z2956 57),(R Z7031 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4456 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5588 u32 32) u96 96) u106 106),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2346 u110 110),Z6469,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3263,Z7197,Z3263,Z3263⟩⟩,⟨⟨Z903,Z4705,Z903,Z903⟩,⟨(R u65 Z1698 65),Z5674,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2667 52),Z6753,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3566,Z7346,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7407 u110 110),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),Z5109,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,(R Z5730 u103 103),Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z6812,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3837,Z7620,Z225⟩,⟨Z1130,(R Z5330 u106 106),Z1130,Z1130⟩,⟨Z1985,Z5978,Z1985,Z1985⟩,⟨(R u128 Z2893 128),Z6943,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4326 u91 91) u103 103),Z7800,(R u78 Z478 78)⟩,⟨Z1308,(R Z5480 u91 91),Z1308,Z1308⟩,⟨Z2224,Z6250,Z2224,Z2224⟩,⟨(R u121 Z3028 121),Z7077,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4504,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1495,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1495,Z1495⟩,⟨(R u112 Z2430 112),Z6542,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3355,Z7241,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3682,Z7444,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z5136,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5757 u106 106),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2744 117),Z6850,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3879,Z7688,(R u15 Z301 15)⟩,⟨Z1163,(R Z5371 u103 103),Z1163,Z1163⟩,⟨(R u112 Z2067 112),Z6050,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2927 57),Z6983,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4416,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1330,(R (R Z5515 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2258,Z6318,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7132,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4568 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u78 Z1536 78),(R (R Z5629 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6634,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,Z7262,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,Z7476,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5803,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6898,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4140 u32 32) u96 96),Z7715,(R u4 Z353 4)⟩,⟨Z1186,Z5414,Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z6114,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),Z7009,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4439 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1367,Z5555,Z1367,Z1367⟩,⟨Z2316,Z6390,Z2316,Z2316⟩,⟨(R Z3209 u110 110),Z7180,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z875,Z4628,Z875,Z875⟩,⟨(R u15 Z1573 15),(R (R Z5651 u32 32) u96 96),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2610 u116 116),Z6720,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3503,Z7300,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3778,Z7554,(R u68 Z173 68)⟩,⟨Z1113,(R Z5262 u103 103),Z1113,Z1113⟩,⟨Z1949,Z5855,Z1949,Z1949⟩,⟨(R u53 Z2817 53),Z6921,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4263 u32 32) u96 96),(R Z7759 u110 110),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2161,Z6186,Z2161,Z2161⟩,⟨(R u121 Z2977 121),Z7043,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4460 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1446 u96 96),(R (R Z5593 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2356,(R Z6478 u110 110),Z2356,Z2356⟩,⟨(R u128 (R u112 Z3296 112) 128),Z7206,(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨Z913,Z4719,Z913,Z913⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨(R u52 Z2671 52),Z6758,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3574,Z7350,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32537 ok32537)
