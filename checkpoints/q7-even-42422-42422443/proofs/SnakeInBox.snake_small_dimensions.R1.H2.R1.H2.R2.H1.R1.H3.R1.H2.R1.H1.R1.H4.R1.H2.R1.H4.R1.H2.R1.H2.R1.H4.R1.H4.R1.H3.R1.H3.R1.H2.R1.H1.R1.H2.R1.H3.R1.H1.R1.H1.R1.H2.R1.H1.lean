import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34504 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539291) (lf 7231970443788607258660) (lf 90119)) (node (lf 96218610196643) (lf 112155286732844) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436416071) (lf 1022431474957811738) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 116557292929068) (lf 8560181059691454447664) (lf 2885787659)) (node (lf 1433647) (lf 12214255668) (lf 1433647) (lf 1433647)) (node (lf 14966939847) (lf 140752723673156) (lf 14966939847) (lf 14966939847)) (node (lf 1958119) (lf 90170020102166) (lf 1958119) (lf 1958119))) (node (node (lf 1220629) (lf 12482723847) (lf 8560289153779092930622) (lf 1220629)) (node (lf 34638441930775) (lf 138550948364346) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 7305703363693911605260) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065756220) (lf 6493974574551758274586) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 87971266199692) (lf 112159246647372) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228341807) (lf 9371927891819419615318) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862875) (lf 6789140487533087719438) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 6789194540624220913696) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3457383) (lf 8560226089090658467876) (lf 1204363)) (node (lf 3825541159) (lf 981902372551442476) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 15235022880) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 7969822183543728963604) (lf 893003) (lf 893003))) (node (node (lf 9887797121270329483268) (lf 954858787440328750) (lf 104465953177656) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 16912449588) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192721) (lf 15235530846) (lf 62128917192721) (lf 62128917192721)) (node (lf 958515) (lf 8560081966206000955414) (lf 958515) (lf 958515))) (node (node (lf 819738705199775878) (lf 13690830853) (lf 118760544075846) (lf 819738705199775878)) (node (lf 100617327796375) (lf 119860995244116) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917878962077846) (lf 7674728317161321299980) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 141304358756543) (lf 7674593216869081333786) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4228079639) (lf 981902375571374166) (lf 4228079639) (lf 4228079639)) (node (lf 1597507) (lf 1022425976460066828) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 103363622961166) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522871) (lf 8560118000500578123808) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3506547) (lf 104464745218086) (lf 1105927)) (node (lf 15637815465) (lf 100067235512366) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 1022424878693253158) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 8191327227616722354196) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 1089588) (lf 7674701321951836094524) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 1144039658134208564) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430150867) (lf 6051198665889813790732) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 8560136009401529499670) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780631) (lf 15033171973) (lf 17181687902) (lf 10805780631)) (node (lf 101717040758936) (lf 126458467762266) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709622493337) (lf 5682272792713718054926) (lf 123709622493337) (lf 123709622493337)) (node (lf 3383707) (lf 1153024869035114522) (lf 3383707) (lf 3383707))) (node (node (lf 15100813465) (lf 1035947769988956250) (lf 15100813465) (lf 15100813465)) (node (lf 97926681079912863791333380) (lf 140752723230734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214162190496) (lf 122055320911886) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227973) (lf 7674728328156437577760) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384583) (lf 3408255) (lf 103365904662576) (lf 1384583)) (node (lf 837765199679471754) (lf 138550143057966) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886822541) (lf 1022425979412856888) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 6936696430122569564182) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 9060614196) (lf 118759872987196) (lf 14027202705)) (node (lf 12550824099) (lf 8265060179407863906358) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 6493974566855176880140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17181769944) (lf 7674737329858134196246) (lf 17181769944) (lf 17181769944))) (node (node (lf 14698111115) (lf 16912449543) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 16912449648) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331803290) (lf 7674539167076483022862) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277077) (lf 6493992592248802672672) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 125353251962980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1022413882503069718) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 6125039689778361270292) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 8560289137286418513952) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3473761) (lf 8560136017098110894116) (lf 548875)) (node (lf 100617059360931) (lf 13690830892) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286981) (lf 1044959918455324698) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 7010510426915794632724) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476770955) (lf 125353251864620) (lf 8560226095687728234544) (lf 11476770955)) (node (lf 34637770711055) (lf 12482723892) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040845455) (lf 1022439174492110918) (lf 16040845455) (lf 16040845455)) (node (lf 1958063) (lf 7010510428015306260502) (lf 1958063) (lf 1958063))) (node (node (lf 10182981044251920580612) (lf 954865384510095418) (lf 108864805060676) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 1144016568390123578) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110882003) (lf 8560081960708442816524) (lf 122610110882003) (lf 122610110882003)) (node (lf 141304224653501) (lf 87971265249306) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103364831641740) (lf 963886877550231636) (lf 103364831641740) (lf 103364831641740)) (node (lf 69823216672815) (lf 1144031961552912470) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967070935) (lf 7674593210272011567118) (lf 14967070935) (lf 14967070935)) (node (lf 3522861) (lf 7305703374689027883040) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3441003) (lf 127554355527716) (lf 1597587)) (node (lf 7046766629) (lf 1144034160575987756) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1022408385884373028) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 7231970434992514236436) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 1026916381478387758) (lf 8560172056890246201400) (lf 1171471)) (node (lf 8781505959783715651750) (lf 1026937269984591924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 1044959923018727518) (lf 14027432081) (lf 14027432081)) (node (lf 811091) (lf 7231952421693516349462) (lf 811091) (lf 811091))) (node (node (lf 963870385950048390) (lf 14227767301) (lf 17181491270) (lf 963870385950048390)) (node (lf 828762948696850582) (lf 14227996756) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287348809) (lf 8191246158425383026700) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153061709118423230) (lf 7674638252865355120666) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 6375858203) (lf 1026938371845161046) (lf 6375858203) (lf 6375858203)) (node (lf 5033746499) (lf 1022439170599796748) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 7231979438893234110478) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309881) (lf 7969840204539308245024) (lf 3309881) (lf 3309881)))) (node (node (node (lf 581639) (lf 3449251) (lf 8191291208715307974694) (lf 581639)) (node (lf 3154485291) (lf 102266258800686) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 1044959919260631078) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859755) (lf 6493947550754970746902) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 112159246352436) (lf 8560145037491505184828) (lf 3288604689)) (node (lf 11879694480) (lf 102266795671606) (lf 11879694480) (lf 11879694480)) (node (lf 14698602707) (lf 6493929530858903093260) (lf 14698602707) (lf 14698602707)) (node (lf 7852433461) (lf 7969849206241004863510) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 15301640197) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 125359358771296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272217) (lf 6936651389728249266190) (lf 15101272217) (lf 15101272217)) (node (lf 3260681) (lf 1153025968546758682) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 1135026961791287386) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1022418280415428628) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876195) (lf 1153043559927758862) (lf 1876195) (lf 1876195)) (node (lf 3162439) (lf 7674737335355692335136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384581) (lf 3539327) (lf 7305766433879904206896) (lf 1384581)) (node (lf 33538124898317) (lf 963865985285799982) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062963875027697804) (lf 1044959920468590648) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484325) (lf 7674566193072293806102) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111379) (lf 12214902838) (lf 17181409340) (lf 1812111379)) (node (lf 33538661834789) (lf 1008906379606097974) (lf 33538661834789) (lf 33538661834789)) (node (lf 117112149942421) (lf 7305631306099873546252) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753059381432) (lf 8191291199919214952470) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 981886983751221386) (lf 17046683655) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 8486466156383682871372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034775) (lf 6125039686479826386958) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408159) (lf 7305649331493499338784) (lf 3408159) (lf 3408159))) (node (node (lf 1026913085091496068) (lf 1135033558995271782) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736542807803314182) (lf 1022431474689376278) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1044961022799544484) (lf 7231844334202947633172) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424599) (lf 7231916400593078714404) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1153025969217847332) (lf 1138821)) (node (lf 6715398561535624495238) (lf 15033172012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159881) (lf 1022408385615937568) (lf 7047159881) (lf 7047159881)) (node (lf 15638257893) (lf 7231916391796985692180) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 9060614188) (lf 122057602613296) (lf 13624270987)) (node (lf 97318524510351) (lf 13690830900) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159822) (lf 15235416144) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129454063665) (lf 6936768487716607623190) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295441557) (lf 1008908580172857402) (lf 118760409858116) (lf 14295441557)) (node (lf 105015777091763) (lf 119860458373196) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881943) (lf 101164465455116) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089087) (lf 6493992588950267789338) (lf 2089087) (lf 2089087))) (node (node (lf 6375612443) (lf 1026937269984591879) (lf 6375612443) (lf 6375612443)) (node (lf 105015911309487) (lf 1035951067114553440) (lf 105015911309487) (lf 105015911309487)) (node (lf 1144037465621479638) (lf 7674638246268285353998) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244337) (lf 8191147090228696973344) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106501) (lf 3408241) (lf 6936768496512700645414) (lf 106501)) (node (lf 11342766245) (lf 1144040757645852716) (lf 11342766245) (lf 11342766245)) (node (lf 1679563) (lf 1022425978070679588) (lf 1679563) (lf 1679563)) (node (lf 614443) (lf 8560136008302017871892) (lf 614443) (lf 614443))) (node (node (lf 96216999387275) (lf 95665028186117) (lf 8191291218610912624696) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 1144031961552699444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 5903597691702104670220) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 1153022669743390742) (lf 2056419) (lf 2056419))) (node (node (lf 5972893719) (lf 14362001413) (lf 122059750096976) (lf 5972893719)) (node (lf 31339772813353) (lf 123159664394326) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210438467608) (lf 122055186694156) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249067233) (lf 1153018271965249562) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375858191) (lf 1135024762768031830) (lf 6375858191) (lf 6375858191)) (node (lf 14161584323) (lf 1022405085873045518) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441489) (lf 7674728318260832927758) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473723) (lf 1153024869437767712) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3391869) (lf 7231952435987167510576) (lf 1630343)) (node (lf 3959808043) (lf 112161863598126) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1022431476434206768) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023323630321834) (lf 84672461881366) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 123151745187847) (lf 7674737350748855124028) (lf 10805715087)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 7674521151578461880332) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 1153025968278323222) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139161) (lf 15436128358) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559979) (lf 139653010145376) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696389844703002650) (lf 7969669057857863204878) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195149) (lf 114359544709146) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 1026943869403299936) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 1022435872601735188) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 6789077440436839301140) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 8191291205416773091360) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646737) (lf 95666571690028) (lf 8191210149419573297200) (lf 1646737)) (node (lf 33538124849165) (lf 9371927869829187059758) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966989003) (lf 15235252284) (lf 14966989003) (lf 14966989003)) (node (lf 1957999) (lf 8560009908611962896406) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 981884783251111990) (lf 114361960628286) (lf 12013707411)) (node (lf 64325524332597) (lf 112162668904506) (lf 64325524332597) (lf 64325524332597)) (node (lf 972894631594852500) (lf 8560009903114404757516) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007675) (lf 8191327228716233981974) (lf 1007675) (lf 1007675))) (node (node (lf 10403094669) (lf 963882479369502796) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860077) (lf 1008918474234003532) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338135) (lf 7010483402019495477262) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 6494001599448057430048) (lf 3178789) (lf 3178789))) (node (node (lf 30239321546787) (lf 1144052852273938439) (lf 30239321546787) (lf 30239321546787)) (node (lf 15503794375) (lf 1022439171270885398) (lf 15503794375) (lf 15503794375)) (node (lf 108203214782563847118798918) (lf 87970862596116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277145) (lf 8560081973902582349860) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 1153029267752779812) (lf 1138823)) (node (lf 8486322024707295297670) (lf 16912449580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 1022424878290599968) (lf 15638012103) (lf 15638012103)) (node (lf 15638241449) (lf 1153018271562596372) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 837765197262700590) (lf 7674692312553558081592) (lf 1155085)) (node (lf 131404458762415) (lf 15033172020) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 15235481688) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 7674638250666331865110) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5838659603) (lf 102263641997370) (lf 1153043563551637572) (lf 5838659603)) (node (lf 105015777091735) (lf 13691125836) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 8191201122429109239820) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544365527102) (lf 7674584209669826576410) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228128783) (lf 1135023663256404052) (lf 4228128783) (lf 4228128783)) (node (lf 105015844192430) (lf 1022407284762116108) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332689952801) (lf 101164599672846) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 7231952427191074488352) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155205) (lf 3359091) (lf 7674674288259443916838) (lf 1155205)) (node (lf 11879653541) (lf 11677368366) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 1044959919126413348) (lf 1663171) (lf 1663171)) (node (lf 2056429) (lf 107762072190996) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 1144009971790233646) (lf 122058139484216) (lf 1187857)) (node (lf 62125695672361) (lf 1135030259721961524) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 7674485122781442850828) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7674692293861860409366) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 14630469637) (lf 122060286967896) (lf 3825475609)) (node (lf 1405154423445192728) (lf 138552827412566) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101272279) (lf 6493920524759159963662) (lf 15101272279) (lf 15101272279)) (node (lf 3227907) (lf 8560117997202043240474) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1008926172224684122) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1022435872199081998) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 108861181181966) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 8191210140623480274976) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598033) (lf 3506557) (lf 1153022671488221232) (lf 598033)) (node (lf 12550791339) (lf 123156980039726) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 1044959919931719728) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 6051252714582900473878) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 125353386082356) (lf 114361826410556) (lf 11879456909)) (node (lf 3959840803) (lf 126456051843126) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 5903651734897633214476) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248887001) (lf 107762206408726) (lf 17248887001) (lf 17248887001))) (node (node (lf 50031738707979) (lf 917511) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 1153003977508569102) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 17181130778) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 123154362925152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1022401787874983958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598382910851810972958756) (lf 82473304375316) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3490125) (lf 8191327234213792120864) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7379454317793767374980) (lf 360455) (lf 107763951239216) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 9298194936729743179822) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027382927) (lf 1022439173955239998) (lf 14027382927) (lf 14027382927)) (node (lf 8523735143) (lf 6936714444521079078934) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 1135007170581987382) (lf 1153040264614051902) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 123157785346106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721031) (lf 8191093036038052151308) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 8560289131788860375062) (lf 2056379) (lf 2056379))) (node (node (lf 12684894357) (lf 1008918475777507404) (lf 12684894357) (lf 12684894357)) (node (lf 1564735) (lf 963886876006727764) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 87970459942926) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 7305658338692754096160) (lf 3309861) (lf 3309861))) (node (node (lf 88858040197222780681601030) (lf 95665028186156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503909063) (lf 1022407285701640218) (lf 15503909063) (lf 15503909063)) (node (lf 1071984270166999238) (lf 6789140490831622602772) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3391835) (lf 101166076067876) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 7674692301558441803812) (lf 155655)) (node (lf 100617059377319) (lf 12214255660) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973286983) (lf 1022435873004388378) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 8560027921910960783380) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 117656670355500) (lf 7969930285327948841008) (lf 1812062219)) (node (lf 34637904994343) (lf 954863182198259764) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966939791) (lf 1022431477910601798) (lf 14966939791) (lf 14966939791)) (node (lf 16040911023) (lf 8191093041535610290198) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801122323) (lf 12483354682) (lf 1153043563148984382) (lf 46732801122323)) (node (lf 65425170178103) (lf 139650460008506) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038939215151174) (lf 7674638245168773726220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065690684) (lf 6789122479731647971354) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 103364831690900) (lf 1135019265344110668) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823216705583) (lf 1008923971792142422) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321431) (lf 7231862345302922264590) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 6936768493214165762080) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3309929) (lf 1153035864822644772) (lf 1335435)) (node (lf 7046766631) (lf 1026938369496236076) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 1022439171941974048) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 101165002326036) (lf 892971) (lf 892971))) (node (node (lf 13758472331) (lf 954858787574546478) (lf 8560145035292481929272) (lf 13758472331)) (node (lf 105015105872015) (lf 17046683700) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632368042000) (lf 15571116136) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974947) (lf 1153018271696814102) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 13691297868) (lf 8560262136579375169606) (lf 963853893275631750)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 107761535320076) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140203773386943) (lf 6936768489915630878746) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375563287) (lf 1008923973201428566) (lf 6375563287) (lf 6375563287)) (node (lf 4765294659) (lf 1022431474018287628) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 8191201123528620867598) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211577) (lf 1153022670414479392) (lf 3211577) (lf 3211577)))) (node (node (node (lf 122887) (lf 3539315) (lf 7674728331454972461094) (lf 122887)) (node (lf 15637881001) (lf 7527091332868290822190) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1022425978204897318) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 127553281785876) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 425991) (lf 7969849227131725791292) (lf 2214731789)) (node (lf 97318457376912) (lf 1135033558256894004) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698586323) (lf 6493920523659648335884) (lf 14698586323) (lf 14698586323)) (node (lf 8389566517) (lf 1153024868766679062) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 15033475168) (lf 17181769832) (lf 12416393367)) (node (lf 1531963) (lf 14630649946) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 5903633721598635327502) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 104463939911706) (lf 3178761) (lf 3178761))) (node (node (lf 15100813457) (lf 1035947770123173978) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115941660810297348) (lf 1022405086275698708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 127552879132686) (lf 827491) (lf 827491)) (node (lf 3260741) (lf 107762877497376) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646727) (lf 3441023) (lf 8191201142220318539824) (lf 1646727)) (node (lf 33538393350187) (lf 139649654702126) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062963875027697860) (lf 1022431476971077688) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501005) (lf 7010483406417541988374) (lf 8389501005) (lf 8389501005))) (node (node (lf 7674638256168252850316) (lf 138547525812276) (lf 8191327249606954909756) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 9298077847537477845046) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 6789122472035066576908) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17181769912) (lf 108861718052886) (lf 17181769912) (lf 17181769912))) (node (node (lf 14698373275) (lf 16912539772) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 17046683760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 84671925010446) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293461) (lf 6789140497428692369440) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414891845003001860) (lf 125353386180708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 1022418280549646358) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497435301) (lf 6493974571253223391252) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 1153043561135718432) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 1153024869706203172) (lf 286739)) (node (lf 127005338427555) (lf 14227767340) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 738678306463055904) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 6789194534027151147028) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624254603) (lf 125353386082348) (lf 1153035865627951152) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 963872580610506804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065159878) (lf 1044959921408114758) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129856913489) (lf 7674593214670058078230) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980840614172431630340) (lf 954865384644313146) (lf 114362363281476) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 9372080998813587701818) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 1153018271025725452) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754468946156) (lf 8191075029336124031002) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 2214813719) (lf 981901275925528660) (lf 2214813719) (lf 2214813719)) (node (lf 8523341879) (lf 1008926170815397978) (lf 8523341879) (lf 8523341879)) (node (lf 140202699612375) (lf 91268994875406) (lf 140202699612375) (lf 140202699612375)) (node (lf 3408175) (lf 7674638256163890004000) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597603) (lf 3457387) (lf 17181212708) (lf 1597603)) (node (lf 3825606697) (lf 123152819290156) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 1022413883442593828) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 7674692292762348781588) (lf 909355) (lf 909355))) (node (node (lf 3154255887) (lf 1026916381612605486) (lf 7674737348549831868472) (lf 3154255887)) (node (lf 8781442908838841073806) (lf 1135023662652096564) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206729) (lf 140752723886174) (lf 15101206729) (lf 15101206729)) (node (lf 811059) (lf 7674674279463350894614) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 14228168788) (lf 118761215164496) (lf 1677910037)) (node (lf 855785096552431766) (lf 138552693194836) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332287348761) (lf 114358605185036) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555359906676926) (lf 96767358402586) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 4228046863) (lf 1035945570965700694) (lf 4228046863) (lf 4228046863)) (node (lf 97322144410151951708749891) (lf 1044959917515800588) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345490641) (lf 104463134605326) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 103364830920736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171591) (lf 3187075) (lf 8560226090190170095654) (lf 1171591)) (node (lf 3959791659) (lf 8412553062806469427246) (lf 3959791659) (lf 3959791659)) (node (lf 12248998395249496195084) (lf 140752723427366) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056395) (lf 7010456384819777716246) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 116557158711348) (lf 107764756545596) (lf 5436088337)) (node (lf 97318457376912) (lf 837769593765707830) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 7010438364923710062604) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 104463671476246) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 15301910628) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 126458870415456) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8265118743802991411352) (lf 7010438366023221690382) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3293449) (lf 7674728324857902694426) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 1144034161180262490) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1022420479438716948) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 5682272796012252938260) (lf 1892579) (lf 1892579)) (node (lf 3211591) (lf 8560181050895361425440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646725) (lf 1105925) (lf 7674701315354766327856) (lf 1646725)) (node (lf 33538393350181) (lf 9298122879135705120814) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062962225558880396) (lf 1022431477239513148) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 7969714098252183502870) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570207763) (lf 12214919222) (lf 8560289152679581302844) (lf 5570207763)) (node (lf 33538661834773) (lf 8486529194683838267446) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307415701) (lf 7674566187574735667212) (lf 119311307415701) (lf 119311307415701)) (node (lf 1024123) (lf 8560226081394077073430) (lf 1024123) (lf 1024123))) (node (node (lf 10805797013) (lf 17046757502) (lf 10805797013) (lf 10805797013)) (node (lf 1548349) (lf 8265123241897275113548) (lf 1548349) (lf 1548349)) (node (lf 69825498701915) (lf 6493974567954688507918) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490079) (lf 7674584212968361459744) (lf 3490079) (lf 3490079))) (node (node (lf 125355399856260) (lf 1144040757645852679) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821732469624815622) (lf 972859989528608790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062975421309026468) (lf 7305631310497920057364) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490135) (lf 7674638258362913259556) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 7674728330355460833316) (lf 1204357)) (node (lf 8486285992611741450374) (lf 15301640236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1022413883174158368) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 7674638249566820237332) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 138547525812268) (lf 127555160834096) (lf 11476885643)) (node (lf 105015240155303) (lf 14227767348) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065127054) (lf 1022439175163199568) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577312605488510992464) (lf 7010555464011580047382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954846693886673028) (lf 1026922978682372154) (lf 122058944790596) (lf 954846693886673028)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 8560117989505461846028) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529118) (lf 6936714446720102334490) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214780943) (lf 1035944471454072916) (lf 2214780943) (lf 2214780943)) (node (lf 140200551866551) (lf 9298194966416557129828) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 96766553096206) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 8560081971703559094304) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3441009) (lf 7231916401692590342182) (lf 172037)) (node (lf 11879653543) (lf 138546787516460) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 1022431475628900388) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 104463537258516) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11745239183) (lf 95665028186119) (lf 8560226100085774745656) (lf 11745239183)) (node (lf 1450033) (lf 1135026961187029044) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 6493893502061884063756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056403) (lf 7010609507207108591638) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 14362386518) (lf 127557308317776) (lf 2214797333)) (node (lf 31339772813337) (lf 125358687682646) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210304249880) (lf 127552744914956) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249050849) (lf 7231952423892539605018) (lf 17249050849) (lf 17249050849))) (node (node (lf 10551960982613844508694) (lf 1135024762902249558) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14161600707) (lf 1022407284896333838) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 107761669537806) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506491) (lf 7305766425083811184672) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335879) (lf 3416479) (lf 7674674293757002055728) (lf 335879)) (node (lf 3154468875) (lf 116559910174766) (lf 3154468875) (lf 3154468875)) (node (lf 12249124497688531337228) (lf 11811971120) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941613) (lf 8191048005539336503318) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 123154362794036) (lf 7969885255928744820796) (lf 11879456911)) (node (lf 3959857203) (lf 119858981978166) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 82472767504396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 7305793441184017317910) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844702937114) (lf 82472901722126) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244301) (lf 8191291202118238208026) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 1035951068523839584) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 15234924564) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 6936651393026784149524) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244363) (lf 8560226086891635212320) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1384601) (lf 102263641554988) (lf 1153025970023153712) (lf 1384601)) (node (lf 59926403915789) (lf 1008901981559586862) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027415695) (lf 1044959920737026108) (lf 14027415695) (lf 14027415695)) (node (lf 7584211047) (lf 1153009475603660822) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 1008906381015384118) (lf 8191291221909447508030) (lf 14161191059)) (node (lf 31339638464533) (lf 116560715481146) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112082825364) (lf 6493992581253686394892) (lf 117112082825364) (lf 117112082825364)) (node (lf 2072827) (lf 122055857782806) (lf 2072827) (lf 2072827))) (node (node (lf 12684845205) (lf 963882479503720524) (lf 12684845205) (lf 12684845205)) (node (lf 68723570810925) (lf 9371972922318135263308) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523620447) (lf 7231844330904412749838) (lf 8523620447) (lf 8523620447)) (node (lf 3195173) (lf 6789149504627947126816) (lf 3195173) (lf 3195173))) (node (node (lf 56628003282983) (lf 95661001654316) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430036163) (lf 1044959918186889238) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798886) (lf 8560009907512451268628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293529) (lf 1153018272636338212) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 108862657576996) (lf 1204359)) (node (lf 1384489) (lf 17046683692) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1022425977802244128) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 6936804515414115024916) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217707533) (lf 11678031918) (lf 103366441533496) (lf 42334217707533)) (node (lf 131403519221903) (lf 15301640244) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 1022439175700070488) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 7969786155846221561878) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5838921751) (lf 1135009369605242938) (lf 7969930297422576746566) (lf 5838921751)) (node (lf 101717107859607) (lf 138552156323916) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878962176198) (lf 8560136003903971360780) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 115457101795695841518534718) (lf 90170288537626) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375612431) (lf 1135023663390621780) (lf 6375612431) (lf 6375612431)) (node (lf 139650796044470) (lf 1022408384273760268) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332287299617) (lf 8560117990604973473806) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 7674674284960909033504) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1220741) (lf 3391859) (lf 8560118003799113007142) (lf 1220741)) (node (lf 12416524453) (lf 1026916379263402030) (lf 12416524453) (lf 12416524453)) (node (lf 1794251) (lf 140752723410980) (lf 1794251) (lf 1794251)) (node (lf 1941707) (lf 8560172037099036901396) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 1144009971319816199) (lf 127555697705016) (lf 1140973581)) (node (lf 62125695672337) (lf 1144037459110920244) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 78074720927756) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7969840199041750106134) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 14630821978) (lf 127557845188696) (lf 5972959257)) (node (lf 1405154423310975000) (lf 139652339056726) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384969) (lf 7674512145478718750734) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 7231970438291049119770) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 1008926172358901850) (lf 6509830169) (lf 6509830169)) (node (lf 55531042021443) (lf 15234875406) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976446263456) (lf 114358739402766) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 7010609521500759752752) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 125356003328046) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 140752723509296) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 6125039690877872898070) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940557) (lf 126452897726516) (lf 8191291220809935880252) (lf 14026940557)) (node (lf 12550856883) (lf 12214730806) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 84671790792716) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248886969) (lf 8191237156723686408214) (lf 17248886969) (lf 17248886969))) (node (node (lf 12550627475) (lf 1106032) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 15435956326) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 5903651735997144842254) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 8560289133987883630618) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 1135030260460388448) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1022405086409916438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076771388835266596) (lf 8191029990041315360788) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 122056528871456) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 1105964) (lf 8560172052492199690288) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1135002771931398190) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845521) (lf 1044959920871243838) (lf 16040845521) (lf 16040845521)) (node (lf 7449927727) (lf 7231862349700968775702) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 1144014369366392839) (lf 122058542137406) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 125356808634426) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65427317923927) (lf 1153011673955860492) (lf 65427317923927) (lf 65427317923927)) (node (lf 2072701) (lf 1153043560464629782) (lf 2072701) (lf 2072701))) (node (node (lf 12684894349) (lf 1026932874152804428) (lf 12684894349) (lf 12684894349)) (node (lf 34638576148527) (lf 9298185950421209350228) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604055) (lf 8191075022739054264334) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 7674593220167616217120) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 1135002771930857516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1022408385213284378) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071984270166999206) (lf 7010501419716539875348) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440987) (lf 8560118002699601379364) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 103365099356196) (lf 548871)) (node (lf 127005338443943) (lf 12482723884) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 15234973722) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 6494001592850987663380) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9597722763) (lf 119855693643820) (lf 114361021104176) (lf 9597722763)) (node (lf 26941189316623) (lf 1035927976698888244) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845511) (lf 1022435875957178438) (lf 16040845511) (lf 16040845511)) (node (lf 2089199) (lf 8560027923010472411158) (lf 2089199) (lf 2089199))) (node (node (lf 46732801155093) (lf 918836587491065914) (lf 1153049060707205182) (lf 46732801155093)) (node (lf 31339772698647) (lf 963872582355566650) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 96766418878476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 7010483408616565243930) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103364831690892) (lf 1144026464464650316) (lf 103364831690892) (lf 103364831690892)) (node (lf 8523341883) (lf 9298167937122211463254) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862871) (lf 90169483231246) (lf 140202833862871) (lf 140202833862871)) (node (lf 3440941) (lf 7010555469509138186272) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3359083) (lf 118758262374436) (lf 1597579)) (node (lf 3288670245) (lf 1135024762163740716) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1044959918857977888) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 8560117993903508357140) (lf 909411) (lf 909411))) (node (node (lf 13758505101) (lf 963865986695086126) (lf 7674728341350577111096) (lf 13758505101)) (node (lf 131404458745999) (lf 1026932871938015284) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716473473078722576) (lf 2097379) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974931) (lf 6936804516513626652694) (lf 974931) (lf 974931))) (node (node (lf 7896026202252887867526) (lf 13690830855) (lf 122059079008326) (lf 7896026202252887867526)) (node (lf 855785096552530086) (lf 125358553464916) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1777753) (lf 8191237151226128269324) (lf 1777753) (lf 1777753)) (node (lf 1153061709118554334) (lf 7010555466210603302938) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 4228079631) (lf 1008923973335646294) (lf 4228079631) (lf 4228079631)) (node (lf 5033730115) (lf 1022435872064864268) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 8560136005003482988558) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227961) (lf 7231970441589584003104) (lf 3227961) (lf 3227961)))) (node (node (node (lf 188423) (lf 3252619) (lf 107763280150566) (lf 188423)) (node (lf 8560118009301034123428) (lf 8264961095818015064110) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 1022431475763118118) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 17181081620) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 1105972) (lf 104466221613116) (lf 3288473613)) (node (lf 11879694504) (lf 1144040757645852724) (lf 11879694504) (lf 11879694504)) (node (lf 14295916739) (lf 7674512144379207122956) (lf 14295916739) (lf 14295916739)) (node (lf 7852564565) (lf 7231979443291280621590) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877015) (lf 15033171975) (lf 1153049062854688862) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 138553095848026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 6124994650483552600078) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 8191210137324945391642) (lf 3211529) (lf 3211529))) (node (node (lf 123156108083344) (lf 119855693824090) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681115943860034904068) (lf 1022407285298987028) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 843875) (lf 17181032462) (lf 843875) (lf 843875)) (node (lf 3293509) (lf 8191237162221244547104) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1187973) (lf 3473791) (lf 8560136023695180660784) (lf 1187973)) (node (lf 26941055131661) (lf 918829989012013102) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 1022435875017654328) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389500973) (lf 7231844335302459260950) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 139646432870405) (lf 122058407919676) (lf 1204243)) (node (lf 837769598262853778) (lf 9298113876334496874550) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307530437) (lf 6936696424625011425292) (lf 119311307530437) (lf 119311307530437)) (node (lf 17181638840) (lf 8560181045397803286550) (lf 17181638840) (lf 17181638840))) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 139654889193596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1153006176531857422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326229) (lf 6936714450018637217824) (lf 3326229) (lf 3326229))) (node (node (lf 92370051022980) (lf 1135032459483644004) (lf 92370051022980) (lf 92370051022980)) (node (lf 56630687883331) (lf 1022420479572934678) (lf 56630687883331) (lf 56630687883331)) (node (lf 1062977070778040516) (lf 6789122476433113088020) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490133) (lf 6789194542823244169252) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 104464611000356) (lf 548883)) (node (lf 127005875298467) (lf 14362001452) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352521) (lf 1022407286104293408) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960348811304) (lf 6936768486617095995412) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403045515) (lf 8926396460) (lf 118759067680816) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 1026922976333217844) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 999913480043151502) (lf 140752723689542) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856913457) (lf 91269531746326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981059645284720644) (lf 963872583764852794) (lf 8191291225207982391364) (lf 10182981059645284720644)) (node (lf 93696104730989123407855638) (lf 116561923440716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 7231952416195958210572) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754468946108) (lf 8560009910810986151962) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 2214813711) (lf 1008922873824018516) (lf 2214813711) (lf 2214813711)) (node (lf 8523341871) (lf 1144034160576168026) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 6936768483318561112078) (lf 17114587355) (lf 17114587355)) (node (lf 3457327) (lf 7969786161343779700768) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 1153043561404153892) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1144037459110920236) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 1022418281489170468) (lf 6107521035) (lf 6107521035)) (node (lf 811083) (lf 7969840197942238478356) (lf 811083) (lf 811083))) (node (node (lf 3154239499) (lf 1035923580733145134) (lf 8560181064089500958776) (lf 3154239499)) (node (lf 8781505959783715651726) (lf 1144030862041055284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206673) (lf 140753059471464) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 101165136543766) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 14227767303) (lf 8191327260602071187536) (lf 2214797335)) (node (lf 855784546461073558) (lf 139652204838996) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103971162662587912732344344) (lf 8560226075896518934540) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249067261) (lf 8191147086930162090010) (lf 17249067261) (lf 17249067261))) (node (node (lf 6375530511) (lf 117656670568534) (lf 6375530511) (lf 6375530511)) (node (lf 13356277955) (lf 1022399588314824718) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 8560145012202737745934) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 8191201133424225517600) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3219847) (lf 6936804530807277813808) (lf 1237127)) (node (lf 3020251147) (lf 837765195719196718) (lf 3020251147) (lf 3020251147)) (node (lf 100344827885064449117683724) (lf 1022418282294476848) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056363) (lf 7231817313704694988822) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 117656670355508) (lf 8191237177614407335996) (lf 5436219409)) (node (lf 11879645328) (lf 112162400469046) (lf 11879645328) (lf 11879645328)) (node (lf 14430134419) (lf 7231799293808627335180) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 8191210135125922136086) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458905) (lf 15301640199) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 15033303136) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 7231799294908138962958) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1153029267081691162) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 1026943869269082208) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1022425976996937748) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859779) (lf 5903633724897170210836) (lf 1859779) (lf 1859779)) (node (lf 3227975) (lf 1153030366995988512) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253521) (lf 1089543) (lf 7969849220534656024624) (lf 1253521)) (node (lf 26941055082509) (lf 981880383795314734) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 1022435875286089788) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484301) (lf 87970996813846) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 918834388467810358) (lf 107764890763326) (lf 10134659219)) (node (lf 33538930286629) (lf 9298194941127789690934) (lf 33538930286629) (lf 33538930286629)) (node (lf 118761551708356) (lf 87970325725196) (lf 118761551708356) (lf 118761551708356)) (node (lf 1040507) (lf 1153035863883120662) (lf 1040507) (lf 1040507))) (node (node (lf 10805797005) (lf 954875280114745420) (lf 10805797005) (lf 10805797005)) (node (lf 33539064504365) (lf 9371927886321861476428) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338139) (lf 6789122473134578204686) (lf 6510338139) (lf 6510338139)) (node (lf 3211553) (lf 90170691190816) (lf 3211553) (lf 3211553))) (node (node (lf 125355601207428) (lf 138547525812336) (lf 125355601207428) (lf 125355601207428)) (node (lf 12027736550504451858438) (lf 1022435872735952918) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 65427989127207) (lf 7674566191972782178324) (lf 65427989127207) (lf 65427989127207)) (node (lf 3178841) (lf 96768029491236) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 107763145932836) (lf 1335429)) (node (lf 8486322021408760414342) (lf 15435874348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399367) (lf 1022418281220735008) (lf 14027399367) (lf 14027399367)) (node (lf 15638257833) (lf 96766955749396) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624369291) (lf 139646903238700) (lf 17181311024) (lf 13624369291)) (node (lf 97318524477583) (lf 14362001460) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770662473870) (lf 1044959922079203408) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 7231916392896497319958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 1035930177937129530) (lf 127556503011396) (lf 1237015)) (node (lf 101717107957911) (lf 125358016593996) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 7010609501709550452748) (lf 122609976631447) (lf 122609976631447)) (node (lf 14093884496544902529086) (lf 7231862351899992031258) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128791) (lf 1035944471588290644) (lf 4228128791) (lf 4228128791)) (node (lf 140200551866543) (lf 1022395190134030348) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 8191147080333092323342) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 1153018272367902752) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3457393) (lf 96768163708966) (lf 303109)) (node (lf 12416524455) (lf 139646433361964) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 1022435873675477028) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 8560145015501272629268) (lf 1958125) (lf 1958125))) (node (node (lf 11745222795) (lf 95666572230702) (lf 1153035866164822072) (lf 11745222795)) (node (lf 62125695688749) (lf 1035951066443415604) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 7010402336126691033100) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7231970436092025864214) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 14362001415) (lf 17181573200) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 126458199326806) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509781) (lf 17181016076) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304291885280) (lf 7674674281662374150170) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10551960982613844508686) (lf 1144031961552699399) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14161633475) (lf 1022425976594284558) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441441) (lf 8191237152325639897102) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522875) (lf 7674701306558673305632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204817) (lf 3441021) (lf 101166881374256) (lf 204817)) (node (lf 3959775243) (lf 117659421818926) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 15235153968) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 8559982887014198624278) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940559) (lf 125353251864628) (lf 8191246184813662093372) (lf 14026940559)) (node (lf 3557187619) (lf 123157516910646) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 8191029985643268849676) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 7674728322658879438870) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644171) (lf 917509) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648939) (lf 15301738596) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388194831515674) (lf 8191029986742780477454) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260685) (lf 8560226083593100328986) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 1044959918052671508) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 7674521155976508391444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375437) (lf 1153035864554209312) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646745) (lf 360453) (lf 7305793455477668479024) (lf 1646745)) (node (lf 90671650296583557193433100) (lf 1026916380069101614) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14966988999) (lf 1022431477373730878) (lf 14966988999) (lf 14966988999)) (node (lf 8523751535) (lf 6493992586751244533782) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 1026920779524898870) (lf 1153035866567475262) (lf 10403111059)) (node (lf 64325255864357) (lf 117660227125306) (lf 64325255864357) (lf 64325255864357)) (node (lf 118761551593620) (lf 7231862344203410636812) (lf 118761551593620) (lf 118761551593620)) (node (lf 2089211) (lf 127553416003606) (lf 2089211) (lf 2089211))) (node (node (lf 12684845197) (lf 981896877879017548) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 8412679184486756958292) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451415) (lf 7674566188674247294990) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 6936723457217891975200) (lf 3227941) (lf 3227941))) (node (node (lf 56628003266595) (lf 11677319212) (lf 56628003266595) (lf 56628003266595)) (node (lf 15503777987) (lf 140752723296278) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563297027211302) (lf 1153009475469443092) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342681) (lf 7231952429390097743908) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 8560181053094384680996) (lf 1335431)) (node (lf 2751782949) (lf 112157702848556) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1022431475360464928) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 7231952420594004721684) (lf 909421) (lf 909421))) (node (node (lf 9887652990688889487364) (lf 11678048302) (lf 8560136028093227171896) (lf 9887652990688889487364)) (node (lf 105015105904807) (lf 15435874356) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843418129) (lf 1044959922616074328) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 96767089967126) (lf 974965) (lf 974965))) (node (node (lf 118209782161559) (lf 1135009369739460666) (lf 114362497499206) (lf 118209782161559)) (node (lf 105015642841255) (lf 139651667968076) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917878962176150) (lf 1153024868095590412) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141304358887647) (lf 8191093043734633545754) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6375858209) (lf 1144030862511161428) (lf 6375858209) (lf 6375858209)) (node (lf 139650796044462) (lf 1022413881831981068) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457315920) (lf 1153022669206519822) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 7969822190140798730272) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3424627) (lf 7674692302657953431590) (lf 1351813)) (node (lf 15637749925) (lf 1135002771930906670) (lf 15637749925) (lf 15637749925)) (node (lf 1663115) (lf 1022413883576811558) (lf 1663115) (lf 1663115)) (node (lf 1941675) (lf 8560181044298291658772) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 100064618266676) (lf 17181376568) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 1035953265466703924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 8190993956846249820172) (lf 6107586627) (lf 6107586627)) (node (lf 137454121795762) (lf 103364159832086) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 5973155865) (lf 14630469639) (lf 17181638744) (lf 5973155865)) (node (lf 12416639145) (lf 123159932829786) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 81373390077966) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 7674692296060883664922) (lf 3416479) (lf 3416479))) (node (node (lf 6509830161) (lf 1026940570734198874) (lf 6509830161) (lf 6509830161)) (node (lf 55531042086981) (lf 1022439170734014478) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909216) (lf 1153035863346249742) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490115) (lf 1153025968949411872) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1187975) (lf 3359103) (lf 7231970450385677025328) (lf 1187975)) (node (lf 12550758563) (lf 126455514972206) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1022420481854636088) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 6493974572352735019030) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 8926396468) (lf 8560226102284798001212) (lf 11879587985)) (node (lf 12282388643) (lf 138550679928886) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623812) (lf 6051252709085342334988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17248755897) (lf 8560172038198548529174) (lf 17248755897) (lf 17248755897))) (node (node (lf 14698111123) (lf 16912449541) (lf 14698111123) (lf 14698111123)) (node (lf 105015911276699) (lf 138553901154406) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331868874) (lf 6493947546356924235790) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195157) (lf 1153043560733065242) (lf 3195157) (lf 3195157))) (node (node (lf 55528357437477) (lf 1144037459715145824) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 1022407285433204758) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132933) (lf 7674539170375017906196) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260753) (lf 127554087092256) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1006739467) (lf 112159112134700) (lf 1153029268558086192) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1144009971320356910) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966988943) (lf 140754334236734) (lf 14966988943) (lf 14966988943)) (node (lf 8523735087) (lf 7674584207470803320854) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161240211) (lf 12482723845) (lf 127556100358206) (lf 14161240211)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 6789194529629104635916) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756268) (lf 6051252716781923729434) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684796045) (lf 1035940073541779532) (lf 12684796045) (lf 12684796045)) (node (lf 4228341815) (lf 1144030862041284692) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195735) (lf 8560009904213916385294) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 91270202834976) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120682653817520134) (lf 1144009971319816236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1022421579353014298) (lf 1646665) (lf 1646665)) (node (lf 1044962122311188646) (lf 7231862348601457147924) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3473755) (lf 1153022670682914852) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 8191201135623248773156) (lf 155659)) (node (lf 127005875314855) (lf 1135009369000722476) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 1022439171539320858) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 6936723450620822208532) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403029131) (lf 123154362794028) (lf 8191291214212866113584) (lf 10403029131)) (node (lf 34637904994319) (lf 100063074762804) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966907023) (lf 15235334214) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 6494001593950499291158) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836929063844724740) (lf 918836587625283642) (lf 7674737355146901635140) (lf 10182836929063844724740)) (node (lf 65424767508503) (lf 9298122885732774887482) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 8191147079233580695564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436585663037500) (lf 7674566195271317061658) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 103364428988556) (lf 963886877416013908) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228309039) (lf 8486529212276024311894) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 8560027918612425900046) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 7231916398394055458848) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3391851) (lf 122056797306916) (lf 1335443)) (node (lf 3825541157) (lf 1144031961552699436) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 140752723378208) (lf 1663051) (lf 1663051)) (node (lf 1007727) (lf 7010609506107596963860) (lf 1007727) (lf 1007727))) (node (node (lf 918813498284261508) (lf 1008901983103090734) (lf 107764488110136) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 1144026463994478644) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206733) (lf 2097403) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 7010591492808599076886) (lf 974899) (lf 974899))) (node (node (lf 963870386017198214) (lf 13691314252) (lf 127556637229126) (lf 963870386017198214)) (node (lf 855785096552530070) (lf 126458065109076) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332287348821) (lf 8560172032700990390284) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153061709118554302) (lf 7231916395095520575514) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 6375563279) (lf 1026938371710943318) (lf 6375563279) (lf 6375563279)) (node (lf 5570601027) (lf 15234859020) (lf 5570601027) (lf 5570601027)) (node (lf 141302345490649) (lf 1153024868229808142) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277113) (lf 7674692299359418548256) (lf 3277113) (lf 3277113)))) (node (node (node (lf 319495) (lf 3309943) (lf 114360350015526) (lf 319495)) (node (lf 1400875) (lf 819750797209681966) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 15235072038) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 5903651740395191353366) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 112159112134708) (lf 8191210156016643063868) (lf 5435957261)) (node (lf 97318457376912) (lf 139646433361972) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916691) (lf 5903633720499123699724) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 7674701301061115166742) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 15033491552) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 139652607492186) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 6493929531958414721038) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 8560145018799807512602) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 119855828041818) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 1022413882368851988) (lf 117111478853827) (lf 117111478853827)) (node (lf 811075) (lf 8560289127390813863950) (lf 811075) (lf 811075)) (node (lf 3342661) (lf 8560172043696106668064) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253509) (lf 3506559) (lf 1153024870511509552) (lf 1253509)) (node (lf 24741897609229) (lf 954858786031042606) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 15235219512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 7305631311597431685142) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 139646432870407) (lf 127555966140476) (lf 1543675923)) (node (lf 31339638579221) (lf 8412679167994082541622) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530389) (lf 7231844329804901122060) (lf 119311307530389) (lf 119311307530389)) (node (lf 15571026104) (lf 114359276273686) (lf 15571026104) (lf 15571026104))) (node (node (lf 120409073868939) (lf 17046741118) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 8412670172889455689804) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 6051252710184853962766) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 7231862355198526914592) (lf 3359007) (lf 3359007))) (node (node (lf 1026913085091496068) (lf 126452763590758) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027664485213765386246) (lf 1022425977131155478) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1062977070778040484) (lf 6936696429023057936404) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408215) (lf 6936768495413189017636) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 8560145024297365651492) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 14630469676) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 738678308073668640) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960214593576) (lf 7010555462912068419604) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11476787339) (lf 7516553223) (lf 8191327243009885143088) (lf 11476787339)) (node (lf 105015240155307) (lf 102262098051124) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074081079438) (lf 1022435876628267088) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129722695729) (lf 6789194535126662774806) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408787) (lf 1008908580038639674) (lf 8560226106682844512324) (lf 14295408787)) (node (lf 93696104730988573316399126) (lf 117661435084876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 7674674273965792755724) (lf 122610110881991) (lf 122610110881991)) (node (lf 139105000063164) (lf 1153009475872096282) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 4228128795) (lf 1026937272199315540) (lf 4228128795) (lf 4228128795)) (node (lf 11732696719070832541742) (lf 1026943867859796064) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 17114587351) (lf 7010555459613533536270) (lf 17114587351) (lf 17114587351)) (node (lf 3211569) (lf 96767761055776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3375473) (lf 6789194543922755797030) (lf 1089541)) (node (lf 7046897705) (lf 125351842578476) (lf 7046897705) (lf 7046897705)) (node (lf 12175256454401242972170) (lf 1022420480512458788) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 811051) (lf 103364025614356) (lf 811051) (lf 811051))) (node (node (lf 9961448974183116652550) (lf 1035923580867362862) (lf 114361557975096) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 1008923970718318644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085556937) (lf 5534662810227242549260) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 8560117995003019984918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 14228185172) (lf 8560262142076933308496) (lf 3825410071)) (node (lf 1515577) (lf 119861129461846) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 118756651761676) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304359002337) (lf 8560081968405024210970) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6375858199) (lf 117656804786262) (lf 6375858199) (lf 6375858199)) (node (lf 13624713411) (lf 1022401787338113038) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 1153025967741452302) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440955) (lf 8560136014899087638560) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3375485) (lf 7010591507102250238000) (lf 1368199)) (node (lf 3154468899) (lf 9297996778346138517550) (lf 3154468899) (lf 3154468899)) (node (lf 12249124497688531386380) (lf 1022420481317765168) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1663147) (lf 7674539171474529533974) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 123154228576308) (lf 8560172059089269456956) (lf 9731956877)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7305586270103599759372) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 8560145016600784257046) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563942553) (lf 15435874309) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559987) (lf 138553498501216) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696389844703002698) (lf 7674521152677973508110) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178765) (lf 108861986488346) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 1026943867054456839) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 1022431474555158548) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859747) (lf 6493929535256949604372) (lf 1859747) (lf 1859747)) (node (lf 3293511) (lf 114359947362336) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384593) (lf 138547525812229) (lf 104465416306736) (lf 1384593)) (node (lf 33538393350157) (lf 9298140893534214635566) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027415751) (lf 12617277500) (lf 14027415751) (lf 14027415751)) (node (lf 138554371768524) (lf 8191075027137100775446) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10403094675) (lf 963870384741597238) (lf 7969930293024530235454) (lf 10403094675)) (node (lf 33538930286613) (lf 1144014369366868022) (lf 33538930286613) (lf 33538930286613)) (node (lf 118761551708308) (lf 8191075021639542636556) (lf 118761551708308) (lf 118761551708308)) (node (lf 1007707) (lf 118757322850326) (lf 1007707) (lf 1007707))) (node (node (lf 12684894363) (lf 954875280248963148) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860085) (lf 8412724216084984234060) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 6936696425724523053070) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 8560027928508030550048) (lf 3244321) (lf 3244321))) (node (node (lf 1368103) (lf 139646903238768) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 15234940950) (lf 14430052551) (lf 14430052551)) (node (lf 57731273252903) (lf 7969714097152671875092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211609) (lf 8191147092427720228900) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 8560172045895129923620) (lf 1597573)) (node (lf 8486322024707362447494) (lf 917548) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270279) (lf 1022421579755667488) (lf 14564270279) (lf 14564270279)) (node (lf 15638241481) (lf 8560081965106489327636) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 95666571739182) (lf 7231970454783723536440) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 14630469684) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 140752723771472) (lf 1712209) (lf 1712209)) (node (lf 111225344864161882050265136) (lf 7305703369191469744150) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5838675991) (lf 102263507779642) (lf 17181474884) (lf 5838675991)) (node (lf 105015777091751) (lf 126457528238156) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 7674692288364302270476) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902398014) (lf 7305649328194964455450) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375612439) (lf 116557293158484) (lf 6375612439) (lf 6375612439)) (node (lf 140200551833775) (lf 1022405085738827788) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018337) (lf 1153018271159943182) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 6936804522011184791584) (lf 3424565) (lf 3424565)))) (node (node (node (lf 565253) (lf 3482023) (lf 8560081975002093977638) (lf 565253)) (node (lf 15637749927) (lf 837765192095268910) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 15235055652) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 1153025968144105492) (lf 1941731) (lf 1941731))) (node (node (lf 783705509597364358) (lf 1135002772669693998) (lf 118759604551736) (lf 783705509597364358)) (node (lf 62125695688721) (lf 123152819290164) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839167571) (lf 7231763265011608305676) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7305757412386998288406) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 14362402902) (lf 1153043564356943952) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 14362214486) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384981) (lf 5534689832924518449166) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 101165404979226) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613844475918) (lf 1144031962157006934) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 8338874188302428700867) (lf 1022431474152505358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345375905) (lf 1153029266276384782) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162431) (lf 104464342564896) (lf 3162431) (lf 3162431)))) (node (node (node (lf 335889) (lf 3473789) (lf 8560118009296671146032) (lf 335889)) (node (lf 11745452195) (lf 119858445107246) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 1022439173015715888) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 1153006177068728342) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 125351036878855) (lf 7969930291925018607676) (lf 10805715085)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 8559964867118130970636) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086115580952630) (lf 7969876227838769135638) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 6107389979) (lf 1089648) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 138553766936676) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825607806998102042) (lf 8559964868217642598414) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293453) (lf 122056126218266) (lf 3293453) (lf 3293453))) (node (node (lf 12013887651) (lf 123154228707424) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 140752723279892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280612) (lf 7969669061156398088212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457357) (lf 118757993938976) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646761) (lf 1089580) (lf 7674728336952530599984) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 1035923579323858990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040730823) (lf 15235268670) (lf 16040730823) (lf 16040730823)) (node (lf 7584210991) (lf 6789140491931134230550) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 100064484524086) (lf 118760007204926) (lf 12013723795)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 7674584201973245181964) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 17181098006) (lf 2056411) (lf 2056411))) (node (node (lf 10805747853) (lf 1008918475643289676) (lf 10805747853) (lf 10805747853)) (node (lf 16912982202) (lf 8486466160781729382484) (lf 16912982202) (lf 16912982202)) (node (lf 6376087639) (lf 7969714093854136991758) (lf 6376087639) (lf 6376087639)) (node (lf 3260709) (lf 7231871362397781671968) (lf 3260709) (lf 3260709))) (node (node (lf 56628540203047) (lf 981880382318559276) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 1022405086678351898) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 6493992585651732906004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 7674674287159932289060) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 114360215797796) (lf 1597575)) (node (lf 3288670247) (lf 1135019264605519916) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1022435873407041568) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 7674674278363839266836) (lf 893027) (lf 893027))) (node (node (lf 9887797105876965343236) (lf 918829990421299246) (lf 7674701319752812838968) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 917556) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 140752723837016) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 8191147084731138834454) (lf 958547) (lf 958547))) (node (node (lf 118209782145171) (lf 1144016568389681159) (lf 8560226107782356140102) (lf 118209782145171)) (node (lf 105015642841239) (lf 117661971955796) (lf 105015642841239) (lf 105015642841239)) (node (lf 972895731106496662) (lf 104463000387596) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304358887615) (lf 8560027925209495666714) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1812127759) (lf 981902375437156438) (lf 1812127759) (lf 1812127759)) (node (lf 139650796011694) (lf 1022418279878557708) (lf 139650796011694) (lf 139650796011694)) (node (lf 1585320401457315872) (lf 7674692289463813898254) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424567) (lf 101165807632416) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3473779) (lf 7674701309857208188966) (lf 1613957)) (node (lf 12416589993) (lf 1144009971319865390) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 1022418281623388198) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 114359142055956) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 425989) (lf 7231979464182001549372) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 1135032458745249844) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586579) (lf 5903624713299868942348) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 8191201127926667378710) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 14630838362) (lf 127558247841886) (lf 10268893333)) (node (lf 12416639129) (lf 125358956118106) (lf 12416639129) (lf 12416639129)) (node (lf 15101272277) (lf 8191020979543525720078) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 8560136011600552755226) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455625232) (lf 1026940570868416602) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926090784102505085681668) (lf 1044959917650018318) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564843680) (lf 8191327224318187470862) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195205) (lf 7305793446681575456800) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253511) (lf 3383707) (lf 7674692308155511570480) (lf 1253511)) (node (lf 12550758539) (lf 11677859886) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 1022424879901212728) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 6789122477532624715798) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 7516618759) (lf 1153035866433257532) (lf 14027071633)) (node (lf 12282388627) (lf 139650191573046) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 6125039685380314759180) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 15638143161) (lf 1153029266813255702) (lf 15638143161) (lf 15638143161))) (node (node (lf 12550627467) (lf 16912523388) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 139653412798566) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868826) (lf 7010456380421731205134) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227925) (lf 6125057710773940551712) (lf 3227925) (lf 3227925))) (node (node (lf 55528894341157) (lf 1035953267681312868) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 1022408384944848918) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132901) (lf 6051252713483388846100) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375445) (lf 17181179936) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1812045835) (lf 116557158711340) (lf 108863462883376) (lf 1812045835)) (node (lf 90673421238059478307602444) (lf 9372080992216517935150) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040730767) (lf 15235317828) (lf 16040730767) (lf 16040730767)) (node (lf 17114718439) (lf 7969732112650693017622) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 12483338298) (lf 17181425726) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 12483166266) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 7231916387398939181068) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 6125039693076896153626) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 846764701211852940) (lf 112159112429644) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216705591) (lf 981902374027870294) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 1153009475066789902) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 8560036935707285307424) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952419553286) (lf 426028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 1022425977399590938) (lf 4899528773) (lf 4899528773)) (node (lf 1071983720075411622) (lf 7674584206371291693076) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 7010609514903689986084) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p34504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aa61c58ac8a54f19e42f84747908a1d1c02d5277894a49dc02d52a59026212442a52a38526084a950c54900f149fe0a6927e9077214c41d86aea53f4a74502836f13fd4a761b8837315111d263a4805aa5374a5c08492998fde1d76426875ca52f10242995295a50a1d12949c76f037d4a465a88b3d0aea2cc28dec14502411e463d287908ea346f43a8528f87f612523cfc8490f3d4a36363928b909220f641e86ae8eb7212c3ad528996020dfc56e52878d9619e428f851d0ace0f8438d881f0be14a164268750a5070c148e35281829e49fe06e8078a4fb0144247527b88421b824dfc9bf137a01e23a4c749021220b43b052798806470e299805b23861fc293bc747108a1f6a3bac8450ee949d606a8078a4e707bc194527182a201e2937c24b06e20d22936c12f027a1412935d1530d82188437e470f8de61c3a934c34924c2155a933c32d064a03d40a18122a4cb1bdc342872aa4c70ecc1d684eca4171bd4343920aa4c31ed43dd8800a2ff1bd433f87268fef16848bf87f6861f1b54187470b8dee1c2a92fc6f30e15497606e81c48fd321243f4525b89861572413c6750aea1b34413525981c201e292bc7bb0f69208641b8820a3b31bc41bf91d8a4ab1bc416b837d0689217642e87ab0e2b1bb438a86a70689494e403859ea4a34604427524f8d2a0acc154524d897615a42a7524b8de2055c2b68552a493038425980770599491e8fc8650a48b214c40352438d9619e438951fb8c8e1adc2b1430f82360c3a405c80b23f549062188462a47f107c03c523d886a130c2b152018df2452c1b3914d05c20b8c900523ba386016a8a5c6f90c9e097412f914a8f4b21143d247a990061ea291cc4bb0a0948a629a9228a46f19d43a052358cea1c4a415c82b0c6547fe37c86bb05c20b8c8ff8564a4631be4918855ea4671be40b185610abe193c918c6bb06d11cf639e8850a3db1bbc214866323d948be12c8650a45b1be41ca86870e5548ae1ea84628e831bbc405874123f5485e90b87e8a453130428e52278d7613ba3a0c7f70e261d0434e884f0df9489642f87f6a3f71bbc2a985510c5247ea38cc6ed0e31488e1fc9148a4431b3c38b480b8dd6217443087410e7a213c3fc92208e7f1cfc40551c580b6471419d52218aa61544310869f0df9487e07a8128a43b19d48c7521b8a4e1412906c665241a1c4a164c4c5098e00b2162c2c900de0b12744c11b070e07dc744521984020ac290bc84910c5485621e84390059484e37686fd23be484637686cb0cf21c522fac5c50be9483e2e5868107f217fa383c6630d821c1a906d1df0e05482e1ca8726a4130e5c3935207846e08c42f352058b96173c1094827904e1c4a412c741104a18ca3ffc73f0ffd15062a08078a3df1be48f7520390a61fe2900c44123ff10fc01651fd886e10cc016517da2fa1fe240fc81f10c547ee3528712a3f317342e7802c8faf20dc3eb51f78d2a47d64288853106147ce8a7882ea3e310a437691eca3df0dd438751ed90c21cf43fc885d0e82213c37e869f0a9d47ae33a91e98dda1c528f3c66b0ca147962e486690bcd478e0ea82db0431478612c82aca3bf473442e481f9092207a8eec249056a0a2a8edc0d90595476616b8344a3af094416b834ca3ab12dc28147138dda1c4a8e9c54f089e47463fb885f0fa9473e3fb91cd90be213a3c6c8370f19472e1088683042947260768112a38f0ce402d91c58f4e470e416874883cf00f411881e6a3830c641a051bf809e08cc1498210a37b21343b640f181e603c435e51bb8a121af28dcd1b91f0208bc7c951b9845608b47d051b781fa13942ac84d2a34b17dc20c91a483cf07340f347ad86e21eb28d8d1b11f8e101c7e951b5a36a3f2c1ff8fc6a36b10142058fbe853b0a741af91b383a609828d8c40f08163f028d7c681235b10c432851a5809e46928d5c04f046a01e28d4c3990d0e0e6a8d3c17102ea379a8d2c21500560fea8d1cf910e423e528d0c5cb0dea1af23b9c84d0ee546660279198a33b08c48ce519f829a07128cec04f039a08528cdc0d901b63e2a67ec0d701ba33f28ccc215002a01e23e4c84b0f91465e2578078a32b1bac8c88553068e1fdc35091938e821c164278704a3231bac3d587b30e821cfc42787ff0aa2154c34f86210e09463e37686cf07161c6a8c6c42300f1462e41e88490f5d4626261916d8dee15fc8b6518780da152a8c2c4b70a4e140a8c1c6890929460642f87aaa2e345c42ce517f90be20128bec73d10c145ee37683830cfa094438c9165069145762e186c70cc245728bcc5270b3917962e485e4a2ef1bdc21a8562a2ab1bdc8aa51758de619b4387517382ae0d328b8d14f100945be37b84c90b1245b621d855ca2d71bdc2648589087615928b4c5c907aa17aa8b3c6c30cca0dcc37f5161886a11aa8adc6ed22cd1eb637691610e82213c8ad87ad0e7a21848b3c7170e321a7430e86fea2b70d1c350915aa2cb21848b1c8530f59458637687ab10ba0d1c3538716a2bf0b4c1a2515d83be176a8adc3490c461bfa8acc6ed0fee1fe43a0873d109e218437e861d0e25455e0ab82510aa21ab41a65155887613242b248278c6621844298826a2a71bbc25c854ea2a31bbc0ab8348a29f217c42e514d8ac61aec1b3514b8ac6133c268802ca293172c341820f0bfd451e03680730599) (ReplayFast.packedGroup 6 0x130429a84eca667129c998c431245719ac915532f8c76497a996c4a70862122a995c53f0dd14ca62148838a64f1a1c392532585a60d32991c5d5264313743f28816a63f198c37e531d8cd60f542f2531ba39e1c0298cc66924bd4c5e331930d262b473c37e531388761572988c73f0b394c3e336925ea61b12ec985c4290a9d4c1e34285870e494bd66bf81951ab14bb611591c6a5b308e40f652c78482186a953c4dd0fc21fea951c0f502414a562148552a51f148428d84cd02414a1e2be927f8992157293bc3bd0ba949be128834ca4d71a1439240ab81564932246c643091949a61d683faa4cf04e48e3524d8e6e1cea910c42922a5486636392c6a41b1bb49435209809249da8f8c031252947763789268904f1bb441351d38dde474a8abc38122ad02460258090a3af006494751c18dd648328dbd2d124cd469e375926a8e1b1bdc38651738cae47c28a6c6f92299457e378917290bf1bb498348538b8a4bd2426c6ed25d9212e37b92d890931bd490448478de2457a422c5c5254d210e02792a2908308fc93f483f8de249ba41cc6ef249920de0a191c0906b19dc8ee482d84ae4862415c37b23ad20a63769220904705b48d3481b8a1246da408c0d905990d2637883488bab170c2ea41078066041a2f8c5c50be1078e01a81e283c300d40f043c1806e0f021dfc037077d0f0e01b83c2813b00c404e409f8062027a050c0310141042e019810a815f010c05741fb808e07ea0fec04703f907e602381f8821b00cc08643c5806e0f120ffc04703fd0426019810887d301241f443eb80920faa1f3c04907cd0fb602483ec8e2f1bb438b45f38b8a17ca406c85310211d2e42f874a8fbb217c40d479b90be1e6a3b3c85f0ecd1f0e41687c28eff20b43bf4777905a1dda3aac82d0ea91f3641687dc8e73211439c47c1908a1f023bec8450ef91d7e422875e8f7721143e647a18f761e823c4c7bb0f110eae40683aa8fd720343f547e5901a1f923ecc80d0fb11dae406876a902720dc4154803906e20d23cbc8490f2d1f8642487e08f8f212440947b98f721f1a3fac7b90fe91f463dc87d08daf200c36b47d39006208a3c9c8030f251e0640187808ef3200c3bc47bf909a1efa39bc84b0e6d1ede42587b68ef7212c3bd46d7908e1b5a357c8430d5d1ef642086ae8e9b20fc357474b90721aba319c8290c6510be3e9842e87571ef41d5405b8e9a016a3a2c74b00b51d0e3a2805a8e771d0c02d400f8e76003a39cc739001d1ed63da87bb10d21c6a3fcc579070a055c1a386ad0dda0d2431886a70c561c6c43088530ff2155a1a2c6f106890d36378834c868f1bc41a3434b8de20d2a37ec6eb0df91c0e37587028e371bb438d45538dde154a2abc6ef0aad153e377854e8aa31bbc2a845558dde15522ebc5c30bad17662e185d88bb7170c2ed51bd809a46f2932c58d24c9478e02791e2a397013c8e552078b92481a8e4c03b2391487e026921e853b024c14e51a5846e46928cdc0d72335084602782108427013c1094215809e085210cc04f04310fee02883fa8e531bd439447278dea1c9a392c6f50e491cae37a872a842f013c10b45618dee15822afc6f70abd0da637c83688acb1bdc2b2455d8dee15722b1c6f70ac5496e37b925aa6131bcc38641d98b9e07621dbc5cd076d17fe2e585fe824701340914125809a0492094c04d0251049e0268126816f012c05b40a78072029a089c03b0225048602681208bcf17242f345e98b9217a22fec5cb0bf917ee2e585fa8bf3172c2fc41e5807a07920f6c03d03d907a601e81e883d700f40f543d9807e0f621ebc03f07ad0f7601f83dc87b700fc1ed43df807e0f7a1b0c6f906c10d8e37c836286cb1be41b243678df20d9a8b3c6eb22cd17ae2e485eaa47b1bdc91e52d3807a4b4a8fdc6f723f54816027920499f709bc1358cfaa60f0e342bd92ec8e6f1cdc0075277819a100493b4091816e023c0488650a60b2d8453082b514314c0e1fd85cd07661af2980c6bd01fe4bea97fc64904be097435e92fd8996133401652fb8c924bea94dc137006e4a6a97dc647012e47e297cd031209a0c1474852f78312060c04380a6a5eb19e42f952f384b20e4415652f18cc2077c13b52ef80a21482976c67b0d961c6a5c9c5c30b8a2e4a975c5450dc94b5619f92d4a5d30cfc08e8328a5cf047496d52e58a6e1b92971cfc30ba63db2947c025087a4a3a950c54725414b860a281430dc94b7e37086e302a20d0296ec43109214b6e29e8520a5b3130c35e52d7a5a20cb41929267023a4b5619e8078a5a7018400e81e8a5a30134027832ca59f3c24736819f1af14b362a186e08f571bac3d552cba29e203a922c5c50cf61b4c96545a38b4621469228850a59707dc2f9485d8dd62172964c135238d473601d803f23994b1e2e1880f0f2a175c17c8601065e1b8a382c6bf0cba1bac38252c58d7e197437fc6eb0dfd4b0e3cc8787906e1e1a8e6c53f09e91c063758700a2bf09448af485d8dfe473442e50bfa192174c85f51938aea1c4a3d5d1930f554b062358922a537136494d52bf8a161af295ec2e50d794aee17c8815902a20dc3cc483d909212d441e518ba3161aba95cc21d18914a5602d929501414ade032806905854ad64e492b3898613ca958d1d108914abe29c86e0a55b20dc40a520d8ad64832955c53f09e1)) (q (ReplayFast.packedGroup 6 0x18041598694a7571aeca6493ab06cd53c62539240901b203441854ef829e53b606f81c4a9d719ac231846b0bca036c30c861700f153a630185d4a9cf1b0c1b786fea3e747cc38954e582c648f2a71c49b0b3953860b184c922ed537e36086fca9bb534c0a28123237a536e286831f863e1af2a6cc4b301aa1252a6bd1af07f5535609294d381f203dc35e54d18d060aa2a67c027004603440a080b704120482a66c5ff0c3511b6236863b08c9532e16e8340a9930b8412e8366a98f041c19a87a90ec547de1ff83a3021247dc1df54c58bde07eaa61c023014d5306000809ea97f0c242f781fca35b0f6c1eb866b23591dee3bd81f9050202daa5ec0c3006201140738748a97718f43278468a9730534068923e8927108c259448d891a124aa5bc67f0e551d661df87b90eb149ee211927aa96b038425954b3a95a12caa58c43524b54b7634292dca49b18d43218468a3ef1ee43b2428d8cae47da129c4050e8d093e207869105160a34127825301824932a57c683041e17eaa56c45708be1942a55c227006a0114097923aa953015402b94a78f520cdaa52c4e50d79528e2188468a94320843a65477819e51daa4fc0fb0d7952760738108a9371d8c3d4833aa93307440f454978cd6179aa4ac06f0c35524e27b854aa9230c5435e432186421af23bac7750ea60272a47c0e9021152363ae8108a91701f405754898d720ca238ac6f1290e204c3d888650e29521e35186ab290b47a4a41d1650689520611c81e8a3ef47dc37e547fa42a5142a3ec0dd233d48fe01f923ea8f74a7c550947994320db45805477810a029aa3ac0b3073951ce264851ca1af134c35e4fa9a1c6435c2cc8fa8a8e34a942ea546f8d4e0d12a36c0bf017a3e2aa35c0cb018235aaa34c033006e00d46fe5467862e0a8c1cf5465881a3252a31c319024d183e3a287d30c1d51867c7908d0b364212a2fd2fd0a3949a62099268a8bb07240f0545b852e034c16154598df2506aa1fc2db287d137e25b84dea8af050409354558d02514e10685fea8a31a043284d71833e35c2a27c2d127c151361798ce2a8970b6c1935449845248eaa23c6c12679508616d83932842508aa22c2db07260d8aa21c5270b3d4ff632f93fca8831d543b0543f872250f612c8368a8770ecc269543988521142a1ad23b286950de55b8b8f03be28aaa1ac7f10a5d50ce97f8360a863083c196542f8cc61c0aa16c0f5024550ae35294298c52153aa13c7190e2e187434e86fca84b046c186542387261c9aa10c64506d145461289150a83f0dac380541d870a2bfaa0dc2db0d794e562929394a82320043ff925710ce5042a0cc68107f217e2a0bc1df0d8e175a414c38b10515056318834ca8270e3438b5411870a1c6438b862b0d4e0d32a06c38d2819503e1b78846a81b19f438c540b8d821c02424c6871091502616e8212a80f0e04128915ea80b055c1a5540383be0be250ec663143928be32e8665145d500625c8550a7ff14fc37053fd877a176a9fdc3570d794fe6214924aa7ef07dc18747a18f421aba9fac6fd23be1c5a9f9d2ff06cd4fc62538431274f1a049d353ef8cd617929f6c62d0a9d2dc63318b70a7d7021401653e98cca1bf29f3c67927c2218c8c74a778cfa29da9f2c2d10d864f8230fc61f0dfd4f8e09f8120943b199450e53e18b8a1b4c94553df86fa2c229eec25f06c94f6e30085faa7b3055c1a6863124954f5e125837124a94f5616b830ea7a7054c2a953d1a6ee14129e7c11b0daa486e25b921aa79b046c91c53cb82361b5491c53c985ae0d1a923c145024d059e30085e682cb059c0b2835f248d4f1e26084ee8f230f2427642c18f220b029e2c06d09654d4e9a9872a9b7f3bc40c98dbea787050409053c18eba1d0a9dfc66b07b54ef6360931f239e4882900c16324014eee0b19176a773092c169834aa76f1a2432853b586a60e6a9d9c36704b20e7a9d8c8610e7a1bf29d7c65d0d7e1bf29d6c25d2757097c164539789724e5a9d4c4350ab94e9e1fc848aa7371b0436685272736167a9d2c3bd08914e8e1d883d6a74319fc3925159a2b2153c31086290dfa477c389539f859e4e76364928aa72f1b0499b91590a9e21849cb5217a42e14129cdc807100a1cf48a793998dfa187438953978c521c4a9cac6010dc14d662e583f909824b9429b9358a727184490353838ffe1542903c5f90bfa18d43419207270608429c8c4c309d94e3e8ef86fea71b1a0c2fc538b83a207929c4c7e510b14e1e06a82aca70b19bc3285383839a179a9c0c2d326ff0dbc9be5311a62221629bec6ff24a20d1a9bdc3bd09ba11249bcc7d70fc54dde3f587bca6eb1304276537383163b42058c25b01620ab29b8c23704214dbe0a48340a6b31af428f80f726b14db6901854ea6d71b0498f5369877e4d9e3dc805aa6cb105c20c86e0a6c71cf43f353618cd60f442f2535f8dda0e14169871b107621829aec6690bc94a9e1de92a6a6b7023405b5359828604829abc2430c354d562939253a66e494a9a9c64506c94d468a3934f847e0d029a6c2ad055e095c10a534b8f261d129a4c25906c14d1e99f85528f6b0e143da87f8a68b0b4c1a353438c361b8215fc7450f260afa93bc65f24ed4a9e9539220a68321849019220a67f473c37f533d8cca1bfa99dc4c326730f542765337a4061cf48d3533587aa) (ReplayFast.packedGroup 6 0x52e612194b8a98b088ca62567d8ae620a22e3c73127fd0eae2e383aaac9f0364b3455eb8836593a09fc13f2bd5574e2d295d2a8bb0874a2e567b8292044aa45c0bb291551b6060946ca8d70334a3554638286518a50ec657143928be32b8a2e90a71b2c42948458d962112421c233108520ae378882a90370ec440d5679847e2042acdc0cf2b3559de399930eaceb010c6e2554b8826552aa8ac37f2a2a476204ad49f012a05a2b39c3932a194ec69d89532ace34e3ca99566fa4ae216c380566da4c20d2a30ec61d0c465212938c23f24e159ae1ec8025014d59a611c82cca37f0c5c8df566787ae525c1ed44e989d21af2b32c68926b5598e02281310e8d598631d8490acbf14e4290565d8d12123ab2dc22f027a1d1a1dfc0370f821d1c002c005077d5966179810c8ea31d440df5657854219428c6c2412319595604a80930ca1594e2378650aca3037c259564f88b6178c1ec564d81be0622b25c0db0311592633184290891591e0af815b23f10abe8fa8698854f0abc32282a6ac8b17143398824ac871844a5756418cd21c3ab1fc63d0e1d58f64348718ac7745fc30d53bfa77e11a2232c46508d219acaa55639a3f20eb435e82e1005958de42b92ad0bb558d616d9348ac6717342e483daac631954a74562f8992162c2ae562d8cae539aa4ec12b293958aeadb86bcac531464091562782860c640905625a4761fc42985623891a49a4b0284310d021242b10c3d72c0a0ebc245561fa50a57fab0ec5ad0389586e2d981c4ac33174c54d5617a91e0feaa4fc0fd293d585603e9614a2d319ac8b441ff851207fab0ac0bb013d584e0e481f8ac2300dc203923aac1f105c03c560d8b5e07120ffc5ef03fd5236179833a8a5f14bca4687eeac170e8c1f35609883e0f6ab03c41907f558161d6841307ad580e20e854aac03031c223809eabff01fc04f55fd8b1e570aafdc24300f157e6af98d8cabef130c2b155f5829e57ce06881c4abe308d41a055efa9a6048aaf6c76d037d57ae0768122abd30c4435e55e78986157a129c04904a55796009801b00f1578e0e882e4abc3004400c8078abbf01b4037831106815776a6995baabb70ebc1ec55d980920e8c9b455d7a4d2523e34085fa811704cca4740898112022c32855d58a22572aae9c421028a14442a54003806606fc3b6876f0eba1d1c0018108aba3032c0608d6cab9f08c4aa3474980661d22ae6c033026e10343a443e9874617bc1f455cb828a50b2ae4c47308fe1942ae3c4210b6212caae2c3ff07460f9c1df87bf0f95570e342872aab831234218848b249a566e344959aab7f163c91655bd8b1e49aa14dc3b107b909fe148829b0ca109d613a862304fd56ee0a28511024556e6a53874483fb011c20285ef0e8a1e040fe55b78a2a03e409155b581ea46f2ad9c22706020cd28c3c071230d56c601180b6ab5f08740e481e2ab5b090c11d85e6ab57130429b84f0a31b03848c64b4b9692180c5a555a9811a47e2ad3c04d009e5222ad2c0d305960a5c14a8324a50704e49415595a5522c0c1be8adea5530e149544c5dab2a30b462e82f71791568e05e8bb6ab432f0c09b8c1eab3f111c06380a0ab270bbc09a8106a573564c95c8c3897a304ec0998bd0ab3b033cacdc085016d56663d3833aab2f17242e79480ab2b56545e582ed1789565617782f3185d564e114822318515646ac887429747030c0658ba2ab231d74086556f882e55baac7c0e925355636648958b8d223152ac4ca9315360ef454855878b92173cab05585a3021e5260cc5d31831560e024804517cd560635b851f08ea1472abfc6b90b96173c10a8213072e0c9aabecc212af732442cd8c98aaf317242e7823d03d14c8e32f83bd264555de64084d9193d55d660c84d9183d55ce2b49571897615423e9c7d30e8955be2e585cd0a1e0feaab6c41b07b155ae61c8bd505e631a2ab4c41b07b51ee602d87b90789559e20d80db08ba12caab2c5c90b96018c030861a98bf30b42e98c5ea6974d2c15e5563882a1252ab0c23b03d1557e09982232979557636385d305f1326e6448c9b09fe2fc2aadc243068155662e485cb2aaf01d4039861aaaab200492b8346aaa705840ae802caaa3025407d8168aa9f18d431e82acaa9b0754172554b875a0f6aaa4c43b0921145e28b86bca39308d410a4321864204824a6c13f239121e6461887903be2532aa3c1cd03c928ee36186bf14755516170825d06c14dc62ff93710bf1550e2f5823d0bc9346668c900704da418a233c0d901c2119aaa0c0d708d154fe068935aaa7b10d42b051ff8d7647faa9dc4bb0aad54e61c9872aaa6f046c7795535877a541aa99c6cf23d154c611d81ecaa5f130435e552d8d9a12ec8ac552ba71e1c4aa94c1410245549e35d855922960da2a92c2d10daa1d2aa91c72d261d548624b848aaa3f215c4018692aa3b01b409051ff8aca11048ff551b8992146aa8cc3f90a35464e3669192a5271d1c94951af8b9646baa8bd14f2485545692b886923d1544e2be9154aa2315f49d4478f818a0af404e92850f1d543e8f4862b0689543616d8360aa171f1c2eb474d90261d32a84d2ad0ff9541e2ea84492a0b1f6440b55038b021c92a80c23d03d953fe20f83dea9fb1314370841f07b153ee30886e6a9f31ffc42c8702a9ef19d432c849b0d2553d61258344a9e7))) (q (q (ReplayFast.packedGroup 6 0x17c08957d387e60edabe8c24b2a294fb642a884f251648949f657cfa9a604a2a79c25729e55f362c5951aaf970fe4a8c95b50a455f261be82d70de212e40ab97070aae5f1e318862d2316457a8d3c855234d5c1e1be82d702ae5c1a139c26704e6204a8bed17d23255f1633a9192aeeb1bbc38988632eea2182be1c2d305f55f060ef94172f7f205417d558585a6092c0ef834b2b0a0beabdec38529e952161c1867d04a25212bddc4c928b15ee694587fb0a9d5ede32782acaf6b0d2cbd9d181101d5ec62c69748af2b0dc4bca94468e7312e4bc6442f8e7210babd7c16108821592bd6c6790be95eaeb1a954504255ea61b89446908f0dbc42357a78d0a1c9abd2d1cf28015e8e8c09404af43060c0c4808702d15e7e1c09686af3b28bc37e515187024542bcdc58b2df55e660e886bcae3f0b74b8f5797ac5e190cbbe5795a4a220fabc9c1c52e895e460b1916aa6e30fe43409370af1f3e1474981931b1d5e360ab857928221542bc5c7ff24415e26722913d09b2445abbad28b2cdf480c9f6462f8dda18baa87c575272d521e8fd97750ac51abe0b1953c8c5f18bc357928b24ae218ca87462f8c5e521a423d66f108d5e1e2bc9396ae57147429086b30d6e133426580512e555e161ba9174a45f1bd4343922eaf0710d4b1757818b1a5beabbfc58d24d55df62c58724aef70d643285779a44a1542bbbc43522ee47ecbbac4cf09a25caeb958650aee74984a0057719b563b2c0c98fb6aedf055cb6c576d8d0a54e2bb5c3752c695da60a781c4a6930e549a457678cfe17e2bb2c41d07bd20264018808aec719a42f55761807e00f42f5575f8c025062953c4b9254d5d7602e802caeb713448bb5759886a11a2babc7d708915d5608f84cd01fd12be23484af08d55d4e32386bcaea31044b12574f894e16eaba6c6810bf15d2e25b970eae9310ec2b051018d224402ba3c6012e8d53ce10594f2ae8f0cbc3735745807200ec0c05743881e1d1aba0c6890921509636a9424ae7f18041dc85e4ae7b1024b12417f877a05fab9dc04f00a217fab9cc6632e6f10a4227573582c6544ab99c1632db95cc607481068fb700cc01b84e287831f6c3e083c08fbb1f7434a570f8b8a5c3a007c781001d5a7e16e969eae5f10ec2bf8560ae5b00a401592bcae57096c12b802cadaf1b1432c96d724ed05fe2719439020202640bf5729877a1b142e184290cb24ab43eb881324ee1a2c22457278cc21752b92d50528715c8e26486bcae4300ac1e596a8ae3f0b7c01651978d1210ec2bf969b04ae465ab8ec5552e3718c41a457198d1210ec32857178d12122ab8ac0d92d695c4e4068692acdb59b4b6c5711a8ee0602b87c6d125154f6e3c6880305161a540f793daae1b19fc2fd570b8d0a5b8ab84c0ef02255c1e37887fb10024a2c92b862f06995c1608a8328ae07161cae157019fc235f40d68e70adc710c4b7156ff89165bf6236841308c95bee34383970e555be60f785faadef066c6c744af895e0f6ab7ac4a729455bce0148168ade3527c0b456efa15e111c68856ed81b2029ab75cf911e02068c72e42c3847e0b0ab74cd73035a39926bbce6b035a35dab73cd6f1cc206b47d656e581ea589a6d1cd791cda06b47ed4d499b463afc0cd8d489b47065c0c98da2adc7129c24856e1872a5b7e12c8364adbb157c2b086bb0c9e0d9ab6dc45908c21942a1ec39528795b4e36283bd2da65b6625c84290aa95b5e4068694adab1d2c40756d3aa12176ab68c6350c86118ab67c41d07b55b3633694f0ac7f58fc1b356cb8cee1a52b64c6110bf55b1e0c480d925ed36866d08fab03263af2b1ac3912c695abeb5496af07ad0ebe1d783d6a7674ecc1b156c58c224e4cb61c5e70bd2104c1d6866b07ad5b060a58112ad7f01441fb802cad7b08d410956bb8c861592b5cc1e705520ac411c96aa8fbb1f7441756b78d120aa2b5ac2410599465e8cb855cad6712e42aa56b181c20b321dac3b509a548c6918864f0ac15abeb548077083e07942f356ad8cb609eab55c0d305995aa62f5954303c95a9e8468e1509b241e29b6d193097615d49b68860ad4b4ab440185d704d61a52b51c143024553ce34182a929e617eab50c2d702ae12ec8c593c8a64f1614993569f84ae08240ec569d8cba1afc2eb416588760592b4dd6972aa6157c2b084d1088200b2b4cc20d03b15a5e267843f0ab95a5601583b32d01465e35b8650896312c48cb52558dfe494492a569384924bc2b39d4230c8a59cab48c7310e4d493e34194af041e180492751dd8af2055c38c87170c5618a435291dcad1f1bfc8ef8828ad1b459c8ef940caa231324a88534788524d1ab45c37304920ad48b392f12d131e2442d538fa71e47a2b43d4e724a2503ab42c603248953d6169836d29e9000e0998002a967036ca59547f8b9651fa9f9c6f927e550ce37c943282cb1be40b2520d8b8a483204ac64b01294ec632b93b0ace3195cb38452f826e14baaecc3ff2bb107f611181fcad07172c35e54fd89ca53f2a63c135298d4f9e37693e6a5ff1be497f530380a24c0a8e9c42923a5455e3789156aa2b1b3ca8a565b8822596aad9c12d2b6507fe11181fea97b04b4a5e54bf844652faa43c625290d4d562b493548f6b15e43da52a78d8a4a9ab40c67f26e154ce33a9532acb304d4b2c43e988160fa2b3fc1330211) (ReplayFast.packedGroup 6 0x63e63018b5e98b71a4462d58f78b92173c0f558f58dc61b9c29c8734ab1b563465158f3986e174c63f58f18c8e1adc2e486370b9a106c20e846909de0f72b3fc0072cfd56a607a95a8b1df109430d58ed85de0bcc80258eb8b926382161c0dd058549d62109274b1d315448e7940ab1cf295c15a8a0eb1cb3f7c89a85992281638e7ef913d0b3644d2b30c6352cc163862609458b1bf14dc37058dd8ada154ac6dd71f0d79540e3989502b1b3129c24658d789924ea2429c43b10a56356342843109296056c0a98d3a4061cf4c68d30b0d3e4c7ac67c32b05c9633633f973a8217105c210848a801704d419d87a30eba1dcc085800b03c5632e21d925aaf9701340288522af7745ac26497bb2f956326253846cb18f0b7435e58c395fe630c2b898c582c645ac59b58c3b0622d32937c38528264594937492b925624bc03c565388ee594a9f1c0ed27c5583e028960eb18310c41e497d2b17f1324be5571ba19638bc26c90e0a3b321848b188630f2e21943c392ad0cc2092c169836d0d8e077ca0b91d904ee0be4c4482fb0bb6102c11692c8a32b5c6c8ca58bd894e16e2c5dc36f23b962e609c9292afef1b34bfb58b7895616ea9eac37d27a94f7605b935b27b962d6261981890a71a1424a434d8aea12ecbfb9415069a2184315871a903f484440f8852b16710541fd58b18d9a15ec38d57538d421bfa2b2c6f72ea61592317c4b70d9a18bac57c6cb0e3562062ac8724a73b12e49ce5483814611aa3d5c7ab0695114e12898808897114c310844aa3d34ab4a0b485d90ba47a43509482a3d347a434e885cb15b195c37f58ab85c209741b44da79d86064c6d358a9879a13cac53c70902ce1a52c52c6cb2a55628e1e696a8b143021c01657238dee5c8ac4fc10105f53ac68a4820f090e0a9a6cecd9d1d62064c7d1589d82ae50143568550b13712ec0ab8556b1330dc441f92512589625e7ef87211fb562562c1851ab1271974a3893aeb117622c93b589190aa4daac47c38307122b229c7c38506e24e3ac46c38b15a5622e952936ab11309f40628276a26f44dc2d080c9018609ea89bc0cd018e09ea53cca790b6216cc7f14a79a26e16d47e84a6b94d64fc453c588787e6122a533c6750cfa299ac42c5732819620e8ef871889bf149c26f588187020d22133c63104cd61fe1c28348b0fb5fbc1fc93a728aa047c90a546f8e321c5c315946eaf931b54be4460d896e1832c3dc4b9077a138a85fd0bf1ffd183629384dc88a310a425c865f077a1bb42e1986b24424a9c3fe87fb255a1f5c40987e124ee1144224867909c608a420780c7026e1832b92c3bd2e4a4ff23bbc7770f4d462e37682d723164762c3cc3bd22254ac632a83bd0852488424d92b0aa1f1b34a8758778cea1c62c3ac85128854f4625b85270de20b5c08d86d527a14c362bb930caf4b5e94a6f58738c06604a0bfc4b902fd61c632b94deb0df537c2b697a48fa714fc372426784ce1142306c7d30c1961b624d9170b0d74884a8493fcb0d306646e258678d0a122ac32c6750af61b3438958638916618620b83faa88715c4a215805abce496c0b99804b0bf201c361873d263d617623e8da0a62b198c352869d262a4c2ab78d6552de1616e06e82ccb0b35104a4e585784de34d2c2ac08d02d1614e08884f4abf7108cafd4dc99b92064c77d58518e5a49aac27c56f309b1b3491a584b8c02505ac24c2572e314e5e2b59396b08f0b44364883ab08b15acc21c71930834cdc43041d383a60ca2c1fc36b22e960f626085370a3960eea698120b073107401f804b01a649c2c1bc50d0d7960d629b84ecb06749dc1de9724b063058cb9757dba2ce0dcc0ef97db10a960be2bb9316b05b2d7ca0c8b3aa76f09649db569dad3a4a949d7582b87720404279582981ce1d22c13c429102560968f295cf0bf547761c291dcae4319acb90552d8ad654b2bf8c5832fe15f8637b97e0a7fb1b149fe57ad8d965eb293bc6c524ed5a6616e9698a82f1984a0b54b9809652e2ab0c1d12ac1608e1ba8163300a4532127c677049d58e60289638a5771984a0b81df257560860998748b03f18d439245858b0a1c92778c5711de15f7633297dcb03b1c8477847298e4a46a4394581b84ae0e62c0cc58d26254de69bc8450b02f19a4bb05815900e1672c09c6730d2560463d7834ab01f0ee4300935cb01b294415a8a08b0172a7c51c82b513fd6026349844f045a1e3aba7c5832e9d601e92d98058c761c3ac01c43b0ac560061d683d8a82b458c9019414ae7f126c32c8698943f19d434945418cb2287a226c6932e7e11321e9c4f309de0f4c2a05415a82a155abffc3d909e5190e321846aaffb1bc4125865b10255fee20e84f2a6834d0438d57f9877213ca8eec7f922ca4772bfbd25710d21ecc3ff84bb0aea1c6c3148556afeb193c15557f38ad64c2abf8c4c10a6a5462bf7c3f90a4554561259514a65f4cbc2b057ed8afe16faa8ac6752a295fae07796c0a9431714a509244a7e3160c9f857e9814610dc234464d8c9a0ab2bf3c66b23fa00b41e58462afcb0b3c1a657198dee5c6230ec61d271d5f8e12897deafc3172cb9157d580365f5207bc0f702515f7e3d58344afbb0dc43d593d6af9315dcbe456718cea59c2b7cc67f2df15d6e094921f2eb55f6e3cb82f8ad7f5afc2ff57d9a7da5f5e32b86fcafab)) (q (ReplayFast.packedGroup 6 0x13bc1e7994928ee06141b586ff0d862a6a257c03f0c8e1adc32486b90b9218dc2e785cd07ba12bcbf4802d2aca643cb23836902fa20dc07f55658b9228bc94f86ff0d822c92519cc7f009600fc962836b321e4a7a512c0af037216ec2b386e1248621949568733144a2a84363915d2c6228ca512c733144955063909702995b01dc0308a22993701240208bb50826288a632c13b187b04e46324c2d8826123a613c22925252f3601a803117312f160c680ae9783086c90292b895cf032cad14a8b806600d45e24a23807e1adc2e486370b9a58cc1ec84ef2fd2043c8fc47bb809600fc35b85c90c6e172c2e6841324d2552c24383d90a3a13bcbf49958815f31fc5e08c210f7602bc0258a2302f200fcc878a8b253e31c2545c6370e1e328c5128b610b96180c5ae4a258b922d5a511c1ff01a218fc32386b70b922b9c27796332a96106cb06848a83ff034451140af98422f040578c7f144a65b454585b70b5e07fcc6c4a8b944a2a2c573c6b700ea053cc994a8b838a17242e6807119592896b2d841b2c662f34c8647bb984231fc2e485cd2c121eec51295653219289663f8bc10db265923ddcbc1184203443dd8a23829e16d40e247bb98fe30843dd8c21178231fc20f874f0b9217341ec86db2c12180435b85cb08ba11e430d847d046e08f436c851b09de04fcca48c9b184e288c59c8c2d0d720ca42e48a2515ce646461e4a258c921ae435f97270f8e2154962916706d60dc41b38a8a9447288ccb48a24984f05e48ba4bc1815e2f046134cadaa820f6262dcc5b19595506323863701be55025e0cc7f1782053cb1380df2c35589e31b991132da191c23480d7029e63f429f81c4a973035c0e24bc198fe1b8437294b917811eee20f86470d6e172431b85cd0f752f360258bba8f7758cc1ec84ef02ee11a2057c0af184231fc2e485cd2cc6106c22e963307b2110c3dd8ba109aa037c05486b7179a2f9c0268141321a589a5e6d6150ea61d7c0cf949d17fe05ac5e647bb8b92173420d83d92c66117406f80a9007e129c3dd80510d6e1ae435892fb021e13bcc899300acc731fc054965b015218fc323848f03ff18fc32386b70b92552c248956f09dd02be63f996f03fe02bab2dc17731e107fe0ff864707c218fc054848e98231adc27741ff8d6e106c06f9633182207fc2774c118b92173420d83d908ba037c0a386371821589eb0d84ee982f04acc144c11adea07125e1c14103891eee35b81c502d6053c277477d8c7e191c247474f8b92172c96341ff8b665da2057c5c90b96173460e841b08ba58cc1ec8b97088600c403e80bb013e1d4c3a7875b015e0a040ff990118220a149638c1283ff1d7c3dd84d50086309420281ff183e64445e1949d17b61df460a8135045e1d1a3bec77d06370c6cc96477d984a10141f0993518220fb414484f728c6305a0ffc4050efa010c35b85252cb613bc60a9587181a08a4b318bdb01da4f8cb1382fd0636305c0ff8c10b2e7326427f8beeb2e30dc437f44e3896e138acb7c64707c218fc0548497091d65b635b85c90b9a0f741ec841d09dd63c632385c90c6e173423483dd07b2018cc78990d821e6432cb5ccad18b6325a22ec5c90b9a106c22e59698d7e624a64dcc9b32d213e427e8be6b2d332142808becb2cf0504a1658a1809a03d4c5059658d6e17242e684ef2c11658e323863f0921658620b9912b2bf1adccaec04d00a2147acadc2370dc54fae02593eab2b303b48fc477f825e0c140fc83390efe1e9aca4c04b329162ce2e585cd316562862e785cd00726282cabc233052a4812a46c76f0f4a04d4113948caa0f197ca835955845a094aca9c29726b5653632386373299654623e82b0b29f011c11187428eef0cdc3bb81e0b29b118ca3b41f984420c140fc594b967e077c507590d80766432ca2c94b282e21da5d6d94b031606345d64c3db28a30f2ca5cbdb033e2ec2ca4c03b0b9e173404680ef0059651e03f878eafbf092cbef5945860a2f82b5ad8ff2d69640e2e785c903d6640c61b59438b96173cca0c2370429640e551990316b164fe5ef8bf30bde2f9ac9ec07500ee0d02c9dd8fb16c564e60bc84eeb26b64d460d54658e6a329264ecc9d0822103c6474c9da8ca3272c9bc40508063272c9acc110bde3092625cc4b195964ce2779632b263173c2e481e8b25f197435f9637275d64b62e585cf2391312e62585ef191955d611f96b0990355d45e14c3b995a32042e98c3ab2573064612590f8c921ae4c87437b96060dec56f59298b92172c9ab5927a82e5ecebd994f4aaef55dc5eb575d972e304c1368c0c97ef173c2e680652eb92f6614281b6975f2f645d7819317ed6496a0b87c710aa459ac91d29f16c96486037991f80e60712c8ec14f0dc9646e62a9919986e09b45d34c2d989a30b41368b9eb22f089c1158c2ab22b16cca77445d88ba0f62c89c5cb0b9a144c1fd4c419852174c620591189d663f2c87d64706cd210e35c85cb0b9e0c9c421948898333064606590d82ee05ac97d54c785e6531a2f9c6d10be54c5e2b49316a907191c31b9482b2171094a6651fb8b9e17348fd59098c6e497ac83c0cf00f16416169836f05f1562eac58ca2b207077c50d5901846e4812c7fc5c90b9652560389494a8bb0cdc3bb945ca3f7554c8fd58fd883a58cac7cd8f916b163ee53182b51435) (q (ReplayFast.packedGroup 6 0x31fc22e8003015e2ddc099803304a602c43b68761192231545f78599008a3284652956f190e100491d822d0456328c36d8c668edb2ddc63f80b131fa1354a4e8bee800702bc5bb81330066094c63f80b1322265b422198fd09aa000c22e8bbf17222a2c5cf876d0ede06fc5ce995517412e7e0578c7f000611741298bbf17792e460578c7f000611741298bbf16ee04cc5d98b912bda02bc63f80b13222094c5df8b77026665b422198fd09aa1d740df810d173e0bccabc8b98972302bc63f80b13222000c22e8253177e2ddc099996d088663f426a8b90976702bc63f80b13222000c22e8253177e2ddc099996d088663f426a86df17232eacaf681bfa50a1d74b3f809e8213086c63f80b131fa08ac10f8c69187e63fc0278545247d000e0df8ca31722094c0848003045e08b46264109881e10145e68c830ede01440844003976631fc0588b7731fa135400180ae972302c436e8c970b9631fc05898fd0a6e49a431b86dd0a7e054412981bf322265b43238469083a00fc62d8b91014a46ac62541bf81621b7c5d98c7f016263f420e85c90b96186c29b821b047a49a461380af16ee04cc63f80b131fa13540df80030eda10043ae8bf2984f2ddc6318c33291a2f325f9cb7718fe02c4c7e84d5186259646304bcd976602bc5decb77026606fa084c75f0c6e31fc058991132da191c23480af16ee04ccc7e84d5007e18fcab78491010a47e40728108951731fc05898fd0b9614dc934433581620cd45da956f17790cd623c847d1911094e19a8c7f01626444cb6844331fa13540578b77174e030c5e68c8704a62a2c6024bcd98fe02c419a8637322265b43238469083a11e4ab79913177632840d68bee84a702bc63f80b1066a2e9c061841d322265b43a78ca316ee04cc019844331fa13542028bcd177658543a992850ebe094cca7949d045e311c5f7831b18cd2f3663f80b1083a0cd43a78ca3174e2ddcc7e84d5015e00fc02599572b52311caaf8bee978b030c545c08b288257fa19acc7f016264445e9833502ea02bc5458bbb031a3012545c0af02660cd40ba80d918fe117405898fd09aa1074c88803f0d6e1ae4025808532ae47e407280ff028a644c03c8a25190e086c1208bc50e9210042028c94866b036463f845d0162107401f863f0c8e0cd4c1c927d24e10cd60578b77026631fc05899110b9e1724a408a8b31fa135462e810d0ec20cd45e28bcd0b3230dc6338ca1044e55bc643804917db100491d4bcd98fe11746484bc598fe2ee622e8bb3815e032c648433598fe02c4c7e84d516ee02bc09985cf0b925204c888c5d021a1d8c3d480d908ba2ecc02b80cb15ce318c0429957066a311417f80b7052e31d25d9cc7f016263f426a8b77015e04cc2e785c92902644462e8b79821a1d74af64b7798fe02c4c888bd296eb17242e781e9185528ce06999528f4b587c3a1479381d21d223abc5c90b96186a109c63f0c92172c2e78235042608548d5831701c24e1a1e7c5c90b962ddc5ba860316f10af636397c0816331fc2e485cb0162107c15e845d195a186a15ec0b118fe107c3a78c55174e02bc0588c7f083e17242e683d90e9e2efc35b960909de043c2218111007e173c51982bd009a0484016807b013e1d4c3d2875718ca0f3a3abc41f32510f3e17e833918cd0af663f80b1083e17242e683d92af218dc323846914662e9c057874f177e110c2e59581144649a41e78bed186a09b405087570f260af40c9818b050263fc5dc935b180528ce2e485cb0436186a1e7c3cf04da30da1e7d58323e2100c64340b198fe0f3c35b841b2c6613bc08780b114662f1463f803f009a106c35b963309de117497d8479027e11f428d4a3398fe0f3c20d96330d6e13bc08785cd007e02c402685c907b2044422e80a925f64a8c254807914665b943734a3398fe00fc51982350dcd28ce35c92d6816331fc1e7841b2c661adc277810f022217242e78bb303d602bc2e58c7f2b0249a45198a232b0611745d38c7f08ba2f3405780bd0b92173420d83d9088600fc31f85cb0b9e58543a9874704364ae45e0804f042a00b403c80e10162064cc8b831717c52ece63f83cf083658cc35b84ef021e04445d94bc5b2922eea5d9cc7f08ba172cac0926914662e9c5dd80af018600c42e58c7f0836560493495830b9217341ec844308ba00fc2e7804b01aa00b403c807b04362eca5dfc0c901862e725d9ca230e864a1404f8ba6946764dc64284111915288e09d812d17d90f3e0578c7f2af632746569931079e2b9c5df8a2317722ecc64d8a32944702bc63f83cf0c7e191c5e2813b025a2fb40268a22978b02bc63f8cad32620f3c5738c9d0c7e191c5e28bf32572013c5114bf398fe32b4c988bf3008602bcabd929297e700d45458bcd02e22fe25dfc0af079e1b9c5df8bc51812064c0cc8bf32dca31ea519c13b006a309a511cc2d14452896024804718850f3e0578c7f009655ec1e78a2300e232b4c9882cd0b92324461b958b286d1eeecb98c86895f18fc323848a879f02bc37081b90b760f3caa09902879f1b8439985cb079e2d741e785c90b962d4c63f804b144601c465687bb059a64c435f80af2af6624c6488c99190e30dc62a958b027600d41149208879f02bc0dc85bb0ace1b9c92188610e7a28945198c7f195a012c51180af03721adc2e48a2f095e) (ReplayFast.packedGroup 6 0xb6c911820f236d2feeaae915c97f31a9491a4bf38936547a5f8c039007e19b45f5c43108d52f9e2e1928c97bb12ec9bb93ca978b09bc7f74017802e2f144b347f78fee4ca25e7c6530cba195cbb089e0979b195c3814bc580ce019401d80390026004401f8bc5179a164c4af81c5030206242798375098605a25e2cbc5179b47344a14bc58b2600ec01f806700ca00e40098011038a06045e292b302d12f1601c803b0b26019c03281c503120604375803f09ea004c1ca920b245a058c1ab88c10ace56ecad586dd127621dc36184f3064e24cc8b384b511d21b5416893ec977f126cc0a4bbda49618c4c4e4bb98cc64d1a0d3c1a7033e39ba5dbcd7b0346350a5d9cf6305ee3e5a5d8c37703112eae35d84f2975305a4ba249c9807e00ec959491b9e0a35c473141258452102ca5e401792ce2e5400b81250b1a48b447f41258d0e005c48d89c92f021634a81834300ce01940e2806b024a019c009812100ca00f401f84c928e64ea436c95c70bd213249d4803f12ae248c4a5849b077a3f0476a8b9b832e44324e4c6872a06250a48dc34300ce1a1c00b950300d62124bbe81258a96049200bc06700ca004c0088b9b241605a400b85932f25136eaaa8550802f2e6c9058849002e1b044a19327127623a447f97c91265005e5cd80130022482c0b4806700ca5e4c00980111736482c0b480671092048437a803b002e00fc99384d3175223e448d89b11392055cbe4811b1c9a136c6e54ba980260054c8492bc97371cc44a189570e5a019c0328731038a24ec4af856d0cae5e940a99744824b019c009812511fe23a44998b9b12852e8e24d90129743199437584292e720994b224b9f827238825cdc11b007600fc2b8852717d6375c76b84db27a12e66c0b894a972b01ac033806900ca24aa5c8c6010bd2263a5c3d19905512dde33297de96eb170c412878325e12b9e362932293bb0ef40ef9014939752bc10786df065526de399925e930f0b4c364866326fd24364db807913962b9c21d928716ea272c4db8079130e24344ee4b75936e01e44e58ae716ee159cb7d89850af62dd44b84b77807200fcc64490d8af610ec57385670ac260c40a9890d070a220cbca89b1302e269c1de88cd2f6645725bac9cb087626dc03c928715cd2da61de915c95cf2b9c4ee4987939626dc03c85672df610ec4c3925b1339261e4e589b700f2261c573c57b0ae645bc4d149878ace5bec4db8079139610ec8c4899d0af64a1c4c34a838cae484a30ec38505a60dbc30e49dd8ace5bec4b349cb936e01e42b396fb127615e44b349b78ace5bec026804b00a22a0c8c1843b139615dc2b689b72cbe2772545c04f009a1aec1964a8380a2012c2b3918308762a0c2b38051009a15e42b9965f13752a0e2bd857913410f9e1d1805b2bb21f4426a949307cd17de11b84190bee186a421c41330011f3e531876f870a29223b6c665271d1b4e2c795188a5b0bcc71845238da65282278c65f2a6901565f78055016213c40bb8c2089e3015405884f102da3082278c6b70d7203fc02a84f1033e3012278cbbb079f00e42e785cd27d501565d380c518aa0f3caba8054879f015412983cf0dcd01561e78055174e031405d80c7016202e400183b90d6e30745f48bb718a2323ccab8c45233e318c4218305038a051c2788bcf2b2e136461982f315050f3e5d380c7079e02c460e814f018a314402a925c879f02e402a9769079d0fa600183b90ba6310462f830517b90f3e5d380c5017602c45d88c1308fa11e4058825332ae64d46128c1b17b6000c1dc86b70b92172c61185230a022e1cacb8c1880ab2e9c0588055079e16cc61043cf818e02c460e85b5192d015635b80550b06147202acba7079e0fa42968c9900aa2fba296c00307720fae323863708d501562c980c5017602c402a8059000617242e5876d1762304c60d825332ae0e8c27f993507d62da45c387c9077a1fb4296476d8b6e32921f4cba7018e32421e7cba70176031c00183b90d6e172c2e698b32c0e2fa45db8c8f192a121c64984fd03463004ca484f1179e13641e7410989fa14ba058c109018602c405e8b9532ae2e6c5d18253175611e45d085ef000617242e595971732174c5a9410982122b9c00183b93299042605e8bbb021211f4c508bef032e3282084c0850162094c23e810907d2064460443e98b9e02c42e49481010a11f423c810901720644cab80030c7e192435c85cb17f62fe45ff83e903921db42f787cf0e560da45fe8afd0f02640c1c194c48edb0a5c05b4109816202e40848c0684a7108c3a74109831e02dc14b8c788163032462a40af821e13ca001cc7f015e094c0018bb9177d000e63f80b1015e63f426a991132da110c5bb8003174e2f14602803f02122fbc02695d52b520cd6650819b1775042663f80b10eda328c0848003174e2ddcc7e84d5015e52f40cb840506691db6058845d8db23292084c0b104a6315422e81090dbe328a22ec21b045a08a45ba433580062ddc63f80b1322265b422198fd09aa02bc19a8bc5175255bc5d04335815e31fc0589911000618dccb6864708d20cd40c98c7f0162107422e8c8932262fc222ed56f17ce57545ff400398fe02c4c7e84d516ee02bc22e8003314230140458761083a644c6438049028a01340998033007e3244200818d24762eec10d99068007))))) (q (q (q (ReplayFast.packedGroup 6 0x497a465c6c7280522e6456872d302e005c034806b25be0e64b1d452d8a5a427417b8e24915b22144b34895910a005c46588b913de2e64b3b91cd115a019401f8069112a0b1c15a907891971ccc98348c7abd24b7a456c885130a0ef44ce48898ba63f92442c8ed110a22b44ab867d0dda21dc12482b51286605c4a58957002e019403482cb007a01ac46081df1fe622248ba89230966126c7f5488986d61c2444448adb02e252c4ab801700ca01a41658067007e01ac8e696770e6624ac49183bd20fa229615a887691431ccc984489f85a65212444d817002e00e401e803f256e23044a5866103be2dd46798fe9084e11149604885910a257a296c2ed0a592216476888912ae19d443b82b50cae00e401f846d092e1a644428830911323b41c689231112019c032806900d6227c430873d26d624aa44fc95730ee47ac90886cd126622842b388890af2227c4c988a51315227e44f89c128321804308988b1379227e44f84c9115a45b44e948ad914222962e597ba9143005c44d89570cae22841c188f091432284444890926d6213c8c088ee9143255c32b890507065a1c463489f92ae19d4444889f0cae00f401f886510c2200c39e987112da126c6198b910d25227e44489570cae19d400b984f310a227c45088a509364dac42b88030d26180400b85732486506445648a9893644d2444c889007600fc27a8525239a255cad584f3098630b4454984d13462efc4cf48a990ce47b439f94e3137122268e6803b007e22244bb95ab09e625c426189752a5a1b0c4634889a39a00ec01f88890ace52c4ad58c2c911300fc01c846d092e00f48b489570cae00ecad588a9143e180444448a9906220bc39e914f275e232a444c03f007613cc26191cd2b56255c01c846d086211ac31a803d22d223d444486bf0c0623e42fc8475204d2226032801700d20b1c01e88a911120ad47f648f580ca255c00b8069058e00e447a88f71152222415a8d0491ef255c01c803f0d7e180c2e988f91a4a11d42fc48f592ae1bec38888f50d7e180c2e988f90bf211d447b48f993a626aca9689c091ef00fc39a911891eb255c33a89cd134e26f444486cd04e24702478d687118121761b8885c91df23fc4608383281d23b600b889a91bb0b445f348d58d82198c99f9220919f477cbeb48cd8cea0e2c9d8488d877a220a43fd181229e15cc1c2946e8f7b1b3c43f40178f7a005c0338065007a00fc034806b11821b2443b888d1296605c2f485eb0c22257c4ab82cd0c6a18f4329895106e619d43658a832a560de44868b86911b21dc0ef88cd12be233c336888c919f1ef4032803d007e01ac49183bd20321ccc4a184b31746255a466c87703be17442e187bd002e019c032806900d60dcc962885710aa213c9568797229e65148ae8601119a23a448694af17fd233636486ed0d9e0b443a584d705f522360ef8017180e59dc49d89430ad600e401e803f08da11ac23890269107459c952915c90ff092c8c5487d8d8a11423dec87d0f7a21fc4af803f007656ac466888d0cae220c381836b2c6a4a7a441c06900ce0194035890d002e213c8a78957309a220a466c03f007656ac034806700ca01ac4868017119a23e492189ab309a279a466c66500d2019c032806b121a005cb2194af0c02233443288610e7a459c46e88d50cea1afcb5292c4919b232cc9288dd309a2332465c9e1309a269a43fc7bd10fa01a4033806500d6243400b88cb133221fc8b38857109e4ab48a792431326590ca57984b131d1ef643e88ed172a170c00b803b007e56ac4e48bf1239a1ef44bb8971118e25d436388cf309e25fa467c4bb002e1b3446386ed10c64a2c169976b12091ef68e68bf1007e00ecad58065007a01ac3de89a3119a26b4259849b203e077c44147bda39a27242e180170f7a233c4dc86c711de19d44eb48ef8976233c00b86cd00d2019c032806b121a1bb4389886325160b4cbb5890e8f7b005c366865f139201a4033806500d624343de88ef0e26219440189c509361a4c3008603295e2702477c0170cea27123dec0170d9a170c034806700ca01ac48686ed097610a4985936d0ffe19d433c88670e2e0de446e89e70d8e2ff43de82d3122d23b6c0b801700ce019401d803f00d201ac4c795ab13922fc44d389bf12f610a49b6867513c121f64788b9511da2e6443e48ed807e00ecad58017007a23d4477916911da23dc33a8c01184521f65ca88f112ae26c443e894a9363005c367895f11f20e2c8f548f990c2221639e8c1a90fb005c33a803f007656ac01e9169110621f460089c9110923ce0228c1691e3019c032806900d623c48e6892a91e3309c00b803b007e2e54ad589b111de23cc366856f09e612d426188f111ee30944309203261623b45f888f90d7e45624d8c943002e00fc01d8573186a218c43087e924064ebc4d88bf1139213cc49d84b52616248a4d8c03b007e4ad401f803b2b5626c400b86cf007600fc27a8525279930d600b8573002e1b3c91a895698671afc98f4c27972a473400b8c270d9e00fc01d95ab109e453c4ab86750e264acc616cc2d134615ac4cf4c2d8ade15d44dc4c27807e00ecad5884f229e005c47788f7184b19d48c98c23939223c260dd1671181306633a86572a553026367918a980f19b401c803f22c13006214936c97ff490c4a84bfda87e) (ReplayFast.packedGroup 6 0x1cf443891632bee054c0b18903070a258c387836b068e45ec169889690e361c432b931f0dfe0dac49386570d96118c1dc94e910e222043b6890b1117058c8a6487192ce48f40b1888b0eda244a437c051009612340f985910876123c3408952815725ac0f98051009612342c8843b091e1a04322965d12f6159c34e86a101562754457923510c2219c39e873f10de27a4387836b290a608c57e486fb0e21afc163899513be259c4be40ab92d607cc028804b091a164421d848f0c8a59744bd80ab114e21bc4ed86c311a521be350869d0e1e0daca428279b0462442055c69d12d607cc028804b091a159c91a88670e7e02ac13c82c712e509e634e8051009612342b3896b246a218439e81f30b2223ac4d998710d7e26244b389a881570144025848d0ace25ac0f985910876123c322965d12f609e434e923510ce1cfc05586c311920b1e24d897481571a7491a886122c602ac45b98231132225cbde887081571a7435080ab0e1e608c1b59485120502ae4c1886f093602aa13cc69d00a2012c246856712d648d443288030f0e07cc2c8843b091e19c4b2e897b08d2026447582c7116e224c32d8249056a09e434a81db0c02180c2f389e4858f1a742b3923510c21cf443298710d7e228cafb82c691471a8434e856702a615640b188ab245625b493788a291571a8434e88ab24de244a475c051009612340f98591087625ec234896b091e19c4b2e917506d65e140ba839d0ac62a2c481887b2fa223aa0f9c1f322de24fa0f9c1f3022e45bc00d801912be05a402f805d00360714089898592fe06024afc1f3022e251c4b5804b00a225ec02f805d23de26140e2895e930b25bc4c293971305261602786cb241e25f24afc05d0032029c0258051091a159c02f801b12be044c0c4495f86d60dd449788d512c5247677b8dc503263f7a48acef7033e3712471c18d1aa521ce0c58ef686cf055ca08924a83eb0dac8ee41f3822e01440258431091e1a04338864512f611a404c965d08c645bc4b586ed091a159c00f806307b607cc1b389c7116a2d6c4cb84b9071a1714365884d308a218c430920322c650048ab815303ea24621b3c36710ca490c38c838d115d0d9e234809903e6118c00f806307b60d9c4e188af132a12e41c6978d308a24544f483e586ea59021b3c78708c6007c03183db08d20b1c1b3893e858f228c1c688a310061e3402e805100c20b1c440865b056a20d483f83e38bde1a521b3d24310c2480c43186cb0b8a1bb49cb84b928025e342a781530c6207d444c809903ea24744399641056a0dacb5641f583ea0dd44b141f5ac820d9c9cf88e283e71bb44dd89d9114e27544c6838d0b8a1b2c25c884d10ca218c43087872406153c318862111a6221c36482b504f24a2c17496ac822f13044af40ad898214dc27740ab80a2013c020804b009a3b9c823911d1b76045c08c81f503e60f8c1f280ad015525fe02e8019014d25ee31a863b091d25de4f693af13c525d6025804d1dce36ec0c985a092e333b47e784471f8525b621a922b22ee058c4854967886a48aa4afc051009a14dc28f4957a6321b649ae4951894e4cb4246959b2499252e910950924ed250ec3891df309d24ee07a951d26b5122624484830ca124ce068919e9257050cadb949130751e9600895fa83f7011c00781fa878700c43d243a387460ffc1e14923880e00dc06581390e85245e01880bb0e75243ebd38590921b0caca048326921300448a3918c920b1084a5a48ff818657fa47cc72b0546460a143c6012df10a16143828520810a0e6c98d8b050636aa476c65b04920ad413b48e986da092c16981df0d8e198442b8855109e4ab43c387972302457413b9889320a0bec1a5840b045604d43c948c1828660ea452c3193075226e01a9448910b096c05a809690db1ecc92b87ff10b61554310870285970d4c07a832c849f0964154406b802201e493882410dc501a600880e1231a49c437140678d06590cb6495cf2d8901968788d1f088e43b201fc6c1267e5aca01ec025086e5fa401dd56908d500e601b8447080e4da2017c2b52d25005e88b85d32055005636197d6802322144b380171136004445289568027195cbcf401192ae00e446086c3002623b433b88ad0cae0de4342801700ce0194008801500d201acb4382cb11fe250c1c980b7038a084447482d1005e24ec2c69549092e12cc34c94b1106224ac39e94de805f21b433b865706f21bac01d802f007e15b437e828d2346215c42a860103761e34401970d0d3225440fb93e10c0e40cc70283a701d6093a009c0132bfa230401c86c30dd6570c932856712ae24cc49d88e909760b4436a97d8802757f401c86850e4e00f40094877833206ac72e403d9182005c01e803f12ae226c36d85e912965a2c43b40138026019c09188c1002e0c9c16d8bcf11365e7c47f48ad8e624c1a01cc03912bd2256a7a81df2302486201cc01700ca01a4163889b10ee255c15a88ad112a00e401e88f7a0ce342c1388ff2915b1cb445648f585a6136e0ab84bb09b522e61368ffc912b0dd445c88ad0e5a2254379806700ca004c008806b038a23d42e5867f22fe497cba2863b02d26204b1789c92bd2152c37248f591ea22b43968895302e019c034806b13925e5c2a5934291eb019c0328895038a004c0088ba891e31cb4477c7270c6a)) (q (ReplayFast.packedGroup 6 0x1be4328825f2e4200b2225cba3129e113449889410fbe24e4225895d09be24844aa8035006e64bc61389491252130429b933889bf112c4ae8b950faa1f5c91288570ada6342225c9550bb2248422584e30faa25248a793190e5a259426f92428bb325544358031006a19b492f870f0e5a0dac4b284df2486219443092ad0f0e480c2ec8949182e24a425c854f0c62188443a47df889a45bc49844df8ad645bc49c444d928211344a484df12422554271c5d92a0a112a26fcbed12ba19b492f89550e5a17644b2880f0ade545a226c94109be2574334844d12ca1cb492f444d8cd200c401a867909c624a4b20931912aa0dacc2788650fae1e1c40187df1242126c32c844d0c6221d613e88748fbf21ac98e83d508621b64c2989c0889700c401b844a89c715bc29384b7184600dc01984e10d9222fa26fc94100661f7c49c84e312ca15bc921886310c21f8439e843b09be21ac6208c351241138e2718921179e21542c68c2c986b0f5499d8545138130b6a58892930e225525e7c0330fc21634a5884df92521b0426f44e388761634271925b12511f7e4a087df12422e548e893288fbf15a44358033179e305c49484df0fbe1f8491291a6982f00c401b8033263a0f5430c86171a4638e4052811100f12f3e36188be9747305c5e78c2d12521b045d187e110aa5f5c4aa4c2d988624844a78c2d12624cd45f68948985b30d44318c2d115a259261ac7c7186a4ccc4a44c43972a1f5c42b8c41917e1b0c98f4c35806a00dc452c65d114930b633c9192984f1b045d193892fad2f3e5e791891271309611d8340979f305c4948939117e2f3cc1888fc979f1b041b78bcf0f2e2154a054c23aa2e1f7a60bc94f182e257260dc031006e10a432c93791745305e43a8733006200d44aa865b26124c641b589490bb220643c4827d04960dd447e4c0786d622822ecc6550bb12fc62bd811b242e2fc25ffd7f52cb92ff607896c089c71b0427187e131212fc62bd918e97db00d401b992e89c700dc01984e2979f00d4019836f2f85176601a80370c061762225c49b08952efebdf915c975300d401b86c70bb52e8e25c87da97330bec961827c972b00c401b86632871229635f85da8427050c45240118022084a5c8c01124e92e1e008964696eb0044c874a8b802247ea541c0112c1d27be00898da93db0044c3e43d380220f4a4f4c0112d7d279e00897e693cb0044b8f49e38022521a4f0c0112e55276e008977693b30044b6344b1802212c24ebc011232d2756008969a82cb00440b249d3802258e24e6c011240127260089552938f0044a9349c580224eb24e1c0112755270600894ea937f00448ff49bd802251fa4ddc01127e526e6008945e93670044a1949b180224bf24d7c01125fd26b600892f69357004498049a780224bea4d2c01125a9268e00892a090830044420499f8022452a4cec0112429266e00891fc859300441644999802247e24cbc011235500b6008802c80f3004403c49959a0a421422390789327111c669498f84de09ac67b498b87fe0f9a4c1cd1d04da402a4c0c6b72ff2000a4bec6c3263615424bbc5c30d8e0b4441d49758d6e1accbe7496fb10662b24b6c011084249624b3d2f503560664739495f8ae24f4237dc0490df5249e377939c92330e1c9fb41bf818606fa3bfc2210efd0d36366834c84cf188c13349138d865f6a15ec6610579244637c93b68edf0e343b7475788461d5a485c6c33209241e332997091ff173cc6348eb8b1262fa470c6c530f5232632f9832916f197cb9248b58aee4f2a438c36d10e122be32f96d2915753f414d48a78ade4e6a083c12b020d228e1ff960a910b10f4442489f87222ff210ec21d2c25226626597d290a71634429489785be5d52449c6f12d41224632a96a491171bbc9f64887ac6646b2440c6c7257521c63639584908f1b0c423486f8dde5ca204ac6470129217e01b95d8909b15ac8ac476d802210941209280820f039c0834039888e0efc3a9809f0002002401c46fb81962fb21f1c44711fd0b1e39e916305a6539c311834484f30cb419280f92d4507ce33691ae8157012c028848d0ace25ec4b581f30b2210ec247965d0c8a1a0405589d9116a26bc5ad838d109a218c43087e122c61cf413c89ed3046246447094f5112109e613c86c311c109e637d8977263e2604231922b077218344cb40ab92d607cc028804b091a164421d848f0d0219c4322965d12f602ac16389a5114e2754366885f10c21cf413c89db0cae1bfc1b5888b12221db44434279934a217c43292ad0d9a0f8c4e8964111a60dac44f827887c7180cb1883b908c625e493b898d098657dc387817309e50b1e028804b091a07cc2c8843b12f60b1c23183b908d225ac24786450ce202ac43785672486219495688610e7a21c41f18967247a05d48ba889313ca196ca7443e380a2012c24681f30b2210ec4bd82c712d6597424786450ce202ac43785672486219495688610e7a21c443187e910061e3436588eb136622dc4cd8893071a461432d82b507c620d2163c04b00a225ec4b5848d03e6164421d848f0c8a19c4055886f0ace490c43292ad10c21cf443888670e7e1b2c2e28881058e25cc4c1896f304612dc483935f11912206025805112f625ac24681f30b2210ecb2e848f0c8a19c4055886f0ace490c43292ad10c2) (q (ReplayFast.packedGroup 6 0x350a3acc91b031a062c6a541a78eb2069c0c581911aa91d663ac81a7176d1d666ad8e47035a3c2a003d29b09b2001c00687589e9b467cc8e81c49dbf616404e4e19826a1d226dbce1f1c5637fc60b8e12930744d44c18d34917322b445c4983888e445a45cc72d0de6260c45c814d24be4c6498486350c6e19b40bd87250e4e51f44958933038a01bc06f95df06821af442488ab1b6e282452390949b6f44d46db84471a6936de6db8f4d033e3b7a45cc8b90e5a1b940a7925f263219b442181c501be03444bd49838e5a322245cc72d11de1cb4372814f038a037c89a872d2632497c372814f038a01bc98481ed01a2037c05c81790de618dca6e817b24ba34d44c188b904da40aa45cc72d1c321cb445c925f0cda40ac13682f3132a2a4245cc8b920b1260e5098e45217a260c113822b1fe5260eb3a81351306445c20383bd23e1260e4c18edf19f7101c01c498391e6101c88b48f791ee33ec4c15023a116408c85a8c1721bd4736342858f310d472e1e4802ca3830f342f4441b883612ca8d6c04b28ee02144cd83b7005946ae1b8824b0cca5d4c1a2436788520d9a8d3c65910061f5c224980f0d25468e1cc917e90572c044158adca33316f42dc9197829a037c3d2518d897615dc2a8480b8af2202c25c9337281621844278719244a50a2405c57909aa0e2c1c2838d2f0e543ca0586cb10ae213c95692251016054c8c68a5514ba506451c89f50c021844a0b8a5aa31b4634a1f8afd24462bd28c6cad115b250640338a8114061804a0b8ad6a31750048e7944690bb092c42e4b9180962e428bbc41d02a246eca52854aa2e310441179624a2cb073c0f251618d7613b28acc137027604f46f25157804202da8a6cce704da3d9a8a5c08d01260ab2251d1cb0bf10f0620383c109454476a6995288a5f13fc073852ea21b053c2a542cbac6a50fc16d8397064a0cb41658143149943b629f85ba834f06340d350d78b9217acb54802703a2435a84ecd5d1e02064c724507f8b860b4c37886d12daa31d283ec527309e15bcc364e33a01a42841798e32a08f15d49104ffd80463ff2820c1d504293b8608a92cf0316064c6b14a29a606362c1fd47939d323b8476a8dd5019201241ff8792944328a42b5856f144128a65148569144d1c2e385863b2bed40ce0698078998b40cc66280c51c2540ce06380cd19853bf66b38e59033e3bf280ccb812521405680a8cc5019632fa80ac0c7018637b2005c2f30015402e2f095009ffb00841724fef8d022fea7f5c2d10d9e5dd276bc5731c9b0e14a7a8e41a2ca61da71cc56d02ae5dcca024e35809e08dc03c452385a2148a710d17130ed386e0ef8c5a9a3307440f5489585a60db444a4d178c02637a4c7c98f1a2d341e25684ab00f133e631d86350096014424a4ac18d8a1b245604bc59a322f1413582711a0d2f165e28cf88dd30db43744e0785ae092c8af4a8f8d8a175a543ca8f06fe2a1a40ac8cb102a4572702c2710fbb174c50945f18fba17c268bd00304da345a600c67518012e062b985710ada2e0267ac037006a00c467a4dcb8c06649a5fdc61130491ba6169992729ea18043d887af0dd24ab43cb832f17f5362e014802b05c935ee09a813d1c8135c603b80730a95347671a82f32145183e2e9840b0c1d33ce0e4877e995b0a842398650993b180415e4c9b8ae661da4e5c32b139608dc30d4c97887e1104016498782a6261a3cec2d727aa055c3ce4c95a8ae3b42644c16f26111e76a0a879c90a31684428870299071af427683b9000531fe015802709a531ee036834098eb180ca0b4c659992064c6594c639c4e386c17f8e068d37196424d869a98c3084411a995a98bf12e421483bd27fa61ac62d88170b2a1f642244c5b877a4c849fe4c518d920b4c3174c478afe2752622c0752789310e36193169883196424d9812986b198ca7c9328919f233cc274c2d8ade453cc264c2785a62f9a611d7fb09dd305e1358bed85da27fa53bc6790cea29da5e7c3b107b52e56afb856301e703cc0894b0581d2531a565c0e72b2523ae01880c524750b1e1b782c6843b13248b58589043a23aa534c58f14a9299e39695bc8c4b18a431297b894cb623c520837f14912936afe81228eb358042238758948f2c6415a8a5093db013c0e689d4937b1ccc98c49658b921af24aac4510ad64e0a4a4c4510ad65e2a4a0c56b08a21c5c38c87ff285522ce4a59395254d1c6e0a584eb2c0518b636784510ffe15ac37684b90a9e18a4316871b308e2182228c56b10ce1c5c2b5886708a21c62458c4c1306911462b5886730ee1b3c56d856b08a2219c43a987716b61b349118b3688a315ac433887530ee25545ad86712e7619f431586cd0d9e1a9c34e85cb0f6629ec53488b31162291c37983f92832514c3088a7522be2524c70894128b2299c2668451137a19b4532495590ce21642b59426929f1ab41a34949949a2b2c9118b049283097412f86f914d2291c4d8941a90eb19e4c5745db8b860bdc17596d50bb521ae421829b2eca146a404d6cd2a9625423efc089014d1f56340973b241e0fe4a0c820d046e08744d8843d274e125421180d525ce01e210ed419241e08dc10683f90d025cec4f6851b2fde047c0a2899d17221252007c047001e08722ecc59d10121a4a271c2b52d95137e3779826886710cc1db444d8cd6) (ReplayFast.packedGroup 6 0x31c4798e5f05e639626b7d44d19b92ae67538033021a1d8c3ae87a91ade031c55c4d6f998e338c19b8cde96f33a9c1488bb316f1350e24b91b1081e1004aeb8fca97672ecc69ec2ef05e63d925bcc03309aa04343ae8ab5157323cc8fc994f1cb52ad62508a988523260437a8175058a51dc1bb8687052250f4b6d8baa80a7014c6f88d3d03263762468ce231c020bb47174823904637941768dde8183388c7008dd92956566202bc7a7066d014e24b872d0dba1b6426a8ea700ae03040c48181197223445578053081e2ad41798eaf0326366a029c8d300a62ae45bc8eaf045239da5bcd49d0ec2064c6cd889b1b012ae6113822f156b3a140c98d8691a723cc46982f31d592abe11c81e5058a0ddcae782570d0e0d4c15848d391e63a02468c497197239b47ee93431f3d030639684d52c9e4e7c060881104362344207852d1ff60bbc80448d191e61b46756849985de0bcc73c41079cb2397c1768e6081830304ae880cb05de35ba02bc6dd1302125c39685450a8614dc29f86d90dea015c0c481811972041c5bc849b06ee0d5ca52846d1521041e24b8cb909aa3a9c08687610eaa041c24c8d431532126cb0a938689331264207961519e1015e26a8ea7021a1d8401980d900ae4e3c2f8849f0da21bee10d88108da300cc91d88f30086354a2f8c2b311a6234455c8aaf00f2195c10d823324761becb86840f156a19cc36885f0a71f3a9c26a8ec51a86127c54c4ec584364e3c762405789aa015c8fd95d0a73f0b1440883770d0e08cc12c839505612f0e0688bc2a73b3e2c794818b1d3132ce6598f25035639229cdc0e92b9932ce0d2819f1d251f063e087528177015c05d8cb2a6374c6c6a38ddb032a1c846c753978b32166c847496792ce36bc7de81931da1107e20f8843299941de223960100721d4c30587c18f820f126a1c8f31ee6010c6a14f73806656425cfd159173d3dc66f18f711f26088c9a34ea7826a04cc0958e5e9247064c0cc89231d4d3b167b98ec498cb31946704cd59c26422483b905319aa3a62819c12f0071350602590329987384c70b8cc31c1635047084e878066103c479994f1d0d4e5610d902f271f013c03c5389a112102c83b4cd5845e4962665ccd50e42332a9c3ccf1045e338a0fcc1c903f1350609c822f081600e2681cded236237946e68cbf1be637a40978d02976f1d645db8199032a35029c1d1a92cae0e6219bc305066d02ee05d80c71b214d0e207822f11e5347e6c98e9d033e3caa685c19f1d31340e11780388ebf00c402196150ea61d7c6818dcf1c26385c705812f1a3d33f60a781c509aa342468586dd242a33f41178cb29a07527408681351d1d32ce6618cb31a12340c66480c126854dfe9bf80c30196340a9bfcce1018e3e2a9bcc6dd24294dde4ce9182a62f35ac72e81ab1f094c1e98b8d6b0176338265cccb9260e031c0608cb0a60f33ac05d8d749973030c06580bd19714276983909ca6bf3c3c6bf819f1ce54d1e7c58f931cba4d0e20788f29a6f34dc6f85321a642354c0ca8daaa64306640c98eca9ddb4c8474e8ddb8326065c6ca4dbdabc205a25bcc4d516f134fe6de81931dd9041e0198d6d1aea350c6be8135008a041c117840f278134de6ed8d37032e34fa99fc139025a3742983c721260d4ce628095c4a64f012c0678078a13b069c84e5323a8da51ac6c853219ad639740d68f90a63721dc0c98e92a62f030c05e8cb2a60f1d6484e5301a63a26b2449c6d511254bfe3b18305294d3e562c88f31a0324502751cf311f2a062c75152fd8382070c03c4d979b2e3e540c98ea297d72fac25952fb8c72192c23452f7a58a1afca384dd5948e282269dcded1baa064c69d489d913a0ad443d52d7a60a4b5c93a52f58bba19ba96bd2d725cf28245078c3514194b5e15a8a4714ae30d452a4e6b826639aa96ad275260a195c38188570fae4b5c50492d5141d4b5e15a8a4714ae4b5624d9648a58702fc6ba479391e639a472781330f251f7e33787dea5832c6cb4e8b14a247100489152bd8932127c58952bb8326393a6eecdd50316377287ecef5032a43f2050c26d01414ade34296f0a56b02fc0628cb0a567076416443b3876613ca952ca13056a296a950c19b03263be26edc19b0326376a735c137025639aa6ebc12d0276375a6d6d2911b5a06546ab529183260664767528d81be467a940c0df0b6e467a93ec26d142549d650882b514b149c67cc92591cbd2de60998b78a4df331c6739259881623ca90cc0d508351e8e34287de800b00dc19d87a30f4e1efc002923aa42f036c259931d01461a147f981cf059201840f4521593021cd43738545015a482637a95eea403036c25951ff8a3204a28feca6514c547ee09a949b021947e66f988f31ce1168e2d193e8a3bf00dc9b451d1812e00b286fc6f50de61cd285ac13f29b64f8a845c047008635a282cd0b90e4242f281bd03720aa40ee1128ff8a06f089c1158fec8427084c37c86f5073540be81b902f045a087c81d502fa06e40bc1119056a06f0884117822b206d3dce111822f1ee53b167bf82211f41248e0218ccb1d8a3b3c763807d045e580494289229fe752b40534d5f8a2a25d26aac1451505347e1179742997706540c98d1f146632ea4d7c2db135d2fc63668bf09a9700acb544bb79c963c140c98d5e8eb31d640d2818f0342)))) (q (q (ReplayFast.packedGroup 6 0xa4422cc18b1e950a4601a85d308161ee202cc28100b202f41488297065628a417281c708b2174c1e28a9b0f8a0bb43c0903d21a252fc86044598efe410a148ccf31b1107e6060813900a61cb42a285430a7e1b6437a84d5130207e40c48181293e0a4427985e90d76131423084591cfa37fc67b90132042011407380c3081608bc3a4446181c22fac3a2863d03b25ac41bb806102be00b222cc46d044e06040c486f509aa0b14337837706b248b42448d3b07470bcc8fd429193021bd40fc818103121cb40f141f98e5a15142a180d90e8a041c0c18087102201840fc84f30d7607f616481d904ae0b120fcc6d901b21cb408393010a8615140c189810dea527c3a286dd09ca59ac22c8461058a1a1c0fe410785224e7a060c0530e5a151436e85430a7e1b6437a80c1020e139c27587790bd20e8c46981f88747338c7cd8fa11ec63e6407087451c0a1d8c7cb41f98dea1b6408384e709d61de42f48053018215142a181f9198e39c472c8e651cd203843a2877b1c0a39820fcc4eb0dea1b6427387790bd2151429f84d5008a04bc3d4877b030a07e47b58cdd1ede3d9c2058685058a0a043ad83a31acd1d6e48b875b291507e60978fcf120a110c162828112da07e47d78cf10eee3dfa542c30528b907e62e9840b078a1f143c081f919be38147ba496d825e339c7bb8fa50eef0c140e4827105da1dda3bdc4eb0e5a150c29f877a8f53013c119896d1f9d1dee7e7877181c21d8e5f586850c7a0b141bb85f1a45a0e54ca8410780a6030439685450a8606240c0810704723504557410789aa14fc2f886d911a6041a2f8c6dd19c63e6c72f8de5120a527422186850ec21d54b0a8d6d074728cc23e872a820f260439685450dba150c29b853f0db213541d184f30bd21aec2628107009e08cc3a2896d017237b4296d1b111e639a2083d70d0652585c08343a38dea078ea52835706ed03062a286dd0a8614fc36c86f501b2593c76287452e1a030427384eb021e05c40be83371cd23f4c7b58fc10ba63e6c7bd81c91f4e043418282ed010a1dec3b881e2866f241422b80a308be1a14162881100c226640fec6f50d7a48bc328828f03ae633a086cf07033e35d2060c5430a8a03643a286d90dba3b1429b853f09aa030427985e90d760ca49818f9f020f041c7388dcd1cb2399472d8e670ba60bcc2f78abc820f04bc083810d1bbe3dac7b480e7120a110c8fb410d821a37cc6f08deb0ba60c142f78aea821b04bc179949d0ec21d8c3e187a9066e3dfc7bc85d30745041e6f48fc71ece3ddc7df82f3060a17bc54240c1abae559c7e48e691bda3e6c7e98f6b1ef61014a4e88f305e60c14a54876280af011c0218d4480a71cb42a286dd0a8614dc29f86d90dea135402984e709d61de402b810701a635043a2821b018217c406584d5027214b409c80cb09aa04342038039031632ec66d410d808a33d40659115208a103c94140c18bd213540b8817d01823ab40c58f368183030476c8e811d7a3bd41769618818304e46a0821b01a61d140658045018200dc203810d0936217c9b483a12c2e062c7a7410d808a62e2060c0450272432c086803505da0302083c0570dea1de408381fd0df71bec7fc822921751bee113822f205107f626a81fd0be33ab4065812d214e101c01c8d1083fb33d406584d5027207f4296ced9080e00e466941fd8272032c26a81fd080e00e4250c197032a064c65a8721197907f60228139092e11b406592bd0e8e62e43a9849b1a4658546d9410780ae1bd43bc81710df6041c7708eac820f041c6c2818d1e3504360c58f14820f4e7c06c84d5020e04341768ebc821b04e40658ed9080e2a6424d8004820f00d408382ed1b41041e02281390183566406585f1093e48ea02bc6f50ef203040698ec50e8a015c7cf852d092e46c42f484d5020e33747b380c70071041e24b846d2362041c06384a1093a33c467385d316dd015e0be8f9f1cda04bc02b81fd1ed9015e24b91b1156a015c7388e591cb6399401a81c9329e174c3b981e280af01140868f671ebe584402b410d892e46c4a5587a7066e3df2060c6f50ef203047cf810d11a7089c1178f6e8ef3565c11c979903c9043626a8f9f0a5a125c65c91b1020f33b401c8fc2818305c406c964f273e3b143a280c1020e1de40868f028ef33bf40fec2ed1f55030606081fc8e8b013c119807881832ad4060852d825e39b20fecf031cbe04360cf8d6c8183422c24b91b11dfa00d406087451ce2396c73287790ba656ba060d4ab0f4e0cdc6b4819f1dfd014e39685450dba150c29b853f0db2014c6a0821b047208cc08681fd0a5a030414881811466234c6ec8a33032a38ca469d33f1c46032c6ec8e0129561e9cad983371c1103060c18a33018114b6203840f080238ecaeb8e3c8183030471180cb1c0200d41768dd318c6011493340c1a67e032c06041fd892e13546e68de51be6377c6f08d43008a04bc01a8305039214b480a8d0303fa575c6f5452d9bbe00d46f282910306208c55a95b8821b35041198239043613547538ab9021a14b414881811466234c203840f0802347480b95d7203934761798d1d16f3065475748d38196234a296c0cb030628cc36888f3081e14b40ca900e821b032c0198d410466086c069810d0ec217c424f88f31ee6011c7464ab989aa350c5bc8ab91ade) (ReplayFast.packedGroup 6 0x2f602a80bd15361af4176905f1b1a2e4423c824503aa46b2135c227045e3fc2065d093019604e4207826b006e0c1c2e982b70936273c94943079cea062c78842b78ba60a4402288d705da3a42135cf2703163a52002c6f52372001419b8f9b1f023e847cc8c151f2e036c35e84b3263a34647b182398ba603061358a12800b1bd426a8f8f0116030406d84b308864c740518685000a041e9698d1913321af2002c0051f5e305c7b74005847200dc06d868f0d1a041c20582b7181a39646078c0b1eca1af47f98045025e0b3c1239369238e00141d383a5060e0bc43a642b7881600dc60b85d31cc20f14022812f26cd08e67b38c171f49041e15d92e3142503067348f070342068c7da87211fa1022e3488fdc80b3014c39685450dba150c29b853f0db21bd426a823900b2022c060933f020e387c7058e251ba22f2470e80db019208b402284f30966110c14892171bf1041e083822b0dea135427989810d76131c261846101b612cc22180a30d0a485c7f982b7093a14b47188c171c0514b60c180c91bb25e84022819506be0a446fd449d9bfa305c71444619bba05d469d97a126925672083c6f509aa384c70b8dcf1c222f1c06d822f008a13cc2598443263a028c34292171fe637dc2e98291153602f41768d391c1a012c4e283768183135475380c1020e03241d180db0d0a12cc05184430dea13542798981242e3fcc15b8461093a08b41128ffa893b42ec064840b11e639dc36888c30521118684b8ff505ee09ac4ff43a3a14a3aac859840b045a23ca083c6f509aa3a3c828905320ae3134a4e840b01b61d8427984b30f86110c1e292171111030606084d5045647ec177812501921bd42798981020e036c25980a30d0a485c7f982b71cf2402492c9000820f131426a8125019208ac083817503f2573cb0b87932266102c88541f99cfa408492c901281831bd426a84f31302030406d84b301461a1490b8ff303f24e5409291fb05de3f9a0fcc17506ee2714025909c8183135408381752739022e36e8f9f00b208e4029872d0dba150c29f86d90dea13cc4c0808b1bc637b406d84b301461a1490b8ff31bbe0adc60b8de68117022c8dc86f509aa13cc4c080c103f2485c29641f9a3721bd426a81f901b612cc05186851fe61dc415bc6bb02ea0ddca1e889d1389030627986bb130246e437a84d5017202fc15b82bb024a47ec17780c10746485c7d343a382ea27d4a1e837681833a9c26a81f91ece39646b384b301ce11e422191f71ed1022e37a84d51f1639747c9919b18263e1c259949d0816110c2798761242e1f0c7b085d30789016611c80530e5a1b742a185370a7e1b6426a8059066e17bc0658ea720aa1a4475790a9008a039c20387490436089481795471ff5016602c84610272032c26a84f307461aec26281750182573c1bb902f2c2e50f4045869124ea126c88a885f224d022e84980cb081e3a1c479875d0116392202cc0591bc61a446f9405989e6131424b91b12372135475380c100b20734b0b877b019a127472e8f871f12039c8fb477b892e47e434893468ee334f48fd423980a61b7429f86d90dea0ee4ab38003294a08e485790550be31a4485d45ef9c161a4471243379f021a447d04239866e08e2083c107045647ec17790d8820f422482f822f020d0cde0e883b900061bd419b44619c861a4470a43a38746439c17791fb0456424a1d1c0cb0d22103c11788f3020e3a4219bc1eb03ca4c742f1806f0f4501668dc84d52b9e07ac6a1931d28ee016211cd5670182407c71f822709aa0e8a0fcd1b91bda0e8c7b5410785de47ea060c4d50182032c08390290d22103c1178df711e639d2083c4d5020e13547218125844e0e8a083c0cb0d22103c74e822711e63852060d1b901823d843488f6e818313547c78691074637ca02cd46b1ee21a448fc40538e5a151436e85430a7e1bd402980c103f20164083812509ce13ac0878239030a42bc0708beb0e8a1a14c5a86370c7a1af42f882c4847342bc07087450ee1049608386d90a86151439681f90dba14fc37a84d5047204940c084f31302527c35d84c508c20622092ceab1c3e42cc8528ff7024a343a11cc6f50772078e001818903c60602083c6d90a86151439681f90dba14dc29f80d90e8a08e408384e7021e05c419b81fd9e6a062c7554107820e03643a284f303061aec043881100c207f211cd70d09d6559caeb81071c3e426485990ab20723fdc17b85ef153907e637a964f047235043bc84e703122abc0c040598182014c39685450dba150c29f86d90dea07e427384eb021e01643bd80e117d61d1434298b50c6e18f435e82c50ee206142f8c77f0be21f167fe81688eff0e5c195477b8bd2407c236810f0dea1dec119957f0d7a1dfc89990d90f730bb454d85d322151dfe0ea804f058a0ddc337899d245d1dee09c970d0f721dec77590dd1a5a09c43bf47b988da05cc37a82c506ee19bc343922d287a09641ca86b909120ac202cc6d903f213ac2f4810f09ce0304029872d0a8a1b742a185370a7e03640b8817d0e8a0cdc02c87a99cfa062c78c405981b21d1426a80588f030bb454d477f844e437482582ed15091dee86c82ed0eef2a743018a9a80b35c3406c86f5058a1a1cb7087771d7231ac86e86bd0fbe110c02c477785da1d8e94f8aa080b30114113813900b2)) (q (ReplayFast.packedGroup 6 0x27c000823884d7217c13583a508f2333a135c85f032e128423c847d1a51028698e80a11a463b640c9911503fb11b4302860916a65c340f38a13254a09b41028b911b05028698e81e308da110c0508ed9027201148f888eb238e196c13687a702360cec59c8b330d8658dc8b340a1814233320f1ccf503fa112a050c197094211f46924009a63a110c26a81bf0dea00247cc8c1519c63e849388de509ce1af40508d191ec5028620585d30f820282004d31d088613540df81e304d613547368037008a04bc42f9369077e1d0c1d080090ea61efc04f83c519e233a42e9961703ce33720f1c4431cca3f1c0f186050c12284c8a68b5303fb079cb8641e3825e0114673803123e24534ae781e3238d00e636c86dd00a60164065821909aa00140df803903f90866116822504560adc7fd40398e5a1b7429b853f0db200e410c840708160ffc89995c701aa11646ab8ee508ea4a8222cc1931b850c1e0f2802b039a585a10cc2191dba1a442028ed51da611e423a8d4d03363b6a10cc2192b8e03540c98db284334af48878405220e064c6d88487173500e610c83070072571c06a98b5074a3ab422c8925128a258449a88c3188624f222cc13900fa354a1d2ccaf0332066c6654039874a00e475786911d5500e626a813900723b9a1d2ccd10d22335a183c0370a4a01140968307092e571c06a84a100fa0e946cc430789aa04b401b8525060e00e485783a5825a011491d87a72526471c19d819702361674587985f16710c1e1838d0f0d22344a183c12d008a4a4c8e3811b161e126c695421984320c1c7548edd02721a4476a95c701aa3534021807c860f00c4022812d060e571c06a807d032e06546da87211b510c1e18390a50d2242a2183c12d008a4a4c8e3811b161e126c8854219999a349c3488d212b8e03540c98cb683fb13540028059019606fc02986dd0db246e40fe821904d7102c7ee42198db21b740028059019613540df8053237207f437a82191cda46e4135812f1f3d09ae26a804500723f3cae380d500fa35e211cc00926d108660fe803709aa2e5c6718cf1198e1a449378045025e33ac65f923b2b8e139c3d3806f01aa1af4658819f19b205cc67291c706760c141768cdf19ba07540f241fd99ce39947e38f99008a04bc3488fc12b8e03546b9807d236a11d4b748fc483c70c147bb407d80fa00c43a3875b0ea60ad404e41bf8172032406680bf018a32c46738cc719d6571c221847d08f233bc99c8ce88197016400280530a8a1b7429b86d9037e139c065931d03c64154236931d08861bd426a810703fa086413598b30d7a346411c840b1a123a847f8830702e641941388bec860f062c797423999fe3a5483d8fe90c12284c138905d02e6062c79342198dea07f409c8219006e0efc42f875304724da4004809f1a0211e46324239808a000404f8cc88433000c67f8e950d7a011411c91f102e6417468c82711fd107f67c38e5d1f26304c022812f05221af468c8f6083c711b437a8055260e1af45c8847308fe11f423c872b2ece346412281d511f20c7410c40cb80a61b7482a853f0a86014c00281e300b21b7436c84d5020e032cae380d51f1e3a740c98d92819726540fe813901960c1c83c8037077e4da43a98009013e3412183c0cb008a00046648e991d4241dc74a40cb81964e2211cccff07863c9a0fecce11f0e39748d890331f1506fe02c800500a61cb436e86d90472110c2368189030211640df8f811c163a3c82b830704520e920dfc4d5020e07f409c8e1509aa00cc1838cc91d423a540df840b077e1d0c3a994c0860f1354479826b08f20c1a22cc46d260e11fc23e872b079f0d4c1bb423980b2001402986dd0a8614fc36c84d503c608e470590511d1e415c753949d081601143b088f311360e9615b8fe4847314fc2a18053000a078c02c86dd0db2135408381fd027208e466a95c701aa3a7470a830791e609ac23a8dda84d709ac83d83ff210109ae205840520e908e624b80cb198623cc05e8cc883fb378c7c38e5d24b23e4a0f1c0b909664dfa083c2b704d502f647980391d290166002872d0dea0ee427581e2800b014c36e85430a7e1b6437a84d500b2139c275810f02e205f400280bd20aa17c40fe920108864c740518307020e08e4757818b1e7108e6064822d0d1e04b473b82391d490c1e799818b1d5102f636c853f0a6e150c36e805300b2139c275810f02e205f400286f5017a0e94183852d24020f3c01b845908163bac0c58f5488b3032411594772b9e1164727818d1a9d116609c80450316471c1828f20879f116476a4307819208ac09c84d50bd20f3c22185ef060e1a3e42f868f1d02062c0cb8f191e2e11d478e468f90f20a422f7c5ef182e3c540c58e7a8bdf3ad40c58f3a879f480489983cf0f721ea21e7ceb903163cf21d2c6f5074a0f3c296d31d0146041a1e7c6f52b9e5c341e7849d9a3207ac230c5cf0d790f3ea3b849712ca17940e886350c76079403780a7091e00941fd43a58d220c1e1838c1707490e9e54c849b15210e96742818b1e3d0c1e79f818b1d8102f636c853f0a861b742a2805300b2139c275810f02e205f400280bd0dea42741e786bd1a324c74a3b42b78436551c81740cb880e103c83d40bd89aa17a413580cb21260c1c13581390dea41e42e980bd056e110c90087b920bd) (q (ReplayFast.packedGroup 6 0x2dbe8318f83032e3a42575c6370c8e118a47cc99b239623e20fcc98103f10a26144903481ff1ae435b80fe957b39c47f081a31e192ad605e82f705de3f92503c06300be152a4e7d7690311263e14b9182875f10741d7491b832e371a48bc049008a399a469cee11ca108e63bf823901410866b4b87a8814302840cb818b1e59041e08382191fca08a482b408b81163f3a44dc71b03011d7e0a292088acb1d7c35c863f0aca0d4c395475f8dea1af400483572d761caa2d1ce6d1f6e068478443c9831e065472a4285850a0a0a1d3d56f0ef90e8e3018ad886ab04e48e2430984664102122c4c32d2e52c4bff40838592020a01cc039113507e6a52846c839f0904b5540bb848a0aa40e781ea80031b7429b8000810762a4016400babca36f2000c001029e16d436c83092e1a573c0e280d701a2037c037925d1172020c48b86f50016139c0b5968303aa07e405d835483f35114b708210817700040a785b50db2002c275816b038a035c06880df24ba22e404189171235002e000814f0b6a1b64184970d2b9e19fc2e581c501ae034406f80b900ba497445c8083122e1bd426a8187316a002c23685e90cde5bc42d183950176053c0e280df01ae11b492e8a0703f21a4487341f9829e071406b80df24ba26540fc400b861200040a785b50db25d9c1fa98b50b961bd404181c501ae061ca4f970d2b9e19fc06880df00ba497445c8917294a07544ce802d0922024c0af96550e420ab432983a70772053c92e84d50016110c98e947b03f21a4498292f7254907e60a781c501ae034406f80b924ba135467e80bd0ebe3632005c3b9108617444e792d51fce3834832904d0452002a05dcdb701760e8c10c812503f10c26000814f0b6a071406b80d101be0174037925d1172150c36c8083122e1bd41e4846d0d0a62d413583090e4219bc2d184e702d6643435e898f288a5b848f188d305fe2ad2469c46d11a6281e0578995093649d2057ca91015e274e1b98a08931f07b448d8355a1b24a7c55e898f15420d54503491b88da273c469d0610d223bd46d2819f1e7d168e279818713022eacb7889c506c1139634382aa879300040a785b5038a034406f806f0a861b6437a83b909ca49a400186bd27161a14247897b0862179caed43a791a61d8c75c8d9f035643021aad29f06da286205ecfe7209a0bcc70640838a6e1a14000814f0b6a071406880df01720174037807102f2260492e816f02f6245c0dc86f50a4a1b6445c80bd06ee020ca528aeb05c60b841aa843107924742041c4d5175602ec184943d254a4c1493a86bf0b4636ec71f8d2b1ea23b9c0418ede817b00042da814f038a22e434280d101be05e44c0816f02f6245c37a8377017a10c4a5d846d091e025c27294a505c6274a05ec5b5029e071445c8377148a1b6434280d100ba01bc03889810dea2bac5d5943d074e4af455c891b029e071406880df0172497426a8cfd20aa3854083833301792baea5282e305c20d549c5899d012e1f7c8e0802c948b0e4ca254a439486126c5224abd9e52342c6c84ab9959a126c56a4ab5a1b22ae4540cab515012ae6982899515c52ad61b98a02955f1274af18964950b4a7ca3c4a29a4ea214498249cfa53e02ba05dc0bb19a925b657e860315f5246e93a849b1ba9245e00085b50db214dc45c813f242923e601682c9076d23ae1bb818291a723ac4698e2b05e6400a475c8d305de0bb46ff45418cae196c2a040af9636126c5a7400191d614dc00081452412048c35b80ae91d71cb429f86d9000213ac9bc48d78d8662b2469cff71c3e0bdc84c44a1804612823e1c6692d5111860f2949908c117c618986bd0c9217c23e0c7c30f81226e7538dcd025e3792444c889031e062c74948899e4a06547244879845623ca411c19d032e3b3a3efc3b90006576c9c241078432041a3e1c0c926fd1f069bf80cd018a33aa3dfc033006a00c466047b99f0a3e440d78e5c8f530094b7947a786ba1af23d1d70d23421e4e0ea831d05c91dfe3bf818b03223be23bfce55032e3d6a3bdc1a31cd108e634882388ee310845f5475b891a105c1354759b2565d74509474d80062e746278c591c0a30aa368c1d913391a3e7dd86911f6918166be8e7103563eea2f8c2ad240917be0ca8eaa861317942f4830712f50bfe17f909f1d8e0c1481f42ff86123aac17f8e8a86130c0418490388a5b3b6477a85d31d01078e5db81e28943009c0b44473935a116603781ec878b131c26197a081ff03fc4cc43bf8b9a5cb2065c17502e2032a11cc2390316064477443a59cba1a44738408b81163e3a02bc04500ad0cee0ea802c84d71a14248848d08720fea11ccf53032e393a0fec0c92645078e48d87591ab606ac72341bf84fe0b12002c0052645032e5d98822814339240c88e9e80b3062c0ca81971e89014e028848c807304cc99f40098dea0d3c35e4005819a4b0a000c4d50db214dc2a186dd0a8a1cb4029800500b2032c0df8219007211b400480a103c6000420583ff1d5e42b40c984791b350006236844309aa3ab401b812d0001078e98e844309aa42a46868ea903c6064c0fe41e3825a01148f883c311e609bc7998e1d02e6425a050c46d263a110c10c84d50272078c050885f0002102c11c8ee504d611e46ab426ba5221c84950423988da064c6e18479224d00061df875304d6) (ReplayFast.packedGroup 6 0x1a3c01497a70a86181405280a30d0a4c3c37a8f4d0ebe11f45d6818309ce043c09f864329661af40eb835b04c221241724bad82fa0ddc4c0835129651d7e3478605014a00a47a697a706f21a1498793310ebe121cace82a3241621242ff924706ee2eb494f8b5d16ae2c045508dcb14312eb67d88ec303163d023afc68f0c0a02940148f4d074e1d7c42846058d1e00a498786f52f4e2eb427584e708da0fac35e84a91e9a18140c24bad8302061cbb484a90c0a07e24d5c6b90d6e26aa321cbad175d032606492b483fb1a4488241c98c6a190a002c1fd0009003e0e4800e821b043465a818d257532d66b0818b1a9d1a3e2c3868e99631b8c078967a8d1f32c43478567230e5da40148cb52f4d32de50883731531231e46386e2996300a4bd3868f0ace32c465ac183027e1d6a658c53f0a8a497401495f52ed201bc06f88d30ebe245206cc0d923b632be030806a922b24547ac4c6b92ca17a4632c23b2715318e6318f49032a395a631c18f26e531666b891870599310e5488b1515e2649c5044c2bb2161b8a606c1931b892f1e5a48a991422649c57c468f8d1e04fc2b380292f4e05e43ad4a29a26a425434891428d1f161c347497f81b225fc0354851a6be21446b281931cad1a3e3478d71230e0b345144bab8d0a1bd4241809110924e0a514c68f005235c48c388e311a65e9cbb4818128ee1bd4a6e828291c7108425948d38b961724c77996a90f3461cbb4468f805214fc2a2868f24ba0b14424934f0dc65c540c04873847a4e2a428c18d03163562347c53f0d1e51dcafa81808d1f14fc01497a70a86159c37a868f0ebe00a4bd382830a8a14fc26a836b037222e4bb4854106ee01bc05c942124160d0468f9275260a214424fc49f20b23bdc43c8e449037034c035475b8512625a347c6b90d6e0e9c259920131fe01743719463135504360868e688c0b0d3c1bb40e381c62eac4cb86e2863b260c960429d88fa3b9a144c8731eb10a161db86bd2bd20c744f286e300c25332141c8d31dc2238c9674215850a0a0c144906e81973d5c0c58ef2805300a40a580011856032a085c095091d032e00080290196052c34286f50e62152c085864717f9032e0008c4300521bd42c386d91ae20b34ac68bfc805308542d884210052054c06586850dea181410c80010e5a310c6b8910d0db21b74259872b06f20a749ad82a1110e4fbc3ad8189296607b462e8a8913fe1a3cbca8aa08eb7181439683768d1f2bcc5958a0b31322c9214ec685019608542d880290c0a00043958421188612cc218872d0db2443410c86f5092a62ccb0b829d29662ec2302c2150b62108401480cb0d0a1bd40008c43221a12cc3958431245a0d4c1af935b092a62cca598188842b0004621802901961a1436c87310e565da410a8219082e4d6c151970d30c2122c21d8094882f552404a8490842b48b41a9935b25ba26b2014c001005210842d8854b028a310c34280cb0e565da450384b30dea085420b80b5054203fca568180882f56740c042158196000401485b10842152c0a28c432ed2048e0d388d28053000462180cb0d0a08540a28123248e00a4b7d872b0646455c246875b082e355430a9616842b1cc40658001188635c416697690db207a611c808a8197085423e84750b0e00046218d71059a1cb434795cb0e4216342b386850dea181406582ad2a9e192495b40cb8db25d9c16697690dba206c2e786370b9263f40f4877102ea317406587771b59206e36e890d042e125c0a986f5293e4adcbd0865306d6206a302c58700021cb436c821508ea5d9c2108c43096611f46b882cd2ed21b74503868f2b96054c390858d0ace1a1437a8b87148a478410b8a29139e551460681e501964c6c98298e70cae3162065c0cb0eee1812514c721042a11f40008c430b0e35c4166868523c21cb436c84752ece1b7434795cb148a085c5038b8708e2125cbb481530b1a159c37a836b06b21944329881b98c628a210ac5870002310c6b882cd0e5a1b7436c8a070d1e572c390858d0d0a1bd440d8c65090e02349ad9767042a05a45e4949e842b1bd45c3815b148a0964154821520822f1a632c431059a161cbb486dd0db2054c390858d0ace1a1437a83a7091e527c20b8465010e05d40b49545148a478460682112a96118c045865318c74c6c98298e718b35e941428a529037161c0008c431ae20b34bb4872d0db21a3cae587210b1a1a1437a89ad06d65634045949f18b26154241935b06ae0d6432882a92b9e1af4337881b0bd1316634286f526364b5c8f0954f256d28a65149316989f39b40d58d788d1f1c842c3800118865da4347847d2ba6078a347c5870002310c6b882cd2ed21b6439086f50302313ca3b868f17925772347c3a511120f243488f5103163b9a1e4c3c91e8e062c76743a5874a3ed473481a11e0d0e961d28c590d221a3c0d08f0c98b33e140d08f00989f161c0008c432ed21c841d3875f03c5310e3989186985710842d8854a875b11b4a5d8431083a221c1d6848a981f10c43368468981b19ac2f393ef22ca5b6a48dd2a11236355a605c2e52082095c1554bed810e029a0e9c39904c20b740e94bc9b1fa2baa21bc46d004a10dc9df4bc78d7a00ac2694bb7928a4a4a5d9c437012d2a1654280bc975738d415180e2973b09b480f4b9b984609125cbc0451dc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e656809082171dfc55e40e3a19e111c68d40c981924c1a050cc0d1ded00a672b81971eb90016002802924d5006605096ea800b181400281710c0a0014077814b02261bd40148605000a074c07180ef0296575427584e70a8611b41f581c90d7a11f40b581730e4e0d74218846b0cd616340b48019093a01a447b81f9253e2862071c605000a05c4302800501de00a4071810b011a16342c39855230e482c05b410b800a052c07180290dea161c8c3854b11c610941d38cb081c7181400280ef00521bd427380e332921af4342858d0e4e0d74c2a40e3800a139c29f86f5005218140e980e30d1e042c391866f0b1a0544c7f88e3074d074e0b993088217038c00286f509ce2594302868f06ba172430887230a8614fc08594b503a507e66d38fb082170014302868f0dea139c4b2835d01de1e4c07184eb0216177c31e8029263215040b9837909ca23dc50341d38b1a2a0a085c619271617aa071c029000a1b8c0a580e3058a21249a740e3800a18140a5816b00521b8c37a84eb09ce31aca98868f0e4605cc984866f0a86163407181510c921d3400884e50215054635e835d2de1038e2c68605000a139c01483a701c502f63af80bc815f45943284017a2ca178c32840058b0e181401486f5000a108400b86850b1a1c9c0e981510a96260405741d38c0a005c01480050842163434287272402117cab386f503a607e42f580af0b9626046b8861a83f300a437141d388421a1439386f50dc655e4057d20108be52cc1af96f0802f00a40028017230e1a144718605015e4c3c1e240af8e4e0d4c0574017800a11d40fc80290c0a005cbd387230dbe135423e95d503a622e4987849300de642c0f38d9d2056049472241d3800a074c1e2c377015d074e0fc80290c0a0014bd387230dea0d4c1af8471130219440e9866e83f3163400280170c0a00a4bd384712632186437a87230a8a10840fc800b01be2ec20fcc5c906be1944335849301be07e200bc005002e02be05781d38952273a085cc3b2549005e347800500521b8caba860508fa575437a835302de0ddc4c0930f2632238c03795df03da4b7c8bb88491b2e4a9400b9142815f59344714005815e18140858425000a152caac80292f4e163439186f5293e021c212816924160d742fb959d0d7a4c0c1da848e800b1bd430280af010e2604a4f80050b1a05a206cc25703a500160858605005202bc347854502da135436f84252baa159c905959d01b22ebc00283c5212902be2c6810b0c0a1bd421280af221a00a4bd386850ec6127a503c9f514322814b4389fe8ec7109423694bb03f21ea444345f78dea527c905835d07261af4b4a84d2893f00a4bd386850216181437a8425015e152caac949f221a57540fc87a9012a1d8cb7898552c12123c31e85f7228e0aac24f8983148e365a24fc983141102be057868f0c0a00a40fc849f261e2ec23b1c5c90c22527cc2a8a82893f1634057810b0c0a1bd44c0949f0d1e07e439183790c02575401498551506184418e8bae883f42bc092901e863b310c24d8bc683f30d4c0c440af8d1e1bd4057843103f248aca5d860506ba042c37a8981293e151492e88b90e46135436f95d50ace00a4afa976900de02e40b7879329320aac18e83c522690c76542876306390f1624f9274863b383482680bd1d2240c47f382272cb204d497f40af82160f1430a86110c0a1bd43478981293e1c8c05785591096058c2798793083d02be302816f021615141e298cd0c221a3c4c0925d11721c8c01486f5015e19bcb7840af93021b7c30086f506ba0d7c0af94a50d7a0b2418e81e72046260c05790e8863b07640ed831c878b181437a868f1302527c2a2925d0e4600a41e2920b109257d4bb4806f1506302c42543c58216181437a868f1302151492e88b90e461b7caea8567005254fc1e2816f15065da403780b9140d2a0e3d496f130c225ea503c98109aa1bd41ae8393294a085c89a8983015e281c24f9066940f49d497c8ae0878b1bd44c0949f10960d74bb4839900ba52540b082dd0105042e0858d71140e00a44088a28821700a43718a830c0a281c043810b0dea2604a4f868f0e4605d45d58169078a212c27995e905ca606cb6d4a83940e2a0c302918717d92a0e01486e30c0a281c0ba808702161bd44c0949f0d1e2eac0b483c51096231caf4806f15052eae37a86e306ba0e4c1af86bd25be018411d823525652a0ea6182e4940f2eb45d5868f0c0a2a0c2ac8d71140e00a437a8a8b118d2a0e347860506a600a45d591871ae21c8c37a86e3012a0544541848f14666154cb5949e975f34fc7ea4bab97562eb6085818881c71bd4a4f86bd06ba038a5d5c0290d1e042c30286f506a62604a4f858d01c71b8c2a292cd0e46615404a87a902d2123c011961730c246fc07183172345234e037834082171a3c43c8605005205bc0a7925d32d61c8c37a92cd0dc65da4afa806f118e4b7c26285592ce60c5cb0b810a8d1f00a4bd346058b0e181434784212ba6443444dc47d05051a3e30291871ae200a4166868f0dbe28a2347c0290c0a35c48c3868f059a234c44d86870e4e2124923920b2ed2214424382a3175619ac6154ab58862597244dc605230e35c4347802911365674bb486850862123c6aa8850913718148c397690d1e226c236475f956a382c1768df68c0b) (ReplayFast.packedGroup 6 0x143c288807d0a7a14ecade8bc9011a05ec05580a3014a01e430c88512b36567475180bf0142318c01940bf8df223aa050c4310d7a2a14142834f07350236987925f28ee25ea03ec07d0b1e1cd203ed16f003a14dc288850f0a1200a40ba872d02f601f4a3b828280fb1b640bd870921be2f2435e807d06ea10c4231808d2b3a2a141d283c90d222222046cab5073a078a03ec2cf02f61c2486f836b06ea10c42318bc901460434ace8489150a091c14f832b05fe2b3c5648ad51c722b4a014d16f005200740468ca71a6a391485e9135212a329409a822b0142527c03e816f212a08ac72281351a6a031401891351fbe639495e8bb680fb031465285090a1e18e489498550092100403e8dc48143425485e822b1c8a04d469a8f5901420604afa848d0a262452050d095018a44d4287851122523bdc024840100fa062c6e295f51fbd023600e90df011a02fc39a95fd0b1e0d4c1a780a1056e57d406540bf86ea0232050c53d0a1a144c2578038811b0ddc29b86d9003a437c014872d0e12028405f816f09421ea4b5781a7011a05a407a949f01162af40cb819d17d20c745f041a7882e12343448513181a3bb205fc72d015614f436c941921be07fc0c0848d056e26ac0e285130a160fcc03780bb017e30343b78e931b1e067c79240bf8d1222144f2934c81770e741cd888513dd0286396801d21be14dc36c80290a760dac2878511014205bc04a87a907ae022c05d98552b1a527a05dd65d073a1dbc4918daa8143144428785090e5a02ac29e86d92832437c0ff8181038a01bc0508bab121a1dbc10b854121e102863be839d07362214b2e843913dd00a68b7801d249a14dc29d80292bea10c4232848e80735164c1d4029803a11b4a5d92fb249a14dc5e4853b0072221c284818127f61ea200ec1a7017614ec05092010886115cab380a308be05d406d853d29da1b8c71a920f06ee0074a80861b043600a4ace8ca5122100a6a3486f9113202fc01485130f9e18fc24a40bf8a7a14ec28780be803b270400e96a8814302ec29e94ed0a76075425980d51fbe37140508511033645020eac0bb095245bc29b8c430a7a53b40c0853b0dc638d40ea815f0c720d641a9850d2d6e02dc48e41d58952002c3d486192d9e262a0d3c0bb0a7a53b424b853b0a4a1bcc98c9909261e497c3719201096618d431e949501aa45bcade891707f217fc28891bb034e0604a4f87c50f26272c3b78c2b2f1d069e0ea834f05b60ab463040bb8a7a53b429d83352402115c0ba845f01761cd42c781a7194230840c88c04834f1cd434295fd0dea14f4a76865106a223aa05dc53d0db214ec19a92012ace4fbc051845f02ea115c06d94ed06d61bcc1ba872d01761adcc8181a72f96266444b839b0c0a4aa42b98c78834f144423e86428177506444c853d29da0eb405d87cf034e072465a896d0eee0b4c65847cf8a7a32a205dc47f17225724048814b053e02ea1d6c53d29da144444d43358a7a53b429b853b075a18dcc7e8beb01aa1f3c39a858f066a30823e7c3ad0a7a53b40c0853b0c6e14dcc7e8beb00ba2e1c1f5916f01aa01bc31f86470b92173c36c872d03ca640c3e794d90a260724c798ca10af22cfa3e7c5370db2172439699030006172c24b85250ace5624ab58cb51c422d2a1d6c53d29da06041d68735079e57f21d6c53d29da060436c84970a761494379870906ea1cb43e784b301aa45bcb78868908f60e743b783ad178d1f3e29e94ed03021bcc8b78cac8edf1f3c3b78381160532d64b6838531f132c65a5877712da0d1c92b886919362d7c5ac8dcb143532b6a4f853d29da125c29b853b0a4a02543d481692de211ac04696672b9e1a2423d839d075a2f1c10a87ce978f2f1c83843adb27649d41d6876f1c4132a6026983b0a1a27ba64bce41068d26ae323863f192e26aa5e3d6f71f09262e5e38376817f262c72290bd212a371489480bf222d262e02480431b7102fe09a80bf1315325e28984949927329c5fe4b9780922e5a635c6410c96125262bc6f317fa310ec7e83ea8c3318643714c0d875a303218ec691063930aec9d83ad1c4249d2606d13121221a4489f4c0b883a58825e3c421096619b45f549178dc64c6492f930f0c6a18ec248849509260fe4a4a42b7891a658c95f4107856e041a31cc6f927f50eb693a993b0ad6639a01cd4a3249a18e41d64033807237d47d18fd51ce63ef448b8fcd006608ac06683010802471a368c64f0da12ebe2c88bad887657da5d5c6892f6e59722ebd7130bad2b868988d31088e444a14fc29f23652af66498c570d2232a20ffc1ff03012a161dc8003054a0a84b6d4a838b9a172c323863f30c5290e879910120e1281e69586911a65273eae7938b0649246e7f08f910d223f4247bcf011e1a1a447834337866e3e6a3b8c0df02f61dc23bfc139025a3ab23b1d17528ed1d7e5048a0d14224ca4507474d992e57da391cb150c062c5a347c03325910cee028948f07ea0cea302cb5114222be4a8a8ad48bef47cc34c45438caa196c5094541842a290c4fa8a492a2a298a20fc41f1c7d032e2a080cb0322065c72845419e1239b40d18fda89cb076c476402980523c3c73981a31fc5127e06a935a805300a40c581911df50f16a3b91d7014d07e60cd81971ab1074e23692692659072648d970082a339cc7f181ad1afd)) (q (ReplayFast.packedGroup 6 0xa46001829110be30c2136c2f304da2802113cc3718ce089c0018c21174e1dfc2f78c908a271ebc3cb85130f611596431879710ca144e95681df0a234574c1582fa8a1f08ac81d449d81b63fca21ec1a50356394220bc66504961eaa1e7c5a3079e06540c58f42879f39440c78eca875f1004203910885cb000c20583ff19150a661c08846834f26344e883bd12f103865948b55077a2c62004c0090a7614dcb1980e13212004436c86b70b921ac424e8ca331e62d52070c011169a069c1a1800900220384c6182e50e6a162465540e1834e002429b801106d61494070858f053232820d3c009034e191c1c1c58924fd069e00881a716990c2692b963c80a7012c029420d841a00b214bc99d09210a4e396920a834f14dc008836b05262ca2004c00900222d32004c29706ea0a5c0d3853700220b940048b2885cb13242c5856480130a5c0d38011053200441b5852516c22d0c99b88d52bfa163c3428807163200242ce84310a16548214cc56d16850a5e0d38a670a6e00448b78b2900220dac149caff16c22d0c0ab856d097263a2147d4f5141d09fe1c28b00834f14dc008836b0a4a069c1ba916f01c1069e8b7801106d62d0c5b180ffa3ba2bfa070cb6116522d8c0708b8b14562adc2bc97872d1a462c3678a7302a650fc57440e1a816213c9128b430ad60384a00818f24a503862b580e081f72bfc1c18a5e81c34cdc430894080d7198444a406990ae23a48f4401d96120e0453e401180d6007416296b5228e191c31b801100060ee423195970a76038436e83a732ae51dc14b92b90526324407d850f144a000c5d3844700d103ee6108ca1033a31da070c01d00d6004429d853d077e0e9a008c01d00d6565c0088421296a110c12980e100060ee431b91470dba5ac43a28beb0ee2520c030821b02ea05f407f9961144a01a6001803718ce30846438ca3027202c40d3401184a6000c1dc8c3b04a617242e5801100d2014462589de8177607c92f406b8a6e0a6400e82c506ea1bcc5fe806b0e121a248b780bb04fe0a4cb7884312e2102ee14c806b22de007416286890e121bcc5fe837501f602ec287848f156a0a4cb78843d2dda060205dc01d053201ac36c9419058a1a2439686f306ea03ec24682b70922014428583f30c9e10f44f7830907360ac2035c01d05321bcc29d82c5228e0dd407d930f12fe0b941df868914ce01ac28485110a1e16243bc897b091e5bc41d785eb051e078a035c6890a760efc24682b7082e1244028850b07f20fcc442864f00d602ec4f2806f20820ac21dfc04b10350b968a380dd195e616a147c2c50de60a3c96386e3047e231a14cc01d05ca0a64afe873501a6012c00e91470a7601aa172c2e50a220a64afe8735003a0a4c48e42e5853257f439a801d05263f7c87f819d22810a261448fde8533007414982990a22163c39a82c5052e247214cc537003a0a6414b82c4853303ec14c87350dea1c7c00e82932a92124415b939f17fa0d3caa881808533007414982c5052e123428981508527053c92e428f85320a4c2ff41bf8cae48da07dc01d08420384a5a8431079e451c3a2861d0cda0a3c3798375261e0b14aba96b1037e59a429b86d90d120ac41958061105a479412d89b10d7a0efc17283db01f61dc40f1428f8de60b1414782990ca10f3e00e94ef079e57f439a861d0c72012c034c53d00d118e6afe873512cd0f3e00e8639228e0f3a31cc01d0c3a1cd42c782c5052e53bc014cda300523bcc0c98dc0879f1874a77801d0c7211f41e789148c7318e40a842af8cae0abc5e6463981c21084025806a8c3b007421094b508621444289861d0de619b416281bf2305187600e84210c3a57f439a80e1028a0134035461d8a26144400e8421296a10c44c782c48023108429e80110dc5186e30d861d034206946ac461d9aca06ac72b461b9b5e3b440cf8f4883ab32cc0ea437b94ca0dec8fe41f9933a5c5a0a8c15103f2372230cc66b2945181647b891b0d221dea2f7c0c719f5150633a896e807b028c01e42798d7609e2271cd492dcd04ce0998b9e898b197497b42138632084a232c37d1c0d117e32d84e2874f0e9ccb144578b0e5c2a21cc4c531510f9e21c91cc879304cc6eb43c3847607921d6c5b112090e9621c889882ff197c0bf43598cee4f6a034c42100d10cd606183c2863b15b45de43158d86187217fc6f713c50a7e37b89da850b1bdc4eb41ff8bde427a0fec1951d3107a685e8e451eb22c1481541d59b1e351c0d08d5c834f10141f3408d811a5e3a086c385192d00a60cb819b1aa5007600e86dd0dbe00a451440bf83fa43d2014c01d0dba3294014408d90ee364a014c01d0dba329c29e94ed003a1b74014808d01433f7c8a081971ded023629e9837062a60ea014c01d0dba14f4a76892b00f900760148ca5003a00a429b8c9280fb11f448e40338992162c2af40298a6e007401490df17fa1b64ac640298a6e00740b9853b02f200a490084b300ba035401987350dea163cafe80cb01da269c85a403382e61bcc5fe89a701da190a014c01d02fa007429b8c5718861cd437a8bfc803b00a40ba801d006600a40bd8fdf228206447ac401d805205d40198029003a01f4289848d019e5704a3b407d803a1b64014817b03d200ce014817500fa1444014803302f63bdca3b8ee0806714dc00e80290a12) (ReplayFast.packedGroup 6 0x13b23eed0eb200e43345e287dc97173ea45dc8b8a87931be4bbd4135879204d24dcc52100a226e25f0ce432276136488a481180062f4c602958f19310906b3c8241102127462ca8f8c826b39ac4e881311b9904ce09991591f3a04d409c8dee977b18442f24bb98b2e16547d34bb7a1c613fc75f4bb380de31ea5d5c1371ba502bea80823d0cd602ba5cfc4f509a52e560ef866104f91fde2b4849b0fed159636385649717436c2cd8fac97030ad415741f796b607dc52f4b71b1ce2d0a5a5d173262a48d2280c61726c113e627c85011d75175e32a85d69613180c62045578976155a582c4bb09722c7a574c2b514a52af604c827a956f171433d84de956b200c22f4aa98daa2372106d74d291e0fd41064a858592516230ac2b514a9184e1de8afa84f7196c15a824904f5074e92681d287e31a041f886130bf1081e30a8206840b081430a85fa8287050ca6a4a7da1aa434c27e8eb694ef1a0c10585fe94e71b043618a92860f08ec183494f929e5c72532c7ff10b250ba527c6c3177128ae43188612cde249a500d6bd06590d36169834c93c749d45a649df8d8659c24edc3d51381216e92b885b17991ef62e186c50f79275e12e82e103b1259e31f98b30929081e103948e81c7038c86e48eb92ce416a05fc0bf20e50ecec3092690765226644c88eb1f7106be4828f05035e391a4e8c3c91cd637ba4e5c23f2d5526ae8a382c506ee50fc9a749a7a8b20b6c4e28368931f04441a0498d938e158a4c5cc4529d90cae11d832a92ff1ae435b8c8292f31f14bce493180ee01cc49848d3b27a311446984b292ef5ac4aba824184821b9a21ec43d1b563b2c0cf8f42887b10f46b181a11aa525be6a590d692cf42fc7ff927d1a2924d64968527126918661ed8619274524c64cb96169253096c5d9482dab9e20b244cc8eb1131248e24596650919246e87498572129245e1c28af091d723ac02c8e53033a392a486c65716e124160d181a91cc523de0a195ee91d7063c0c58ecc8f230b243c8802c91d34c8462797708f571b0c16987aa918f0ec4ab6489ba27a3bdc27f912891333c2c0d08e6e912b424484685971f1d22263369758908f209c4234877898613ba423d3df15b503ee16e8964803b03ec00e482da2ca0aaa202c4052235107e895910b083e136471f482787162b6a40dc4d90a5d1f3e06d8bec8f8b1b0435f86c315511e4e53b87188ed705c427a475fa1ee43c42cd8fb68bd70e141c68a4e85e718f4155427196922c8c1de8b12836706cc31b870f28c906ce17981b304e217acb20870f22ea194c5988b3d16a22d245088b13169a1b3437784bb0b8610a433a8827232609244308a592c6a2b544bb8a988bd7590438786530cda17aa2abc67522fa155a2f5cb31167a2be45a88b4914222c4c5a684290b86092c4134271939a06cc179964104e21c3c3368b3115f22d445a48b231626284425b86cd0d8a0ef454c83678b861bc416996d522b909c6b20870f0c76130c2b1815309de040457c8b49153221c450841b385e606cc5c0859106ce09c450d4367970216441b345039416284c1de8a0886cf0d9c1388a0c86cf45d41b382718ef259043a285031a6209bc138909125b2409a281c70f22ea18ec31a87632ac648020d9c9cd0365124e616880e88e71bc461344018a4e4a9a1b3ca0f1412300450b42eda0fa2a7a0d9c2f30e1e19b40d9859117020bb45818a1b21ca0db455142ed97020bb45978af506ce2c3a176cb810d9a1004430920322c61d7c17697bd05390bb657b932915e10a7654b9329152106d6a4a849283670bcc0d98af516762cdc2b9838530ee59045998931126a28348ec8a94836706cc1799641036a149c579892d12522ca45968b251416613c8ec8a92836b0bcc0d9870f0cda59040da8aa3165a2d6458e8a1b158212dc70d41b58d9a15bc20088630fd21c3c336863b2c8206d40c281830ac651dc5ca84b5188a140c1f0897a836b05740da83df053a0624239920128ee51a44bd83e105d9100691a941d0e2d0bb62b786cd10c61fa48c28af3125a2c9454991d914150a76089967b00e607b48709111216e40941769588836b01c403a8113135906ce17996410de61c3c261861d22ea13bc09f84c30c7615742b384ef02024e4442181530ca618f431a811102e21e4c3668401053a06cc1c2876f25522bfc57d8a8915e228148a486750d8e077c4b6849b0bad06ce36688430e2e219c3b581b5036602a427f897b1f66106c1ce839b0bd64524a4a429d8b360a743e2985d21b10a761bc8195053a4c823e2c56710861c5c43288030f8a0e741cd85eb2bd2452430094952016287c249901f153e0bb485747c5a64211f4878440188023f5a3c9caa316b22c0c4388a1a8803159c42186cd0f261c5c433873f037a06ec87b91211dde2e5c697839d073617ac08d80310b3a57a48a49495247e100485b821b238d1e4e1bc83850ede065457d8a89140a5ae40ef8e7e85e70bcc4e687350eff51ec874477d90c21dee8b1873d23551de68708fab0b2e43923b8d0e11f56166c86c47458ee21d142cb859922551dc67eb8fdb0b2a3f3a2f5c5eb0735183e114860e8e8b44c42cd91388c733f7c89e8597228118762618baf0abd17bea4886e68bd757a437342f38e6a43a41798cb7169d0bce7ef913d0b2e0bca2d1ca9706e6283a179c5912281))) (q (q (ReplayFast.packedGroup 6 0x2602021c0410012001c0a7804300aa1b8c2da81791302461c0e2405581d20102021c0410012001c2128179130244342d48a828083001c02080430dce4a043704043800e010406f8003077218dc21191970dca16dc0bd8bea8083001c0bc80410086001c00183b915d61ac44bf95970b9205ec64c8ca319222e9c5e998f3088e13645b34043ad6a0106003817900821b9cac38007008605bc373800319323154648958d180a2f4c5d3991b018a2ffc44784d92735010602080072af205e4021800307722bac62a8c67186e32445d3826d17a5010e0bd80068083090c36d8007325218dc0b7817924be0ddc2038bd6800f010c07080ef000e329436c8139009e04f402882e5000600dc020804d00aa04b43a1875d034e565cbea84d501ca110c1d6822302e2089a111c04b009a190a0d3d5a700a2013c02685c90b96565c62e88bd11b2236c1f4993f18d231cc5658bd4827b04f41178223187d04f66348221189104e602186370e1e2dd45d2412580960e9a077c00701d31b7465240e580aa000c2e585cd09aa14dc42f98611916560c14840e18b92173c0f580070086329436c80c180060ee42e48c7118aa328c61b98f3018101ee00185c900f502c600185c90a05010e00183b901ca03842e585cd000e0024c308ca50db20b9405883ad0dba03940be80432b2e05cc0018c211922319c37d8ba7180a04e4223833481cb02c4003800900060ee43238637130203945e483eb08ce094cb3c86e30b6203a2072c981000e002405880e518b103a66b882cc81cb02c46528007075a00242d38a8281c305f41f540b181c2172c2e680070012618400180371842321c62a80b100920ffc65286dd18ce04e497682fd248e2fbc0cb8193194211f45dd40e181c2000c07285cb0b9a001c0049861006e17242e78c21190e56346518049194a1b7463381390c1e07ac61b40e188ba001a03dd58d01c1002629c8008800f000c1dc86b10b92001c07486e7027a08f409280ef329209c43ab897f15d655f40d38171133232e403d8c2119222e9c3a8960084e301cc511423d8d6225fc1f18183000e03a437382710eae000c1dc863700de108c5f5817d024b03a437382710eae08f40018c9918ce30dc5e984d9024909c6003957d0d6225fc1384241a2ea51ea021c04332ae2892074c0e90292288c47980e9994a03a440880070636062435b86b10b921184003881101d2329418d98a12b0262cc3ac86db0be2090431b870f28f5090632386490d72058c5ba83610482012c39089668637000c1dc863f0c8e192431b817508d626a4396957517b647bc54582412b025b9418d82a90ede31da120d0190b223282074c24101d23082120c241030103a665286db0b9e0f0c0588c1100060ee42e48c9917a6301462a8ca3081213640748bff31e62644c104811aafa001c608827180060ee457585c904e1101e32486b9106e0da2072c0b1183a03346094007800e204407286e70eae01cc51180e50dce001c3ab80610dca1ccc4088b87080e62845d8440781ca1b9c0038757046e086c2c980552b022f7cc598759080d0396072814914462042072c9ab0e6620440728189135326a41bb40e593561ccc072446184761182072c811000e05d42c984a701c926a66018c2892e7000c2e4897313120ef44d4481191e620425d2d47b18e120462c988109357001c2e485cb0dc249ec9ab47599856000a003c7590dce55644d58007144703bc3588a22800f1d64003800307721adc95586e72af2317400183b90b922bacac449ab935623ce358897f07c51d663588759029223cc0778a2392fe044a479c007030a1d6400183b915d605c4358897f129a51dc32147598eb2001c0c4475993561d64370873300060ee4003859315d603922f8c05500060ee46398bcb185e2f94b8d822911e503960438bed00ba2fdc5ba80e528f617c24d5c00703051d6636d85c08be3000c636929b1795101e5d28003006e48ec94987f1183e2fd494b421f862e17c2003c00702e61d6437396b5043d0f8e4a68c38843f1d6437385c10e66087cca19901287e0dda10fc007176a1d6437385bb0f8255e4aac8593043e0f8c9f18c3887c704f42038003006e5224076813f2c5213dc51283e28eb32ed400385c10e66164c36d817313561ac44bf894d00aa05ccac38003077217242e585cf0eb20ddc5118bc126de472410d8bd09783288c32486b906d20154a1f831717822f465ef8407000600dc9494bb582fa001a09ec13d187a307a003c4070b26001a021c04900862ed21f1d73d07c6307a203c003080e1024647400797a2001a614cb8700c2017c1a04c038d722e1c1a992d097a3164c0ba8810974b2f44ad043e3800600dc3a1973d250a323c60183e31749001e0018c9919222f4c0038ba697eb000c1dc8c8097af4d941fe80030772327cabb8c8d17ae14bc5fa421f843e30a261ccc21180a062c5f74c158b6e1b848cc86e4827b04f409d8c149853645c6264bdf808e01145ef4bff845a0894ac38c38843f089410f8c2897c71a245ff4bdb80c60174259412d825a30540978bda825b04b409c8be2986343d42cd90f8985b0b242774a0194020c9a615c3ff08123212613d1e526ba079401583d684db111c1364c0d881e10348914c018b961bdc21d945097fb00440024be9a2ca479c0f64bc58cda5bd25dcc51f1086) (ReplayFast.packedGroup 6 0x1acc29d853d077e14dc27b848b0c9e221c89a90952252445c77b8b97075e033445180370f961f4494284a30436016c09596c11c89128e29e80090a764c9c48d959f1a6907368ce81cd09450c1677490b1060a4122449d8d51889223e28191bc90ff4b84321485f8cca4cf4b44827690bb0134977484b8a0604a23f5c44307725814224842707c7125490c848a818303041f147bd87aa4dd23dad64114250dfe58787b5159a2c6433a87bd161a28241bf8b1507ca5904578836b2fa10dfe58c8a911412248449286cd0dda0dfc589856f246a218c8ec8aa915e212ec3978b1086ff2a4450488a10e6614fc1ba8af106fe1ba23decacd096e1fac58988a1137a0dac1ba8b1514121ef457847eb896e2b3458c86750a4e2fc23dacb0f0f6a2c6457889170fd62c4c39989bd162a28240358a908fd715bcc3b886122c62824a7a8a908f6b2c3c366871106ea1cbcbb588a114a240641c694130f6a21920c5c52703151ed64018b1914a21c3cb208a090a8618d422f8a4704920d64391420dae9a0144106472fb04618f48f745eb8ae60e141b7887f058e213c430915a848b06140c1959d27c60a0a0e0c24b05a60db471c418b8ffe1cfc3f595730b3e062c91c4177b00a091201cc1db314d00764fa85eb094e160c29a974f003a4ccc0e181c102ee4becb7a8bc52cc202dc01084c1307a02b46418121007204041678235149651ec64e8a3682ef14d4ba78177015917ae2f5967714c117ae9999189115a27d43328a6314b6297c52a82270cea1b3435f952b08af0dcc51c401da312007422b872f115a17aa397c3432312129c607930f22ea1cbc1b582c5073a1ed4538993b0ede055c0ba8f248f6b477452b45eb868629bc53d8a7f02ae19d42f5884b0ff21ed4bfb86cb14d5212e1b68a3c88af007422b8bc513f5115e00e91892b3a115c4fb89fd13f660fc8ee401d915a212c999801d115a212c42e89fd02ae195c12581f9147d2176425885d06e2477242ec84b317627ca00ec343003a29d40ab989913f1212e456918914e229b41c28675008627da22ac45b08aa111a41bc78115ed206eaa4848d0d0261823ddc57b1d991e9ea068a54844f089c3dd8b46866b1e9c19a48118af21eee2bd8b2e8f570df458147a78af215ec5bf47a1a7462592113c5790aee2cea02cc899044e01623c0c36f152d101e25d840682ff1334105817e8c671714a2786328edb0e3452b40ed805a26e407688968ebb1a049d3951907f2514c266899c8e9f1d3c910475982ae1b04169836f0dfe00fc42786312f451d5e33b8b808a47180c2914751871a29423a7c7ff10ce61da37dc6753085101e36a84068d7b1bcc334896e8d730944a0386ab8d56137a27cca7d09f22eda19cc11b15b90b0611582c10671000e0018be8815f000c05743c980060f220a1c00302851ade0018a848d63000c4d3431f80060c7a328c00311ed19260019848893b000c24e4039800600e20a5c0030295005e00180168c8f000ca6d4643800657ba109c003042518fe001911c889b000c226463780062302313c0032db5122600184888c4b000c48846158006594a307c00313dd181600198e08be3000cb9145ef800660ea2edc0032de1173e00196548b9b000c91745cb80065c62274c00309d1022600180888b93000ca4f455780065722299c0032c55145e00185168a5f000ca9745038006534a190c003064112be00194d688cf000ca59409180060242230c003109503c600180f088bb000c8dd444780061942210c0030d7910664188698880f17143d0891887ff047c4dc43eba7e22bf21e5c3cb07490fa6c268b2e87c728ac8c743ad800651621d3c40d0a664a64a4e42978d0a0a5a1c4c0030dea1e9a1b3ca5707122b4a19acb8d0aee2e2218dc38b2a650b9636186bf15350a4636186bf154909c62bc8b4a84db15e40df425384a635dc0cd81971aa1094e6df8fd8847b08b49a5423988765d02085c10b0246516c00c82390c0908d600185ee835f0e2c56e41398c2a283202cc899027206bc02c8e4a844f06740d7422380060c7c1cd421f800624aa102c5750aad07e61b787aa834f090c498419f931a48c20c8c6c706cd05fe02981f8827b1cbc5b1413983222412096c571279d0496341820481df1b140bf40e9846a087a072c6d517b9038636385da818b1b1c83f40c18c4e1892058c6c518bd01ee1be88928087199442e4041880614ba007c6c518b5001e01a800e8007010400183b900f618dc02e80630086001c2d98beb000e0104025804d02da30145f7819f177501ee0218125008101561b88b7680870104028804d000e000c3ac804302ee32646438bef10362f4a021c6b700060ee427680410c8e18dc235995f00a201343dd89728083010c00399150081010e003804101be010c02a86e7323e1d5a02ac043000e4a3402040438082001c2d68c14808301ecacb8007008601ec3b680550082000c1dc85c918e2319c6518c3731e61e0203dc0410086329436c98f70181015607480438082001c02186e700aa1d3c03a925d00861b9c372804100aa1d3c20c80070b5e12ba02ac00307722bac358897f0dce001c6388c5500aa05dc5d3826f0161015663380030b922f4cabc98ed2b11010e6528043047e616c00340438db6000c1dc8aeb0d6225fc03d4041800e01040a78009008616cc210854b02f2)) (q (ReplayFast.packedGroup 6 0xdc4125885e92331cb4984411d87f2160c48b811d0a41245e2c183be92230b1484a43bf87f20efa484c40d0822447a482c009028b0514321490385ae0d120d9c0f12cf5002e00581b2841f002c107450b8016142a076c00b01d90a5e005829691ff002c8cb48f9801630b235bc00b0d6d23de00589da8d63002c358419f8016067a3c8c00b0f211d36005874c8da3002c36840838016020a479c00b25f9236e0058d06918b002c623444d8016113244ec00b12111e9600587a48c1f002c30743d380160f4a447c00b13cd21ee00589e485ff002c17f485d801626ba14fc00b053d12c600584b0850b002c1424851801627520b2c00b02c9210600589cc8f57002c4e447938016271a325c00b138917de00589c28b63002c4e045ab801626fa2ccc00b137514ee00589b288e3002c4d8431580162692164c00b13450a2600588408507002c4cf420b801626720ebc00b1335045e00582c8805b002c0164079801601e2031d397210501869cb908680bf002c907941907f20a8c10586d90a3613349bb4053886a111a028cf910b323e2a027c08f0b21013633a85f680971954c39401bafc2192a005c053009601340058061003624dc02780510b5a2142028c05300c2013c0058051009a14842d98288809f16c42d5885c8037018402984a7022e013c005805f0036018c089898500c2014c2db88f680c7018c3c9804f12c624bca87893e822f018402985ab0b4a23ca031c06100165cba027c117009e1e4c4b1895b126e195c33a88db118a21ec366857b2a55013e030853f0e66013a030c00b00a6017c025804d29da0a0a02ec08f175d007e0b988768017223c029805f00ba587444785670f261c44029849700a2012c026800b02c61564474839b06f20e748a48061128e254c33c86cb10ea219c39f859d0a4a007ccae8936803f14943c981631206007c0318527125e0c5443b939103ae258a030c04b009a223c29d80528017223c02f805d00c2018c005847100a6012c026853b8b562472238c06100ba013402f804b00c614ec37c87930e22014c23d8471123a111c3d5866d0e69223e025804d00521e4c029805f00ba014400f804d00c605acc8a81c50a4216dc44791410af22684253918907ae5e244c4488f80a201342bd8ef3224a13fc89c479392d6227447c879290f70dcc43d47938f261c8444748f98e62227644e88ad12d523de67c925e809f0144027806100c6497c98c8635299a1b821adc65f06b523ce028804d11352276025805300be0134a76891c80a7014c44e895a91b71b0c462489d80ba0144027804b00c20b3484a8be3113923661ba88a08ebb0ad484a40ab84922ada029c75d0156014c390875d111f017c02e81c500960134474475d80a61d7446c888e862b0c5446248d98e66258c2b3924310c21cf4462916710f5223e029858712d51d764a98051009e1a042ff41d782e6075a325d20f0b2117be98887028a1b058caf344a98e5a1b92245c72d0dc1109626486f712c906160c297eb0311066eb74819b032e35321dfc5390d0250649078237077e5fbc0a287d5084a2e44635888e884b122c32585ee877f5064212920f046e1a04b9d875d00f21b6428683bf09522e44b2881508ebb143496d43bf877e123208ed419241e08dc42e811d1a0e1d72460c2c53276425245ec59521210f8e93483e28b3316644e841d3894e074a42dd8b51685214e1b88a1690874ebc5aa476388621d8a3c9c04b00a2014cc6a8bda8ec74c7405791688ebf0fe49c9467d84960dc442d83448c8f00143734645915a2be228cc6c92e95123e33e98b0890b05341a041b3836605ac43b43e787ce0fcc24f8852890315c48bc435b897210a49bd432194ca4c3215ec56b0ffa21945fc854e83273f146da81931db508d6323813e83c7245c58e41d7a2ea59041ec40bb89821bcc05d80010a3a4f1c9f1831f2bf906d66188fbc811302244424111a4c24fe2047c763011e1c24334866d0a6e1bcc341821f25c9023e26087390b1e45ac3b18537278e045c37980f106d605e4297817d03ae147c9f188ff133a0444190920f046a180411182cf0ace06d404780970c8a078a047c08f091106d69ba860109821bcc9e3851f27c623fc11180f1020245ac47c835b079a06d415e848116a2477459e42bd8ebe12041c28aa314360af45ac4481940a2a2415e8afa83c7221404782c5091e125c3b788a332762dc48ee879310ca200c57f8a050cb6287a0ebc48507e614642438481088e075c0f147638a6e4dd43b19175030a210c06f841a90874dd43b18185278e04448ba964110861c3c31d86352be6123a3b1d1752c82210c38787632ace25ea0c3c1832972061a451cf851b1e0634792489986ea58fa39cc60506ea45d4b2080ad27c614dc341c4c117710d6ecae851f0c1e4f8a0ebc35b03ae0e74442802c81831b2425c86cf05a20302281caf923ba2d4222fcb3d15f21ce45a843f78a064f0a12dc5370009059e0ed88030cd6059c22f420fa49e083c8a4868329e6096c1fb89e913ca047ca184897816a028c4944205885208123e8c0f527851f2e98290948f57017403184b301551ace0a48c2486cf0d9c5a344e989d20622327c28306a6368229ec577161d14ee14188e906be002a285c1630e99142600486e6899765048e486e689470e2c3d543bf8a1a142c26584cd0a12) (q (ReplayFast.packedGroup 6 0x79c0f5953103da540481a802b004e071c083905500ee01cc84983db022641e470a80370776040c17782e716ca170c8b3870510ae1d2c3c385ed25e2092412681fa808f011c017c02f2f0a003a017c02f1605011e0178047160500fea1f963502a60dac01f404796ca1bbc2e88b2d158212e455180471436459c42a8857255a0204c92860115be2aa4c16408198ea513c5774047801e25fc3298aa30ba22cb4560943f2c6a054c1b58b650dfe00fc42b884f0c624ab43c392252802011c2b381530ada46345168a27094e015629c816f0b75011e2b3963506d6227c1c8943f0d1209642a6888325e20ee415982a922960824023833500120e944dc811f0059011e63a8b5e805f2a8c5b1800f010259dc00783430ba22cb4560992314360b4c25c84430b861bbc02391810e9653d45b2865505a61bfcc92891300aa215c3008603060623ec4f58787295e00bc45d40478496077c32a82d3101e1e0c3ca87051752505cc4482fb13e218243058105008d02065968b510382286a03fc7351181015632a86ff10aa1e5c42b878705a6077c125992512260154c4482fb0c12182c040400f801e2c72023c24b06da0b4c0ef866109721b1c3a3875300fe011c13e87850f061e5c239918105f253d4040c3030d1d011e023809e80ff092c1b682d303be198436388711732056404f404786da01fc2168984801f027459684b9008e020436385c30dde10a432f83bd01c2164c50d81df111a2da445b986b001e203c40b80310136159c29287d90fca112409b849701de06a40c88497123e04f4125868b104906a6305813c83232da440b87e50d8e04dc25c81df001e22dc04d803130d615dcba840efb2462c2c4f882d30322205427d917081c3038451680ef0a9a289c510840081df1804a0c8a310c0628d2070c65f03be02c45a8409d813a2c72063c1df16d222bc40b81530fb21f94077409d965a197c0408a1b111a077c5b280b111b22d42023c0471639016e2bb989a808f2cb44a585770102072c59686ef097223244a58ae70d8e10a427880c70936103493b880f244a5b6440b87e511c204dc1de810300fe20643c48c1b0b8614c43f987ed0fde1fd43e49285013a06a40d181df008e23b402d874b05a20b5407083ed07561cdc4da89eb1176488c47d40e1a4ee203c32a80e080b749dc29887f3101e1954353888100b61b5c070c6732c8a0994b6b405b866225a4b1240478f921e6c32a826901c20bac17796450dae0fb418583ab008e1cdc0f8805a83bb160c48b951883972cb458e84b901021b1c21488c9129649dc57384f1102e10342ca87e5026e07743f881ca827b04f42dc41dd818e1f3425240818ba22a9c47388e5155a10a41de8ac109720d6c2c987430ace0204464927715ce13c4063880f102e14942068497244a1f94b6c88e1026e01fcb9887610f9a1d5491d809d043607740f684a504360ae42dd985b1fe253fc7f44081954e0d6c3a18593155a12e42e88ac1077a02043f187fd11c2137409b96d908225cc43b287f5039715dc2984081955a197c1de8429255a1f5c9fe8449287208a406381e10102099c3ba81ca83c30784556413789720ef4470813709b91d0e32f8aad077a10a447288e72442252c953986b0ffa1fec11484110fae1f84224943911c2031c09b87430ee6072c0f0c86f158d072e0e5826703c10d6e5568aa715760d6c435856725622b1a1adcaa70ba22b041ad8973158d21ae5538aad1576174456083bd0852149c558886b0b2a541c3009419158a180c563486b8ba22aec5568527156221acc3c8aa6930b12e412582d306961ecc3ff855493030ee48ae44c7898e0b8c21049739576126c55344a984b612a24aad05b0e42418a0f9cb2903e60f9459248ab8cea10a449282bc8ebb0de44aa4695858a4254123cae9141507ce0f98b2d14161cb414982c50eba294a0f9c8ab0d2a282c3018b27164215ac33a86550b86091c43287d70f1a200c0f98b0d0c4b126c21484df2e7e09942274247a43a5034567889f14a507ce30086f3048e0ad4529825903e5091e33686750de610c40f9948f0c4a091c0f78a53071a0a2a34ac6550d2a20cc3e389728d2b19d4a7b8695161a19b450582b508621894529497f886218924b9ca0b282e2a4a455c8d9164503062bc80c08fd7097c0af836486135ef41c283088e4f1c9c3968b0111562be44b98af5115625fc2c5979b15fe1a1c3f598b515e51fae10e8afd22d6126c33184d526d6215c0ae87d710061fac620860112da1094af185e892ff2bfc24d8af70ada4ef45798a89002a215c2c787d72df660f4b2493e3077256aa4b9c8ab15f22bfc24d897315e64dac4bdc52710b21cfc2b8859c92e762d457b8a890d8660ba455c7310e4d1d6e27788ab09e91c9eade8af50d0e1c942c68af70d0e1c942c695bd115a159c39388490dea212c57f8af90fee06e43ad491d8a4e2bca3adc6f50eb624740dac5c930a906360a981b9031a318c0c78daf248e11f40da496b827e491c4ba84ee863f130418f4967b0ea61c218fc31f3079258e8b78b3a879711c41e5860e92b731143a24953a802154c2148b0c928f0e1464d432b84620caa49fc209073924de1bf8b1c926303c40894793a45a0e543c9414b81aa052a497d81d1d9124ae0ab82d306de5554a9d4929af1a1ab41c293d8924b10a424d91a69243) (ReplayFast.packedGroup 6 0x255c36c8b3b083a479428c8c2722ca46bc5af40838cd21c3c92f800f0de60174261816102ba05cc041887701f61b6455791e481c3013c0078a1b07ca2c0ca7a87b30ffe2d442c88b4703824fe45968b1d01c21ef2027c3e50cd203ac00786f30ede078c5a88a1b16060bfc5a386890382176c0278b2c85ff1624334870f01d60f940f1876f09462b7cb218b5f14362c0c125836d05a61bc43798b3b08761924344808905fe054c0ae81730696020c3d785191659078e007876f06f219a42b392a9070a590c57c8afd2486219440183cb053e078ca7b860123ca45bc21d85cb0c921a248b283c305fe0cacae586e6853f5c8432486890f560a7a1e5c00f070a2be4954876f0cd21bcc2c88af70d12022445581e3079610c412b84468ac7003c5a88b1d168e48843fe89250a8b19c43398bfb16bd03ae07583e501d6285c5b1856715fe5074bde925710d2135e43a8b5b17f619c438c40eb942e25645b18b550b861b1c33081df0a8a158c57f941d05a60db412597bd324e1ec43d7822b255a1e1c3cb8c0922ba4bc4c4488cb05f603ac26b840b045a0ccc3a4456386ea55148f781eb0c7a4034a8688268a8b003c50b8b4d16c6159c1bc85450e5e5e145a18b19129210a422881f30ffe4f4c027454586f225645b18aff07365ef4c9382fd0457077c33086c704960db416987b10f5e4ab43c3879722ba4bc4c4488cb05f6102c115868e8a63171433c84de8a2315b42b98b468207040c2b885731675012e3019277101a012a281c1df0f8e1e5c28844958b86218c41e8564851f0a3c57b4445801e140a14dc1c105350d6e0078bfd00024c2214dc2b5149103a65af851912c503568b78af4803f1bbc24a400f915a26f439986f32cee003c29f930924be1d6c31a863b0c7a0a6c2e0801f06b605cc087817d088a54c49ff84232ab61e949ab80d52d32025c016811724c603a42ff4445801e1ccc3e9435b82924baa14dc73302f24c2200fc89d2aea4caa007c9bd2cee007c14d800f0e662a4458a88d906fe28245788539070a1ba214dc01f0a9a26f4017829b03e62bcc60391dc853726f400f829b1536228446c8a1306d62bec12582d302ae59b214dc01f137a00bc00f87330af222ca017c02f16b1007e00f89bd11b259dc0a8cb47167e2a5c57b8a0f16862c44043d7bd088a1ec200fc53102a2021c2be85ad003d021e399932f02de1c3200fc7331912021c1bf801f137a1ccc984817b24be18ec2b1829b13050546b97857f02a10806b7790a682a31ccc2de85490e6616f442889bd0de626dc29c86430c7618f42ae86bb0a7a07642df85bd02a20d6c100849e8a7b54c4a8086e280a71bcc33680528a635cbc399870d02a614c4397801f165a0dac29e8aa31606286c1698b6904965ed229ec9bd16b1007e399853f2612007c38545318e664c3c58e451f858a2dc484a44ffa95e2d0201cc65b06d61e1c401803904ed13ee16d889889e3029c57044dd927e0ca2043d189010d131e44f8b26869b0e140ab834c895f1f1ca0b44a58e021c0c34f86a10c4621b41a5449d8e4e292224ac2d706fa12ecbe3805b09765c1a23fd16f15ed0cde34391e083ff0cdc23f81ff0d222de4851447f9d1e065482743218332063c6ae41b196e24c1419081e6833b2f1c23f81b1033a35aa23fcd9503323e42123c24716510a969f193c712d5021604282a5054212720fbc1f715b511ae36d85f880c301847c844458f0e4ab42e1824b06da4574a0b92f1172a1a3422297fc88d3062c433445d83be02c222dc6410c9911363448088885b0da40ba83608837160c08e920f07f2245c9b8848d0a42533c2dd440d96922c4cc358b3c86730ce459c44018e5e2cf21ffc4c1278e0eb49f143f78852126cbab82bc80bb0174af343ed82e602b21f3c6cb10990f6e1ca86872d210f563969318810f15fc043880887a30494c304087aa2215fc04340fd90aa218c9cc408788761bdc335953d275253c44a884a708d25a5c04380fd07a212bc447962304ae56721ddd3a12b7a09aa1d5c7a107bd0bce31a82f2874b0c5ca6642a9854e566c15442f7b1da3fe417b909a86b716fc5c88150866b0c0c29e8b6c8213630c19a40e781ce0422185c1492e11003e0078b72860715ec587413b827649e2010c021004e0ffa177d24b24c25012175c24b06e215b40ab9191063a0d2c3ff86a110b2241a16ad191109e489418e42b9928221848b184510ffe24a215bc4bb0f3909f621a88f70a8a4cea134c7fd1002495c35c424d858a1f2a11bc3770efd08c6569811b165d07ee1bc806a813f1bdc04f41f187ce45aa0f3c139166d02262e78088839b08c40e641e18dea0fda0d3c06f034d02c632f80b083af100c48441cb8df2131a0e3c3bf2a3106a6a0c920f046e0fe41df852106461a0424a82a304224a3c03695b081cb1bbc072419188ba0ada00bc01703d905660eb844c82830504299414b8fa20d8c17193c2827b0ec430c41379d02409427f901a823f1bd423f80d50836116c0a54107a6264062082c66b07aa550c98e843108d6490406d842300f21514c294103966215ec5a840ef858a41ba070c3d512ad027e264951b043e147a04ec72d117224645fe98e2810319ac4bf40478a7216ea021c385008500be0238081005e01fa040c00f1546286c0238b2d09721bbc162993b2cee077c2e88ac11fda))))) (q (q (q (ReplayFast.packedGroup 6 0x6c007800b10a254f4c6b81750206222424b8053051e2bd432d86cd009a0ad43248a4880a7003c00598d7020654f40a9885122ea0dac00d82d322f60c240868a5f0ce2095c02940398cd2006c007800b00f6045459e8261169a214412597bd0cea4c64b2087b1007219244f1411580f6045400d822b051e0f945788af315ee41f406a403d8cd200f2147cb430e5e2bfa115c01b0ae60e14bde925710d2251c26b41158036003c1f2808301d72cf457b85111c9a2d0a03dc01b07ca59041b5844523ba2bfc4558af0807b03acb028bbc8037003c5a88a1b00362d1c288803d165a00bc0e08b0316c65e142b1403d801e006c5a38a1b16a22d8c03d83e52c821514581836b05a6092ca0287b1124a00f203dc00f16c62d4400d85111436002c5ac81df00ee01ec58e849b2262409c22c84b280f72d6436385c300362d1c50d89692f0a45d4581836b05a6092c08a940516761ec403d92ad0456505a03bc07703da409a00dc00b0e5e006c261980501062e6a00dc963001e1cbc58182d31436092c1b6800b16a22cb4ba4815306961ebc3f487b10f0e4ab45b1865b0de225a428c812d16be006c5ac81df04562a3a13bc6690de61f0cbb185b112de0b74ae792e884df613c43386cd0ad6062a130c00f08022be2111c1df255a1e1ca0b88ed0c0252bc524421b801e23f448081df0d8e174426a84b930d62bc48ba902715fe07ac0f6950125b254c433a802700ee01cc10d913f2122142485c8feb0226152c30482bb1af6471a0ffc6cf05a21b1c376978522ea2bcc1b58aff092a48720aec6cb18ea4b2c91a40fb801e2cc45978b3715ea22acbc2893681d718442fe95cf23c9031643d8460807b041458e401b943618440338b6323ca1394531400b801e006c0058a1b16b21b1c07d8b0305a6092c1b6815d0b2200f45d784c30a06054cc08403d801e05742c8800b1676006c07d8b0316b21b1c2e18a1b16a203ac59684b712be031456f8b5f040e0fc40f6803d163a0f7c4ee403d8de619b48d7803d03fe108426784d1179e00b4920847528a907fe16e887b04c20fd48a4415d8016006c07d8b03022a16245a3411594360db412582d316b21b1c01794050982144a07dc00f0e5e16445a380e9005d002e00d80eb001e159c005872f2f0a164407481f301f628445078a132562282207dd7850e5e003c04f8b4903be1032074d7850a6e0ffc341409faf0a0dd439786750dda150c04f8b3f162a10a424d82bd0fae200c227973f04ca09bc6378812813f5e141ba872f0cea170c36381df013e219495687d71006505c63a860128322d043128b16813f19d4007918f30ee490c1bc853b05b62ae456c975f0bad002e07586750036150c2b3800b013e281457d86c703be03a4432918f30ee490c56483790ede078c10794af10661804a8540e981d6006c005809f15f6281495694170c0250644b6409f8ace03842c4809e81c319d400787af24ae21a48c78947128a28445a4822b095d027e1c2800f2f7a0a3c50881570ff250441b5824127f22822005c01b01d6159c027886510c6218495687e922c603a400586cd096e027cbde84731425027e0078af9140a2bec8c2941707c21804ba6896c809f003c0278af9309e2bd2027c675001e0e144a398b11661002e007859101d619d400d8567013e03a45d784c30d9a05840ae804f261245d4387800b0db20dfc31a871308c2219440180e103c603ecbde8a1116121ed207dc00f15f225b4a7b40e1867617e2027c153001e0dac0b984f30772023c57c8493009d023e1698385068d013e502915d15f5006e075800f0ace0f9402780e100363fbc0f1887510c2458c04f96410106164400783ed011d027e57997bd1415006e07083e501d6159c00d8fef03c5006e00d809f0012590204fc567009e038443a886122c6218c3f487e10d96006c29286c909aa1bb41f2866901d6003c379859110f203ec8c38d7101d210ec2f291e5059a459400b84b70a32141492f83b90b9611ec27081150dba0e7417381fe8037038402783e50cd203ac0078567013e076cae7801b0b2203eca4781e30e1e21d41b5886510c21e1c8b180e918a22be4502907d11da24dc14f8a488037027cae780e10dda013c1f2866901d6003c2b386f30036078c2e286cb10ea218c430920304461ab416782d305a217c44b28af915922bdc28a88ab0a9e0ca41968af1084e56b41ce86890005088e36486f3251612d421081d110e60f0c373401bab9e53ec632801a83c719d4111409f89aa03ac0708675009e0f942b391e52ec6180430880fb03c6027c111cafd0612285204fc6c909aa1bb437985c50d9621d4432886310c22084945892722c6211425a828f07c2483404f894d044638ca0f1c6170c22180437982cf05a60b444b283ab15fa2b2428a930f103e1b6c93940fb8c22180436480eb01c219d4376804f07ca19a4007856724be1c3c36d836b0e322194431886110421fa48b180e90d9a314425b8af915fa17ccb87944f243607bc1679705159103a657a97bd1419038602783e501d6286c581865b0de20b4c1b6824b29ea1ec43d7878701c2020c59680fb03c6479430880e883c72cb436487971436076c13b82f932760cbc0338b5f0a322cec2f888730dcd03ee00783e501c2020c59686690e1e497c0278a1b160653d43d782d30de203ac37980111ae2) (ReplayFast.packedGroup 6 0x2c0298061011225240318a9b11560f94543406389725fcc3fd87e10ffa1f5c2b586c525620ef405887db04ce237c43e4061804601340058a671529014602880610b2e018a044c00b1521021e2cc853b02a61d72041c6010d35008e029800b0072008c5498a970ad2020c987872d153e2a8c3668469309d020e01c800b152e15a40118a930a4e13dc548829d254e1ff454d87d7001627fc548866700722a5c2148a9f093611241dc86bc8047002c01c8a970016008c0268a9f06b6548c005800f153e22e439684a9013a122c31c931911de090c34288d308ea108c1d24023801613dc01184510ffe4ca41bf917506d60dd48ee8a888047002c011838d1471008e38884f7004624dc99487ff0d9a15a4433923500d5008e388800b0cda25fc011407b8cce02aa03bc049008a141a035c00b153d01760058a8880a7003c0058a98809f421445e908c8047008c026c00b154500ee162980b212900e6027916f0016003c3978a9915462a544ff8a89070a092c01c8a9300ba054c54f984f10c2458cbf284608073002c551803b0e5e2a241c2916f0ace15340078a951532149c26a89ff04962a8c36688c3117e2a7c01c8675309e196c49b886310c245d43f4916306d6475490d987f068a1c5408c815505b20ea4217403b887615840b1916f001e040c026843b24b645bc00588510c9219b449b8039801e2a645518a9505da2a4a011c3851511008697298df0486263a00dc46105be0b743a6400b80161cb498793092632006c1b583750042284c58a8afb007610a4169824b05dd0086005872d0042497c31a87250ace23bc1bc930906ea0dac53398b50046283c50288f51419008e005872d0de6299c43f925f0c6a1c944778379263214f498483750036003c0ef806b15fe2bd4002809d08ea04da010c00b0e5a0084011803900765dfcbd381fb141d00ee396977f167d00e60118021003600e450981c1164900e6011800b0e5a4c3cc2897a70ace0de40358a091166282a011c02100161cb498780390046284c5048a0b1166159cc2840398016013c396803900764252027c72d2efd00ee57b829316e100e601c8af705260b1201cc72d261e1cbc57887270589008e010801b00161cb4987803900764e848bf856706f2008c5928b55162a2bec910865b09360a4c3fe8a5b254a1e3440186770d2e0a1c41a402380161cb4987801b004200e401d93a10ace19fc2e186c700462c345789423159a0b445338b0f0a4e0392011c00b0e5a4c3c00d8021007200ec9d085670a9a008c45981f280772c5c593845d16a500e6377802100161cb49878039161a2c5457886c909720dd4149967314a22c642918acc80731bbc2a680210036002c39688b90cce10a40118375052607ccb3980c714b61b2425c8ad704922d5433b863280472bec22e8af280430f54005401b801e2844005872d12324c644778b4d06ea2ff45a483790dd22be2005c00f0016006c01080390046153401d8053009e09845a68b13010e2d22029c4c3300a308c0bb404f803615cc0058021004600ecb4b872f00720f74029804f0e1e18ec2ae84c9126e01dc872911306da184a03bc0230e5e2ca403b8af280a7002cba48022809f15cc428872f02de05d4027874515c200241bf404f801e45bc027918711c5013e31c87090c9201363b7839d21f500eeb4b866d22ea54f421a94b102ea00ec44440238072006c00780232f0a013459e8b431dae2bda026d17506d65e1401c80210036002c2bc91dd15fe2bec10d86c703be057457981ff03c62b24111879910ca48d402786a7313e02b2011c0390042006c376800f004601342bc805316262d240ef986b164601dc57c80e916621b3425d82052f8a054c43184fb11ba2b5203bc0390042006c07097bc80a7006c0268579004619d401c865b0042002c184805315e22bec10d842907ee2bcc9b683b911622bd2029c01b004601342bc86750072196c010800b00a6219443087d71006480c03b842909364c2cb9f844f0d52099426f40778036008401c8023009a15e404f837e80a70dd42bc9235243a326c35286a306f255140f58053159a5dac3a840538cea196c37684290936474c15e82731006137c80382632e7d013601180210036003c59e8b1102a215cc0268865243a326c569976b0ed90136007801b167a15cc01c8021167e05745a0994b0cea002c37992ad10064ff4b9f8b2131ce03a4bb58125109608c40f68e8280472d0c01c80210036003c005857916aa2c640ef8077204e07ac0f6802b004601bc1ec84b309e100e6010801b009a283c50b8a13001e284433a854300a6282c01c8a0908520fdc9b683b911622832029c00f142215cc25c92b12f1a2824bc28a04809b003c00d8a110ae60084509800b0e5e281450b8385128e03842a188650fae5d240a9808f264a0dac1208631300e2824505849b2749008600d800f001600845088a170ae60134507872f010659045028a0b06d60b4c1c286c9021a18bc0a99155141901360078a111156282401cd78522ea07d45024021803600e4bc2917506d6013422291dd020a2bfc57980210ede0e7414d80ee8043006c01c917506d601348ee854d2f0a111457f810515e609bc07d80c11592002c00480210a025c8433486f308621a2413b8089110e095c016404d80725e1400d800f01d600e48ba97850cd2)) (q (ReplayFast.packedGroup 6 0x18c0208393058a22b48378f2b034a063c6c98bc31f1d018e1c981f5115a278c02080630d62511404f8b7130161b0c123836b03ea1c04427922510b21cfc1c986f5120a083409d852700d643da031c39303ea22b44f1976d00821bd40a9816316e208343ff885904521944a16813f00e6273cc0580630d86507a114c2db0c0a14544b28978841b0e4cab9813babfa079a020c3932b860e4cafe8a4504ce1b7402040c793c6079c0fa8b71186a3752020ca45115a099c37a82db08421b6c00b871d07260cf402098ab140211ac243843c808312d42b382db065a573c162815302be056c1068a012f5600ac12e836b02de05d40b984d309aa13d49348041018e07d45b8897d3015031e046847d28c22d32020c1350f7e054c162806108fa12243e0865304d6518406380411bc63e341d38e5c808304ec0ca906920da0104707413b9d423a6c73a8e970452012409d426f9f1e3a740ca906e84d749d409c81f516e253e4ab9426787265e9a131c5712a6d098652a838715a108062b6930a825f1bfc96286c3151903ce210938b0bd1035e3018c4123ea30ca02ec05d083501c637380170dc1019607980710b6a1c6c06b80df04c2019457081e3000a2d342b88b3680cb04fc07980d700e216d438d80df04c203744ca80b90372078c2b386dd040214940028721169a0484331859f04c60194403812f06021cf456d82c10e06512c94e426180e216d438d80f301ae037c236826b03c505ae5a48a99324a2842038c0f301be0344130853f02d6035c275846d09ce01c44c18267175e09ae0028b1884cf157c1dd8f3084c73b9c4c98ed884c303cc0e1918681e75da429f814701e65da429f814704c21ad449841d383a61a2419a8c0b13050986bb485b5194e108212bc2db06c50936540817084871b0ca9642419082086a11cc1f51221066e37288ff0dc1064e0cd819283631bac9f2400b801606c211bc00b067108ae00598f480ff002c03f41af801606ba111c00b04fd086e005947a83ff002c3ef41fd801620aa0fdc00b25e907d6005930483e7002c5c941ed80164a220f1c00b0e6907760058b5683a3002c4ae4189801628620c3c00b163505fe005896082ef002c576417180162b720aec00b14c105560058b0682a3002c5ae414d80162e1209bc00b160104c60058b648243002c5b0411980160dda08ac00b156503ee0058ac281e3002c55040ef80162b8a075c00b0cdd03a60058abe81cf002c57240e580162dea071c00b165503860058aaa81b72bd448e8af8802f002c00b857f0b1a1cd200bc0db002e03841a9974881c348cc06dc00b06ee005a063d06b03fa3e2a062c2dd10a1030661295f103b102ee23081cb05c2142a04fc2833156067c1b4843f08820b8c0164079971611e427c401780161bdc36e86db108251ec00b80790e6202ec0d980c12d2e03140a6925d2972467cc90928d10a201c45d994cb2d3e599c2f885e92e3611b431f809f161a265475e90e109fa079a062c00b01825a5c37b80bb036601e43988017108251ec36e86db0ef22c8cb8d966708265f3436e865109f22cc2060c58d00f102eec5a8079801601e48c4873480f3002c39a972f00161cd400b884128f61b7403c993d017615fcc5b40bb8b5e2144b4f839d0ede431203cc00b0e6a005c420947b0db601e42d7821902da070c1449667062a17a4aca839b11d501e6185818900161cd400b884128f61bdc36e86db02e201e421085f1099e156432896670b765c6c06d83152b2a0e6c86190c91c4e431c759841101cd01e600587350d7645b200bc23b2716002c06080170e6a164c37b85c904762104a3d86dd0db6108423085f10ab61564b3d865113da02ec062833f236e0e74a578ba300f20ff406384152bae16ecb8d823902da28ccb7e8b0d01c63af45708995045a011487091c301ce3312063c00b0dba08ec00b873501821bdc21085590b921184b3d884128f6031419f807900e2156c06385b71245031e00586dd0476005c39a80c10dee10842ac85c908c259ec420947b018a0cfc2dd818909621f3a03cc07911e6592c2dd40c5ab2a0e6c86240178dee03042e486dd02c2005c359967b2722118406283cd2ac1005e2c6800b0dba21dc060884128f61bdc36d885113da074421085f10ab61944398823b018e1de40c48b232e36138cacd8016818f5c34398928d233e24cc038826a81835d2406380c10b02060c0a68186818f1bdc35980f1003659ea060c00b0e6a16bc0c140bb81763aec0958e2c817704c45d540b1881e1044202409f80161f74b99947a813b002c5a7408f80162d12044c7312b79021ec389363025901ae0c7944280c70bdc46840618c9e23a202ec1dd241e0fe42c1817e80a7176c091404d801608da01ec00b167100e619181208047002c39a824c801f0c6431b400b801e002c4ff400f8016003c549800b0072008c0358a95009a163c05d403b83be1b1c5df403980a6003c011800b152a2a4c01c873900b900e601c83850571003e007930f001e00e4bc2872d0972002c026978d1511003e00780398072002c54b400f80c2003c01d839311e100ee026800f00c212e4011805300160b6c1ba80871529003e044800f007612e4bf987fd0cce13540058a8900c6092c54d8531007a2a7201dc03b0099003e01d800f0072117a01dc0610e5a2124005803a80c3) (q (ReplayFast.packedGroup 6 0x3f48c4857f0f762df20ebc18d2e5e2d0a0c6c14f05fa211c5a181a901fa0e6c0f1818d17062c8c08d8ed1243e18720c6c1e30352053c59b82fd023615c40eb8ed122063ef490f818d1e91053e07e821f16862b6c594822f0b165bec020858b0dee053cae1422f8242181454f8b6315fe17ac8c48b4c843f2d0c59b81f715b6087c117426182c650fc460422f96c615ec11782db08c1090e5ad889f14bd08be0908aff283a056c54f421f82422a7c23082cf05b62bfc94f821f1632198cbcf978114bd087e09086c3247a054c20b8a168413048432e890d020a2e3a0fbc0fd1651074e0828a1c832b12dca924109872a2dc207ec1210212065457f80fd03a62d0a07ec0fd22de2cda0d4d16f168506560ca8a5f01fa2cdc08481210d8256fc5b19791168612e41f3884d16b61b3c1174195821206545a1856d02424cdc430940d16c61e2c9de8b1909720a0407e8b370d821bac21886850b1e57f4a9c83790352285c5ad8adb03ee4fa4124867b10aa0a2ca27980a832b631407ec0fd0212149c2b8812116c606545a193370fce22d456d804115fe074e1758a16832b03f4090810916c6149c2b886c1032a1c0442b885510b21e1c3f087e90e7e1834096859d07722b6c24b804115fe074c21a846d08c6285c04c866b04962d545ca8a9e83a7042429381210d821c0442c873f0b3a125c42a87e91632198c2c6843b2b86619cb7d837907c2297c8c286a72fc506561b58121108209fa07ec1090a4e15c425b81210d82229c36680fd0fd214140ca81d327e9042610f8b6304c21b3408481212f0e2d0a084c21f041209e41a1810904862d8c09086c102c621041b58a170cca5a3c56d943f14bd09e657f821f16c60984366857b070a048450b877d0e2d090e10f8b63169a0e341218261091e21848b181210afe5d240a9883f142d09861048b368487087c5b182090212048454f968d142d08fe0ab875906de0b4c311862106964984b59420984122d340908b63153e08fc5a197352a22544c57f941d130e2c6211fca9f04122d8c090880b046b0dcc50b421f915a2d32104c0891699074e3328a16833f058c0cf41c38c22179cb6186350bf1053e18f83988287163c01c40f781ee487ca1e412b95ae0e8c56d4125837a0d5206fc23527c50376a1f963502e6181429f820909dd03364eb802c817f487c4ba855e814f00bc5a3406581e206240ef81dc808b132c158403581be00d411d8044806b037c29c8065006a037c2d485b5017e019406f814f0a8e070c4cb88f30b6a16cc36f82890a7e00d42d481b90df222b44eb839f10a2049406e817b02da0334a3b80a705e61132066c8ad27660b8c1cf825913ae1be41a185930886028c01683a10d12189c84a8a29021244648a28243205a03342e983c081bb16d42d985a903a502fe394839a806b00d4032c0df067a01162a388f2806b037c01a80dd047e0b2201ac21f0502037c03285b50b6609848088e37212a089401a90f5019a31f436f8143017e4414768840f008a04ac15f426181be5c0c2d485b50b66053caca8259246657c4a6882a90a7e074e0e99140843f037c2da90ff0586037cb8185a90b6a0dec919826106ce5c0c29f821f1182543c11c421f848e425206fd4ef029e64841a082830dba21e414782870dbe037c10f86810bf60c4c13c421fabea21e410f80650765087e246821f121d0a3e36e80df2f4d0a1e14186dd029e497406f82872bea05bc22d81450c350a1e36e90e9050e58d410d4287829e497406f82872bea0a9a143c14f2be10a0e0a781c50dba037c5d98009009a2174a86421381c600f483e809c81bf1b7406f90e9042624cc0b7891484ff214c57f40df8dba0dac499976901be2ecc188821b0df20644b39963510f209e6230814084ef005c0da40c98f8211f4064427386e2105a01cc593038e0fe490783bf03521334290803908624f0c4ad426780021304c1e93e309dd09763c993ba808f160c29a983d098262541f7825d008e0a9419e88f284bb12b418a82a4848729e42d385a50b523f52042c6890b065b8c99680b307c20fbcbd681ef062a0c9202cc123010a01620b5c16b013908be44f8ada841350fc1c8963502e6057c13c820911f1066e2db819a8453161cc5e421f89860eb40264021804202b2106c3ff3079080e34f97d683cf06bc1c6943f02b9075e27b811b192906965f9931e82b70b1c430836f28de49448ad414180fe08e428f82c5212a278c0f38243301504ce0ef87c70f2e505c8ae88cb05f608bc2058e18822304448af40b18852637204fd1cf12a501261c3811b0ae22f6418740418dea0e4c16d80410d0e2124b7d8259287e0b2c216815f02b6058c10495cf0d6e00b40248a450db6108423883b5076217a42e680eb08da55d423e82ac80930104a1f815f02b60b2c104802d115a58d435b839305b6573c101816f02e6096421696fb05020bf437a95d5043e027cad2847d090e1f0409987bf06861bd43889037084214541d8804901620ebc20f40b1a38e1cec85087b7071d01260248945126a448204fc0410dea5bec16d868725e6451c299406b981a02c40eb912e80c7228c19080631e010106020806a80c7228c19081a51ad50106031976d00820b1437a839302b6050409d809f1f1d066665b809c82830e4c9ad806d149904ee83781991b25027e16d814080d7) (ReplayFast.packedGroup 6 0x964b1a922d0d0e1be4024804f02b207ac8028065179a213c91295fd0ace054c90f8ebd04622c142a8404fa45a159cb1a81530012163c90f8ebd046e08c404f8bcc809300b4004825b22c20f343c883c703fd0096020800113ea057422b800900020034342872b02ba29044fa954514720b44361916710ae21549568797004a07ac52d81df18ea232c7ff82fb14ba0c0424c968101ea47fa012c6f90b9228e40ae81530e5605642b38a51149e058c52b400daa8a0004b70836526a651141b1863d04be0b8c01689f5147229040ae86eb22ce0dcc427800d0d8631bcc518a53032a29a2006c9f5147205741b9954503d6296c0ef8f131ffe063c0d08f65029639e2000c281058a002400082b5001a283c0eb8731050207d44f1802503720104501804f13fe0b4400a8855109e570c2c7879f0ece0124506404f80120ad4501838705021cc44f1856d03721c840278769100e20742d084970d22126c9228dd5142a4b740a180a9141a046c0db404f83ea002439e98d3266e4ebc6ea8247020a4a92006c04f03ae000493287212dba16aca9e800c809f013c14080252a7e075c398992102de0104094404f82a60024000828103ea195c0eb873113c6009415a86f90e420e4c1ae87d11406058c50782630ada5e9409c852f048d00960048001056a075c39882810df2009439083930e3e013c4f181f51406195c028824502a60d7c0318431088e19ac95286af141e4ebc2b697a5109e091c912852f2ae22832031c15303ea00246ea8063141e059423080eb141610940438a0c80c707d400480b10ffe216400a89fe80a3002415a839314060a040fa81d70e62278c38f87210df20dac1a8800d0862111c33592a5258a215c4109685142a050c50685710236212c779400d83ae1cc40048bfd06d60a040fa865713c60ad433b8dd5093650bc42b88030d261804038836b0df20424006856d0a5e2354505404f804a0d741a7839305020912012d5c3004a1be42c780411095009647482812b86002400082b500820094c5581f513fe280c37586c305a21634243858f141e5a0450684071429009602081d70e3a0a040048001056a1cc49ad84870906163c03780252a8a5a041088a0d14063a2450a402582c6054c004836b0792194c1354001808200040f081d7004a1c84027835321223a740d18f2a809f00240eb802500020a04398872100a2648438f86f900c6066402794ed251a262c0a388410862000c05e806d00e715b4848406d8b460452031c72106f21cc474881f712aa06b40d1806d1b1a4d6c791404f809e0662028c7310e420014c8a95f500a20b84171829680a31be40c8400183ae009439087310502002403180191dda0d4c24f959d16de066402880010309018e020828127c6018cace893b0301018e02081d7004a1c8437c800900c6099c42540638082075c012871f0e421cc437c800900c60d3c5fe835306a2212c0398517091901ce9f18073082a119c0c0407391264a3a031c04127c6060c02093e303ae009439087310502057c90f95b525465b9403a8073011a11c437380910c22085c4eb85e100c502465e78062811b0e240124063912a5a9c591402580820a040128091033a02340318d5f254601cc0688129aa8a084410a40d185021be41ab9683042e0852048c0250502010413795fd024e04a40369156804b075c39882810df200240d5953f2b3a0344ae1858f0d0a4f7404880b708fa00140bc863d004a07141b48075244e10dc44389952d4e2c320d5c04103560754afe9456835701043e88d931d3a06ac83741f7a0c63a445b781ad2bf1075ebd3839305021be400482c52b7a425415a81391406046c43f8ef68177055c05d419b8aee0ada0c5c7311675053e3988228826716cc0cd41218e6204c207fc395066d03f63988584817746441a48623232902ae2b4818a801b4b9c0c4400981fa2ca410481f701fe02ec0908b6303ae2a7c57f88ad0d86010410f8b4d10ae21544278859255a489439f822f142e053c0068a5f245a0e5412c80ab020a2c6461a929504022cdc0a984b500120ffcc9c83ce815703fc5b18687142e2b6c16881210d862d54b5c888303be505c48985030772403430083011abe14b2006c787255a2b6c16881210d86075c4ac81f701fa092489b80ab163204145aa8883282e244c9788133045a102c199800d23bd02ae09080bb01fe2d8c0fb8c3501562cdc5ad81432bf908be0908a9f0d86082457f821f109e48940fb90e901fe2d8c0e58121017622b45a6804115b6075c87287212a8a43141c38a5f2dbe4d240a9815f0d7655cc527802d166e630458c421f83ee1c040904209841202ec0ab81f701fe04845b181d7153e5c0c04486c305a60de459b937d0c4224aa104ca9f03ee02ec169821f0c4618841778208843f048405d81f729ce213c9129181063a2d320fbc121046a2a7a0ebc0bb0aee15b407f8b63169a022459b40ff81fa2ca40eb80bb01fe075c13f812083af02ec2bc812103ae21848f6873d1632041442141d783ae02ec2bc940d2486090a0ebc1f715b602ec2bc812103ae20a408288610e7a210a0ebc0bb0af2048441491ed1631074e37591672a4a213a0a7c12103a628ba05dc1f7168602ec0a741a98b1a48b20c6c1630c39053e07e8b2910b606a459b814f05fa0e6c0c68847168606a408d81d7243e)))) (q (q (ReplayFast.packedGroup 6 0x1b34c56834702a900a6002916f000a163c002873117fa000437a95fd009600a43988bfd0dea000400295fd009606d4065404b81be060c07a97a080931c840f140198142006437c86f5073600de19f833d11b6078a00cc6dd001200dc00c833f067a236c02481e300020e5c946821b023204e493a807909c5006600c800900ae00040f184a700a60d7421088c70b9200dc1bc839f2a6212d400081e3094e12ac36e80170db6125c0288061287619d4408938d30ee013c0254057806e015c94680cb03c60e6434280170b9209dc3d48169012a024c8c1841507f6069c0f186dd002e1b6c46987a326de11545cf40578e620e6a029c5b7019501468b084ed09ea192c0a495f101821b4408b815f0bee03ac0be8557012d006636e86db00ae00642e384ab095a0c54028823b0d660f4c27a839b087257ac2db85c70c9618542ab81cd263a0e7c0918689276a27641554051803212ac25683150b6e015c36d85c7263a17a48e0839b03960e7c028835d276a1f3c27440518246016444294670199006636d8057263a00dc0f18c450d0a00642f385e90c760f8cb8683172be100660f1928d0d0a1b6c0008057263a00dc00b80530bca492431d80510246006423c94d9327a086c1cb80c680af00dc00b86db00ae078c0008685251a019411d806300a71a1408f85e300a501962f381c30bd2525c31d83e280af00dc00b86db0b6e1cc425584ad094e0c540d98057240e01942f385e90c6a0eac1e2839b06ba0602032c1b30476018c1eb83ab1b160d741a7818280c703cc63f81e480af0c1cb6140378dba1b6cc1e852108f20fbc23b80372d8608ec02b8731095a236c18a9147105a0e7a02bc01703c60004946812300a312841e140378dba148423b846f07de11e428e84b5001260f436d9419002e0de4aa58051009604840f1803700020bf4031404b8dba1b6c24b86ed0e22078c25684a7062a06cc02540518dba14841f78009307a1b6ca0c8017092e0de40288037095a129c03083150cea013c9088ad8809f195c432804f10c100de36e8521307a552c1f784790a3a133436d941909ee4a340e482530326104401b812b062e0cfc18a80570226012405c81351a6e08b426c943480a31b74290847708de11e4004983d0db6506400b837905fa014403081e30002018e94683990246278425091c92aea0bca030c731014d014632b84970e2219d4a9981e310ca2184253804f90061cf40278692809707cc025806101c201445f0404b95ae05dc077804b01cd0186a9986cf05a2218c430984717ce0392028c0fb0c0603a2027c7c5263e1c8a024c1e3251a000437a86dd12ee3bb413b8018808b08e44248189026219d4078804d287e054c44f816302a2023c36585790e26219443092ad240631d40ee8045007a63aca0080e2808b0814040818680830ad4502402d95f22bcc4a18af480571b342ba86c31831009e0048005029d009633186fe802b0dac120400d8862129c4a896fd2b3a124434092692da1002e3b5846c8003000416283952bfa00041ed8009072a00345fe80151396002a00ac009005a00041ca800d06d60f6c5fe91472492010492e80150c76096434382b1046600941668bb30dcd005637c8127245a096424480608017073c37340018002002c00a89f50b1a002400088ad002a29640ae802d14a2002c51c86c32fae21543f480411482058c28685ab14a622340968a5b084a295200ac1a9001700540058687072a093c00695cf01fe00b4a3b88ad00122ff4916847d04b2010400086f92b7e122424380f701d64e4c5cb844b099600ac01382e1315610840b9816f0192134c27a813503f6022c0358a0721fa1a445ce823c802b002c1ca800d115a00245fe922d005a03fc343824f04b2010437c95bf0912121c07b80eb2726132cc55816f04dd002e00088ad005a0104004800b14b20054842849b14a1005600088ad005a01040058a5700e600b4456898b1f1e4254390847d0275002e0048b711baa278c0fa856d148227d424d9815262a1494c0580150d860dcc1688857109e222c00587d7174212d43698a5c80730b3c027402d807256fc01c8687008200241ca800d06d648b42b3825d04b210c407b85cd0ca619acb5c802d02a605d40b788e908fa121c23683b900a22f3442b884f255a48940228b3f231a2cca022c6bf0baa58c43009767166a55c45a0402d807250f417186bb072a62ac3438259245a0f6c21885cd0cd65ae412e804101ee00240068bfd06d610f402283cf016a121c49981b9005a10cc37383b90c0201440b584c5167e2c949aa8b3280730124000815d058a0004456804114b2295c52089f50ada018c01c8a53020a42446298a391476163c52a84bb03a500e6456800114b201045208009097261c4043885514aa57f42c7803900ca28e2031c8ad000229644fa8041148200240318247097261c4043885514aa57f42c78039301601960d88a5c80c7002412d810530164a94168804f92265d1cc9240498b1a1aba022d8ab112e1e42012c295234a5972006c02526920b8c35d922d0ace0964b1a8687001a054caa286f90012013c3f58163005a01242c7820b000a487c2e6804500c60edc03385dd09961b9c9a8824e80c707ac02889790b46213c582977880a308dc0328e80808b121c1fa8044809f0024012800d02c655149a482e30fd6) (ReplayFast.packedGroup 6 0x4c433a80230e26490c367815102e2088c1c6889f02b9008e00f813110c2480c011809d0a72014400f8033026101462c180e32442006c25384312e9e019c0b681e70445008e430920310c6219400f81310dda164c01881e30046038c02284b9244205c40f6801b0d9e020402780f0809304dc078821b268900ce1118605035d00c60198537003e04c4956880329ee006c3de807503b9007e078801f01c600c40478001026e062445681c10139007e00081370312092c10d80f105a6096c388801f0062023c08281dd02ae501443887b102024ab44c084f4806362d4006809d0e22000400f9783007a15c4002803500625dfc0289265009244b44bb81f5211d014600081370e22007cbc18005001a0274018977f2f02003404e9783007a15c4028975b046e24ba041c575008d01fe8c98047801a023a019c6010066637c0f18047045501de2c192288067180437a800100664c740ee860302a202b429b852f0cfe17ec08786e70626553203ac0f1282e0622037c59303c64502020c06b0232086c162856d00ca2924020906080d7164c00081e30a9a01ac0378021028101ae000856d0b26078c34a984100d501be3028f9480d7164c0f1807f0d2a6214035880a80cb055c16a84a480c7063c9dc4061854a48a200fc131115a027400f806100c619dc932839702b9018e4568061003e00cc01e8571006a006c32c98b500621764300806280c3007c45680330036196404e8061072e0574047805f026e19dc1344061803600cc456801f013a023cae1805f026e1ff440080611006495c0a880f105a6501c0ae8eb1295e0acc041405f807a4ca4047401f915a027409b801f316a22b400f8033000a017c62281270b1a00f411b80311de1017e456801f006a00cc02f839923525dfc2c6954902e2005c05f82a3060a15c401e405f80a2001401890ee80a30df40b84031807a149c071401f811e22b4019801f0aee15b40a6401f806600f40b8801b00be127425d8429115a196436a809d09364ca43fb87fd0ff648948e987d70f3e1fa440280310186112403b859d081214ac16b86d506fa007c0cd84db284a0884178805080bf006c456809d2652200492b81fd02ae04da019c8ad22de57f400d95bd0b1e04dc019805f013a023c03081508067023c00d815d06f219641288677013a4fe408886ab0ff9006e0c3803300360194589401b80122a44361807515e2282412583710cae0bac0fc92551622054c00d8acc80cb01bc58e80750e620132019ca91001201bc58e807515e22c3411f8b11001a2c4c01a962d05322164528873f00662b34bcd96fb161e159c8bc403380ea2bc4548800900de2c74586823f1622003458982d30d86086c32b837d00ca4e0458781530065022e32b986e80eb01bc0008b1c80df0024037800d030e022c1488657162615cc03a8acd002a5a3a03ac18701160a4403a8751012501be0458187162a2c4435f8579011a2b3403a875100dd02360c3808b162a1afc4664075830e022c58a86bf0cae19d403a9635113e0dacc528b168117061c03a808b07161d445488acd0d8658d4a1f889f06d6058c58b8b110d9615e460c408b81162c3403a808d01221432046c08d0123159c0484093830e01be0378540811b0234048d87710c21cf40c38a9113a6235a046c08b161a01d42b9857906062dac29a820c8117061c33a80750116159c03c857b161e2c440b185ab0849022e0c386c100ea1bec2a0836b10822c4203cc579308501d603c8075001a15e4588407595e2061c03a8157070a1eb4504407580ea01e65788385030e2bc403c815b152101e62b98b1280eb0034588407380f6286a037ca9113a6061a035ca3902ba0dcc4fa4035892e01ac01a406db242616a035d16f0b1a52c421a986725ba01acace96fc80d7163493580170d0a1cac004800525ba0a8c15084350dee4ea4a9e86bb099e1b9c3d580af03b100d600484970b1a62d4036806b006a5d22009caf90026296201ac00102320024000858d274262d410e821b000a10ecc33960507ea005c03894fb0f5652dc0b0971b027e5c2406c803480db606424b858d001210ecc3384c9099e0014b03807080d72c8c24d8b0c80cf4934b7f40658daa1bac25b812d0fce1cf430f883a80af078c874404b844a242a01ac0eb1802555a006c035231260c4b97800d095a129c03298310afe0034004803500ce16f410d80710c02125cb978153118a10ec94388ad00ae04fc0b984e308f2127c53b84f9050a555c0c586530bbe287cb4f95950095015e25384ad00ad019e00684a7095a5cbcc18803523121524032d70900ad00368b686bb306215fcb97821902c210ec01a9287115a462437b97ed0b76005c00481450db2151c40d806528ea02cc06980cf064e0dec0068a43027a019c0358971301a1ee2035c19710461a4474940679d8e065c7da406592460b241e880b6806b22b421d98312e5e4a1c0b79967006a0e6caca821b218900d6456857f306223140628133006a13741934035802e00d42dc40198032042a031c0630b1a5bec37a84c903e25ebc3074063aefe005c32340618ce617140ab86590852126c05887fd0fae200c26f97fd2e6e5cfc349825104aa181c3c7405981e2054428c803c80af04644d640538ace041a028c1252525013e46e81dc809720c441791630e7a453c8f5869d0d4e)) (q (ReplayFast.packedGroup 6 0x2a64b81808906f22a542bb80ba804b055c3618a4f004a159c42792252302253c1bc95c2806f00c400380010c8900c600d801f0046001c00080310e4e0102018c01f0036008c003800104362f34427922527f1008e0038023006222b459e4031800e007c0118a970d86000457b8781127224f400d849b263e0a6442b8855109e216452b88030f2e460439f803115a60e5cb7d95fd0ace2cbc2ce85a10a5214ac0de8033006e5cfc34d86730c0213fa01bd34b25da012a019c06329e900c698f884f2302215c40187d70936195c1be97dd12064f2431586312e7e0694019844e800f007c00386750062008c00d827116422a5c50791670086213c57b914f063661945698605165d001e00d8023168e00c45968a1b003e2a8c8b3884f23020dcc3618857104221543cb9225000e4c3459d86f90a6e14bc302803916b21d7c5af8673007a078c68b8036807b160c030400796060b4c00d842900b60c740ab9151280a2cec5a88555129e18ac12a84c10b0614d4bf886a5097a12fc1be93c716be040428d82fb07c2001c2fa4037803e195c0d28b50806300c400f801b0046195c37594df10ae213c3eb8803007a00dc9de84292e7200fc1138579023a2d7c33996450d32099450d403f8036007c32b94df10ae1f5c01e803708524e9425c93bd10aa1b0401186eb044e15e45ac8adf0ebe2d7ca278aa2806f007c32b94df109e453c0118b47008e007c32b94df10ae200c01e8023168e287c300804500621b040248b4124264abc115804f006e00fa027d88d168d0126401801f0cae008c5a3975f143d011600f86570036537c427914f10ae200c0118567277a2d1c33a9877309a48d49218379165e1b3c5a08ad3041e1db201ec01f0cae537c427914f0062008c01e8b47008a159c2c183e8808b008c01e8b47092e007c32b94df109e453c018804500ba011ec328b2e808b008c01e8b47092e007c32b94df109e453c01886c11682484c9218227007f0e143b6988d15ee58d402a943e807b006c24b801f0cae537c427922510aa215c36086eb277a10a425c803d008a2d7cbb78b031546513c56f803f00e6298a022c03100460174113403d803600f400f4031803e006c0118031167a2d4401ec579277900c600f80230a22078c00d88a90936195ca6f88590e7e213c8a793bd228216845a3847d30d261da011c01f00460034018803d0002058c0f18b51165a45ac1308b3b010e2b7a01ec0310046003400d801f007a2d44596843b008a0e0c59d4045b0e2216439f849b090100f6011800d007a16343428af31646006c00f872b06f2011410e8b2701ae2c9421282cf0cfa282a022c023001a00f45918b1f000a1634935801715e61b9c3008045159e02fc131404580461a142c6872b06f2003401a801f0cae0e5c52986770d2620c43bd8a0a807b086c00d801f001a00d401e849d0eae281201ec03d06f2499201ec00d0036007c383884f2302215c40187d7006a00f40a997b0807b195c41f834908a618ac318825530120aba019c22d328d00c600f8023001a00c4591916f163e29cc4674031a2de006c388800d0206007c9b5884f229e215c4018675309a1c4c9218b310d9e2cd4a7b8ad10c0252bc3d34023801a45bc0118b31006262d40f14031803622a421d8c452bee496ca1694ed00f9008e00a84c30036007c32b8023316a2eb4c6581e316a2014c454849b0bde11d46228525285a226a011c6cd175a058c00f86750e2200542618657175a054c029952b0d421b0c0868a88803f007c0988023007a00c404e984f10c2480c8b180330036084c02f84c3300606340a98223009100ce011803d003e04c4018809d309e218c36686ed008a023c25d8047020a03c40ee88dd006605c2023c08f004600f400f813100620274c2788670d9a02ac0714045804600f400f813100620274c2788630fd215bc3668045003e00c40f194e500990116071921b006608da018c047003e04c4011803d0cea01fc018801f0262008c01e80f103120d3409b867510ca4ab43c6804502a2227c340815d03ea0e34124828b03de523cb648601282e0772022c861240621943c692ad0062007c0988023007a03c40c4834d026e31d40ee804501c6013c823838d003602040ae404f81c6007c0988023007a03c41a681370df200c416d8965010606242a686cd0cea4d0400d80810a025c84253866b02ba07d426994a304920a2c07c80a503de0c54194404581ba04140ae807b003500c60c480f1004600f425d801f0262020c2c986cd0cea1bb40e8817f02e206bc11b8bf1231e0b44292886510c61e1c3cf87e9009e0c34283832f066249b420194fb02a20164b8780e323860bd417881050576006c04d82748047007c0988023006202740068579011d00c6011801f0ae604c2011c0310066008c09b800d011e007c098821b23b900ce00f81e30089008e018860501c6008c00f81310a720034047874f0036160c25384312e9e254403383f3014605b40bd94c901d900c60118171003e04c433a918f10ca00cc047818910c2458c23281370062027429c80510b060832028c17101e20b44019808f003e04c433a918f10c61b3c37680e309721b2402793e70ebe0542018c01f026200c4071862d01e100ce00f8023001a078cbc8839b0b12440a011c01f0262008c047800d03c601140d74023803e) (q (ReplayFast.packedGroup 6 0x4003800b0d5e159c00f94e514e621041b58435033e0de42a08260801700140008003000e007c5a38a0f152e147c8b38857109e4ab48a7831b15a6227c5a08c7501022cfa002c04d0016001400681e2801700140058003003e2d1c33a8043141d00160018005127a1bd40058007003e195c00784d5152e539c3428763167e01a4507400f801e007c001800516421b04005800700362cf450788372fba61c4569884f2df646042c78b2f12ce00cc54b400f803e000c0028b210d82002c003865714ae19dc1288a0f31ce5ea4490885703b60a343008685292e2cfc1c0860306b22d02002c00b003e003401a8005316a003c5298381141619dc32b82b50ef61062007c01f000e282c2c692652a7a21441bc81530c9262643358b24800b002c0088857109e003c4019181000e5e0c0068005006a007c0098a55141a4f5cbc08ad08027007c32b86770d2618040384011b0e2007a007c01f0d82003401a800b10b21cfc240800f15aa5f74508400f801a007c54c97810025002e001801f15ee002c579800f15ea0044006803515f225ecc3840118016003c0018af7003e2c0c006802c801f000c23f400b80062bdc06a801f0cae000c57b800704fa0054097884f229e6194c5a8b028007001c011800300162be4007801b1605003e001802300162be4003801f00222bd40078af32f0e1b2c1f5400f8046002c0088af50af2007c33a800700062be401b8657266a14d45448afb015a04049ba83b9001e1a9c502821b007500462bc801f0cea008c00580370cae1b34007c21b2a55002e0058001001e1814056802103c64f8c03b400f803e29cc00786750cae15e4008880b00f206fc466836b06f2054c12b824c802329cc5498a0b06e65a34a95968f14a61b2c2638ace801f000450d801f1546459c0008aa3001e001c0018b510016215c9568aa314361be42a6853901022d64053915d0a5e0ee48b0400f8002001c50d801f06e61b0c53198fb0492459cb45885f10ae059c5ac400b8002153400f8011003200740058a0d152a1b0c8b3837310ae213c3c3914f044e001c253801f0862306492186cf166a2b4410383f1113e23cc52a90ed04f60264033400b803e19d4a8791930aea12ec432886310c21cf40058a93001e27fa005c73d003e459c0058a0a803b007c0018b31033200ac54c401980022cec000800700062d4450d84bb003100460008011167612ec003854d0b22286c00cc4a7003e195c00c8b2d29be215c3c38001000e007c0178aa30cd602041b994a3157a298a00cc0070002286c00f933315460b945ac85c32d16074c53180dd15bd004600380010a9a16442b3801f0cae00445068019163e4ccc54a82e506e65a34b47801d01ba2b4200cc01f10160dcc54a4011803e19d4000854d0b22159ca8791930976219443188610e7a002c50591671525002e39e92ad0d9a007c00384a70df21bac99982e518320dac00789ff14262f9c16782e90a7e229421083b9001617da007c01f0d9a001c99982e518320dac3f486750df21bac8b38a9b0b86224494586010eee0b3ca4786810a7e17e421086e707c2192c283836102360c5c1264003804615b400186290cea19cc007802716062bf442792250a9e20e425a8af50b1e071a007c0030ce619d42b6801f0b26153400386f9000201ac0f1806f16be02042c8889f26b2029a001c01f001e004403585930002078c00c854d0ada001c037859108621be434480810cae3f7cc90806d212a0094172848500061bf485e850f2056213c60b914f0042015c01781792cfa07a2012c15302da05bc3a0891b14350066a1f963502de3f7a008c5930022078c0264011804615b4007802710b21cfc2d084970b3e1a1437a8a05000e10c42c98a89043604640129921000643942c780db245640140ef8afa801f007c01181b9001e125c2cd8011004e213c8a7801916060096026821b023200a43b840118ada007c2c9854d000e000403581e300de02040188591109e453c00c8a1b154644f41b9801100ad0066136818f1281003e0de81bb0ada007c2c9854d000e195c007800100d6078c03780810b2213dc00c803110ae2164401873f0d261a642ce8601082208b4a0c98df089624b4a1a4019803e01ac0008007010215b426a808b266e063c4308941005d003e012842b037a06ec0dc856d003e164c01180070cae009c42b884f10b2200c912914f0e7e1a4c34c859d0c021044116852500721354a0080db02a6063ca0c894112da2c0c33586f52bfa163c37395ad001e006201cc023120223f400f800708862bcc8ef8041263a2a241408afb11064d2a01bc01f0d862a22013c023003e009c0034025837a06ec2b6801f006e00942ce880724061cf4101854e806f001c00f806b010200c42c980010a9a007c2b6800700de164403580810cae215c4278803244a453c34985530c02063ca0c894131f100c600f82e52fad009600f8023000e0094013d3af30e22bec0828af2804b008c48088fd003e195c42b884f1006489434986991072454c208822d2869008e0ab8343000e007c10d802500461b0c1698027003647741398a1a804f007c1a1821b004a008c00f802505a61b0c0ab82731421008e0118a98804b15b40324023800e007c4ff801b154619d4021401b8d0a03f40134007803e006c0038001004600c401b821b004a) (ReplayFast.packedGroup 3 0x9000a00040018007003e195c00581e3001a0b6c0088b47141e2a5c33a916710ae213c4108803229e6194597800f06f21db410780851681003e0018011003e00140008b47141e2a5c8b3884f229e619459786c3001a003c2a092110ace1f545a04011801a007c00180050002002c0f1800f000e10d4a7281630d5e067c00b8a73287e159c2d383790dce62b42a0860110ae286c55a8a62801b0014000800b03c6003400f8003000a00040078b47152e2b4cc4689de801f00542d1400b800a0004003801f001610d4a7294e110821abc0cf8a7306d6159c1bc8541165a2cec0078adf010e00345a8400f800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34504 : (runProg 6 (evenMask 217) (s34504,get4 s34504 0) p34504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h90 h96 h103 h110 h120 h122 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34504 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,Z7523,(R u1 Z8 1)⟩,⟨Z944,(R (R Z5076 u86 86) u90 90),Z944,Z944⟩,⟨(R u4 Z1825 4),Z6270,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R (R Z7091 u46 46) u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z181 1),(R Z4152 u86 86),Z7671,(R u1 Z181 1)⟩,⟨Z1129,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1129,Z1129⟩,⟨(R u103 Z2014 103),(R Z6626 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7211 u46 46) u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z440,(R (R Z4371 u32 32) u96 96),Z7794,Z440⟩,⟨Z1347,(R (R Z5519 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2207,Z6822,Z2207,Z2207⟩,⟨(R (R Z3181 u46 46) u64 64),Z7295,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4500 u120 120),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u15 Z1567 15),Z5795,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2430,Z6948,Z2430,Z2430⟩,⟨Z3505,Z7423,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7555,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z5157 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R (R Z6334 u46 46) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z7123,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4214,(R (R Z7701 u46 46) u110 110),(R Z254 u14 14)⟩,⟨Z1169,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1169,Z1169⟩,⟨Z2050,(R (R Z6690 u46 46) u110 110),Z2050,Z2050⟩,⟨(R u57 Z2918 57),Z7236,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4421 u32 32) u96 96),(R (R Z7823 u46 46) u110 110),(R Z540 u79 79)⟩,⟨Z1381,(R (R Z5609 u32 32) u96 96),Z1381,Z1381⟩,⟨(R Z2240 u123 123),Z6857,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3247,Z7326,Z3247,Z3247⟩⟩,⟨⟨(R u15 Z717 15),Z4592,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1659,Z6002,Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6997 u46 46) u110 110),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3579,Z7442,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3840,(R (R Z7601 u46 46) u110 110),Z88⟩,⟨(R u68 Z1015 68),(R (R Z5209 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z6418,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z7164,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4262 u32 32) u90 90) u96 96),Z7735,(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R Z5407 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2112 121),Z6734,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2952 57),Z7255,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4441 u32 32) u96 96),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u68 Z577 68)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5627 u32 32) u96 96),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2281,Z6901,Z2281,Z2281⟩,⟨Z3341,(R Z7361 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z797 78),Z4630,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1735,(R Z6098 u64 64),Z1735,Z1735⟩,⟨(R Z2506 u110 110),(R (R Z7031 u46 46) u110 110),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3635,Z7462,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R (R Z7648 u46 46) u110 110),(R u68 Z162 68)⟩,⟨(R Z1070 u86 86),(R (R Z5245 u32 32) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1969,Z6506,Z1969,Z1969⟩,⟨(R u53 Z2760 53),Z7192,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4300 u90 90) u120 120),(R (R Z7759 u46 46) u110 110),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),Z5447,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,Z6781,Z2160,Z2160⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),Z7272,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4463 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1495,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1495,Z1495⟩,⟨(R Z2345 u110 110),Z6926,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3417,Z7399,Z3417,Z3417⟩⟩,⟨⟨Z885,(R Z4678 u120 120),Z885,Z885⟩,⟨Z1765,Z6186,Z1765,Z1765⟩,⟨Z2602,Z7069,Z2602,Z2602⟩,⟨Z3710,Z7486,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3761,Z7529,(R u1 Z14 1)⟩,⟨Z954,(R (R (R Z5115 u32 32) u86 86) u96 96),Z954,Z954⟩,⟨(R u4 Z1833 4),Z6286,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,Z7098,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z207 65),(R Z4166 u86 86),Z7676,(R u65 Z207 65)⟩,⟨Z1146,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1146,Z1146⟩,⟨(R u103 Z2023 103),Z6642,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7218,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4382,(R (R Z7799 u46 46) u110 110),(R Z462 u14 14)⟩,⟨Z1358,(R Z5583 u120 120),Z1358,Z1358⟩,⟨Z2216,Z6827,Z2216,Z2216⟩,⟨Z3199,(R (R Z7303 u46 46) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4556,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1571,(R Z5813 u120 120),Z1571,Z1571⟩,⟨(R u103 Z2438 103),Z6965,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3534,Z7427,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R (R Z7562 u46 46) u110 110),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z5171 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z6350,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z7129,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z4230,Z7710,Z281⟩,⟨Z1177,(R Z5376 u90 90),Z1177,Z1177⟩,⟨(R u103 Z2060 103),Z6702,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2926 57),Z7240,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4429 u32 32) u96 96),(R (R (R Z7829 u46 46) u64 64) u110 110),(R Z545 u79 79)⟩,⟨(R Z1391 u123 123),(R (R (R Z5613 u32 32) u96 96) u120 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2247,Z6866,Z2247,Z2247⟩,⟨(R Z3260 u123 123),Z7337,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u15 Z721 15),Z4600,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u1 Z1672 1),Z6018,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z7001,Z2487,Z2487⟩,⟨Z3586,Z7448,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,Z7620,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),Z6442,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2748 117),Z7176,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4268 u90 90),Z7739,(R u4 Z351 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5418 u32 32) u96 96),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2121 121),Z6752,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2956 57),Z7260,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4445 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,(R (R Z5632 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u124 Z2287 124),Z6907,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3355,(R Z7369 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),Z4642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z6126,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3642,Z7468,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,Z7653,(R u68 Z166 68)⟩,⟨Z1084,(R Z5281 u120 120),Z1084,Z1084⟩,⟨(R Z1974 u110 110),Z6526,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2784 117),Z7196,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4318 u32 32) u96 96),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u1 Z392 1)⟩,⟨Z1293,(R Z5490 u120 120),Z1293,Z1293⟩,⟨Z2171,Z6786,Z2171,Z2171⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7280,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4467 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1499,Z5675,Z1499,Z1499⟩,⟨Z2402,Z6933,Z2402,Z2402⟩,⟨Z3462,Z7404,Z3462,Z3462⟩⟩,⟨⟨(R Z914 u90 90),Z4704,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1788 u39 39),Z6210,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2610 u122 122),Z7074,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3719,Z7504,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z7538 u64 64),(R u65 Z20 65)⟩,⟨Z964,(R (R (R Z5120 u32 32) u86 86) u96 96),Z964,Z964⟩,⟨(R u4 Z1838 4),Z6298,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2694 124),Z7110,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4176 u86 86) u120 120),(R (R Z7682 u46 46) u110 110),(R u65 Z214 65)⟩,⟨Z1158,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1158,Z1158⟩,⟨(R u103 Z2027 103),(R (R Z6658 u46 46) u110 110),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2878,Z7228,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z479 78),Z4396,(R (R Z7808 u46 46) u110 110),(R u78 Z479 78)⟩,⟨Z1368,(R (R Z5590 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2222,(R (R Z6835 u46 46) u110 110),Z2222,Z2222⟩,⟨Z3211,Z7308,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z709 15),Z4567,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1590,(R Z5843 u120 120),Z1590,Z1590⟩,⟨(R Z2450 u79 79),Z6976,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3547,Z7431,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,Z7568,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z5186 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6374,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2735 53),Z7135,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z310,(R Z4237 u120 120),Z7720,Z310⟩,⟨Z1181,(R Z5389 u90 90),Z1181,Z1181⟩,⟨Z2071,Z6716,Z2071,Z2071⟩,⟨(R u121 Z2939 121),(R Z7247 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4433 u32 32) u96 96),(R (R Z7837 u46 46) u110 110),(R u4 Z555 4)⟩,⟨Z1396,(R (R Z5618 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2267 u60 60),(R (R Z6878 u46 46) u110 110),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3296 124),(R Z7342 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u15 Z725 15),Z4614,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1694 65),Z6042,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2497,Z7010,Z2497,Z2497⟩,⟨Z3594,(R Z7452 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,Z7635,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5235 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),Z6470,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2752 117),(R (R Z7184 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4287 u90 90),Z7748,(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6758,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),(R Z7264 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4450 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1475,(R (R Z5637 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2318 u46 46),Z6912,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3373,(R (R Z7384 u46 46) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4652,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,Z6150,Z1750,Z1750⟩,⟨Z2560,Z7042,Z2560,Z2560⟩,⟨Z3651,Z7476,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4124 u86 86),Z7657,(R u68 Z170 68)⟩,⟨Z1093,Z5291,Z1093,Z1093⟩,⟨(R u103 Z2005 103),(R (R Z6554 u46 46) u110 110),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2806,Z7200,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),Z4338,(R (R Z7783 u46 46) u110 110),(R u65 Z421 65)⟩,⟨Z1301,(R (R Z5509 u32 32) u96 96),Z1301,Z1301⟩,⟨(R Z2186 u122 122),Z6791,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7284,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4478,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1509,(R Z5689 u120 120),Z1509,Z1509⟩,⟨(R u15 Z2408 15),Z6937,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3488,Z7411,Z3488,Z3488⟩⟩,⟨⟨Z919,Z4731,Z919,Z919⟩,⟨(R u103 Z1797 103),Z6222,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2634,(R (R Z7078 u46 46) u110 110),Z2634,Z2634⟩,⟨Z3729,Z7510,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,(R Z7545 u64 64),(R u65 Z24 65)⟩,⟨Z969,(R (R (R Z5125 u32 32) u86 86) u96 96),Z969,Z969⟩,⟨(R u68 Z1854 68),Z6318,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2707 124),(R Z7117 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z228,Z4200,Z7691,Z228⟩,⟨Z1164,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1164,Z1164⟩,⟨Z2042,(R (R Z6674 u46 46) u110 110),Z2042,Z2042⟩,⟨(R Z2883 u64 64),Z7232,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4408 u120 120),(R Z7816 u64 64),(R u15 Z506 15)⟩,⟨Z1373,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1373,Z1373⟩,⟨Z2233,Z6845,Z2233,Z2233⟩,⟨(R Z3235 u64 64),Z7314,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4582,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5974,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2463,(R (R Z6988 u46 46) u110 110),Z2463,Z2463⟩,⟨Z3568,Z7436,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,Z7582,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6394,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2739 117),(R (R Z7148 u46 46) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,Z4250,(R (R Z7727 u46 46) u110 110),Z334⟩,⟨Z1195,(R Z5401 u90 90),Z1195,Z1195⟩,⟨(R u57 Z2089 57),Z6725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z7251,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4437 u32 32) u96 96),(R (R Z7843 u46 46) u110 110),(R u4 Z563 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5623 u32 32) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u124 Z2274 124),Z6889,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3321,Z7351,Z3321,Z3321⟩⟩,⟨⟨Z758,Z4622,Z758,Z758⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R Z2501 u110 110),(R (R Z7018 u46 46) u110 110),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3613,Z7458,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R Z7642 u64 64),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z6486,Z1957,Z1957⟩,⟨(R u53 Z2756 53),Z7188,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4292 u90 90),(R (R Z7755 u46 46) u110 110),(R u68 Z372 68)⟩,⟨(R u57 Z1253 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z6764,Z2151,Z2151⟩,⟨(R u124 Z3095 124),(R (R Z7268 u46 46) u110 110),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z619,(R (R (R Z4455 u32 32) u96 96) u120 120),Z619,Z619⟩,⟨Z1481,(R (R Z5642 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2334,(R Z6916 u64 64),Z2334,Z2334⟩,⟨Z3380,(R (R (R Z7394 u46 46) u64 64) u110 110),Z3380,Z3380⟩⟩,⟨⟨Z859,(R Z4660 u120 120),Z859,Z859⟩,⟨Z1761,Z6170,Z1761,Z1761⟩,⟨Z2583,(R (R Z7049 u46 46) u110 110),Z2583,Z2583⟩,⟨Z3677,Z7480,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4139 u32 32) u86 86) u96 96),(R (R Z7663 u46 46) u110 110),(R u68 Z174 68)⟩,⟨Z1099,Z5305,Z1099,Z1099⟩,⟨(R u103 Z2010 103),Z6590,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2817 53),Z7205,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4362,(R Z7790 u64 64),(R u65 Z428 65)⟩,⟨Z1310,(R (R Z5514 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2194,Z6803,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7290,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4488,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1553,(R Z5757 u120 120),Z1553,Z1553⟩,⟨(R u15 Z2417 15),(R (R Z6942 u46 46) u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3495,Z7416,Z3495,Z3495⟩⟩,⟨⟨Z938,(R (R Z5069 u86 86) u120 120),Z938,Z938⟩,⟨(R u103 Z1808 103),Z6238,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2660 u123 123),Z7084,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3735,(R (R Z7518 u46 46) u110 110),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7525,(R u1 Z9 1)⟩,⟨Z948,(R (R (R Z5089 u32 32) u86 86) u96 96),Z948,Z948⟩,⟨(R u4 Z1827 4),Z6274,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z7093,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),(R Z4154 u86 86),Z7673,(R u1 Z186 1)⟩,⟨Z1134,(R Z5317 u90 90),Z1134,Z1134⟩,⟨(R u103 Z2018 103),Z6630,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2845 117),Z7212,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z450,(R (R Z4372 u32 32) u96 96),(R Z7795 u64 64),Z450⟩,⟨Z1348,(R (R Z5520 u32 32) u96 96),Z1348,Z1348⟩,⟨Z2210,Z6823,Z2210,Z2210⟩,⟨(R (R Z3182 u46 46) u64 64),Z7296,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4508,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1568,(R Z5798 u120 120),Z1568,Z1568⟩,⟨(R u103 Z2432 103),Z6951,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3527,Z7424,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R Z7556 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z5159 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z6338,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),(R (R Z7124 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4216,Z7703,(R u78 Z263 78)⟩,⟨Z1172,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1172,Z1172⟩,⟨(R Z2052 u39 39),(R (R Z6694 u46 46) u110 110),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2920 57),(R Z7237 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4422 u32 32) u96 96),Z7825,(R Z541 u79 79)⟩,⟨Z1384,(R (R Z5610 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2241 u123 123),(R (R Z6859 u46 46) u110 110),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3257,Z7333,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z718 15),Z4594,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u1 Z1663 1),Z6006,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6998,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3582,(R Z7443 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,Z7606,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z5210,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6422,Z1924,Z1924⟩,⟨(R u117 Z2744 117),(R (R Z7168 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4263 u32 32) u90 90) u96 96),Z7736,(R u4 Z345 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5410 u90 90),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2115 121),Z6736,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2953 57),(R Z7256 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4442 u32 32) u96 96),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u68 Z580 68)⟩,⟨Z1447,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1447,Z1447⟩,⟨(R u124 Z2282 124),Z6902,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3351,(R (R Z7366 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z799 78),Z4632,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1736,Z6110,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7032 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3637,(R (R Z7464 u46 46) u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,Z7649,(R u68 Z163 68)⟩,⟨Z1078,(R (R Z5246 u32 32) u96 96),Z1078,Z1078⟩,⟨(R Z1971 u110 110),Z6510,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2761 53),Z7193,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z384,(R Z4308 u90 90),Z7760,Z384⟩,⟨(R u121 Z1280 121),Z5452,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z6782,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z7274 u46 46) u110 110),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4464 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1496,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1496,Z1496⟩,⟨(R Z2346 u110 110),(R (R Z6928 u46 46) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3418,Z7400,Z3418,Z3418⟩⟩,⟨⟨Z888,(R Z4680 u120 120),Z888,Z888⟩,⟨Z1773,Z6190,Z1773,Z1773⟩,⟨Z2605,Z7070,Z2605,Z2605⟩,⟨Z3712,(R Z7487 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R Z7530 u64 64),(R u1 Z15 1)⟩,⟨Z956,(R (R (R Z5117 u32 32) u86 86) u96 96),Z956,Z956⟩,⟨(R u4 Z1834 4),Z6293,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,Z7107,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z208 65),(R Z4168 u86 86),(R Z7677 u64 64),(R u65 Z208 65)⟩,⟨Z1151,(R Z5331 u90 90),Z1151,Z1151⟩,⟨(R u103 Z2024 103),Z6646,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2865,Z7221,Z2865,Z2865⟩⟩,⟨⟨Z464,Z4384,(R (R Z7804 u46 46) u110 110),Z464⟩,⟨Z1362,Z5586,Z1362,Z1362⟩,⟨Z2217,(R Z6828 u64 64),Z2217,Z2217⟩,⟨(R (R Z3205 u110 110) u122 122),Z7304,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z706 15),Z4558,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1572 15),(R Z5819 u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2439,(R (R Z6967 u46 46) u110 110),Z2439,Z2439⟩,⟨Z3538,Z7428,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R (R (R Z7563 u46 46) u64 64) u110 110),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R (R Z5174 u86 86) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z6354,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),Z7131,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4232,Z7712,(R u15 Z289 15)⟩,⟨Z1178,(R Z5380 u90 90),Z1178,Z1178⟩,⟨(R u103 Z2061 103),(R Z6706 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2927 57),Z7242,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4430 u32 32) u96 96),(R (R Z7833 u46 46) u110 110),(R u4 Z548 4)⟩,⟨(R Z1392 u123 123),(R (R Z5615 u32 32) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2249,(R (R Z6870 u46 46) u110 110),Z2249,Z2249⟩,⟨(R Z3263 u123 123),(R (R Z7339 u46 46) u110 110),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u15 Z722 15),Z4602,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1680,Z6022,Z1680,Z1680⟩,⟨Z2488,(R (R Z7005 u46 46) u110 110),Z2488,Z2488⟩,⟨Z3589,(R (R Z7449 u46 46) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,Z7621,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),Z5229,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1946 u46 46),(R Z6446 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2749 117),Z7179,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4274 u90 90),(R (R Z7744 u46 46) u110 110),(R u4 Z352 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5427 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z6755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R (R Z7261 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4446 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,(R (R Z5633 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2290,Z6908,Z2290,Z2290⟩,⟨Z3357,Z7371,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),Z4648,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z6130,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7037,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3644,Z7472,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3922 u32 32) u96 96),Z7654,(R u68 Z167 68)⟩,⟨Z1087,Z5283,Z1087,Z1087⟩,⟨(R Z1975 u110 110),Z6546,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2785 117),Z7197,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4320 u32 32) u96 96),Z7766,(R u1 Z396 1)⟩,⟨Z1294,Z5494,Z1294,Z1294⟩,⟨Z2177,Z6787,Z2177,Z2177⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7281,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4468 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1500,Z5680,Z1500,Z1500⟩,⟨Z2404,Z6934,Z2404,Z2404⟩,⟨Z3465,Z7405,Z3465,Z3465⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4707,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1789,Z6213,Z1789,Z1789⟩,⟨(R Z2611 u122 122),Z7075,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3722,Z7506,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7540,(R u65 Z21 65)⟩,⟨Z966,(R (R (R Z5121 u32 32) u86 86) u96 96),Z966,Z966⟩,⟨(R u68 Z1848 68),Z6302,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2700 124),Z7112,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4184 u86 86),(R (R Z7683 u46 46) u110 110),(R u65 Z218 65)⟩,⟨Z1160,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1160,Z1160⟩,⟨(R u103 Z2028 103),Z6662,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2880 u64 64),Z7229,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4400,(R (R Z7812 u46 46) u110 110),(R Z490 u90 90)⟩,⟨Z1369,(R (R Z5591 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2224,Z6837,Z2224,Z2224⟩,⟨(R Z3232 u64 64),Z7310,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4570,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1592,Z5855,Z1592,Z1592⟩,⟨Z2454,(R (R Z6978 u46 46) u110 110),Z2454,Z2454⟩,⟨Z3550,Z7432,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,Z7570,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5188 u86 86) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z6378,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),(R (R Z7141 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4239 u120 120),Z7721,(R u103 Z317 103)⟩,⟨Z1182,(R Z5395 u90 90),Z1182,Z1182⟩,⟨(R Z2082 u120 120),Z6719,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2940 121),Z7248,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4434 u32 32) u96 96),(R (R Z7838 u46 46) u110 110),(R u4 Z557 4)⟩,⟨Z1397,(R (R Z5619 u32 32) u96 96),Z1397,Z1397⟩,⟨(R Z2268 u60 60),(R (R Z6879 u46 46) u110 110),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3302 124),Z7345,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u15 Z728 15),Z4616,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,(R (R Z7012 u46 46) u110 110),Z2498,Z2498⟩,⟨Z3595,Z7454,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3875,Z7637,(R u4 Z146 4)⟩,⟨(R u53 Z1039 53),(R (R Z5237 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1950 u46 46),(R (R Z6477 u46 46) u110 110),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2753,Z7185,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),(R Z4288 u90 90),Z7749,(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R (R Z5435 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,(R (R Z6760 u46 46) u110 110),Z2131,Z2131⟩,⟨(R u57 Z3014 57),Z7265,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z599,(R (R Z4452 u32 32) u96 96),Z599,Z599⟩,⟨Z1476,(R (R Z5638 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2319 u46 46),(R (R Z6913 u46 46) u110 110),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3375,Z7385,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),Z4654,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,(R (R Z6154 u46 46) u110 110),Z1752,Z1752⟩,⟨Z2576,Z7043,Z2576,Z2576⟩,⟨Z3665,Z7477,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4136 u86 86),(R Z7659 u64 64),(R u68 Z171 68)⟩,⟨Z1095,(R Z5294 u120 120),Z1095,Z1095⟩,⟨(R u103 Z2007 103),Z6562,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2807 53),(R Z7201 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4342,Z7784,(R u65 Z422 65)⟩,⟨Z1302,(R (R Z5511 u32 32) u96 96),Z1302,Z1302⟩,⟨(R (R Z2187 u110 110) u122 122),Z6794,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7287 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4480,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1518,Z5697,Z1518,Z1518⟩,⟨(R u15 Z2411 15),Z6938,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3489,Z7412,Z3489,Z3489⟩⟩,⟨⟨Z924,(R (R Z5057 u86 86) u90 90),Z924,Z924⟩,⟨(R u103 Z1802 103),Z6226,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2635,Z7080,Z2635,Z2635⟩,⟨Z3730,(R Z7511 u64 64),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R (R Z7548 u46 46) u110 110),(R u65 Z25 65)⟩,⟨Z970,(R (R (R Z5126 u32 32) u86 86) u96 96),Z970,Z970⟩,⟨(R u68 Z1857 68),Z6322,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2715 u120 120),Z7118,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z244,(R (R Z4202 u32 32) u96 96),(R (R Z7693 u46 46) u110 110),Z244⟩,⟨Z1165,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1165,Z1165⟩,⟨Z2044,Z6678,Z2044,Z2044⟩,⟨(R Z2885 u64 64),Z7233,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),Z4414,Z7818,(R u15 Z512 15)⟩,⟨Z1375,(R (R Z5596 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2236 u123 123),Z6846,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3237,(R (R Z7316 u46 46) u110 110),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z714 15),Z4584,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5978,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2472,Z6990,Z2472,Z2472⟩,⟨Z3572,Z7438,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,Z7586,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5202 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6398 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2740 117),Z7150,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4251,(R (R Z7728 u46 46) u110 110),(R u4 Z335 4)⟩,⟨Z1198,(R Z5402 u90 90),Z1198,Z1198⟩,⟨(R u57 Z2095 57),(R (R Z6727 u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z7252,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4438 u32 32) u96 96),(R (R Z7844 u46 46) u110 110),(R u4 Z564 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5624 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 Z2276 124),Z6895,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3325,Z7354,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),Z4624,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1720,(R (R Z6086 u46 46) u110 110),Z1720,Z1720⟩,⟨(R Z2502 u110 110),(R (R Z7023 u46 46) u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3620,Z7459,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,Z7643,(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1962,(R Z6490 u64 64),Z1962,Z1962⟩,⟨(R u53 Z2757 53),Z7189,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4296 u90 90),Z7756,(R u68 Z373 68)⟩,⟨(R u121 Z1274 121),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2156,(R (R Z6775 u46 46) u110 110),Z2156,Z2156⟩,⟨(R u124 Z3096 124),Z7269,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1484,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1484,Z1484⟩,⟨Z2339,Z6917,Z2339,Z2339⟩,⟨Z3382,Z7395,Z3382,Z3382⟩⟩,⟨⟨Z864,Z4668,Z864,Z864⟩,⟨Z1762,Z6174,Z1762,Z1762⟩,⟨Z2585,Z7050,Z2585,Z2585⟩,⟨Z3691,(R (R Z7483 u46 46) u110 110),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z4140 u32 32) u86 86) u96 96),Z7665,Z175⟩,⟨Z1100,(R Z5308 u120 120),Z1100,Z1100⟩,⟨(R u103 Z2011 103),Z6594,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2819 53),Z7207,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4367,(R (R Z7791 u46 46) u110 110),(R u65 Z430 65)⟩,⟨Z1313,(R (R Z5515 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2195,(R Z6805 u64 64),Z2195,Z2195⟩,⟨Z3158,(R Z7291 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z692 78),Z4490,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1564,Z5777,Z1564,Z1564⟩,⟨(R u15 Z2420 15),Z6943,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3498,Z7417,Z3498,Z3498⟩⟩,⟨⟨Z940,(R Z5071 u86 86),Z940,Z940⟩,⟨Z1815,Z6242,Z1815,Z1815⟩,⟨(R Z2661 u123 123),Z7086,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3737,Z7520,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R (R Z7527 u46 46) u110 110),(R u1 Z11 1)⟩,⟨Z950,(R (R (R Z5102 u32 32) u86 86) u96 96),Z950,Z950⟩,⟨(R u4 Z1828 4),(R (R Z6278 u46 46) u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,Z7095,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z202 65),(R Z4158 u86 86),(R (R Z7674 u46 46) u110 110),(R u65 Z202 65)⟩,⟨Z1135,(R Z5322 u90 90),Z1135,Z1135⟩,⟨(R u103 Z2020 103),Z6634,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7213,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z456,Z4374,(R Z7796 u64 64),Z456⟩,⟨Z1349,(R Z5555 u120 120),Z1349,Z1349⟩,⟨Z2212,(R (R Z6825 u46 46) u110 110),Z2212,Z2212⟩,⟨(R Z3183 u46 46),Z7298,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4510,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u15 Z1569 15),Z5800,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2433,(R (R Z6955 u46 46) u110 110),Z2433,Z2433⟩,⟨Z3530,Z7425,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R (R Z7557 u46 46) u110 110),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z5163 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6342,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),Z7126,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4218,Z7706,(R u78 Z269 78)⟩,⟨Z1175,(R Z5357 u90 90),Z1175,Z1175⟩,⟨(R Z2055 u39 39),(R (R (R Z6698 u46 46) u64 64) u110 110),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2921 57),Z7238,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z543,(R (R Z4423 u32 32) u96 96),(R (R Z7827 u46 46) u110 110),Z543⟩,⟨(R Z1389 u123 123),(R (R Z5611 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2242,Z6860,Z2242,Z2242⟩,⟨(R Z3258 u123 123),Z7334,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u15 Z719 15),Z4596,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u1 Z1666 1),Z6010,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z6999,Z2485,Z2485⟩,⟨Z3583,Z7445,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R (R Z7608 u46 46) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,Z5215,Z1018,Z1018⟩,⟨Z1931,Z6426,Z1931,Z1931⟩,⟨(R u117 Z2745 117),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4264 u32 32) u90 90) u96 96),(R (R Z7737 u46 46) u110 110),(R u4 Z346 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5411 u90 90),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2117 121),Z6742,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2954 57),Z7257,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4443 u32 32) u96 96),(R Z7852 u64 64),(R u68 Z581 68)⟩,⟨Z1469,(R (R Z5630 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u124 Z2284 124),Z6904,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3352,Z7367,Z3352,Z3352⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4634 u120 120),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1738,Z6114,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3639,Z7465,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,Z7650,(R u68 Z164 68)⟩,⟨Z1079,(R Z5254 u120 120),Z1079,Z1079⟩,⟨(R Z1972 u110 110),Z6514,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2762 53),Z7194,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,(R Z4309 u90 90),(R (R Z7763 u46 46) u110 110),Z387⟩,⟨(R Z1282 u90 90),Z5471,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2164,Z6783,Z2164,Z2164⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z7276,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z644,(R (R Z4465 u32 32) u96 96),Z644,Z644⟩,⟨Z1497,(R (R Z5652 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2347,(R Z6931 u64 64),Z2347,Z2347⟩,⟨Z3420,Z7401,Z3420,Z3420⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4688,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1779,Z6194,Z1779,Z1779⟩,⟨(R Z2607 u122 122),Z7071,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3713,Z7501,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R (R Z7535 u46 46) u110 110),(R u1 Z16 1)⟩,⟨Z958,(R (R (R Z5118 u32 32) u86 86) u96 96),Z958,Z958⟩,⟨(R u4 Z1836 4),Z6294,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2691 u60 60),Z7108,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4174 u86 86) u120 120),(R (R Z7678 u46 46) u110 110),(R u65 Z212 65)⟩,⟨Z1154,(R Z5334 u90 90),Z1154,Z1154⟩,⟨(R u103 Z2025 103),(R Z6650 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2866,(R (R Z7223 u46 46) u110 110),Z2866,Z2866⟩⟩,⟨⟨(R Z466 u14 14),Z4386,Z7805,(R Z466 u14 14)⟩,⟨Z1364,(R (R Z5588 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2219,Z6831,Z2219,Z2219⟩,⟨(R (R Z3207 u110 110) u122 122),Z7305,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z707 15),Z4564,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1573 15),(R Z5834 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u103 Z2441 103),Z6972,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3540,Z7429,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z7565 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z5177 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),Z6358,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2731 53),Z7132,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4234,Z7716,(R u15 Z295 15)⟩,⟨Z1179,(R Z5381 u90 90),Z1179,Z1179⟩,⟨(R u103 Z2065 103),(R Z6710 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2928 57),(R (R Z7244 u46 46) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4431 u32 32) u96 96),Z7834,(R u4 Z551 4)⟩,⟨(R Z1393 u123 123),(R (R Z5616 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2264,Z6872,Z2264,Z2264⟩,⟨(R u124 Z3291 124),Z7340,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4606 u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1689 65),Z6034,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z7007,Z2489,Z2489⟩,⟨Z3591,Z7450,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,Z7633,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5231 u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1947,Z6450,Z1947,Z1947⟩,⟨(R u117 Z2750 117),Z7180,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4278 u90 90),Z7745,(R u4 Z353 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5431 u32 32) u96 96),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z6756,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z7262,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4447 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1473,Z1473⟩,⟨Z2295,Z6909,Z2295,Z2295⟩,⟨Z3359,(R Z7376 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),Z4650,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z6142,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7038,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3645,(R Z7473 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3923 u32 32) u96 96),Z7655,(R u68 Z168 68)⟩,⟨Z1088,(R Z5288 u120 120),Z1088,Z1088⟩,⟨(R Z1976 u110 110),Z6550,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2787 117),(R (R Z7198 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,(R (R Z7772 u46 46) u110 110),(R u65 Z415 65)⟩,⟨Z1299,Z5501,Z1299,Z1299⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6789 u46 46) u110 110),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4474,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1505,Z5686,Z1505,Z1505⟩,⟨(R u15 Z2405 15),Z6935,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3470,(R (R Z7407 u46 46) u110 110),Z3470,Z3470⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4716 u120 120),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z1790 u39 39),Z6214,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2622,Z7076,Z2622,Z2622⟩,⟨Z3725,(R (R Z7508 u46 46) u110 110),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R (R Z7542 u46 46) u110 110),(R u65 Z22 65)⟩,⟨Z967,(R (R (R Z5122 u32 32) u86 86) u96 96),Z967,Z967⟩,⟨(R u68 Z1851 68),Z6306,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2701 124),(R (R Z7114 u46 46) u110 110),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4186 u86 86),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u65 Z219 65)⟩,⟨Z1161,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1161,Z1161⟩,⟨(R u103 Z2029 103),Z6666,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2881 u64 64),Z7230,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,Z4404,(R (R Z7813 u46 46) u110 110),Z493⟩,⟨Z1370,(R (R Z5592 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2228,Z6839,Z2228,Z2228⟩,⟨(R Z3233 u64 64),Z7312,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4572,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1594,Z5954,Z1594,Z1594⟩,⟨Z2459,Z6979,Z2459,Z2459⟩,⟨Z3563,(R Z7433 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R (R Z7574 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5189 u86 86) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),Z6382,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z7143,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4240 u120 120),(R Z7722 u64 64),(R u103 Z323 103)⟩,⟨Z1186,(R Z5398 u90 90),Z1186,Z1186⟩,⟨Z2083,Z6722,Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z7249,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4435 u32 32) u96 96),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u4 Z560 4)⟩,⟨(R Z1415 u32 32),(R (R Z5620 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2269,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2269,Z2269⟩,⟨(R (R Z3314 u96 96) u120 120),Z7347,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z729 15),Z4619,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u65 Z1703 65),Z6074,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2499,Z7013,Z2499,Z2499⟩,⟨Z3596,Z7455,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R (R Z7639 u46 46) u110 110),(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R (R Z5238 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,(R (R Z6478 u46 46) u110 110),Z1951,Z1951⟩,⟨(R u53 Z2754 53),Z7186,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4290 u90 90),Z7751,(R u68 Z367 68)⟩,⟨(R u57 Z1244 57),(R (R Z5436 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,Z6761,Z2136,Z2136⟩,⟨(R u57 Z3015 57),Z7266,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z613 15),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1478,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1478,Z1478⟩,⟨(R Z2320 u46 46),Z6914,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3376,Z7386,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),Z4656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,Z6162,Z1755,Z1755⟩,⟨Z2581,Z7047,Z2581,Z2581⟩,⟨Z3671,(R Z7478 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4137 u32 32) u86 86) u96 96),Z7660,(R u68 Z172 68)⟩,⟨Z1097,(R Z5299 u120 120),Z1097,Z1097⟩,⟨(R u103 Z2008 103),Z6578,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2808 53),Z7203,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4346,(R Z7786 u64 64),(R u65 Z424 65)⟩,⟨Z1303,(R (R Z5512 u32 32) u96 96),Z1303,Z1303⟩,⟨(R (R Z2188 u110 110) u122 122),Z6798,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7288 u46 46) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4482,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),Z5755,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2413,Z6940,Z2413,Z2413⟩,⟨Z3491,Z7413,Z3491,Z3491⟩⟩,⟨⟨Z930,(R (R (R Z5060 u32 32) u86 86) u96 96),Z930,Z930⟩,⟨(R u103 Z1803 103),(R Z6230 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2639,(R Z7081 u64 64),Z2639,Z2639⟩,⟨Z3732,Z7514,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,Z7550,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R (R Z5134 u86 86) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6326,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),Z7120,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4204 u32 32) u96 96),Z7695,(R Z249 u14 14)⟩,⟨Z1166,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1166,Z1166⟩,⟨Z2046,Z6682,Z2046,Z2046⟩,⟨(R u57 Z2914 57),(R (R Z7234 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z529,Z4416,(R (R Z7819 u46 46) u110 110),Z529⟩,⟨Z1378,(R (R Z5597 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2238 u123 123),(R Z6847 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3245,Z7317,Z3245,Z3245⟩⟩,⟨⟨(R u15 Z715 15),Z4586,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5982,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6991 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3574,Z7439,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,Z7591,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5206 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6402,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2741 117),Z7156,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4256 u90 90),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R Z5403 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2100 57),Z6728,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z7253 u46 46) u110 110),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4439 u32 32) u96 96),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u4 Z566 4)⟩,⟨(R u124 Z1429 124),(R (R Z5625 u32 32) u96 96),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2278 124),(R (R Z6897 u46 46) u110 110),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3331,Z7356,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z767 15),Z4626,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1729,Z6090,Z1729,Z1729⟩,⟨(R Z2503 u110 110),(R Z7026 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3629,(R Z7460 u64 64),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,Z7644,(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,Z6494,Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z7190,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4298 u90 90) u120 120),Z7757,(R u68 Z377 68)⟩,⟨(R u121 Z1276 121),(R (R Z5441 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2157 u46 46),Z6779,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3097 124),Z7270,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4461 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1485,(R (R Z5645 u32 32) u96 96),Z1485,Z1485⟩,⟨(R Z2342 u110 110),Z6920,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3413,(R Z7396 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z877,Z4672,Z877,Z877⟩,⟨Z1763,Z6178,Z1763,Z1763⟩,⟨Z2598,Z7062,Z2598,Z2598⟩,⟨Z3692,(R (R Z7484 u46 46) u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4142 u86 86),(R Z7666 u64 64),(R u1 Z176 1)⟩,⟨Z1101,(R Z5309 u120 120),Z1101,Z1101⟩,⟨(R u103 Z2012 103),(R Z6600 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2821 53),Z7209,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4369 u32 32) u96 96),(R (R Z7792 u46 46) u110 110),(R u65 Z431 65)⟩,⟨Z1341,(R (R Z5516 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2196,Z6818,Z2196,Z2196⟩,⟨(R (R Z3179 u46 46) u64 64),Z7293,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4496,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u15 Z1565 15),(R Z5785 u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2428,Z6944,Z2428,Z2428⟩,⟨Z3501,(R (R Z7419 u46 46) u110 110),Z3501,Z3501⟩⟩,⟨⟨Z941,(R Z5072 u86 86),Z941,Z941⟩,⟨Z1818,Z6258,Z1818,Z1818⟩,⟨(R Z2663 u123 123),Z7087,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3738,(R Z7521 u64 64),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,Z7528,(R u1 Z12 1)⟩,⟨Z952,(R Z5113 u86 86),Z952,Z952⟩,⟨(R u4 Z1831 4),Z6282,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2673,Z7097,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z206 65),(R Z4164 u86 86),Z7675,(R u65 Z206 65)⟩,⟨Z1137,(R (R Z5323 u90 90) u120 120),Z1137,Z1137⟩,⟨(R u103 Z2021 103),(R (R Z6638 u46 46) u110 110),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2847 117),Z7215,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4376,Z7797,(R Z461 u14 14)⟩,⟨Z1351,Z5557,Z1351,Z1351⟩,⟨Z2215,Z6826,Z2215,Z2215⟩,⟨(R (R Z3184 u46 46) u64 64),Z7301,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4554,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u15 Z1570 15),Z5802,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u103 Z2435 103),Z6957,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3531,Z7426,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R (R Z7561 u46 46) u110 110),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z5164 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z6346 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2727 53),Z7128,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4228,(R (R Z7708 u46 46) u110 110),(R Z277 u86 86)⟩,⟨Z1176,(R Z5362 u90 90),Z1176,Z1176⟩,⟨(R u103 Z2058 103),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2922 57),Z7239,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4424 u32 32) u96 96),(R (R Z7828 u46 46) u110 110),(R Z544 u79 79)⟩,⟨(R Z1390 u123 123),(R (R Z5612 u32 32) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2243,Z6861,Z2243,Z2243⟩,⟨(R Z3259 u123 123),Z7335,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u15 Z720 15),Z4598,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u1 Z1668 1),(R (R Z6014 u46 46) u110 110),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2486,(R Z7000 u64 64),Z2486,Z2486⟩,⟨Z3585,Z7447,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3856,(R (R Z7619 u46 46) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z5218 u120 120),Z1023,Z1023⟩,⟨Z1937,(R (R Z6434 u46 46) u110 110),Z1937,Z1937⟩,⟨(R u117 Z2747 117),Z7173,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4266 u90 90),Z7738,(R u4 Z347 4)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5414 u90 90) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2119 121),Z6749,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2955 57),Z7259,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4444 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,(R (R Z5631 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u124 Z2285 124),Z6905,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3353,Z7368,Z3353,Z3353⟩⟩,⟨⟨Z811,(R Z4636 u120 120),Z811,Z811⟩,⟨Z1740,Z6122,Z1740,Z1740⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7034,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3641,Z7466,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,(R Z7651 u64 64),(R u68 Z165 68)⟩,⟨Z1082,(R Z5273 u120 120),Z1082,Z1082⟩,⟨Z1973,(R (R Z6518 u46 46) u110 110),Z1973,Z1973⟩,⟨(R u53 Z2763 53),Z7195,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4311 u90 90),(R (R Z7764 u46 46) u110 110),(R u1 Z389 1)⟩,⟨Z1291,Z5475,Z1291,Z1291⟩,⟨Z2166,Z6785,Z2166,Z2166⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z7279 u46 46) u110 110),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z645,(R (R Z4466 u32 32) u96 96),Z645,Z645⟩,⟨Z1498,Z5666,Z1498,Z1498⟩,⟨Z2401,Z6932,Z2401,Z2401⟩,⟨Z3460,Z7403,Z3460,Z3460⟩⟩,⟨⟨(R Z913 u86 86),(R Z4694 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1787 u39 39),Z6206,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2608 u122 122),Z7072,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3718,Z7502,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z7537,(R u1 Z18 1)⟩,⟨Z961,(R (R (R Z5119 u32 32) u86 86) u96 96),Z961,Z961⟩,⟨(R u4 Z1837 4),Z6295,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2692 u60 60),Z7109,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4175 u86 86) u120 120),Z7679,(R u65 Z213 65)⟩,⟨Z1157,(R (R Z5336 u90 90) u120 120),Z1157,Z1157⟩,⟨(R u103 Z2026 103),Z6654,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2872,Z7227,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z473 78),Z4394,Z7806,(R u78 Z473 78)⟩,⟨Z1367,(R (R Z5589 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2220,Z6833,Z2220,Z2220⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7306 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z708 15),Z4566,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1575 u32 32),(R Z5839 u120 120),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u103 Z2444 103),Z6973,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3546,(R (R Z7430 u46 46) u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z7567,Z35⟩,⟨(R u4 Z990 4),(R (R Z5179 u86 86) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1893 u39 39),Z6362,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2732 53),(R (R Z7133 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4236,(R (R Z7719 u46 46) u110 110),(R Z304 u39 39)⟩,⟨Z1180,(R Z5383 u90 90),Z1180,Z1180⟩,⟨Z2067,Z6714,Z2067,Z2067⟩,⟨(R u57 Z2929 57),Z7246,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4432 u32 32) u96 96),Z7835,(R u4 Z554 4)⟩,⟨Z1394,(R (R Z5617 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2266 u60 60),(R (R Z6874 u46 46) u110 110),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3293,Z7341,Z3293,Z3293⟩⟩,⟨⟨(R u15 Z724 15),(R Z4608 u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1692 65),Z6038,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,(R Z7008 u64 64),Z2490,Z2490⟩,⟨Z3593,Z7451,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,Z7634,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1036 53),Z5233,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1948 u46 46),Z6454,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2751 117),Z7182,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4286 u90 90),Z7746,(R u68 Z361 68)⟩,⟨Z1235,(R (R Z5433 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6757,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),Z7263,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4449 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1474,(R (R Z5636 u32 32) u96 96),Z1474,Z1474⟩,⟨(R Z2316 u46 46),Z6911,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3372,(R (R Z7379 u46 46) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),Z4651,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,Z6146,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7041,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3649,(R (R Z7475 u46 46) u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3966,(R (R Z7656 u46 46) u110 110),(R u68 Z169 68)⟩,⟨Z1090,Z5290,Z1090,Z1090⟩,⟨(R u103 Z2004 103),(R (R Z6553 u46 46) u110 110),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7199,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4334,Z7782,(R u65 Z418 65)⟩,⟨Z1300,(R Z5505 u120 120),Z1300,Z1300⟩,⟨(R (R Z2185 u110 110) u122 122),Z6790,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7283 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4476,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1507,Z5687,Z1507,Z1507⟩,⟨Z2407,Z6936,Z2407,Z2407⟩,⟨Z3471,Z7409,Z3471,Z3471⟩⟩,⟨⟨Z917,(R Z4718 u120 120),Z917,Z917⟩,⟨(R u103 Z1796 103),(R (R Z6218 u46 46) u110 110),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2623,Z7077,Z2623,Z2623⟩,⟨Z3726,Z7509,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,Z7544,(R u65 Z23 65)⟩,⟨Z968,(R (R (R (R Z5123 u32 32) u86 86) u96 96) u120 120),Z968,Z968⟩,⟨(R u68 Z1853 68),Z6314,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2706 124),Z7116,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z225,(R Z4192 u90 90),Z7689,Z225⟩,⟨Z1163,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1163,Z1163⟩,⟨Z2030,(R Z6670 u64 64),Z2030,Z2030⟩,⟨Z2882,Z7231,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z500 15),(R Z4406 u120 120),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u15 Z500 15)⟩,⟨Z1372,(R (R Z5593 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2230,Z6842,Z2230,Z2230⟩,⟨(R Z3234 u64 64),Z7313,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4576 u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1597,Z5970,Z1597,Z1597⟩,⟨Z2461,(R Z6981 u64 64),Z2461,Z2461⟩,⟨Z3566,Z7434,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,Z7576,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5194 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R (R Z6386 u46 46) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),(R Z7144 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4248,(R (R Z7723 u46 46) u110 110),(R Z328 u79 79)⟩,⟨Z1192,(R (R Z5399 u90 90) u120 120),Z1192,Z1192⟩,⟨(R u57 Z2086 57),Z6723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z7250,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4436 u32 32) u96 96),(R Z7841 u64 64),(R u4 Z561 4)⟩,⟨(R Z1418 u60 60),(R (R (R Z5621 u32 32) u96 96) u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2271 124),Z6884,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3317,(R (R Z7349 u46 46) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),Z4620,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1706,Z6078,Z1706,Z1706⟩,⟨Z2500,(R Z7015 u64 64),Z2500,Z2500⟩,⟨Z3606,(R (R Z7457 u46 46) u110 110),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,Z7641,(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,Z6482,Z1954,Z1954⟩,⟨(R u53 Z2755 53),(R Z7187 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4291 u90 90),Z7754,(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R (R Z5437 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z6762,Z2145,Z2145⟩,⟨(R Z3024 u60 60),Z7267,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1479,(R (R Z5641 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2321,Z6915,Z2321,Z2321⟩,⟨Z3378,(R (R Z7392 u46 46) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z854 65),(R Z4658 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,(R Z6166 u64 64),Z1760,Z1760⟩,⟨Z2582,Z7048,Z2582,Z2582⟩,⟨Z3675,(R (R Z7479 u46 46) u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4138 u32 32) u86 86) u96 96),Z7661,(R u68 Z173 68)⟩,⟨Z1098,(R Z5303 u120 120),Z1098,Z1098⟩,⟨(R u103 Z2009 103),(R (R Z6586 u46 46) u110 110),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2810 53),Z7204,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4354 u120 120),(R (R Z7787 u46 46) u110 110),(R u65 Z427 65)⟩,⟨Z1305,(R (R Z5513 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2189,Z6800,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4486,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5756,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u15 Z2414 15),Z6941,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3493,Z7415,Z3493,Z3493⟩⟩,⟨⟨Z935,(R Z5065 u86 86),Z935,Z935⟩,⟨Z1805,Z6234,Z1805,Z1805⟩,⟨Z2649,Z7083,Z2649,Z2649⟩,⟨Z3733,Z7516,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R (R Z7553 u46 46) u110 110),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R Z5136 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6330,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),Z7122,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4206,Z7699,(R Z250 u14 14)⟩,⟨Z1167,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),Z1167,Z1167⟩,⟨Z2047,(R Z6686 u64 64),Z2047,Z2047⟩,⟨(R u57 Z2917 57),Z7235,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z535,Z4419,Z7821,Z535⟩,⟨Z1379,(R (R Z5608 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2239 u123 123),(R (R Z6852 u46 46) u110 110),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3246,Z7318,Z3246,Z3246⟩⟩,⟨⟨(R u15 Z716 15),Z4590,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5986,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6995,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3575,(R (R Z7440 u46 46) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,Z7599,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5207 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z6406,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),(R (R Z7159 u46 46) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4261 u32 32) u90 90) u96 96),Z7733,(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R Z5406 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2102 57),Z6733,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),Z7254,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4440 u32 32) u96 96),(R (R Z7849 u46 46) u110 110),(R u68 Z574 68)⟩,⟨(R u124 Z1430 124),(R (R Z5626 u32 32) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2280 124),Z6898,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3337,Z7360,Z3337,Z3337⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4628,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1734,Z6094,Z1734,Z1734⟩,⟨(R Z2504 u110 110),Z7028,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3633,Z7461,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,Z7646,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z6502,Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z7191,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4299 u90 90) u120 120),(R Z7758 u64 64),(R u68 Z378 68)⟩,⟨(R u121 Z1277 121),(R (R Z5442 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u46 46),Z6780,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3098 124),(R Z7271 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4462 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1487,(R (R Z5646 u32 32) u96 96),Z1487,Z1487⟩,⟨(R Z2344 u110 110),Z6923,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3415,Z7398,Z3415,Z3415⟩⟩,⟨⟨Z882,Z4676,Z882,Z882⟩,⟨Z1764,Z6182,Z1764,Z1764⟩,⟨Z2599,Z7068,Z2599,Z2599⟩,⟨Z3707,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4150 u86 86),(R (R Z7669 u46 46) u110 110),(R u1 Z180 1)⟩,⟨Z1102,Z5312,Z1102,Z1102⟩,⟨(R u103 Z2013 103),(R (R Z6614 u46 46) u110 110),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2843 117),Z7210,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,(R (R Z4370 u32 32) u96 96),(R (R (R Z7793 u46 46) u64 64) u110 110),Z436⟩,⟨Z1346,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1346,Z1346⟩,⟨Z2198,Z6821,Z2198,Z2198⟩,⟨(R Z3180 u64 64),Z7294,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4498 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1566,(R Z5792 u120 120),Z1566,Z1566⟩,⟨(R u103 Z2429 103),(R Z6945 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3503,Z7421,Z3503,Z3503⟩⟩,⟨⟨Z942,(R (R (R (R Z5075 u32 32) u86 86) u90 90) u96 96),Z942,Z942⟩,⟨(R u4 Z1822 4),Z6266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2665 u123 123),Z7089,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3739,Z7522,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34504 ok34504)
