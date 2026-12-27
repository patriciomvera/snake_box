import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s34404 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408207) (lf 104466221957182) (lf 90117)) (node (lf 56628540153895) (lf 1144040758115811430) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 1135024762163740756) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 1153018271025725452) (lf 8389533805) (lf 8389533805))) (node (node (lf 1646725) (lf 3375485) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 15435874380) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360086160) (lf 1022407284896333838) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 111830139851395718072385586) (lf 1153009475469443092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 17046683653) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 8265123224305089069100) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272217) (lf 124809335013408) (lf 15101272217) (lf 15101272217)) (node (lf 140754603163886) (lf 120956614672410) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 14698111123) (lf 1144016568389681157) (lf 14698111123) (lf 14698111123)) (node (lf 4228325409) (lf 981886979388637242) (lf 4228325409) (lf 4228325409)) (node (lf 57731139018789) (lf 12617318499) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424547) (lf 936838889426518052) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1335429) (lf 3342681) (lf 990899682912272446) (lf 1335429)) (node (lf 3825541159) (lf 123156845821996) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921869) (lf 8412724223781565628506) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 140752253452300) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 131950455947269) (lf 9597722763) (lf 9597722763)) (node (lf 16040583345) (lf 15301640276) (lf 16040583345) (lf 16040583345)) (node (lf 14698569875) (lf 1022408384810631188) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 120958896734228) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801122323) (lf 1035922481221517356) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642841239) (lf 125351037075508) (lf 105015642841239) (lf 105015642841239)) (node (lf 16980353243) (lf 124805576458276) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 7969822190140798730272) (lf 3187075) (lf 3187075))) (node (node (lf 10805747853) (lf 131950321729612) (lf 10805747853) (lf 10805747853)) (node (lf 8338874188302428700867) (lf 9372080998813587701818) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127207) (lf 124809335308356) (lf 65427989127207) (lf 65427989127207)) (node (lf 3440941) (lf 990893084902883376) (lf 3440941) (lf 3440941)))) (node (node (node (lf 303109) (lf 3457381) (lf 990906280519008326) (lf 303109)) (node (lf 3020251171) (lf 16107044916) (lf 3020251171) (lf 3020251171)) (node (lf 114912858300559) (lf 9372026976508780085344) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958095) (lf 7674593210272011567118) (lf 1958095) (lf 1958095))) (node (node (lf 11610988683) (lf 622597) (lf 11610988683) (lf 11610988683)) (node (lf 7583703057) (lf 138553095848026) (lf 7583703057) (lf 7583703057)) (node (lf 7986683991) (lf 1022413882503069718) (lf 7986683991) (lf 7986683991)) (node (lf 17181868216) (lf 7969714098252183502870) (lf 17181868216) (lf 17181868216))) (node (node (lf 7896026202252887867526) (lf 9060384820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 1144040757645852724) (lf 1531963) (lf 1531963)) (node (lf 6510288977) (lf 124807187660848) (lf 6510288977) (lf 6510288977)) (node (lf 3244301) (lf 1153029267484344352) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 139646433132549) (lf 1318945) (lf 1318945)) (node (lf 125357748953220) (lf 1026943867054456908) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129454227529) (lf 140752723837016) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 891809490222497840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335879) (lf 3375473) (lf 335879) (lf 335879)) (node (lf 11068262641749675245580) (lf 113262180548666) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62127843418185) (lf 1022408384273760268) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731837136) (lf 990906276760911886) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5435957261) (lf 15033475168) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 139654889193596) (lf 3959840803) (lf 3959840803)) (node (lf 118761685827734) (lf 1022431474957811738) (lf 118761685827734) (lf 118761685827734)) (node (lf 208915598884972) (lf 990896381692985366) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12416393367) (lf 139647037456436) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 9298167919530025418806) (lf 12685107373) (lf 12685107373)) (node (lf 1013430876934635680) (lf 1022431476971077688) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211543) (lf 990888686051000356) (lf 3211543) (lf 3211543))) (node (node (lf 55528894275619) (lf 1026943867054456839) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489772093574) (lf 8265123242996786741326) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 7674521151578461880332) (lf 1958125) (lf 1958125)) (node (lf 3195205) (lf 855785091249979448) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3260753) (lf 107764756840516) (lf 155655)) (node (lf 10847144912192706764806) (lf 1135039056419192944) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1663051) (lf 1144037459110920276) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 936852085981970444) (lf 7315693645) (lf 7315693645))) (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 13825114190) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 103363623280654) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 846767999343181844) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 94566925893676) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 8855446056262632734764) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 140754333990944) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067261) (lf 7674584212968361459744) (lf 17249067261) (lf 17249067261))) (node (node (lf 120409073868939) (lf 5637767173) (lf 120409073868939) (lf 120409073868939)) (node (lf 175926021652512) (lf 8412697184591615311930) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598382910851810972958756) (lf 17181409403) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227941) (lf 6789194543922755797030) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3473755) (lf 1153040264614051902) (lf 1335431)) (node (lf 7046766629) (lf 138550008840236) (lf 7046766629) (lf 7046766629)) (node (lf 100344827885064449117683724) (lf 8486529214475047567450) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735143) (lf 7305586271203111387150) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 11543085063) (lf 10403045515) (lf 10403045515)) (node (lf 16040583311) (lf 17046683732) (lf 16040583311) (lf 16040583311)) (node (lf 64327403610181) (lf 124807187431444) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549861) (lf 990899680093700116) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 1135001673023848492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 828762948696850582) (lf 1080977167783411764) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510305359) (lf 103365233893414) (lf 6510305359) (lf 6510305359)) (node (lf 3416479) (lf 855787294031331360) (lf 3416479) (lf 3416479))) (node (node (lf 14832377997) (lf 139647037456460) (lf 14832377997) (lf 14832377997)) (node (lf 55531042021443) (lf 1144027563506122828) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260721) (lf 936852088397889584) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1351813) (lf 3457383) (lf 140750776762438) (lf 1351813)) (node (lf 10994520700901422022666) (lf 12214435894) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1071971074416656582) (lf 9372081023002843512934) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510992464) (lf 1153018271159943182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961593089371192508422) (lf 13825515598) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686381) (lf 131956428636256) (lf 16174686381) (lf 16174686381)) (node (lf 5839151127) (lf 1022424877619511318) (lf 5839151127) (lf 5839151127)) (node (lf 1024123) (lf 7305658333195195957270) (lf 1024123) (lf 1024123))) (node (node (lf 1677910037) (lf 123154228576308) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 981884780365316150) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401054597152) (lf 1022435874480783408) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162383) (lf 936836690403262496) (lf 3162383) (lf 3162383))) (node (node (lf 15100813465) (lf 1008923973335646294) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 1144037459110920268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960348811304) (lf 17181728872) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506491) (lf 936845486496284720) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335889) (lf 3506545) (lf 335889) (lf 335889)) (node (lf 11068532859376786243596) (lf 123157785346106) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 101553310987325458780586000) (lf 124807187365900) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011731607728) (lf 140747018665998) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 9731956877) (lf 15435874309) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 8043618180232095678508) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 140754333941786) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224653501) (lf 990906277297782806) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14563877013) (lf 1035927978779656246) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198956) (lf 9371981917422762115126) (lf 138551150198956) (lf 138551150198956)) (node (lf 9445746396616225063072) (lf 124807321976894) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326231) (lf 990893084097576996) (lf 3326231) (lf 3326231))) (node (node (lf 88253503491431971867082756) (lf 1144037459110920199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 8412724217184495861838) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 6051252709085342334988) (lf 1941675) (lf 1941675)) (node (lf 3342661) (lf 7674737348549831868472) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 140750777450566) (lf 286731)) (node (lf 12282290339) (lf 11543150636) (lf 12282290339) (lf 12282290339)) (node (lf 6107553867) (lf 1144052852273938516) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 7674728317161321299980) (lf 7315497005) (lf 7315497005))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 125358150811726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 1022431474152505358) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 990888684977258516) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 94566926090284) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 9372026947921477763116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 103365099675684) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067233) (lf 846773497706709024) (lf 17249067233) (lf 17249067233))) (node (node (lf 12684894363) (lf 123151745384453) (lf 12684894363) (lf 12684894363)) (node (lf 4765294659) (lf 8412724206189379584058) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260036) (lf 1022431477373730878) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211559) (lf 828753597881057318) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3244383) (lf 1153030369411907652) (lf 1597579)) (node (lf 11342766245) (lf 622644) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 9372026973210245202010) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 1153006176531857422) (lf 17114734831) (lf 17114734831))) (node (node (lf 7453250302387237781643) (lf 12214255621) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731369614) (lf 126458199326806) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12544182333624451366932) (lf 1022435872601735188) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798679) (lf 1153035863748902932) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777027746147745798) (lf 1144008872412823596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772813353) (lf 139646433132596) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523620431) (lf 1022425978204897318) (lf 8523620431) (lf 8523620431)) (node (lf 3178761) (lf 120958896832544) (lf 3178761) (lf 3178761))) (node (node (lf 14832607381) (lf 981897977524863054) (lf 14832607381) (lf 14832607381)) (node (lf 97926090784102505085681668) (lf 131948912214092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 1022435876628267088) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473717) (lf 1153025970023153712) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3260777) (lf 140752254009424) (lf 319495)) (node (lf 11611234443) (lf 119858981978166) (lf 11611234443) (lf 11611234443)) (node (lf 1071971074416623758) (lf 124809066274904) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312604388730732592) (lf 882808890587643918) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 927820697673220230) (lf 14362386518) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080961228892078224) (lf 131956697071716) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 65426780905495) (lf 124809334931478) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 7674674279463350894614) (lf 2072827) (lf 2072827))) (node (node (lf 2214797333) (lf 125351036878855) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559987) (lf 9298086854736732602422) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345474257) (lf 140752723509296) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326223) (lf 140752253616160) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 1026940568519524357) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 1144040757645852748) (lf 118211393167559) (lf 118211393167559)) (node (lf 893003) (lf 1152999579327774732) (lf 893003) (lf 893003)) (node (lf 3408193) (lf 140752253747248) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059301) (lf 138550948364346) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178595529) (lf 1022435872064864268) (lf 132505178595529) (lf 132505178595529)) (node (lf 958547) (lf 7969669061156398088212) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 16107044869) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 1008900880974053420) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438565912) (lf 1022418281220735008) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445872513900345000124) (lf 6493974574551758274586) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 1144014369970962486) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 981886979388571706) (lf 8523341879) (lf 8523341879)) (node (lf 811075) (lf 124807858847814) (lf 811075) (lf 811075)) (node (lf 3277083) (lf 882808892064038948) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565667) (lf 1080989262411497477) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 9371972923417646891086) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 7231844329804901122060) (lf 1958059) (lf 1958059)) (node (lf 3260743) (lf 936849884542795832) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3211609) (lf 120960776110168) (lf 548899)) (node (lf 8486322021408760414342) (lf 113261241024556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 9371954913417183887446) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 7969930265536739541004) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 11879669903) (lf 139651802185806) (lf 11879669903) (lf 11879669903)) (node (lf 14698602707) (lf 140752723230734) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 828743702276407316) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 981879285692973100) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 1144016568389681204) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 1022425978070679588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304224686305) (lf 792721502327144480) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14832328853) (lf 125353251864652) (lf 14832328853) (lf 14832328853)) (node (lf 14161584323) (lf 8855464078357723643962) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 140750239850558) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 990906278371524646) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 972885278631592004) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 14630469684) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 9298185957018279116896) (lf 5436465167) (lf 5436465167)) (node (lf 16040911055) (lf 7674566188674247294990) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797105876965343236) (lf 12482723845) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288703017) (lf 123159932829786) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486509076) (lf 1022401787874983958) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248985273) (lf 6493974572352735019030) (lf 17248985273) (lf 17248985273))) (node (node (lf 118209782161559) (lf 5100699655) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511025036863824265240) (lf 1026943867054456884) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523538511) (lf 124805710676006) (lf 8523538511) (lf 8523538511)) (node (lf 3293449) (lf 1153025968949411872) (lf 3293449) (lf 3293449))) (node (node (lf 990895282853200020) (lf 1144027564110495822) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 109964384813188) (lf 1026940568519524428) (lf 109964384813188) (lf 109964384813188)) (node (lf 57731273498697) (lf 140752723771472) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178809) (lf 882802290967740464) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1368199) (lf 3391851) (lf 17181671528) (lf 1368199)) (node (lf 12550758563) (lf 131953610063926) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 1022399588180606988) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347153) (lf 1153029266276384782) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3288473615) (lf 14630821978) (lf 3288473615) (lf 3288473615)) (node (lf 3557187619) (lf 138553901154406) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 1022413882771505178) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 936852086653059094) (lf 2072701) (lf 2072701))) (node (node (lf 5972959257) (lf 131950321729588) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 8486466144289054965814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622460577) (lf 124807187726392) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277077) (lf 6789194542823244169252) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 1080983766262743130) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 8043744299713359953998) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 7231790286609372577804) (lf 909355) (lf 909355)) (node (lf 3359043) (lf 103366441893944) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 14362001484) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 140754333827084) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 7674566191972782178324) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 16912449541) (lf 14027071633) (lf 14027071633)) (node (lf 11363716797751741530132) (lf 963864884029325356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272279) (lf 1022424878290599968) (lf 15101272279) (lf 15101272279)) (node (lf 8523800639) (lf 140750106083354) (lf 8523800639) (lf 8523800639))) (node (node (lf 1270064574753816586) (lf 1026922978548154426) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17114325179) (lf 8043708259921224646714) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 124809066807384) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 990896382632509476) (lf 3244321) (lf 3244321))) (node (node (lf 1026913085091496068) (lf 1144039658604183652) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 1008923970718318676) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 7674584201973245181964) (lf 1663147) (lf 1663147)) (node (lf 3440973) (lf 882809993186279486) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 140750240579646) (lf 155653)) (node (lf 10846928731713944436742) (lf 1144040757645852679) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564270277) (lf 1144031961552699476) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 7674674273965792755724) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253521) (lf 3391869) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 16107044940) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898670224) (lf 1022408384407977998) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056437) (lf 6493992585651732906004) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 17046741118) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 8486484153190006341676) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905540248) (lf 138003474546720) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153061709118554302) (lf 140752253567002) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12550627467) (lf 1144016568860000314) (lf 12550627467) (lf 12550627467)) (node (lf 4228259873) (lf 1144016568389894202) (lf 4228259873) (lf 4228259873)) (node (lf 64328208785445) (lf 15235252328) (lf 64328208785445) (lf 64328208785445)) (node (lf 3457315) (lf 1153035864822644772) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1597573) (lf 3359067) (lf 990900782423916606) (lf 1597573)) (node (lf 7046766631) (lf 125355869110316) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 8486511200076538052698) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 140746884448268) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 139646903238663) (lf 10403029131) (lf 10403029131)) (node (lf 16040468623) (lf 15435874388) (lf 16040468623) (lf 16040468623)) (node (lf 981902380672499858) (lf 1022413882368851988) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852433461) (lf 140750106034196) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 1080958476085460997) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 131948912148532) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980386013) (lf 140752723410980) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 990893083829141536) (lf 3195139) (lf 3195139))) (node (node (lf 12684894357) (lf 139646433067013) (lf 12684894357) (lf 12684894357)) (node (lf 1613893) (lf 981897974504865868) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 124807723941956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 828759095439196208) (lf 3457325) (lf 3457325)))) (node (node (node (lf 565253) (lf 3506533) (lf 936857581124190278) (lf 565253)) (node (lf 3959791659) (lf 16912449588) (lf 3959791659) (lf 3959791659)) (node (lf 114912858267791) (lf 9371981942711529554020) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 1153012773601722382) (lf 1974385) (lf 1974385))) (node (node (lf 11611021453) (lf 1089612) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 139652607492186) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973401623) (lf 1022418280549646358) (lf 5973401623) (lf 5973401623)) (node (lf 140753864687800) (lf 720658410730946582) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 963870386017198214) (lf 117653515960325) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638576115739) (lf 1144046255204073524) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510288929) (lf 1022424879364341808) (lf 6510288929) (lf 6510288929)) (node (lf 3260685) (lf 7674737335355692335136) (lf 3260685) (lf 3260685))) (node (node (lf 6509830169) (lf 139646903238740) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1035951066443415628) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 15235514472) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391803) (lf 1153030368069730352) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598023) (lf 3408241) (lf 598023) (lf 598023)) (node (lf 11068532859376786292772) (lf 12482936890) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62128917192781) (lf 1022413881831981068) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837104) (lf 1153035863346249742) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288604689) (lf 15033171975) (lf 3288604689) (lf 3288604689)) (node (lf 3959840787) (lf 94563100688428) (lf 3959840787) (lf 3959840787)) (node (lf 118211594469526) (lf 124809334964250) (lf 118211594469526) (lf 118211594469526)) (node (lf 1711436586065756268) (lf 882787997316579350) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 100064484229174) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021037) (lf 9371954895824997842998) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214430691488) (lf 124809335210040) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3227927) (lf 792723701350400036) (lf 3227927) (lf 3227927))) (node (node (lf 55528357437477) (lf 1026943869403299936) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 8412697195586731589710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 1153003977374351372) (lf 1941731) (lf 1941731)) (node (lf 3227973) (lf 1153025970560024632) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286727) (lf 3342673) (lf 140750643232836) (lf 286727)) (node (lf 11342766243) (lf 1144046255204073479) (lf 11342766243) (lf 11342766243)) (node (lf 5302231115) (lf 1144039658134208596) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 103363489103884) (lf 7315693613) (lf 7315693613))) (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 117661569302606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 124807187382286) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 6789194534027151147028) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 819749699107340332) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 9371954890327439704108) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510733439179) (lf 1022408385884373028) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304359002353) (lf 6789149504627947126816) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 981886983751221386) (lf 117653516156933) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926021586976) (lf 8855419042361449857082) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678076771388835266596) (lf 17181925564) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 990888686185218086) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3490139) (lf 140752253861950) (lf 1597575)) (node (lf 3825606697) (lf 139649520484396) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386380) (lf 8855464095949909688410) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 1153003977508569102) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 1089588) (lf 13624270987) (lf 13624270987)) (node (lf 855780697633505422) (lf 119861129461846) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 48933972254741) (lf 1022424877485293588) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 1153029266679037972) (lf 8523800679) (lf 8523800679))) (node (node (lf 83572884127876) (lf 1144008871808172037) (lf 83572884127876) (lf 83572884127876)) (node (lf 855784546461073558) (lf 1144027563506122804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523620443) (lf 124807187578918) (lf 8523620443) (lf 8523620443)) (node (lf 3514795) (lf 882808891795603488) (lf 3514795) (lf 3514795))) (node (node (lf 14832607393) (lf 113255335444487) (lf 14832607393) (lf 14832607393)) (node (lf 46734412161093) (lf 119852807913548) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 124809335324742) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 140750106263600) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3178857) (lf 990910679236673616) (lf 1613957)) (node (lf 1417387) (lf 113261912113206) (lf 1417387) (lf 1417387)) (node (lf 936862535504150670) (lf 9372081028500401651824) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488510992432) (lf 7674674275065304383502) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1216014781417381894) (lf 13825531982) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 16174686377) (lf 138553498501216) (lf 16174686377) (lf 16174686377)) (node (lf 7986667591) (lf 1022425977131155478) (lf 7986667591) (lf 7986667591)) (node (lf 1040507) (lf 7674638250666331865110) (lf 1040507) (lf 1040507))) (node (node (lf 2214797335) (lf 123154362794036) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909018) (lf 1026920777310109750) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890961617) (lf 124809335144496) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211535) (lf 1153035864554209312) (lf 3211535) (lf 3211535))) (node (node (lf 15100813457) (lf 1144031961552699399) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 1080989262411497548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960214593576) (lf 5903597691702104670220) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522875) (lf 1153035865627951152) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598033) (lf 3539313) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 125356808634426) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 1022424876948422668) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153054011597390000) (lf 5903633724897170210836) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10805715087) (lf 15436128358) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 9371783753541599313964) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 1022407286104293408) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224522429) (lf 1153035863883120662) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12416458905) (lf 1080963975053443126) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 9372026953419035902006) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 107764756799556) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 828752498369429540) (lf 3162395) (lf 3162395))) (node (node (lf 88255274378863047984037892) (lf 1144037459715145824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 9298167932724164952142) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 6125039685380314759180) (lf 1958115) (lf 1958115)) (node (lf 3162439) (lf 990900782021263416) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 972891881338503248) (lf 548875)) (node (lf 15503515811) (lf 100067101294636) (lf 15503515811) (lf 15503515811)) (node (lf 5302214667) (lf 8265123247394833252438) (lf 5302214667) (lf 5302214667)) (node (lf 16175177957) (lf 990899679556829196) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 126457662455886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1022435872199081998) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1153018271562596372) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 94563637493765) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 9372080991117006307372) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020867820241098) (lf 124807187562532) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304358904033) (lf 7674638256163890004000) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 14832378011) (lf 123151745384455) (lf 14832378011) (lf 14832378011)) (node (lf 97322144410151951708749891) (lf 8855446063959214129210) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099008066820260004) (lf 1022435875420307518) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227943) (lf 972880884745830438) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3277151) (lf 7969930296323065118788) (lf 1335443)) (node (lf 11879653543) (lf 13825065012) (lf 11879653543) (lf 11879653543)) (node (lf 5436465223) (lf 9372081016405773746266) (lf 5436465223) (lf 5436465223)) (node (lf 16175194319) (lf 6125039686479826386958) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 12214902838) (lf 1155085) (lf 1155085)) (node (lf 1071961176731336846) (lf 131955757547606) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12544308436063486623764) (lf 124809334915092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 120956212019220) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 100064484048948) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655849) (lf 1026938369496236084) (lf 3825655849) (lf 3825655849)) (node (lf 6107619407) (lf 1022431475763118118) (lf 6107619407) (lf 6107619407)) (node (lf 3211529) (lf 140750106132512) (lf 3211529) (lf 3211529))) (node (node (lf 14832607373) (lf 1008919575289135182) (lf 14832607373) (lf 14832607373)) (node (lf 97926681079912863791333380) (lf 139646433132620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008761233574) (lf 124809335406672) (lf 127008761233574) (lf 127008761233574)) (node (lf 3522869) (lf 7305793455477668479024) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3309929) (lf 140751447851088) (lf 581639)) (node (lf 1400995) (lf 123157516910646) (lf 1400995) (lf 1400995)) (node (lf 1071970524325265550) (lf 15234719848) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363537) (lf 936852086116188174) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1187857) (lf 14362001415) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 138553766936676) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 124804636934166) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 990893083158052886) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 125353386082356) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 9371873831031705026614) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890896033) (lf 140749300523056) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178773) (lf 140748226625568) (lf 3178773) (lf 3178773))) (node (node (lf 3422904355) (lf 1026940570734198874) (lf 3422904355) (lf 3422904355)) (node (lf 127008023060679) (lf 1144046255204073548) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 5903624713299868942348) (lf 892971) (lf 892971)) (node (lf 3473729) (lf 140749300367408) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1187975) (lf 3473779) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 139650460008506) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 124809334849548) (lf 132506252353743) (lf 132506252353743)) (node (lf 958515) (lf 1153006176934510612) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 16107217008) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 1080958476085723180) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691760790363645214744) (lf 103364831240224) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445872513899808129212) (lf 7674566195271317061658) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 50031738707987) (lf 963872580610506757) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 1008908577555447866) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 114361826566224) (lf 811043) (lf 811043)) (node (lf 3293467) (lf 936852087592583204) (lf 3293467) (lf 3293467))) (node (node (lf 125905692598437) (lf 1080989263820882020) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028805) (lf 8855473096552094679118) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 7674566187574735667212) (lf 1859787) (lf 1859787)) (node (lf 3293511) (lf 1153035866164822072) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 140751985410136) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 11543412780) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 8486529212276024311894) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 990906276626694156) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 12819243175) (lf 14362001492) (lf 12819243175) (lf 12819243175)) (node (lf 14430134467) (lf 140754333843470) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 855787293226024980) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 1008900883457245228) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 113254932774964) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020317460381850) (lf 1022431475628900388) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248952545) (lf 1153018272367902752) (lf 17248952545) (lf 17248952545))) (node (node (lf 12684845197) (lf 125351037075463) (lf 12684845197) (lf 12684845197)) (node (lf 13624729795) (lf 9371972912422530613306) (lf 13624729795) (lf 13624729795)) (node (lf 65428391796839) (lf 1022425980218163268) (lf 65428391796839) (lf 65428391796839)) (node (lf 3309867) (lf 140752253665318) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3375461) (lf 120959433244740) (lf 1089541)) (node (lf 12416589993) (lf 15033172020) (lf 12416589993) (lf 12416589993)) (node (lf 5302181903) (lf 9371972933313251541088) (lf 5302181903) (lf 5302181903)) (node (lf 1958119) (lf 1153009475066789902) (lf 1958119) (lf 1958119))) (node (node (lf 81000834017446539126980612) (lf 12483338298) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 125358956118106) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1022405086409916438) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 6789122477532624715798) (lf 16443449529) (lf 16443449529))) (node (node (lf 118209782145171) (lf 9060319284) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 1080987063388209204) (lf 12416639145) (lf 12416639145)) (node (lf 1576329145255379022) (lf 140752723427366) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 3326217) (lf 7674728328156437577760) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853200012) (lf 123154362794068) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1026930679425286276) (lf 1035947767908483148) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498665) (lf 140754334384208) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 1153029268558086192) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 138550679928886) (lf 12550758539) (lf 12550758539)) (node (lf 44535523155985) (lf 1022401787203895308) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419347121) (lf 990900779202691086) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5435957263) (lf 14630469639) (lf 5435957263) (lf 5435957263)) (node (lf 3557187603) (lf 139653412798566) (lf 3557187603) (lf 3557187603)) (node (lf 118761685926086) (lf 103364428587034) (lf 118761685926086) (lf 118761685926086)) (node (lf 1711436586065756268) (lf 972880883672088598) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5973155865) (lf 131950455947316) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 9371909859828724056118) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345441441) (lf 1022421581366280248) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293461) (lf 846773497975144484) (lf 3293461) (lf 3293461))) (node (node (lf 12013854883) (lf 1144034160575987717) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 8265105228598277226574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 7674512144379207122956) (lf 811051) (lf 811051)) (node (lf 3457347) (lf 140750106329144) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1187973) (lf 3449251) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 14630469708) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353681) (lf 1022398488803180558) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 7969714097152671875092) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 16912523388) (lf 14027202705) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 1144008871808499756) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384969) (lf 1022425977802244128) (lf 14564384969) (lf 14564384969)) (node (lf 8523735103) (lf 1153030366593335322) (lf 8523735103) (lf 8523735103))) (node (node (lf 1270064576834265106) (lf 1080966172666970117) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 17114325175) (lf 8265069188806141919290) (lf 17114325175) (lf 17114325175)) (node (lf 1859747) (lf 14765490275) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 990899681167441956) (lf 3277089) (lf 3277089))) (node (node (lf 1026915284114751620) (lf 1144039658134208519) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 1026938369496236116) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 7674593209172499939340) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457357) (lf 936853188714823742) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 936856487249707076) (lf 548869)) (node (lf 10847144904496058220550) (lf 1144040758250029158) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 1144034160575987796) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 855787292689154060) (lf 7584194605) (lf 7584194605))) (node (node (lf 1384593) (lf 3416479) (lf 1384593) (lf 1384593)) (node (lf 130304812884133) (lf 16912449612) (lf 130304812884133) (lf 130304812884133)) (node (lf 8855446076609906933904) (lf 1022413881966198798) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007267) (lf 6789140490831622602772) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 17046683655) (lf 5570207763) (lf 5570207763)) (node (lf 65425170178103) (lf 8855419034664868462636) (lf 65425170178103) (lf 65425170178103)) (node (lf 1794139) (lf 124805308022816) (lf 1794139) (lf 1794139)) (node (lf 140754603163838) (lf 140747823972378) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 14698111115) (lf 1144016568389681159) (lf 14698111115) (lf 14698111115)) (node (lf 3825606689) (lf 9371909862027747311674) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280644) (lf 17181409379) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 120957285761060) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138823) (lf 3391835) (lf 1153035866567475262) (lf 1138823)) (node (lf 3288670245) (lf 126455380754476) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 8855446081551400173658) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523751535) (lf 7674512145478718750734) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 11543085061) (lf 11476770955) (lf 11476770955)) (node (lf 12819193999) (lf 16107044948) (lf 12819193999) (lf 12819193999)) (node (lf 48933972369477) (lf 1022418280415428628) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072821) (lf 990896381558767636) (lf 2072821) (lf 2072821))) (node (node (lf 10182836929063844724740) (lf 1080958477495304236) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 855785096552530086) (lf 139646433067060) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 138553499295962) (lf 1022413883576811558) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227907) (lf 828750299346173984) (lf 3227907) (lf 3227907))) (node (node (lf 14832378005) (lf 139646903238732) (lf 14832378005) (lf 14832378005)) (node (lf 46734412128323) (lf 1008919572671742028) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798918) (lf 140752723673156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506477) (lf 1153022671488221232) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1155205) (lf 3539301) (lf 1153035867104346182) (lf 1155205)) (node (lf 3959775267) (lf 17046683700) (lf 3959775267) (lf 3959775267)) (node (lf 131405666967695) (lf 9372026978707803340900) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 7674638246268285353998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774698310208405636) (lf 622599) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686313) (lf 125359358771296) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 103364160151574) (lf 48934106488855) (lf 48934106488855)) (node (lf 16376332472) (lf 1153009475603660822) (lf 16376332472) (lf 16376332472))) (node (node (lf 963870385950048390) (lf 117656670355508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 837769591349788726) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510223393) (lf 1022425978875985968) (lf 6510223393) (lf 6510223393)) (node (lf 3293453) (lf 1153030366995988512) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 139646433132551) (lf 6509830161) (lf 6509830161)) (node (lf 56630687948871) (lf 1080987063388209228) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 17181728988) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440955) (lf 7969930285327948841008) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204805) (lf 3457393) (lf 204805) (lf 204805)) (node (lf 11068532859376786292748) (lf 117660227125306) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843418129) (lf 1022418279878557708) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919390896) (lf 1153040261392826382) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 1144008871808237612) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 124804905369626) (lf 1777753) (lf 1777753)) (node (lf 208915598835820) (lf 7674737329858134196246) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10805780629) (lf 1026920777309929477) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 8486529194683838267446) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214430625952) (lf 124806918635576) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3277079) (lf 1153018272636338212) (lf 3277079) (lf 3277079))) (node (node (lf 55528894308389) (lf 1135030260460388448) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 8855419053356566134862) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 7674539165976971395084) (lf 2056429) (lf 2056429)) (node (lf 3260741) (lf 7674728341350577111096) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548871) (lf 3375445) (lf 936857586761334854) (lf 548871)) (node (lf 12282306727) (lf 1144052852743716988) (lf 12282306727) (lf 12282306727)) (node (lf 6107537483) (lf 1144040757645852756) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 140750105968652) (lf 8389501005) (lf 8389501005))) (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 119860592590926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1022424877082640398) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 7674638249566820237332) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 9371972904725949218860) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 1022413883442593828) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304359002337) (lf 747685506053357600) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10805797013) (lf 119852807847941) (lf 10805797013) (lf 10805797013)) (node (lf 175925618933792) (lf 9298140900131284402234) (lf 175925618933792) (lf 175925618933792)) (node (lf 130307497435301) (lf 1022424880303865918) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 792724800862027814) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3539291) (lf 7674737355146901635140) (lf 1204363)) (node (lf 7046832169) (lf 12214255668) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 9371972930014716657754) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735119) (lf 5903651735997144842254) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 425991) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369638) (lf 123159664394326) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 64327135043605) (lf 1022425976996937748) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800663) (lf 1153030366190682132) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1144008872278605868) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 117653516222516) (lf 1515577) (lf 1515577)) (node (lf 6510272591) (lf 1022421580158320678) (lf 6510272591) (lf 6510272591)) (node (lf 3547567) (lf 936852087324147744) (lf 3547567) (lf 3547567))) (node (node (lf 12684796045) (lf 963883575726948357) (lf 12684796045) (lf 12684796045)) (node (lf 55531042054213) (lf 125351037141068) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704518) (lf 124807858159686) (lf 130857387704518) (lf 130857387704518)) (node (lf 3375413) (lf 7674701315354766327856) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122887) (lf 3211625) (lf 972891875701358672) (lf 122887)) (node (lf 11611234467) (lf 12214501430) (lf 11611234467) (lf 11611234467)) (node (lf 8781587041621250719886) (lf 16845865059) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510795824) (lf 990893082621181966) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13892722831) (lf 688133) (lf 13892722831) (lf 13892722831)) (node (lf 16174686353) (lf 139653010145376) (lf 16174686353) (lf 16174686353)) (node (lf 5839052823) (lf 1022431474689376278) (lf 5839052823) (lf 5839052823)) (node (lf 1007707) (lf 990888685111476246) (lf 1007707) (lf 1007707))) (node (node (lf 3825410071) (lf 125351036878853) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957843482) (lf 1144014369366573110) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345474265) (lf 124806381764656) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244303) (lf 990910676015448096) (lf 3244303) (lf 3244303))) (node (node (lf 123156108083344) (lf 1144031962157006934) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821735768226848774) (lf 1135032458745249868) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 6493893502061884063756) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 1153040263674527792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 3359091) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 126456320278586) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553901350691461164236816) (lf 1022425976460066828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974965) (lf 6789077440436839301140) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 15435874311) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 94563637755948) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438565960) (lf 1022408385615937568) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513900345131228) (lf 140752253534230) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14563942553) (lf 1135007170581987382) (lf 14563942553) (lf 14563942553)) (node (lf 4228341815) (lf 9372080996614564446262) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 124807724630084) (lf 827491) (lf 827491)) (node (lf 3195163) (lf 1153022670682914852) (lf 3195163) (lf 3195163))) (node (node (lf 88255274414891845003001860) (lf 1035953267547095140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 9371954909019137376334) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 6493974566855176880140) (lf 2056431) (lf 2056431)) (node (lf 3211591) (lf 7969930289725995352120) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 114361826607184) (lf 286739)) (node (lf 127005875298467) (lf 102266124582956) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107521035) (lf 8855419057754612645974) (lf 6107521035) (lf 6107521035)) (node (lf 16980517101) (lf 7674737324360576057356) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 131955220676686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586627) (lf 124809334865934) (lf 6107586627) (lf 6107586627)) (node (lf 1126034062429536434) (lf 7674674278363839266836) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12013723795) (lf 963864884028997637) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 100061195714612) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241050) (lf 1022421580024102948) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249050865) (lf 7969786161343779700768) (lf 17249050865) (lf 17249050865))) (node (node (lf 10403094669) (lf 123154362794060) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 9298167921729048674362) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 124809335259198) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260711) (lf 103365233934374) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3318163) (lf 936856481612562500) (lf 1597587)) (node (lf 12416524455) (lf 688180) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 8486529217773582450784) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974511) (lf 6493974567954688507918) (lf 1974511) (lf 1974511))) (node (node (lf 42334217707533) (lf 12214255623) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176328683662) (lf 138552827412566) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974708232082422267924) (lf 124804502716436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 140752253517844) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238889312262) (lf 100064618266676) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825639465) (lf 1008926169741606964) (lf 3825639465) (lf 3825639465)) (node (lf 8523571287) (lf 1022435873809694758) (lf 8523571287) (lf 8523571287)) (node (lf 3227913) (lf 7674701306558673305632) (lf 3227913) (lf 3227913))) (node (node (lf 846764701211852940) (lf 1026933971449659397) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 97926681115941660810297348) (lf 1035945568885194828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071983720075411622) (lf 138003474939984) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408183) (lf 7674728336952530599984) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1171591) (lf 3342697) (lf 120960775422040) (lf 1171591)) (node (lf 1532075) (lf 125356540198966) (lf 1532075) (lf 1532075)) (node (lf 1712209) (lf 1022395190134030348) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 140750105985038) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1140973581) (lf 14362402902) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 139653278580836) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 140752723296278) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056411) (lf 855787293360242710) (lf 2056411) (lf 2056411))) (node (node (lf 5972893717) (lf 126452763508788) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 963870381587464246) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345474209) (lf 140754334122032) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195157) (lf 7674593222366639472676) (lf 3195157) (lf 3195157))) (node (node (lf 87650737709102135901454371) (lf 1026940570868416602) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 118211393151171) (lf 1144052852273938508) (lf 118211393151171) (lf 118211393151171)) (node (lf 909411) (lf 6051198665889813790732) (lf 909411) (lf 909411)) (node (lf 3522881) (lf 855787295641944120) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253511) (lf 3506547) (lf 1253511) (lf 1253511)) (node (lf 103915460059277) (lf 13825065036) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573265) (lf 124803965845516) (lf 123709085573265) (lf 123709085573265)) (node (lf 974947) (lf 6493974571253223391252) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 16107044871) (lf 14026940557) (lf 14026940557)) (node (lf 11363446580124630417428) (lf 1144008871808434220) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12691792317210438467608) (lf 124807187529760) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9335178535360133824700) (lf 990888685379911706) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 50031738707979) (lf 981886979388424197) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325111) (lf 1080966172667117626) (lf 12819325111) (lf 12819325111)) (node (lf 1876195) (lf 124808529936464) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 120958896865316) (lf 3178785) (lf 3178785))) (node (node (lf 774711505958748292) (lf 1135032459349426276) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973352521) (lf 9372026966613175435342) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 1153009474932572172) (lf 1859755) (lf 1859755)) (node (lf 3342663) (lf 120958627938360) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 17181671612) (lf 1138821)) (node (lf 2751782949) (lf 117659287601196) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 9371972927815693402198) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 936825695286984716) (lf 16980484269) (lf 16980484269))) (node (node (lf 2885902347) (lf 9060319237) (lf 2885902347) (lf 2885902347)) (node (lf 11879637135) (lf 14630469716) (lf 11879637135) (lf 11879637135)) (node (lf 14430134419) (lf 1022405086275698708) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 936852086518841364) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 1026915279751708677) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 119852807847988) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 1022435873675477028) (lf 139103322218715) (lf 139103322218715)) (node (lf 1157564759124345056) (lf 846777895753285664) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14832328845) (lf 126452763508812) (lf 14832328845) (lf 14832328845)) (node (lf 14161600707) (lf 9371981919621785370682) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 1022431477776384068) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375405) (lf 846777896827027504) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106501) (lf 3391845) (lf 140752253911108) (lf 106501)) (node (lf 828759099802173604) (lf 15301640244) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 100949364581849158054887438) (lf 9298194964217533874272) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718415) (lf 7674584203072756809742) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797121270329483268) (lf 12482723847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 126458467762266) (lf 7583703085) (lf 7583703085)) (node (lf 5973401683) (lf 1022407285433204758) (lf 5973401683) (lf 5973401683)) (node (lf 17248755897) (lf 7305631311597431685142) (lf 17248755897) (lf 17248755897))) (node (node (lf 819738705199775878) (lf 113258623778868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639129) (lf 1144037459110920244) (lf 12416639129) (lf 12416639129)) (node (lf 1576329144852725838) (lf 1022418282294476848) (lf 1576329144852725838) (lf 1576329144852725838)) (node (lf 3178765) (lf 990899680899006496) (lf 3178765) (lf 3178765))) (node (node (lf 990895282450497676) (lf 125351037140999) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1026930679425286276) (lf 1080983764853276748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 124809335472216) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309881) (lf 7674737344151785357360) (lf 3309881) (lf 3309881)))) (node (node (node (lf 139271) (lf 3506539) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 1022405085738827788) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 1153030365788028942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731789) (lf 14630838362) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 138554572243056) (lf 3959873587) (lf 3959873587)) (node (lf 118761685926038) (lf 124807187480602) (lf 118761685926038) (lf 118761685926038)) (node (lf 1711436586065756268) (lf 120958896750614) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893333) (lf 138547391594548) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 8265123229802647207990) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345375905) (lf 1022424879901212728) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326229) (lf 7231916400593078714404) (lf 3326229) (lf 3326229))) (node (node (lf 8338730055520019054755) (lf 1144034161180262490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 8855401038958056620110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 1153002877862707212) (lf 614443) (lf 614443)) (node (lf 3490115) (lf 7674701319752812838968) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 15033172044) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069898670280) (lf 1022399588314824718) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 811059) (lf 990879888884105236) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252850316) (lf 16912449543) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716797751741415444) (lf 8043744281021662281772) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564384921) (lf 1022431475360464928) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 990906277566218266) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1270064576834265098) (lf 1080966174076698682) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 139650796044470) (lf 8855364999165921312826) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 15235514556) (lf 1876069) (lf 1876069)) (node (lf 3326241) (lf 1153029267752779812) (lf 3326241) (lf 3326241))) (node (node (lf 1026915284316102788) (lf 1144039658738401380) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14027399367) (lf 1035945568885194836) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 7674638245168773726220) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 972881985733853246) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 120959433932868) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1135039055815114757) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 972891882211819716) (lf 1026943867054456916) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8389501029) (lf 882808890453426188) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646737) (lf 3441021) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 17046683724) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898621072) (lf 1022418280012775438) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007251) (lf 7231862348601457147924) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 9371927868729675431980) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586587) (lf 140752723378208) (lf 6107586587) (lf 6107586587)) (node (lf 140204511707326) (lf 6493992592248802672672) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14698373275) (lf 1144016568994218042) (lf 14698373275) (lf 14698373275)) (node (lf 175926021652528) (lf 8265123232001670463546) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280612) (lf 17181728956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 140752253648932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3440987) (lf 990910678028714046) (lf 1204359)) (node (lf 3825541157) (lf 131952938975276) (lf 3825541157) (lf 3825541157)) (node (lf 12248998395249496195084) (lf 9371954915616207143002) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584211023) (lf 1153002877996924942) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 11543814188) (lf 13624254603) (lf 13624254603)) (node (lf 12819161231) (lf 16912449620) (lf 12819161231) (lf 12819161231)) (node (lf 46734814781461) (lf 103364025933844) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 7674728321559367811092) (lf 2007269) (lf 2007269))) (node (node (lf 10182981044251920580612) (lf 1080958476085460999) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855785096552530070) (lf 1008919572671742004) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6510305367) (lf 1022418281623388198) (lf 6510305367) (lf 6510305367)) (node (lf 3260675) (lf 1153022670414479392) (lf 3260675) (lf 3260675))) (node (node (lf 12684894349) (lf 139646433067015) (lf 12684894349) (lf 12684894349)) (node (lf 55530505150531) (lf 1026933971449659468) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798886) (lf 140754334285892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522861) (lf 855787295105073200) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1220741) (lf 3359079) (lf 140752253927494) (lf 1220741)) (node (lf 3959775243) (lf 102266795671606) (lf 3959775243) (lf 3959775243)) (node (lf 113813078204559) (lf 9372081021903331885156) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 990888684574605326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1215980696489771014) (lf 1105996) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11879686289) (lf 126458870415456) (lf 11879686289) (lf 11879686289)) (node (lf 5839151175) (lf 124807187447830) (lf 5839151175) (lf 5839151175)) (node (lf 17181638840) (lf 6494001593950499291158) (lf 17181638840) (lf 17181638840))) (node (node (lf 1253401) (lf 119852807651333) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 9371783759039157452854) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287299617) (lf 1022431476434206768) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326221) (lf 990906277968871456) (lf 3326221) (lf 3326221))) (node (node (lf 1297089471455625232) (lf 139647037456468) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 1135030259721961548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 17181925596) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473723) (lf 990906279042613296) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204817) (lf 3482023) (lf 204817) (lf 204817)) (node (lf 11068532857727317475340) (lf 119859250413626) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62128917192777) (lf 103363489062924) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107209818288) (lf 140752253468686) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5436219409) (lf 15301910628) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 9371765739143089799212) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 140752723329050) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719069) (lf 7969885235038023893014) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416393365) (lf 1026920779524898870) (lf 12416393365) (lf 12416393365)) (node (lf 16980091053) (lf 9371972910223507357750) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214162190496) (lf 104466221916222) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293463) (lf 7231952429390097743908) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 1144037459580928096) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 9371927887421373104206) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 1153006176397639692) (lf 1941707) (lf 1941707)) (node (lf 3293509) (lf 990899682509619256) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 972886383780364358) (lf 155659)) (node (lf 15503532199) (lf 1144052852273938439) (lf 15503532199) (lf 15503532199)) (node (lf 5302214723) (lf 1144046255204073556) (lf 5302214723) (lf 5302214723)) (node (lf 8389500973) (lf 990896381021896716) (lf 8389500973) (lf 8389500973))) (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 123159127523406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 1022425976594284558) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 7969786154746709934100) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 94563100622853) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 9371981911925203976236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 1022418281489170468) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249067249) (lf 6789194540624220913696) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805797005) (lf 119852807847943) (lf 10805797005) (lf 10805797005)) (node (lf 1597507) (lf 9371927876426256826426) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 1022425979815510078) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162407) (lf 1153018272770555942) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3162463) (lf 891820485338775620) (lf 1335435)) (node (lf 7046897705) (lf 12482723892) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531337228) (lf 9371981937213971415130) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194343) (lf 7674539167076483022862) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 1105972) (lf 13624369291) (lf 13624369291)) (node (lf 1071953479747289230) (lf 125358687682646) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12544308436063486623812) (lf 1022431474555158548) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800631) (lf 990906277163565076) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632912558071889926) (lf 1144008871808172039) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825655861) (lf 125351037141044) (lf 3825655861) (lf 3825655861)) (node (lf 8523620439) (lf 1022424878693253158) (lf 8523620439) (lf 8523620439)) (node (lf 3383707) (lf 972880884343177248) (lf 3383707) (lf 3383707))) (node (node (lf 14832279693) (lf 963883579015348302) (lf 14832279693) (lf 14832279693)) (node (lf 55531042086981) (lf 126450682986572) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387704486) (lf 140752723689542) (lf 130857387704486) (lf 130857387704486)) (node (lf 3424565) (lf 990896383437815856) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3228009) (lf 120960238551120) (lf 188423)) (node (lf 12550774955) (lf 117659958689846) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416656526) (lf 15235252347) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488242360368) (lf 1153022669206519822) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13892706443) (lf 1089620) (lf 13892706443) (lf 13892706443)) (node (lf 132503030833297) (lf 126459138850916) (lf 132503030833297) (lf 132503030833297)) (node (lf 7986667543) (lf 1022435872735952918) (lf 7986667543) (lf 7986667543)) (node (lf 1007675) (lf 1153018271696814102) (lf 1007675) (lf 1007675))) (node (node (lf 5972893719) (lf 125353251864628) (lf 5972893719) (lf 5972893719)) (node (lf 11585104749883086422042) (lf 8043708257722201391158) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890961569) (lf 140749300326448) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260687) (lf 120957017325600) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 1008926172358901850) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1144039658134208588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893027) (lf 7674485122781442850828) (lf 893027) (lf 893027)) (node (lf 3375425) (lf 120958091067440) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598041) (lf 3391859) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 131953878499386) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 1022431474018287628) (lf 123709085573321) (lf 123709085573321)) (node (lf 958563) (lf 846759203250028564) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 15436144742) (lf 14026940559) (lf 14026940559)) (node (lf 837769598262853778) (lf 981879282807177260) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103971162662587912732344344) (lf 1022413883174158368) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445872513900345131196) (lf 140747555536918) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14564139161) (lf 1144014369836744758) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 927843783054819386) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 108864268427334) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 855787294299766820) (lf 3244315) (lf 3244315))) (node (node (lf 88255274414894044227608580) (lf 1035953267681312868) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416069) (lf 8486529207877977800782) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 6789122472035066576908) (lf 1958091) (lf 1958091)) (node (lf 3227975) (lf 990906279579484216) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 140751448539216) (lf 548883)) (node (lf 15503646887) (lf 11543347244) (lf 15503646887) (lf 15503646887)) (node (lf 13893198019) (lf 9371927891819419615318) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 1153030365653811212) (lf 16175177901) (lf 16175177901))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 12819243179) (lf 138552290541646) (lf 12819243179) (lf 12819243179)) (node (lf 6107586579) (lf 124804100063246) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 990893083023835156) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 981879282806915077) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 1144014369366392884) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020867820175514) (lf 1022424878559035428) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249050849) (lf 990888685782564896) (lf 17249050849) (lf 17249050849))) (node (node (lf 12684845205) (lf 125351037075461) (lf 12684845205) (lf 12684845205)) (node (lf 13624713411) (lf 9371954898024021098554) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 124807321288766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 140750106181670) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1153035866970128452) (lf 1597603)) (node (lf 11879653541) (lf 14362001460) (lf 11879653541) (lf 11879653541)) (node (lf 7449747535) (lf 8855464099248444571744) (lf 7449747535) (lf 7449747535)) (node (lf 17114718439) (lf 7231844330904412749838) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887652990688889487364) (lf 12214919222) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 140752723279892) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248985305) (lf 140747421319188) (lf 17248985305) (lf 17248985305))) (node (node (lf 118207768879251) (lf 8926101556) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 1144034160575987764) (lf 3825639449) (lf 3825639449)) (node (lf 8523571279) (lf 124809335062566) (lf 8523571279) (lf 8523571279)) (node (lf 3260681) (lf 990896382364074016) (lf 3260681) (lf 3260681))) (node (node (lf 990879889287708812) (lf 1144027563976278094) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 97926681115943860034904068) (lf 1008926169741606988) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243941) (lf 124808529248336) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424567) (lf 990899681972748336) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3359083) (lf 140752254074968) (lf 1237127)) (node (lf 1400971) (lf 126456051843126) (lf 1400971) (lf 1400971)) (node (lf 53331750412365) (lf 1022398488668962828) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507191877809) (lf 990896381156114446) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731791) (lf 14630469637) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1022407285701640218) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 891816090379272214) (lf 2056379) (lf 2056379))) (node (node (lf 3825475609) (lf 131948911951877) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 1144014369366638646) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345441489) (lf 103366441852984) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227925) (lf 747687705076613156) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 1080983764853276677) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1144027563506171982) (lf 127007486173379) (lf 127007486173379)) (node (lf 909387) (lf 6493920523659648335884) (lf 909387) (lf 909387)) (node (lf 3547567) (lf 936852088934760504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3539315) (lf 1384583) (lf 1384583)) (node (lf 103915728511141) (lf 688204) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178595473) (lf 140752723214348) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 6789122476433113088020) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 16107233392) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741530148) (lf 9371873825534146887724) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691792317210304249880) (lf 1022421579755667488) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089087) (lf 1153018271965249562) (lf 2089087) (lf 2089087))) (node (node (lf 1270046982567772170) (lf 1026922976333217797) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 140200551866551) (lf 1144016568389828666) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892579) (lf 118759873077336) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 140750106165284) (lf 3211553) (lf 3211553))) (node (node (lf 8412490009117514285188) (lf 1144039658134208517) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 9372081009808703979598) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 846766899294666764) (lf 2056395) (lf 2056395)) (node (lf 3375437) (lf 140752253812792) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 17181409384) (lf 1204357)) (node (lf 3288670247) (lf 119858310889516) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 9372081014206750490710) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399366828) (lf 1153035863212032012) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5033385995) (lf 8926167047) (lf 5033385995) (lf 5033385995)) (node (lf 12819243151) (lf 15033172052) (lf 12819243151) (lf 12819243151)) (node (lf 14698569923) (lf 1022407285298987028) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 972880883537870868) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 1026915281966759980) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 123151745384500) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 124809335046180) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 7674674284960909033504) (lf 3162371) (lf 3162371))) (node (node (lf 14832607387) (lf 131948912148485) (lf 14832607387) (lf 14832607387)) (node (lf 14161633475) (lf 9372026955618059157562) (lf 14161633475) (lf 14161633475)) (node (lf 65427989127239) (lf 1022435875822960708) (lf 65427989127239) (lf 65427989127239)) (node (lf 3391789) (lf 7674674293757002055728) (lf 3391789) (lf 3391789)))) (node (node (node (lf 172037) (lf 3424613) (lf 140750642544708) (lf 172037)) (node (lf 1400875) (lf 15435874356) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 9371981940512506298464) (lf 114912858300615) (lf 114912858300615)) (node (lf 2089199) (lf 1153011674090078222) (lf 2089199) (lf 2089199))) (node (node (lf 9731940491) (lf 12483354682) (lf 9731940491) (lf 9731940491)) (node (lf 7583703081) (lf 131956025983066) (lf 7583703081) (lf 7583703081)) (node (lf 5973401671) (lf 1022408384944848918) (lf 5973401671) (lf 5973401671)) (node (lf 17181868248) (lf 7674566193072293806102) (lf 17181868248) (lf 17181868248))) (node (node (lf 963853893275631750) (lf 5637570567) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717040758936) (lf 1144039658134208564) (lf 101717040758936) (lf 101717040758936)) (node (lf 1843297) (lf 103365904982064) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 882793494874718240) (lf 3195149) (lf 3195149))) (node (node (lf 990895282853150860) (lf 131948912214021) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125357547602052) (lf 1144034160575987788) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454243881) (lf 124809066119256) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326265) (lf 990900781484392496) (lf 3326265) (lf 3326265)))) (node (node (node (lf 204807) (lf 3285391) (lf 204807) (lf 204807)) (node (lf 26941055082509) (lf 12482871354) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 1022407284762116108) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419117745) (lf 7969930266636251168782) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473613) (lf 15033171973) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 139654083887216) (lf 3691405347) (lf 3691405347)) (node (lf 972895731106496662) (lf 1022424877887946778) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 208915598884980) (lf 140750106050582) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10805780631) (lf 139646903238708) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 9371927874227233570870) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214430691536) (lf 1022425979412856888) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3162391) (lf 7969786163542802956324) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 1026943869269082208) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9371909873022863589454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 5903633720499123699724) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178821) (lf 990896383974686776) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 130304812916909) (lf 15301640268) (lf 130304812916909) (lf 130304812916909)) (node (lf 1008921229322158224) (lf 1022405085873045518) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 679987) (lf 720657311219318804) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 16912539772) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9371909854331165917228) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1022435873407041568) (lf 15101272265) (lf 15101272265)) (node (lf 141304358887615) (lf 1153035864151556122) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12550627475) (lf 1135009369605242938) (lf 12550627475) (lf 12550627475)) (node (lf 4228325425) (lf 963872580610719802) (lf 4228325425) (lf 4228325425)) (node (lf 59930430971941) (lf 16846127292) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359011) (lf 990906278237306916) (lf 3359011) (lf 3359011))) (node (node (lf 1368103) (lf 1135033558861054054) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1080981565829988436) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 990888684440387596) (lf 7584194661) (lf 7584194661)) (node (lf 3539277) (lf 120959031279678) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p34404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7430386db009224847b68968a38f011c02491c59eee3a8c1798fdaa38701244b7892d1edb0cbc0f38f6ca38309548d4804b232a452417283751f0f0d641af819f11ce229e02488a703ce3e1a8dfc047009246f66548d1305e635624b4c96712d2181c36d46df8d921b7a8ddc26d0bf546e630786db13d946de0f38f76a24f18bc33150cf8dba433c8934ff9a00216047fc5097a12e1f028dac88d0e5a0e1a27bc4ab09ed46ce2698694a3630bbc34a51af913643f28d6c2f71083210443387b0a357090c89151a9808a0124164824b051d469e41f887b0f41469616a832f061d468e10e8d389833306403851a180e2306405e519f8c6a09541ba82b4a33b18c4381519b8c5e16ba8ccc4830f9d465e27c86bea32b15d43538590a3270dbc36d519190ce21028c7cdbb1b4e108c63c4721809a1c82065c04d0195463631485a48e6b21e439a80708efb202c0e387cd0ef94536235914d00e1454e038915303d1462e41f887b110d46260b0808ea30f45ac27a5185902e1d7e43e875ea3071404047516182d64582437c88510de1a0239bc73700e145a60e391690ec513de27b8127230320643aac87f0ea913de1f884f6a2ff01c405b8c19a2ca1cca5efc10102612f6e5ed85270a5214ac5ef4bdb97b62fb42998c1897b714d429b8bdaa2fb2f8429c8c12a2f7305c2968be697b314bc2988bd88e7f058c09e417d82fa1cfa8bcc3df08a545de23d808ea2eb015402c82aea2e71aac3598b6ca2e30c4444a87b790f61eda8b7c6a110e321ec4388680903721e440d516d8eea1d2643e8748a2d7206c8b4c8790ef1459e402916590fe1cfa8b1c16d22c303dc047515f880a1afa8aec0f9011d45268a48d8aa2b705bc36051598e7e21fc3b05157874612ba4eac9d513a6023a8aac07103d6454e3c38732a2a30b241b443c180960f0239bc737024e217c3ac514f89ee432603890c91039453639a8879100d452e167808ea29317b433182c90dae0da28a3c05505691e2643c8788a28b27e44fe808ea28703bc0475069a0d20e1a8a0c16f011d44fe121834ca27b0b2489dc635056144e624c839d07b544de19583250226058409f51358daa145c2f78706a0df0d8483751338322067c79b50f78da618fc87b482d8f961f5c416513181ee0732897c16f047644b607d808ea2571f5c3e5484990ce2122869c6cf06e6434a894c3d90b59449e44787c10dfb1b2c37e8679069144962418880a2471b3c1b690d2a24303ec243808d05a1447e34885faa23b085c157511b81da034288cc5f30d1e1462879c6d710b60d7483282eb05da43ca3b5c87d0ed5445e3bd9063a19201c242dc6d70bf2096412d90628f7b20d43de472f8e5e1e722efc85b0bbd44563188700a207185c20c9102a22718d415651118a3a1bc43438512a1e31b5c34982eb05da43c428d48838dae220c28a510f8dae147c0c385170a2a17e4441c69306bd1ca63948882a21b1164326510b84aa17ea884c6d706f218fc38348239122208a883c3d920bd42c644188850fa120de31990b08e571cac41b414582260512882c60d0db5440e31985faa203106c20b80388db71b2c36d90ffa1aa43f636586ab0c521bf22d4c56f0b5116d62bb863907b216d287dc60d0dcb1a6c37250f98e161c0a87bc3790e0543d61bd870290af1cbc42b85de90571cac41550e38dae438a412c885104943ce20f90f1883a00e2877c2bd0c9543b62db85a6a1d715e42bd8038a1d322243fdc8670ff5439e441888510c51c863908749019143968338860a1c70d9437a50e18c4a437e36586fca1bb0af432650db8aea1aa430c8592a1b3095415850d78aea186c85850d5a19e223a42cc8590bbd434e16e8348a1a3208c867c8911101433631d8218a197042c09550c990be1cda863c39507b94316024823103ae07e2861c31b067d43063aa817d90fe1dda0bdc4990a2904460be800f02f5043e088810f0d2942fe003800902ed42f634984daa177011c0b3808ea173075c0fa50b783ae07da1ddc5750af20eea85ac23304620a32859d0b31e7e0fbc7a450b387ee0fcc79d50b18dae093c2fd50af8026000425583b0a15b011414380c4a157016411a808ea15318fc1be50a79ea6191c7a550a584fa0b42851c57721431b4c34a478790fe1e1a84dc2312135427e008800103d2182c0f6509d82d6073284dc05903ae086284cc013000e000403883c70e621fae43e87eaa12f1cbc371c8810dc5425636886190d521bba849d0930dc6220439787c110da0d242ed8680a127173c2e98681069221c443d87c4a0f71b5483d50918106140a42ec7fd0bbe1cac42e508f8c82114a836c4990daa41b428d841d07b9120e44887c088fb11f40438482a11b115c205842aa0c3418428d50738ada1a843059072a1170cbc1c450898ada18241d784b905e6162a843c823091a0ebc397880d095d421605981df0525420e2ba85908fab1d8c43c874c8e5b1cb43ea508188061afa83fc6e10ba60d2283ec6d5093241ee20c8512a0f31b5483650778d3a183c36e5071869619cc838507591261f0e44287c2a0e7079c2c55071869a174c36e506f849e0d6a836c4190932146a42cc88510b141ae1ca83fb0d4e0ef2834c7cf20cf224444750658a321a4c1ae50638a32418624f84a10071417e2bb863b042e16d282ec39b07c5416e041808905a1) (ReplayFast.packedGroup 6 0x138426d849d0279430e24c8512a1730ebc2c250af8c7a1c02225c5ef089542961ca83dea1131c7c3934f6d8d423db283fc03d234141c63649092a0db1b2483f50658d424222830c57523852f7e01291789123433c89b48858daa418243fc049217121f636490708b2315d42c8487b8daa444243cc05b20d921de36b906490eb15bc8f148738da643d2436c04f17bd219e2b7918c90cb08ec8b0485f8d9e44fa42ac1612185214e36990f890a30fc4857484f84720cfa423c0f321490d36367834c8b0b15b42c24125807e04922d2c56f0b4907ae02081ea83db01040f641e9808207a21d9c04307650ec602183b0876b010c1da40bb807a02ea05bc03d016d02e601e80b8817b00f405e4133809e04ca098c04f026104d60278134825f013c0974129807e04a2063c04d018d032602680c8840b0144102420780a2081a101c05104050ede02183b683df01040f7420980a20822093c03f024d0f2602983c88797014c1e543c780a60f1a1e7c053079d0f3602983cc8b4f15bc2d3479f910a1e7a41ec88510791e0e44887828eff22443bf473991221ce241fc891108d006e42f801a8fcb217c3f2479590be1e523c5c85f0f151d0e42f87429073217c42847a990be1ea23a7c85f0e9d202642f88088fe3217c3f8472590f21c923f7c879109d1f8e43c87e28f2721e43c9476390f21d8a3abc8790ead1f5e43c87ee8f671f5c3d947a78fae1e9a3c0c8390f01204e41c88128ffb20e43fe45df90ce177a1c9c8670725075643381d4906b219c432473b90f61cea3d7c87b0f5d203e43d880e8fd321ec41f47cd8f9a1fa2417c7cd10a920863e6882090171f3440547f58f9a1fd2124c83504911f8641a88528f5720d43d54797906a1e5a3c6c8350f191c8e43f87228fbb21fc3f0476d90fe1db238fc87d0e3d1f6e43e882e8f1f21f43c7468190ee1a023ecc8750d011e6e43986808f0721b434043938fb60e4a3c0c7dd07251dfe3ec839284931e6c12441d58f06075239dc78103a91ce63bf81d480e31cec03847338e7201c2398c73300e11c9e398807080371c9c00d47258e4a006a391c723003547d61d786090d3e10b4059829303be162a876c6230ade43b21a4c6cf06910d2e367834a869f1b3c1a746e18d921b82284c6cd0a11161e2b685868b1315b42c4458b8ada162a1cdc05b073510fe02d843e81570154055473f80ae1cfa8cec6d32339446e02a911aa2931b448a4513980b644e2837c6d720dd44f6125913ca22b1b4c88a50cd80b24332865c0472195431e02d90c6828b015c0a2417b8daa05ea85bc231216d42b607a90ac8433016410c43df80b60f7a1f1c05b07c50f7602d83dc87b7016c1ed43e180b60f8282ec05b20b91c1636987048e071b4c38147018da61c02383c6d30e0d07de02481f68a2f1b5428b45158daa14521afc6d706bd146e36a851a8a271b5428945198daa1462378c6d10de107762bd81dc874315e41d0413f80ae04fa0a0c0570281050e02b814281a3015406840c5808a0312095c047025504f602b813c8b2715d42c945958aea16522d9c5770b6516c62bb85b08b5f15dc2d745ad8aee16b20fac04903e907f602481fc83f301240fc41fb809207ea1dcc04b07710efe02583be877b012c1de43598dae0d621adc6d706b50d7636b835ca0ef1b2483b45978aea165a37ac6d10de91bce36886f28ddf1b4437746ed8da21bb28f0c05523c12e363648b8ca3a71b248e951af809246ba8f9c613232946a630b91a8a2331b5488c43bb80960eea835c04b20d51c7e38f801aa3e30f7c2bc839d0d2947a634a811d23d147be2fa825b04b21a548f6c49b093a00e28f5cf33202e151c80d51e98bea47a227bc155008613da8f4c5f3016243aa8f3cf331fb60e147d551e5837e06e405180c4a3c718a42d351e181de1104055443f887e0e6e1cd83dca3bf1a1435f40ab815603428eec25506ea0ac28cdc577042e466a5c6c6cd0d9e2e328edc6a70aea164c3608239238d476635386bea3af182c0f38262a3ab2b2c2958ac0a3a71b343658c32a3a318cc894c577225147368e691cf80b613828e1c57b0bea07e41475081867a470a2c8c6a7210216428bcc031083645e28e6c4e109ba0e741ee51cb8ad2460e27f9182a393058c0b086c2a38f1afc360816f067d470e19d808ea36f0cec36051af80ee00a40fc50cf80ae016419547cb8f961f5c8d750978d92425a3e0c6c9219d1cbe39787c09f0f1a1c26a86c2911f224444790fc9edb1eb417b832d0d811b8e34c86070d921b8a4b4c6990c0e1b7636486dc921b15dc8cd48a7915646a4453890d06d2361a486c8a70aee23ec34e91a90096465403e807f21ee24341b58375067e25a2486c8a70bea1a448d4804b232a45247c348a791f646a403e807f2292229c1b4890d067e471a486d1a90c6a012c8ca90f51eda24344fc897906de400a486c049236e3ddc80181e706de24328e0c2f704c646e63d887a390ce1e8a7b6c69d2352012c8ca836b1eda46e434e80490c0e46dc36d8f7703ce24828dbc049236e24b2453c8fb00fa01fc8e0833f238601f403f833f0096465487b88a713f2259c19783711fc5229e03e807f067e09548d49149238e1b04344835f033e229a8e1c37906d61a748d4804b232a3db44b4c969237327e48dc891e92d325a48e14f6d8c6a16bc14d912692d3)) (q (ReplayFast.packedGroup 6 0x150471d8e6302be03e404790ab0462393c1798e3e8b570e541de43d380a639741ac84d71cca12ec0288e4307a60ff41fd909b1cd2398c72c8e3f0a82160403184ab2196389a031c00d00be018c27783b50fca20721acd34700a2390c73493991cca16ac045808d028200cc0858359043116ae9cc8e651cd216ac9c981408b574d1c0298e5d006a042c1ef83599c4e014c72e80511c8616ac83586a706b2396471f84ab0b0226f29ccc0531cba01447218e69268e058c0a0810b20d61aec3538e271cb2393c86289519c7e0bcc2c08950a68f014472180531cba326c64c86bf02c6135c9a3831d0d814e5e20c844e89b3136434a53958eee1d54092539382c21b1a9c8c2350431432e0ae90caa71f08cc2d94359a18a16ba12cc2eb04b20d629c6c6b90d29195e32e86570bf543c634990f084b717e412c825b11094d7e1d7935ea7171abc86f5389847207f29c3c03303f119ae0f3925c8cd319ac2f08668a70b057c09f5383a1a214229c0d20d21ce43ba9bfc2d50d6a1e0a79acf131e6a0dfc78f537d911220d432450f18a36107c878537b8932136a9bcc3d909b54dde30d8290a6eb44ac44d90dea6e71064224537186e2437a9b7c5b70c4643ba9b6d0df0bb20d229b5c2bd04c543be30290eea6d318bc33053678bbe1e6a92ed2cb05aa49729b2d23f07720e5426d5363a32220a29b0d35d08594d7e2c2842526bb1ff4421535b8c4a0dbc96b5359874610928ccd199070d4d5e15e8386a6ab090c1a453538c360a3241ec83d10c54d460b6934f81f207329a6c5b70b094d2e23e848701de114a9a4c2f303d14d1e0a09345822e045434a47518fea1d429a1c25304264d0631d82aca67f00cc0af821102794cf60b184d7027d1df6072877d08d14cee175825906b94c5e1f38391024e4c5c1d853398b46081299bc61b0b254cd63bc81c6a667168c10283cd26631fd43cc532f8ebe04ba996c03d01c21c9a228c7f50ed1112e2258450a65718dc38353298e661eac16153158446014402081d1262a08143c787850e4e17040f55327a6061e12992c3b10f9a1d1a991c08d01160cfa990c0fb090d4c7e04680890a054c76097801504054c6e98b8126a6330af405b53178f9a1d7298ac0410b7a16dc8aa531387da1cd2988d08b21624c3e300930d8d3a1b72985c63b042e16ba984c5e70bf20a32983c02b07714c16320844ea6071e3c10252c381d24b0a980c1190d294bfe0808126a5fb07640fc52fb8a96140a97cc03507714bde3538592a5eb0c5c34a52f38fae1d3406452f18206049a977c755024d4bb608081270ea61d7c43652eb8f1e1e12974c78d0eb54b8604992e0a5cf45943a552e58c3617ec1398592a54704949518130a5c30324970874aa5c7041c0bc81310ec61dba970d16501714b7e04a80b702f21dac39e52dd814203a406846fda0ce120c37e52db8fa21f3c3e190670df94b663488328a5af1b3c96a85df0f8e225c37e52d58cea19f4969d0df25a341d41a452cf846e07e2966c23903ed4b2e16a832f05ed4b2607b909ca58f052c95d81070e9a1d8c09852c587ea151c072914ca5870284062501389321372797d0130a8a3cba960c5cd21bd4afe083812ea57b036406b8f12a577026c06452b981ca036c71a52b78ec604ba743c03f0086010474352b58636050a959c7330fc2172a958d1ed09b90a9615285faa14b0fec85252af83a207a265cc0c9013632e2956c27903ed4aae34c86daa23f1b5c12a8641223e0d72942c6d725094a561729294a553122c25952a782be050a952c12525471d543b052a18f5e0be294fc2d524d14a761798deea53708a483152998d36483293bc60924ed4a5e16b834aa52b0dd412a835ea527103421652918d4a1afa947c2e506ea49b2946c60d0dc14a2e089813e86230cbc16a8310a4db09549365289849e0d841ac4b7d96fa115c5ba52878c3a1bba942c2e50d2944a631c9128a507079c3508586a5031a6c36f48738c7e21ca93fc6a50d8549f61258290a4f7092c2fd527983ce0bda93bc3af0b1549d65918457165149ce1aa8694a4e344042fd526fa3de0d72921c639248549b61af819f06b149ae0ae813ca4d315bc3598870a4cf1a7436f52658f062202931c5f90521498616e834aa4bf058c0a1525d8f661a0292dc083090d486e1b0921aa4b30a142fd525782be04f292ac7550e61494e30d8596a1e7061c87952518c3a0d9c37a524f8c8217ea926c48b095d492e1a9837ca493093c1ac524784aa0d72922c6990db9490e1ec8448a4831a5491fc399077148f63518870a477435436e52398c7616b291bc1d903e948d6409888aa4670e541ed52318dba48be892834aa45b1824273869f091648ae1d784af084a48a63fd8810a44f148c376522582ce0cfa911c5230abd488630c86a90dd9487e1b2837ca40b1864902521d82c204f290dc24f06b9486611d833ea42f1ccc90ac7970405484e1118734a42309541ac520f83ce3db285cc6092171483630786dca4170ebc273848b0d3e12ba904c7230e95481e099875f0e4d48163549082a4070d94900c5230de147fe05480d0a3fb179c37651fb8c7e1c028fcc58523ef12bc8f1c8131085470e29086eca343183436e5161883245828c6d0d10db945e620c851d0a25458628f8512a27f08dc0fe51378d4a1b02888c035027943e6089813ca1eb) (q (ReplayFast.packedGroup 6 0x52469dc85c6a91f0f6c97883dea603046c980548d8126035405c5215a42a1d9a139c2730bf5522e1c89458a91310cca2c548783a2080aa42c04307de418a963c09b01ae052c96392e30a52515aa41c027003e05a4202808ea9030ffc047547f813650baa39c03d029651caa3ec6bb021d05f60be80b8a8f70ff422183daa8f3418c40e84f4a8ef1fd403854758fd60f32a39c0e50a8a013ca38d06328df1dec0e3429581de0a52a36c44125b951ae35b9344a8d3100c1dc5467812a038460c9444852b110c068428b851617a414a54658266518e22883caa5df1f5409744f389e64bbc40c5461a19a16b29cad395038d517e0fa835903f1517604980c6a8b70e541fd83b8a88b038421180b8a877025405c480782a25112402c807100a1f5c8b2943b28b30fa41e35457829645a4098545582da514e07581cca8a308d419f544f81260354064544d8c26198aa25d345027d51261908694a33b1c3c8ce544787fe0f6aa22c1012181510e26683c6a883042c09f543f86261a52a1ec9071206023aa1dc01301714c4e0299312a873007c013808ea86f07641775435803a0094047543387d210cc234543188ea460a852c395214a0f6c978c6390b5d21fe0a892f0814f029405385fa846308c443f542f886a0322a16c085011a031401883b88e6f00fc39b542b807e05541fa8736a8530e442d183c8a84f024c21180ba888b058c9454441888211142fd5425880a155c24354238c7a1c1a834c64108911bf61b782430df90e663578371065e41a486f42a387320efa14cc299054617eaa10c4c50261507e07a80a7018909a608182f30249098613085d304d145ae0e3916b09dd507602883ed0b461ccca0dc797040d506601b81f8a82f01040a7804f07f24a6aa0ac14b020e45a40975181824e4604277540f82261cfa848c0872121502e10e81d103d94ffe11c8592a5db052497640058fe2418c00283c6a183071c8608126a7eb010c1f89062a7e710041dc53ef8136031a9d1c3811ad145561c18d40a16b42d414d8327043132b66a083851ab1329605490ea97e7035c963495b8bea503a0f7d40b0c3a1a141b386ef0e2a1c5c2fa86f517e607bc96782929297015c02c92d892770a7c14e83248eb71d6c539836d14b91d6e1b78371148d07be2ba8579077e2fcc2fa93fb0d1e1a4412e819d018206bc13c8ca503de24ec875875b02392506517836f148924ee2ba8579077e01e44a0895312b6252c49d93f3277d1d6e654815100ae43ac07f81250eb21e2c8d18d2b255e344a0f7c6910aea15e41df85f527f61a3c2bb857b04ba016485a821921d60bfc07f811d063a32a40a881250eb21d6c3c587bd1a2607bc113833883df35949d4822903dd329613c85f527f61a3c34885770af646f411d8ca500b2086418e93ee994b504413c93f51ae209748d19155196a32ac6508ca5193e160402881d10d7a07aca0087850f0e1e3c398933901ca32b49d18caea2ab45549f9840519ba35b46bc854327bd2fce2fa93fb0bd617cc34786910aea15ec3428291051a067406081af27fe4f4c0fc91af0d8a023404490eb27e6140c08e84d7089234ac5f98d74a827035c648541187ca4fcc9f5540ba81618741b386850dea17d40d4940f85264b3c148540d993a055467f540b86ce33d2a04c6850d8902f621180e10179501e0a48101025d501614f8c8ca807160468953ef823a43aa9f5d3eb1b460fbc6db51a3a7de468c69051559ae2360c6898ca91ada34ac6ba93ef27d605442c0805103a203948aa540182b2054465853ff8aea43129fec759024d4fee024804505254fe606e93f7812a02da967c5750af64b3a9facca905e6344a9f9c55127494fc66ba85471af14fbe11482231a154fb602180411a2d4fae1fb83f31b39454e0e89152a7d3108c83f53c781ba03946374d71807e010c6554bf38aee360c6a08d710c8e2fca9d1c05b0bea15dc2bc855107fa0f7c9d282930522012411c80fb27464f1c04753e78c8e4ca29f2d3e51a9a087c69c53e5845a088c69253e3a7c633fc2a08cfca7c715142a18db0a7c31d940984bf38866168c5f953df820613da9eecdb30c8e352a9ccc07b27314f6e098918509dd4f6606a9062a7af037404a80b702fb05f40e353d587d21cc29e9c5750af64e729e8c4830f594f3e22183dca79b160467c53cb829604c29e4c053009e332a9e3c161278b1a3c26e53c39a024f066d985471b7947e630483af23f14efe23183af1b394ef667c84ab19fd4eee03d808501ea03ec83053b7a76e33b29dcc7e10e654ede2d18cfaa76b459405b53b38b6e37229d8cd21196a0bcc6b253af88024e929d6c5750aee302c60785b718194eae6b283851a994ea668785811ab94e9e6808d63070a352a9d2c0f5090d4e8e0b7808f047608e414753a181ea11fa8afc68522bd4e7e29c8a8ea73b08e40fc539b8d42160417b517d8dee2f6c8be5399810a03dc0789060a68f1c2c88a50c986ce1aa437a4e65830a060401c4951815e04640c54063809e018c715493fa19213ba44fc5e10bd20ac21e9d0c510fe0d6630d908280c701447218063063a393c9a380531cba432c713906b0d4e396486289511cd1018e9a380531cba018c8358e5880c7432c71383d300a639741ac84d71cca12ec0288e430956227c49f939900c615f48628e3f0b0239a29ccc0570a86) (ReplayFast.packedGroup 6 0xe1a892d1252419570635a9070ab7f0cbc17c55bd80b2016c2d855bb8bf20a3aadcc76d02ed55be246956eab6f038c99455b586c256aaad9c40d0855564e0b892949f5f564c7d75167a2ce11a29abc63f0e0d42c690690b126ad56c622c94aeab5f147c0c3817aab5b119406e864d0bae10aaad5c51f2b53061caab516da2da071a0bec09501ba05f279bc37f070a3cda9cac10302a24e52ad3c03f008612da401c53b0fb6200aad2c2d306bd568e313864aaaf315bcabc55a185ce544aacfc4190a2d55562b786a30c06191c2de9083074610943fc880f10e212bc25b86b12aa946c601a8037236156762309470ab37095c1298038ab331164a5851e3a3c6162aaa7c69f0c06553c85c5597896e4a4c08f80b3036956561d7869f0ada103430191910ff6177c85c86450849564e1c08f16ab2312ac7a6558f86da49829aed35d252556363ed853a8fb312bc40987d8ab17126434a55898c56215aac3d457071156161748038ab0705c41a755058c821064a8582532a09560628485dd069955fe32084190bf555f60b8817a905b20b4aa95199a3324d52abdd2c3036d55e63588870aaef18dc2d75575821a04aaab9c12305f155c60aa9478aadf1044284556d857a0e2aab5d4e7260217ec12b818aaad30124022828aaacf18fc1bd8706884310843264bcd8c0617fc5e65565806a062aab1c40b0859558607980c4aabf044ca4c555d85ca4a22886c6272219556e1bc835aaab3096c878835caaaf145428b86930bf20d72aaac12328f14d8e34f83af26c6554e2469552a3eb46443fd91f4aaa710342845551812602dc973944eaa9f20f4325554d8f0620ea9b1d3630b15552e1cb83beaa93100c1de51e5837e03cc8f2521186ea4842aa3c2bd1455549e8419527077155161cb83b8aa8701c44058468aa83077ca9e553f8a3e05eaa9ec6a72472516c2ca549187ee5242a8fc7172a3d54ee0b4812aaa7317bc28d5523846e548aa9bc5b7189154d62ff85b726de20f4941553382c604fa9a0c21726815416a828512aa631234284552f81f60b42251c39f0945220e44185f90a2d54b6156911b056954ae85e95298e7e138a8a3c059228d549e04681f50b2509963028264aa4b1b34246886eaa4703b4168552184b643c41af418985ca4a5424c8189093e22441088038aa3f1c44570551d86e24e2a333c6170ccd546e0b0813eaa3318ec2d755178c6a0b2430b8662aa2b1abc833848321be1764891551384a608440ee551192d2220424190670d32181c918834d0cf2176486f550f8c0e1a642c3550d8a3e542ea838e650a2a145c2509509883e00e2a83c49f083a144aa82c68f0bf5540e127828caa0317fca7e872f26a953fe31282bd07311c0e3888702a9fb079c121936aa9f71b74440848306de1abc89185d92475537e44085d929bd53e612586170bf520de30b8419106d53de0c382e506b921ee37985e710f553d63d3888ca9e71b1c2ac8668a47748ec86f517788f245da9aac2d726a953c600d877102f149be36b926ea9cf17dca7354e58c025392402c0e1100913ce0aa84f2a83b088ca0e400580a60012860c15121814b962ba92e4a58b056496251ef8dae47ba8f8c05b23e1434e35790d2a98b0fe4a62524d8d364932a57c601295d4b1e08392c6a8af041ca2b54ef8296071a96ac5d525a941862f19060a71718949c554d587d65352a5fc401297d457602b915c84d3054c134547f81b651faa17c0db285d50a61f99428a14b0fec8525421829e5082a13c0db284d53b60a593d6a9d7054409352e181aa4b8299cc22326714d2611393488eff15c43bf473b8ae61cea0eac57303a91ce62b98738872715c41c947818ae21e02a6dc0f329b551060ae9440a55f087495753998bc64e629ddc5e32775432630c90c892b7178c4ad54e982ce04aa956c23725594af606d92bca573039c95c52b582c24ad243ac6ab10e921b60a4886c90cf1aac43348538c62214a423c23b108d018e02680628b570fec2d5537588060eea919c3fb246510fe1fe843ea29317948a450c787f6431a85bc049216d434e1b9937521a5539e98080af0315539691d938aa30305548c054e3859249f2a70c3670de5537e2418348905b20b41a752d38b9a174c969514184764502a6ec3bd00620312a6dc23704f20b42a6cc23703e913c643787b5061d13b6276806f09e1535e32092dca9ab12fc21983c6a9a70234043863505a15346111858103a207aaa67c3c700260322a66c0590072085409e54cb8c6619942f3844ea99313e427054c78c821132a62c22f02b61cd2a61c6170cc91c863ba800f0e4153062f085f1051952fe02580f5011e00ac1de40ad815e02b42fd54bd81f2121aa5dc0f5037d0e561ca93f2a97303bc23f54b78c1a1034212515d82be4572a5ac70f222952ce0c1817f21d552c62058424a95f0af490694ada1ce1932a55c4e11f0e136aa54c3fd07b9529e55b8a990a662b0a977d2bb020e4bba159c7490ebe0324007812e85570acc2f882aaa94b15bc31188568de31a94378435b84aa0d6aa51c8930f864982a50c1f103b9527e8c8858aa4230b94908534d8bfe4d32a4ec2510161526e0bc876b0ea550ce1f783910866510a97fc14925fd2016a198433100952660b0831b0279525e1dc945b072e1122a4ad1652875524e39a874d018d4cce06884312665)))) (q (q (ReplayFast.packedGroup 6 0x580630b8290ab1315bcac445a98c5216a2affc535155957f616b9265261957ee1df8406abf306e40df80a3031557de07580d0964f2c9c58f55f5830e486aac2c2e72b0957ce06b81c6abe317e420e841f27f600e259dc7050e020d4c2f795ea964f2cec22c8b26abdf1bf43ce55d58c5a5752923c401089121663e1924710b157b6289819f0a35555e0c385212aad57ae24c851aabd3061c83c55e78a4241f2af2c48326a9578e1e084010cc1176e36585daabc34b4ca7d55df8c0a4372ae8c6cf0f865742acdd1192b361462aeec18725294e7e9cf8aacabb71894300923aa5ab576c53446818f8a4b522edc5db0d0221c489592d5912a4db22edc5db25a9576e1b78accabb32b3455c8537151d442e31a910aabaf406c80584ab1d455756307923aa9f318d4a7c55d39ea23fdc1c28fd090b7061c42d55d1a48e21baae7c48b2125566e24f84a12b3617eaae6c40107812e461d78b90a4930d8c92455c786ca4842ae2c16d03994b8622e92e08c6f18dc2d6527b8c3a07bc93d55c188060f0242ec85d296156c606281b484931c6c124551383e2544aad6c13b093a0472acec6df0f66223226cc05b23da136408e5117838e014488b5593856e1992849c6c906da0b7435a9092aad317cc34a483385ba1a6c419551f87f251e2124c71104922b7a19ac3ab0669546631c85aca1af05649eb433588c21092124c2492a321c44a8f833506d6241c481836d14ba435c55b869b0c021b744438a4505ae555423450d78a3e05ec861950d0be6435aaaac69b0d925302a8cc3350a3e547c34d860104921b744408483110e1c443648a4505ae4a5c0b8817b156e122cabc907115b61ad49858a5ca983122cabc52478bb619f41a4474586721d1405c48338916570219ad51f0e22491c34d860104921b7444086c9066a2b0c5438823081a554c1a294a508d34c2c56d43358e222b0c923951f0d36180412486dd111a1cb444084831046221c4078889106a1fec388853f091a569cac08905148a05d40b982d726aa0d2451585d90bba091454394c1066a1a6c30086dd120a221c407848d2b4e1ebc44488350d920afc160846915aa1a9c985861b15b655e4aaa853b0c9220c441984610f12418c0f5833705ed0cd61c3838b0c9a56b419a83372b3953063008459221a52dc21582c1074a02dc9a9c71f0e79491ea8f871104921a6c30086dd110e1ebc446872d14ba0db416e88890d922b0c5228a87091a0cbc9659269070e077c56d8469168d459e965838703be0adc147513389f2404a86bc6d505ce0844448832509324e32124c2490e2229ca5cec4c110e12cae1fb8b9c84932cac12442138426546285fcfaf1f413f7e2c083b296570dac8878b2a9ef3011402381b696571c445958a86973b03848b380b896571c44595951f0c021a6c36e88871102208c5ce92952a3e1c4434d86010dba220441181711c1f554c5614b9d8f5e0dac34d86c915860954246955302e20d7c52e8a2b148a0b4c93492cb15b6077c0f38b47aa7a2b52595c36b2a3e180434d906f02e22b0c36e88811046554c5434b0d87ee1cd2124c711049229ca3dec3af2961092612487110f7a2c34ae38bbe961b2cac3de82492a3e1a6c38895c5160e2c348584b2bab6a1ef41248711177d1ef6124951f0d361c443de8b2b168e0b9430086dd111a1cb494a921106ea571c94781971d4a0e1c59b82f3065a3de41188324968f0af4ae38b069657547c34d87110c021b74446872d2a8e0e1c58681870a3e145c20c8a45065e2b9c5a986272b612c365af832f166d1ef63f782492a3e1a6c30086dd111a1cb444387af11121fec8c8871106c256d45af8b37065e4b2c1c381df056e5304145930921ae02cc61690b9075e191c21742498e22092453944698ff6464434d90b9075e191ca5b424984921ef4a8f87110a7e564c172869b0c021b7424688811046222441a95530a1255bc2eb8415251e4a5490883750322065c0cd9133219e3a94707815101ba02e439e87470e92202c0648e57161a192c32683f708d12c3615e82bf1e6e24b44978af720fe3f7c06683e521011ef63f782488e8b1ef43a247ef85ca0dd49444333961a16dc587424984921c445434249aa3e1a6c30086dd110e203c24695a7111a1cb44408823111220d43fd87110a7e554c1248387071656b40ab81c70eea1de43b587ef217e0ccc32694b70ca2188c1d783ab045e171a199c4610e6a0ccc52e42498d36180436e88811046554c0b8840d110e203c24695a70f5e222441a87fb23221b2415b82bd057e0b0412490b9168e491ca5b842b0c920eac9fb86270e822cac9a98361125e2b9c39a832f05aa55ca595d5cf16552d1e3d78b4716322e6c96582d524d2077ca9e8b9ca48f116415e82b71102208caa981711112464434d924726a60d8451553538d3628ac44088232aa605c412a835d05da0b4c99d956926a60cbc4b88b532b9a2d9a9a9c8870f5e0bdc0ef935315a9491e92395cf86c22b92124c2b7081a208caa9848d0c021a6c3648647296e10ac1d783ab016602549fb87410e8a1fbc2e394a5047e09240e99269168e2b9c5b3937786c24dda923c64708b242e458c8b2ba676491c176895f15ca25845958b3f2b9b440432090d6ab2f0ebcacb55cb8d121b12ae4c455295d571e1ba910eab8b56d45a68af521620cbc59255c3865e) (ReplayFast.packedGroup 6 0x33d2b89c5750af609dcb88c23703ed4f769ee8dc2ae1f1124a53570d83ce2c42b85c6850d815c261248c0eae0f0b5c350824303ce475c8dc82f6ae0b347c2c08da0ae0715d42bc83be983333e46358cdf01ba054460c4ca582263292b80c4d708915bfe12493acadfb1014242529189f24a42b7dc5e90be2198a8eec63523b9450e2029142adf33d442a29050adef3d4482b854720a15bceb798fd0adeb2cc46068afb181e54d460556f3a0560e0c7a856f18c364bda950d2a10db95bbeac28694addb1c4438056eb9cc610ec82256e989325b9ab72c3ff080a1122b6ec6af06e24692887ca6f221e5b74ad796e4adcf015c02d84e2adcb2b7c56485312bd22a52b6ed10f15be5b74b71cab30a5e2b22b6ed10f14de061c56f96dd156614e454a5209a4120322b70c2e70d29443e5378379221d5b7e0c396dd8a3e567a887ca6f221e061cb6c510fadba5b7c8878ac8adbf14b455956dda8462a52b6dc383200549ae085926aa903016ca40485d848621723ecc69f0fb15b66af585ef0e0d5b5e0b0928a9d43401c75084ab203155c61b7935489e30b54351832f09e155a61fe83dea47b0b5c34e9096a0e31b54ab4851a8cfb122c35685da8cf708542d84675891a48f2337c0e12ae110be33d866f0cea19f48384427885e174421356d58c1a56caa7dd0fb231649da968c69929f51f06121836f0f825b5433992d0adab437c33687c0ada70dcc9c552458c124912b68c25f18b95b3e0518038a557181c955558b8daa562ab66c67f0cee19c4b14c36f29bf4b4cb1494df0db945ee5ed917aad974934524485d8ada21728a9c05122a5538e30b94e2ad93178422456bdad7a42e2b63c6610cc603ec23f56c58a3e430ab61c2490e015b061b7923aa49b0ebc87d923524995afe2988b78ad7b462c87d55d586e25752b5dca9d0a6a2a6ab5cc63308915ade13380df04c55ad61ea8448a6c30ebc30486170d0a1a0ca7c82c904961024984829103be02cc9b09276a553139c95456b38bf2111c15a56b192d2221c40788890ff612341d794b70a8212ba42ec3af0c122172b56c48b2d591d1606e81c30e895abe24683af096d3fe67fc8f6ea54b04040a492a4ad5b139c257485d88ae21729aec3af26ba49da3ddc78b0f7554a6343952909b55aae232842f01be1932a88c36f2a215aa62ff83af21f643a4acc56a7a172462c36e56a58b6e590aacbc48d2b2d578635795e0ad47106428d56a18c021b92b4fd55321a243eab4ec05300a216a2ac9c4552b2551361b790df21ab435494053b98d4e18c4a2645c9a7721722913c6a5244d5a6e31e8448ad331124b4bc3ff07bd5136309944d23b21644330912fa25e1b02b4ac0f705a15a4e08996918152062ab47c7172ca9470e30a87150d4a470ab46c709215d443615e910cad171c6c8ec568984a655fab43c2d50d4621ba9b8c6af26e1454e10e9152a63b1d8c3c9931cad0b1a9437656838d76135434a56819f9a3a4c2558fba9fc70e0c7f1412982aa040c094567f81e60b42b3ed0b9075e4d7242dc8770a42216ab3dc12b036959e600d877102ed589e83b81e72c4e221a927c255249d59dea87918b12d159d61f883f5296d59ce0ef90da983330649fc567182021cda892d125235559be20685deacdb1f0c8d5566b8926424ab34d0db046216bab33c7c30e52448c2e986dca64f0874993510b8dae442ab32c3f31fbd55fe36a957ea4ef1a7c93b45a98d5616a285cc69f21712f363008bcca507182c941565f8e1a597ab24c1d9273921de2908365030e0d74344964910ed4cce1119332a35b182c94181e72359598e0a88736acc31824b27565f8a3a596cb0e965d8bde1c02b2dc5e10e015966202847ea9c31874a7056578e0242a438256478116591ab2ac523244148a6914842c982f12342458c16aca7430c83e839aaca31c042f785212185593e1d7964aac9b22243fd964a90bb102c42e564b88ae52c2b24c5e70de9591e0418480ac8b189c22e8648ac87188c32450bd8da61a5427190bd02c659069a2813ca22b0e8c90247138e264452951c14902024a8a886c603221948be91786de8de7148c379563f8592530ab1ec45d0c9958ee23186030c9958e63128648a4e318cc93853db829e4f6ab1bc78710992e9e22e8463174d2c6e2318b1aa4f71b4493d5635a5865584b19c41b089d21ee28e887aa4ab18d41574129a4aa04a2993c1d1264e07b2b18c42302f947f628a85170d0e47f2af0c2dd06e65782b17c24b055d09ee2f385ef0cc509ae135827b0bf51f662b683af0fb158b6312862d15290b7e2b982df0f0558ae0ae8140ac534b4c91d5623891a173a93dc64124f530d661a83af17855876b0e86eca583009cb115097a12e0d222eac45920a1173e96085cf0baa48eab13c7af05ed589630086dcac4701d409550bb847642ea932c56d24ca25a2b10c3d507414a869508886ac3f420ca2d9238ac3b1a1c28954e58c4a5392aabc3652aad4b06364886f10e2224c44392c0ac37469c8eb561985ae0bea9e8c2d70486079c1a793d105f5585e24c928495e318143018af0a6cf1b2c2b7862926cd5856241883aac271f0c9aa56118be20a42b07c6132105583630b828eac17084419256098d26561420e851aa5834b0436e5509aa0e5424289536da0ce120c9b656078bb20d32b02c185083e146ab01c2112a59)) (q (ReplayFast.packedGroup 6 0x5c542e481b3274d335e94a83688b93172469e89a519ae17d42f1828f145631945068d0d19460bcc5224cd7ae2a06c49d34a0d870a5b4467549c399ae336412f8c5a934b00ec6c180c305920da44a5803b0aea4a54a598a0d12be27e44d2869d0c0e5a9c4e14d3d818634f4164914b06d2064494a4d3d9a7a452e01d8d829abf03140de4d3d8b9217d434885e31a7a069c0c8828f06be0da269ec5f50bc6069c147837506d134962f585e30cc5342e6a58d1f04be31ca632cd3d1a1e097c632444d8aea342c2268d129a1715d483b88811a26120c0f39355173517262e480c30bd6178c96786648b9350242e489b78ab24d422e4c0c30076341434286c10cbe4eaa01dc0c30aee1a14570803b0d8a1b04272871b2e36172422a89b71a16349461f896911161cac2a44d2581861a1436286c10e36342c2028d5f0d2215d42bd81f7216e02146924d5f880a1a442ba857b03f243149dd8d2581120ca44fe81cd276d342e34286c5080a030c360865f0d2215d4862832913fa15dc56d8a0194020e146a285a31a49280669385a31abd26de061868500761b042e4871b0d8a4d444db49e7841a08f24dbc0c30d0a00ec36085c90cbe5c6c3629375275244641c287bd9a1a16046a145c9ae36030c342803b0d821c6c362894b0bd6178c33292af02c61ef44fe89b726ea17224dbc5750af6012411b914b03ed17262f585e3018619944a586430be6172411982c9059a24ec04794c712be279c49689b703ce269422b8d1a8b934ea49f582ff226217224fec5770af2135c1ef47bd80761a1436285eb0bc6030c33292af02c65c6c360871b0c860bfc043808d07ca100c1ff87bd0536073496793a90b9308bc9f6911902ae228c02889fd1a36346407285a30b9127f62c081d11b3a366c072941c9147342c2c08d2e8f7b17ac2f180c30cca15d42bd82c903ee4ea445185811b4236343de8d6c9147344c68a8d1f0f7b06ac1c0911885fb52cc1af403b8bc6030c2f5803b0cc61af49e98ae12e361a64303832d0bea25a4444888723221ebc3de804512be0a3c49689c303ce34742c584ab05f91ef601d87bd0bd617d48ba47bd8f7a178c06185eb0076198c38d971b0cca11541968ae1210211dc07791dd13fa228a3ded71b15c225a444487fb018617ac2f1803b0cca11c4331871b15c25c6c303845513fa2fb45e487bd181127f65438a9911121fec303964f1551228e44387af11121fec3038b3d172e2fb45e482d7273652c201dc2b7065a2b8406186430aea178c2bb89fd277e012c01d88a3114e27e4500871b0d7a197c2dd896913ce222444689c3134a1fec39683af2cc20e346cf92c51b3927f6348857513fa433c1b591b5a36a25a29dfd3d301862b8496c871b0d7a197c16482b7065a5c6c4b48691111a1cb49df8b3d070e0e341b593c0a77f223439686990c0e1a441c3838d06d64efc58593c1a7e24f049368368a77f221c3d788892322079c68e8d1b0b160bdc17e854705b613da9d9d4b306b94b662f585e30cc2457c07d9080a55f1a44193829b25b144669e68cea983b4fc467a4bf185920a3a2d3d537188d113662381e716250f162bd85792231030e9f4833d27a60cec061853f065a2b7c34283c5089a1afc38b82490bfe17ac2fa85750bc615dc9d68c112dea270c4e38b31138a30344e08d211b7e1a64987862303ca22244439191109220d43d785850c92192c1d183f108aa0adc160828f17e2169c2d281ff07860abc20380e9011d2fc633c86b105f2055449f444d8d7a4abc6e443c5867617ac2f986910d1615d42bb868513f227f46218c0b0492477c27f84f9230647c460e8daf078a2fc423a80cd08994b8616b82f697a30b5c3c140c381861c740f78adf0aea15dc5e88c3b187e2cf4a9a8b0a97a3030c56f93b3010e1c740f78bd101f64b845154bd183de15d42bb8579077a5bd45e88b2515e92f462ba93bf15a92c962ba857717a22f3ca9a8b24a7672b7c9f480c30e3a07bc19d82d12a8e5c746a65399994612ac6a152e1857a35043758d4a81872b7c2ba8577018630ec9d98c3e81874fa456f8dc90676477c0618333057a35446c3884705a203b463b80fb193236e423192e081872b7c2bb8575255e310c2de8b3f13fa27e49e98d23045213940f78c47261e1a74443880f0186420427d8c1d275a122caaa82f10965030e12e857513f6034c9cc93bb1a0e36e40e1846320fe030c63b52afa7a6348c2c093751b491eee19c87bb255d4fa634286c115be5c5c34286c50e2e5c749f451199cca4462b8ec5750aee2b542db8adaae3715d456a43338aea15dc199570f8b022b529f4d70f1aca3484b8d971d1a0a05b48988c971a9a036402682270bd617d415882af06460734669808701f203c40a683bb1b6e31d46d193eb04be4fa2b8ecd652e1e348411382ff0d22055c9d583811b2e0a6c1948d3903a2080c3c787b90672432c9d8571b927651549d58d04ae33191c6a857178bd617cc34786910d1615dc34286c10d8a5c5c38e84ff0a9a155c8f8851308920924b8c554f8b6e553ab8ccc0317ae14cc602570f8d2215d42bd81f9218a07ec046832903de5c64089813b0d221a14345857723e217ac2f9868f0d821b1438e854d0aae1464b8757198af615d40fd81ef0d22431419481f9011204fcb8bc6850d821b1427c871c92771a4449d5715995a) (q (ReplayFast.packedGroup 6 0x222c39581290d0a15dc5b486c509ca16dc5b585bb0a924dd465682c9168227e4573844d09491ef601d83330aee2da42ba8b67188e16dc5b5871516da1c6c5b181290d0a1b14272896f12e217ac34786910d16178c2bc896911162234395872d0a921ef40e0909b2e2628049d3866507fe0f744fe81b10366067c22191e88f7b00ec1998b170aee2da42ba8b67188e16dc5b581290d0a1b14272871b16c61c545b6896911161cac446872d0a92070464f865f080a4e9c1de937503662b9c9d48a0d0f79327e01d83330aee2da42ba8b670b6e2dac09486850d8a13944b48887101e22248c885eb0bc6199415b91b5169a41945ab45498bd6178c2a495930715311e01d83330aea2d9c6238b6d03de2b9c64f8d2103ce2c5a64fc1ef0aea15ec0fd4c4780760ccc2ba8b671b0625a444491912a1e077c675803b02524ec458b4b418aee15ec119821893f704a4b8b4333948a27ec19981290aea15ec5a08c9f188e2e841b081fb09d62c4a64fcc9f02520cbc6b24c9f82521a1436282d5065e5c6c4b488870f5e4e6c9ba8d5c98a304a4b854bb3808e15ec2bc80a9021a00e21dec5f50aea178c2bc828f03660ef4b824b4186820cbc094803b06fa356a572c243212d27ee09489fb1ab62b941994b198e2a198a572c03b243d27ee199857715ca27ec1978b4093f7178c34286ed03de15d4197836513f52b9619986eb025244da199c3331ad127ee58c8ae5167e46ac38a87c7168620d49b743338252356419989fb176646fc4964bb382523564199895f125927ee01d837c8667015c02c8332914f0df415a44eb865e079c6874333998e0c1c69542df99f633b42d18d0483ef07dc6e44129ae064f4c199832d007617ac2ba85e317662d9c094811f244a2cfc11d82d50cc61c54623869d2b3a0be2094c8a70d7a229c01d857517662d9c2bb8c4313f6313c8d193ed05be04a419986431816092461d8d3b1a7a13ac6288cb1095a129c6de86eb188e4a042e58887109a49a43c382d5193d13ae25584eb19664acc0e281ab193934f669d8cab1b3e05546d092b3038a06ac67c4d3b87e60fe46cf4c9f9a32327ca058d350956328268ccd17281634ba627c5770af64e425d9c333114e1c6c453868f05be04a45d985f32bda1494b824c459b36160468c48a785be178c19985eb0cc65c4c33080fb047600ec991857523be05bc8a5914485bf1a1445386bf02524f4c16f8c44894b35b46898d2b07e61604a0596370b950b7e1998715114e04a4321803b0aea15dc6b683f3189e344c6bc82290b0212942548c4316ce311c2e586df0d66213444388810f0e49a416f82d503d9327e68e84ab193d31162ba8c0b280635b2502cc6b18e212ac62b48a78d7a05bc0948333007617ac2f185770af615e434286610cc61bbc991823b01f60864a1c9435114e00e4a408a0503ef34ec2d18dae8253372435e81f71b0608d469c80510476353411c8d210436368c6df83f1008615d46228ceb196a12ac6058afb03ce0aec12f812918ea066c6724ceb8362370a622c3331b7e37246d185f50bc608ec11c828f188a06b465a4c4584ba08d469c80510476353410d808507e2010c321815526521c6c071909d1a0907de6d18dbf0666190c01d85770af6086469c8c4503ee097419f805107e2010c196803b0aea15dc0a3816b02ce05846828cb519a612ac6058c0d16ae304410083092b6e46d20fbc03b244a15ec2ba81f71a4236fc6d18cb50956302c57d81e7166131166e48bb38e2a0cca592c685238d0cce9e985e30d0a34f46228b2517664eb4b7f86bd0e3a07bc37a8333057a33ac6b68575034a344c6a08cf50b0247749f88c3a9767360c592cd3d164a1bac0cf81b10e3a1af429f96ff1b4636fc67293df19692c9669e8b250e3a5bfc6e14b259b8634f435e857503de15dcb7a8c4506660af48ba8b251766352c8eec23b2a5d45d642381ad130d457e9de8c9c988b34f42ba915f0e3a07bc62289831a4131162ba8c452e0a34f48af871d275a15d462286eb17a60ebc6b6515fae1234f28a5cdc91b4a16046914d3d8aea37246d2970f1a45343688c8d0499d735e46b684ab1951261e9cc8d4893073114b868b42925b17d434893b281874a0cb0a9354807700ec06186850e2a1b04675803b01861a1438a85e30dde0d9419e80c300761c542f185eb0cc2457c2ba8685236e03ec8a2892d065a0adc4c392d913065c1c4af498792c25c1c4c3492d818600ec38a81ef125a24c496c4ceb8076030c38a8d249813178c34286ef03661bb25d9cc731b66108c6d049f98aea15ecb8845c99a36317c2118d1680772ecc2e4833d067627e401d80c30bd615d42f18c09196a360c66b86650cc652fc35e8da319d636fa604c9f9007630225d9c9f900762ecc604c1af1b852ece5d989f90b92030c2ba833b067a52fc5eb8cd722952f5e2f585e30cc92ece4fc80b3008a172401d80c30bd615d42f18cb51b46452c66b86630cca1af438d80f51b7e12ac60589c71812181c4b49081111211c43fd8bb3211a2f5a66bc27d0336335a675c4ab18212fc66348d6d084635d24fcc0c30b9227e49e985f50bc62fc401d83691b0527e6061869106ea4a5486789f9296646a449649f98d220dd486792950b9215d494794b327a6257c4fc81e71a3d336662e8cef04be33aa4d2c931125a52ca2e4cd3d134a) (ReplayFast.packedGroup 6 0x25c60268c8d00a234bc15e829d1a8513ae1f283f507d225c46cf44a5889a35742758cf9094a13ac67c844d1aba27ec4d28c8c93f70e0414f8d8c934b13ac67c89fb19be040c2268d5d02a6269409287530e92240e06b93ee89d711346ae80f91206032c6978b41255e057c27581cc92072c9468b89fb19be040c2268d5d02a6269409287590e86350c4818c6b04be2802592c9fb19be040c2268d5d02a6269409287590e8615d42bd92cf03f6350c12e8a0118d60a0c6b64a01812a037c05b49a593f6337c2268d5d13f2054c08f803f0d1e1a4434585750aee15ec2bc868505e6345c6b68049259e07e48d781fb218a0a0c6a1808d1b4609746978c6b01be01449fb87410e6a4c4c4d28d9b279e47a24fdc9fb196233e24fdc44d1aba0e041c28d8d1a860a6c0658d2e93f308bc6d1492d995a35b23dcc28f06d113ae2ae8da4889b35b465687b919be113463584eb13f645949fc825d1402350c11d80fb05a2197c6d2444d99be113448193d31a2e27e464f892c93f313ac2bb857907ca01ac6d189a507da32146cd876507ba1d3c218844325763232226c051089a313c697492d89d635b44968d430476211c32f8b251812335a496c03f19f2054407187350ef2071c2a18da50d7a367a275c03f13f234bc028896f09d6350c10f892d19f205446ce8c4727d61cd43a6932904ba28046b68c6b03364b0c66f93ef191924b62758d4313f625bc8b2892d14024fdc66f8cb183263682500c5750af6097412f92cd1a2d13ae27587b9940233e2275c7b9191a32c4635809313f627e4697896f00a24fac6ce9165007e05442758d17291a087439a87790e9a032422b81c699631ee464689f91a5e25bc02893eb007e15d42bd92ad1a2e08746b6819b19be026c0d38cf902a2524a2a4c1030a911ee63dc8d6d183309f496147b9807e27e4697896f27a6345c10e93eb00a2280467c81511ada1ee412e8c19195b067c6d047b99a2e0874076823b053e0b446c687b9233a0dc401d4a019ada06ac6d0496f9b3a0384072896e93f34fac6ce89f901ce036c6a1829d191927e64fc8c4f063a33240a4844d05fe00fc8318765280d27e62ba857b13f21d943a78a011a860a74646945d18d64ab468b8c9f8452368a500c575044a431468b49fb8ec227ec4fcc9f9189d27ee4fd8cc90ec228044364c85999215dc2bc83e51b460fb46cd83df16cf12ec43649fb93f62d9c6a14c518e962c5e06a945c93f7058458b8d2f00a200fc2f585f50aee15e415b821f055e050c09e802d18a227ec04380cd01d603bc1ee8cf91b3a366c0a893d493f72c5c0b085f50bd60adc1578143027a00b46288d2f043e014401f8c8519f205444fd8730990b058458b85f50bd60adc157813d005a03440a18c511a5e087c028803f039a32146cf90f502aa110c39883f51b3932162f585f30ab25c02628c0d301ce038c0688d9d19f2110c0e6855921e9311e3238da296cf08ec0b0833f162f34bc58b82231b452c5e17f879127a6521c68b4a01897615dc2bc84c3099a367cb4b8d9a93f30c7417f9407199116e602882230e611136028804f1a5e0c7466440cb9b4a032c0a3815702b633e46cf855b2261032e22685b90196088402885750af61ee44fc92ad04ba31ac01e87310e4e45943c78203002202da3dcc0511a2e4fb40e892168b7316e417f830724d63322065c2211b4a27ec664830713f63324037806b07ca368c9f58d3b07da03ec32f85571b3612142188443191a032c98e874c8b7316e467c832d259e1ee41838cc91956345c0e8868502a635c41108051089a27ec393878f040a368c2d18d9b14022b9e1ff86c4940315dc2bc83df13fa12ec6cf854328f127ee6d189a587ca34ec1f6897193fa366a2dcd2cf0f7232ac68b82f303a2054c6b8822103fe014458b80ff024a1d4c3ac878f0f16081468c844d20c616e46d147b99956054c1108d1703a20bcc101878f0f720ce23dec75927d6418a226c22100d6019c3de8d1703a225c46a189a513f633e43c7844d0406332417f8301162e057c6c6810b022644c46558cdf0a7e050c25d82690eba208427a8d9f053e156464680db1b3927ee4fd8c8d01aa036c6358d9d14022b9a58bc2ff060e495c6644ae7934a33e40698da50aba197c82d81cc940309f46b649fb934a33e43dc87bd1a2e019c110829f1b1a0c0419c8d6d05e6068c65549a58702035ca028d8c8f7b1ef46a1897181c6037c4b7ccf9125b31ac481c1a71ad91ef6b898d6c8a93054409244eb93f2097405b44a5870a350a226c221060e080a1dec0d701c63212199d3a31ab104a6660810b194500ee2a484a506660dac094803b0aea15dc2bd87bd120608645a0808d010a022462889fb0e360734b8a872b089a291456a83bd09d5240e199836b0bd617d415a892d094a04a4348872b120629141af832f194a330c1848d26925b17ac2fa91468f7b17ac2fa857721364b3c156472b86da29ca2a4ca450af607bc2ba81fb0a921cac275c5f50d220ccc1b5835f094a04a4b8d84eb13491cae25281290aea2e6c2758aea8a930ccc1b684a580762972226cd6506fe3532199c03b06661134342857516ce04a436193751b4a2d341d78b56889b00ec2bb833316d215d45b38c470b6e2dac38d871516c61ef401d833312de25c4496803b06662db42ba8b670c0e1a6436e888d0e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x7a45028bf88ad7130c0038575020e4f6c55783af14f113ce9e280ca86e7017462e8373068631b462c805d18ba01ac069868f09e6571426e44f398ae040400383a30d221a2c2bb868523e20ffc5028c71077b130c279434398b2001c34783c307220ef462b8101099a138c2b585830bbe315421d83428bbf1334003839101a647fc21883428b07133400383910d1e1a44342907106862ab42948aaa8ad7133462b8101000e0e4402e8c5d07460d0c2198c6f0ab22814976444d81a607321dec05d18ba0dce0d28c728253518c436405d80ba0374634805d01ba04a406b8c55053a31849e38c75022231b42d180072e26317c2c085750aee2b3a02ec0e500ba04a46358c191ae904de261813080bb15ec0948575255a035c003868500ba325c6408581026e0dcc22683bd17661b121decc93191e1a3c2ba83bd18f9113606b805d06e604dc64780070252325c2bd8575255a32042c0806b00d21a1464185a32812171c35f884d0cbe1e1c8ee825d29a10dce06b805d026e323c0038129192e15ec2ba92ad1902160402280d30aee10142268c7d06e6320c2d189ef22824abc643830716c91136202844d000e035c02e8137191e0e440948c970af615d49568c810b02011403580d30aee015c0b1808f0466320c2d18bef09be4e8424087130fe600ec29c83ca89bf01ac03487e10b8d113602e81370bd617cc22943bd89be1314557437380b22d048a092ae8687019c03583bc826f04a406b805d0d1e032c1fe8c95026e13742a593a50cbe326209bc0d7025201740038c970af615d49568c810b020ff464a89fd1926150c6498007026e12ac0d78c7a826f15d4603812d8aa2477a088c4430221017602e819d00aa25c402280a121d603fc0968a0119a104b609480a122350176050812900ba446a088c5770af252a202ec12d00aa011405090eb01fe04a414e857b0aea4ab402e806700d601a400380430bd615ac2188443026e36b46698d3919ca34846298391089a0a7c0e88cb50e0e365c01d86f90df6372432f8373024a1d4c3ac87eb0ed61c7c3c583c7013e027484f940b098e14d42ef858302220d0c3cd43738af615d495693b1108e360a09bc57b025215d495680a100aa0114875812d0862110c34886850d1e41c414e8069000e0e8c2f585f50aee332c14f870706be00ec09b88a30b023114a148d150b461fcc536879706e6082209bc44300aa011405090eb0d1e15d455d8535155e136c09b9143058a4b0a665c68f0d2204740d78cd0877b0ef4098476787220f1a096c1290142015402290eb0d1e1a44096811d053e1d9c07f8129053a015403380d3279604bc25d80cb19960c241838d8f1ab6508411d81672286364a665c0ff1a5a34c418194211a4e34d411d94828ecf04a414f81ad00aa0a742bd8575255a01a43b38797199634ac2bd8575255a011403480d306120c1c68a8d5b03a208ec0b38205011e365c1fe85a31b1d332e3cb8d2b290e344a631d215025d2806096806700d6001c2188443140236ac0988391077b1d943f883c68253038c072868f0d220ef46318d4700aa028402290eb025204b46a5819d035e0472094cccf0252352c6a88551153d04a666089710d221a14347907100aa011405090eb0252047c00383a3130e352c2a58cca999f33044b886910d0a1a3c838853f1a96332e96181ef0a4933261f4906299630fb48314cad9b7e08a468e4caba92a1cc25ffcc8d17664f2239bc1030e6d2fe62ba85770d0a2ff45fd8bf90b6e1afc38d8bfe889b015c2264c6381c603746314c9f82b2052c6674c8d80a601446984c85a2da4fba635c0e52825313e184829f19ed311e21885312bb10ac62fa82b098130524b384bd982be07325d9c31d189d2c9624584b6800f5c0c0034ae79b925c646dc4a019b56133466849fb97b245f24fcc9f9097e130c66549f99b52133466749a582be4a2a4b8c0570226002a4b7d2e7016d24ee1ff89fc925b04c43b4882109e91ef606e945689d7015c02d84de894b197c990444d821643aa003c0071b4107a602a8bb2819715dc2bc9568800f001c65581b11ad900268b293f6800f001c22689f91ab9001e252844d1aba054c0038cc90202032c63581e9024a25bc00441e9889a35742ba857b05e6345c6b6828303f5032e0038cc90202013c2528d9d089a35740a9803f0aea15ec0708009024a0bcc68b92cf03f6350c6d193eb01950026027844d1aba054c01f87bc800f11346ae80070eb2002468b8269125a337a005c57b0af20114b674009894a367400584eb0012323422692cf1a8601346ae8153007e15d42bd81fb1b46032e12e93e6801312946ce800b000e1d642758057089a35740a9803f0aea15ec0658d430012345c0248ca519be43140fd8d6d1a5e368c12e82830b7231ac8b28a008013001c3ac80cb1a8612946ce800b09d6015c2268d5d02a600fc1798269024a337c0048015194a1cc4022878718d6097c0f440cb80ae11346ae8153259e345c1798269024a337c07f8ca500fa24ec09e400b889a357407380db1a863234065800a800f12944b7800680170a746974007894a3674275844d1aba054c01f868520c6014c6cd8ae7007e12946ce84eb089a35740a9906300a6366c00580070f161d0c40485770af20f744fe84311b3e15042358da112e24d2405b8d1718d64b3c0d481b32e29) (ReplayFast.packedGroup 6 0x79c47388cf0d3e15b400e86cb00fa01ec0238049009601fc0408023067e25ac49ec6af065e497474284a71ecd239e12e88cf003a1bdc03d80470092012c03f8643057a0b447b28f5d1eb63a0c2558f611ebe1bac2a6871c89e7097430f807b00fe13cc4ae88e705a2256415e893712b2233c03d804b01020ebc7dd87171292121c2318fb491cf01f403d807f0102008c279895d0d4a1c5403f91c689e7187c30588cf0d3e007437b807d00fe239c4ac891f067e24cc357837124764aac3168955127a44a449b8945249a13cc272871b0d8d247e03e807b00fe020401148e7919e1a7c906888120ce222441a801d26de54744aa930b1265187e024804b0c3e28044a7461f8c3e2be448f88e712ce261c4fa4967803a01f403d807f01024c3c44090672a3a259a30fc0490096280400e899910c61f0cab8861f13ea1a944bc89d313be1c5c90149d38c3e27d400e899910c61f0cab8897913aa555c4e949d58a5600724cccaf91332187c57c89f513e6007403e807b00fe020430889ed115614844ea852b0a46277a4f9c5fd0c2a26644f6c25d003a01ec022804b00fe0b444f98625057a193423189df0e2e3eec2118e008c3f012402589ed18b61a9c30f859698b727b400e807d00f601fc04089f329fe259a4f6c07d00f6012c03f808123e627b44b3c02312cd187e36c825d0092012c500861e98b318948774c57a0ee462c83949ed803a0dc430790770d3a221c36d87b713da3156b6e81ff121930260278c0898a74394a8e4c4f856e0e62622c925121a248260dc37129c9239e473891e92fb25f41b18924980f013c9034bf983ce59da5dad29505ca441c10b8890962b118c9be48f38ada45ba473d1a913e5238630086e091a3108ca4648c38a9a1c023c5c2d7246100763c5801d119d22ee7848f490b023cea00ec01d221222ea00ec63f003a47ec4709567162a1c1c1b588d10d3601f400f813d0e1e01ec02380490096404c35e86b7284a165445988f31186239c16e91250c02118ca7d83af2462425c7538fe5048a07a25b2c19f20f12c5638488fa91c318fcb7688e095cb1a6cae7401d803a47ea468c8b31066234200ec70900fa01ec38881cd003e0074884818b0a4a3de24b7cf3d2b2239f23c5c07d00f601fc040943c86c70d8c3c5495f8c1e2b92475c09301aa25bca2e48d98d3e47e2464c3dd09c522ae38a968489e7257c29789488687586c941402389e6023cab39439068650f445586410832233c464813f11a214bc47088c315f2239c1d7930b11ce2344011804b07be23ac224847311b223ca57cc0490096280635385949193579c47d910711d618a4355907920fa233c464944d11752326908837506aa49b2455c8c9119e14e446884990a62238445588fb0a3a144c2f38a04915714c4470853911a256bc29888e10a72234446188bb2a7e05c4455836f1401281638b968494030b5c351860d246123662db902f099a3b8a2efc3af20e50d0e2ef956709e6023c46c8343287a23ec29b88c9140222ec94a8171119e5a7c4614a01919e441c47586290d56513447d46f98c021b6a2efd56709e6023c46c8343287a14dc46484f3011e571c46c91072ace50f446788eb117612342ef86f893fb0dbc87e46f986de1be24f7c7cb26a9261e1b3878a91471c5c948478b849618749fd46f98d56176c16b88aa8bbf1a8c45544f3aace13cca1e456b80b201542fc85ef056913ce279856b0b07235429c88ca8ad7016c02b84e30932232c29b88dc89e7016c02a8057211e106427988dd0a56532447244f391aa113629a88dc868750f446c853511a10b7e07783fd08861202134c03d009a4f620f4d34902cb4ba41344111836e06e414480c480cf18249af4015802a01740338111036633d2088c05d1a01019e00a81a9034e35f200ac05d00ce001c1d185f50bc60d0c06f811102ca4f1406580151a8a33bc6608d49098a352c0d281ab1946261c1488101262e02d457c401583d20d0c06a805d01a6113400a82ff1682427465d8c7f189e33b200ac44d03d20d0c06a805d01a6005414e909d18fd0056226816502224f1406581e900ba019c035806901a6001c279909d19fe33b416f8cfb072213141e594650fe60054a0d44f3889a07a402e80d3213a32ea226c1112811059608881e90686037c06a80e100ba034c0038cfd199a32446a38db1053a34cc84e8d61255e0c1c0e68165195e4b3c2558d1b05e62c52088c1110686038402e8cfd02da07a4226411181a607a4ae2811086e7001c1d1858111464ea41838cbc82230d0c06f80d500ba31fc677811100ba0a7416f8d0519f632ec00383a30d1e15d42bb84e3099a306c967911883d30d0c02e81e906e615642a58d0086e7038402e8cfd0ab636e20f4c68f09ba0d0c02e81e906e615ac2798cbb0aa633422b5ccff0aa636f2279c53f01be035402e806700d6001c2ba857709e631fc6778cfb053a0e4426282df07962ed460d87eb075e205c27744f38aba154c6e2437383d214fc1a180d501c217ac2f98ccd192236c4224806b01a615ac8ff8ce083d314fc1a180d501c201ac00380cb199a32446d88db7098615ac67081e9195e12ac5fc434380ba31741a18c6d06e613cc63780db0b063152279c55909e5160e1b9853f00ba317403585830ab631da2c1c007074631643478c7109ba130c63a856b18b6)) (q (ReplayFast.packedGroup 6 0x367640787af2b4e19fc17d4d9b8c0e25a48c58d8c9b2f00f40219562919f1fec4674d938d361234ad388110ff6363e01e80430c1a4a4a6c6c04100861a642c5401d803a450a652c01d194935c600e94b2878b00741e24d6d803a52026b2c01d2ddd357600e90f29ab700749dc485b803a216a6a8c01d24e1353600e95589a930074ac24d47803a54226a2c01d2c11350e00e959a89b3007426c4d3d803a54320c4c01d031134ee00e91e49a730074a824d31803a542a697c01d22ed34b600e915c9a570074a664d27803a450268ec01d2861096e00e825a9a3300747324d17803a43c268ac01d24dd343e00e92b09a0b00748f64cfb803a47ba67cc01d20c133de00e91e899db00748e54ceb803a4202672c01d2305338600e916290cb00744324cdf803a440266bc01d21d5221600e888499a700748554039803a00e2047c01d011d333e6ff8fc708463eda666ce0d04be3dda437c56d0d420b544374ccb893e12641f14cc983ae09e40fa4cbd803a10148964caf8d3e5ac232bc0530cad24261fa89088ceb1b3433a4cab8d2654aa64cc04122a5325e29f917a992b1bdcb614c938d3a589a62bc69918ad259e0298966990f1b5c9274c858c0e4b42641c69d25c1311e37b8c468e570dc43954c818af65b8263fc69f2d5d31f632096b298f71824b3e4c758c124d72638c60926c527fe0a489fe8ecf0f9c3b340b1883602c25dac375176931b610e948680ff1c2c03f449b89365882635c2e92b59316e1f6933298af1b249324c4f8d36588a622c6ab26cd302e35093d097bf179caf84b7b8c0a4daa5abc6cd2b292c6679b8fae95f30dc4a8a4a098e3653ca503c5f329cd2806301959893ff040409249f5863a487232bc0e51991029607a9561283e0b44052865693e7108c49e495982920404266895927c124262a0890893db3ccc1c08fda93bf1ca43e182d7261a174c1a449d98d5a58a24eac32b064a045ca8d49d3803a061ca9042fd803a17d417e490780aa016c2258906934326640db499d8d4a438a37ac6a50de92666039802506ce0312483c907119614c44724987aa2e08c20f4c1d103d125fe04d80d70ea61d543a4876b0eee4aec0bc8529038d25f635c934492f303ac84e496d8862311caec8529158525ae266945692cf0fb448f4963807a32aa4aec0d7190925663a787f1299d255601e80e10e65253e11c938729d1252601e80d50e4d248e503861d1245251629c8aaa894b1014252493d81ba50ea49bc3ef07ee40ba499c03f007a374a494c0a917bd0d0e60582d70186090c60581e70c1609741a189290f621e8c13194fd056e303c30a8635163124a616b8c0b0d420bdc965832d16ae1a9498586c10e2a5bd21a1cc0b0c1630444e2930d04860b5c0f386a10c162224443888123221e8c3d7848320e6098cb5b92e105f60d3c1f9822b02a61cda061c6a104860d0c8d6837f018524964928f3906fe3c9a492c3851fc50ec61f883b09243058419f491f80824a6a338c14f026102c612b80cf016112e6231845916f512c625c8671096117463e4912b1056223428485d10dc1246600e8918923700748974919a2821b02488c63b0b5e08c4a9e490b8c264bda484c155098613d48c2886c91f7007402b918886070c0ca0348e78d364634a9848cf91121b82459c19f1fa1192e179838c8c3f0bcc78344f38e2242ba278d35506c7079c2418f6c81031a8493c407f8c2a18c4331407d8d4a1c5c900407ba30e071a025c3650093185435287150ddd011e31785ac808b0b54479401f875e315a00ec8cf003a1b2c30f856d0d3e13cc00f8045008e2424494891f12161abc1b882d50a422464246952509e2224c0ff951d21fa3112023c045130e23ea022c4f3119e187c34f801d12d2221c44087b720ce011448f80472a3a22ca023c8cf003a25644b586af06e20b54a8a9623221e2762022c01d0c8646a4484891f12160dc4b6e92ab03fe311200fc4f3119e187c03e807b008e012c03f8081003e01248d4804512120ebca7d864b1d51012630f801f09e6012400f861f119e01f403d8047009601fc04083af29f63aa41b189590c970bcc7f38023067d0d8e467801f21f6220483380470096187c1d78ea929f6007403e807f2a3a247c19f893305e63f9a024c049003a24dc4d085b7261e2674440930b20ce54744b140498c0e233c34f801d00fa01ec03f80812d7a1b744409067008a2684a8e802312c501168d4891080431894325401f89e6012447d86a50da2011431d857709e6239c30f88cf00fa01ec00f8021009601fc040930b0b5a0cfc8e386c50e2e140c26991290d2a1214177834106c625f4485891112360cbc1d784631fc9011627980451242261c4ff404589e60114024c909130e2572022c93d003a1aac27988e7119e187c34f8047008a28244bf85ff0b6e0dbc16b85db0d021fa42c284a71d65011603e807b00fe0204011801d0c5213cc30f807d008a012403f833f128a16dc492896b04961874627828e928b3fd41978987121524f627988e70c3e01f403f8341123e0cfc4a2836312fa24f44854945941225b449ec5b7065e3fd2473d1a9125222ae30a88aa89e701f403d807f0102008c30f84f311ce079c467869f0ada01f403f833f127a258c467804900960ebca7d8f7d0e2a25b249ec8cf003a1b2c0238049009624f2473c4f30c3e) (q (ReplayFast.packedGroup 6 0x113c7c6cc9712da2a627c4c3ef28cd3c964b2813c9e1b038439387350e921d04a27845701713c2e2c783c09c6709e4ab04e2d80a201347194def9bde38b4116821f1f2138b66f78f8904463e8a6f7c221045e08ac7c64deb9bd63c2c1178f0c9bd7088c1108f249bbf058c6b64b0d845e2c326e9c4c5284211441e64cfb85ca33ea4b2c4d52891256621d89588f7737ac6e98ddf1bde37a40a4830704420bcc3dd4017812a024c716400f89ee12ac007801712c93f967018e4b1fd23f9474a83e720eb10ec83a50eba1d643c629190f0a07b414481e8e20a1e31c24352965b0dd940f6211903ca1d71c2486e816b039a0214439833ea1d310e42198e5ca1cb4884ae050e387de0ebc83f50dd8e1244da666cccd1f551cbe12191ab0e5e2dea86bc401090d431e06b8e52a157180c3fd91150849356e3878d5aa13f1a7488250978496421e2ba861b0bf54206314898a803b015400e507581aa2562836c3f9045e51e2832c3e928854186117803f02a64c4a3a8c43528fe1d441e44001809e0acc06480010e4d40be07a840108fd3f9e0ac916a9fc7151c86b4fb782024f2a7d7d34527093de60b685029edb1b24afe49d985ae1a744ec4f6783ce475c8d3927680430adc0104f658a3a47f27afc2d510813d260178f488433076c10c4d9da3e236741ef4f5d8bc61bb257ecf5d0a5614bc57e4f5d960e149c57f4b598d5e1aac3568b58970b2e142938b8e9bb703b40474dd79bae376c06f8e8c9baf03840738dd69dc73a147718acc9eb73d6c6ed80e51ba53d6e07080dd1cf13d2601682ee9e7b16dc5e14db79b3a549c1dc8db68b5716ac92383c09e6f1a7c84395529e4f07640fd44f185ae13c264bc53f192d11d623a846f011d3c1e34f86a3167d3b8eaff8ab8972714dc5454841810221048394b7d8b02288a5b7c29d1f2d12e625c8b7d172512e625c8b7308ba2dba754cef71dfe191c7824b3183ce27c21a1cb3115f60d0c5c14e859d0a2b0c2938ab69d0b14bc2958aaa9d07398c58b8e1e9ccb17a42f091469c271abc1874db783b2165a6d1d39f0a6214bc5454bdb8a9659624fdcbdb13f5367601a803705dd325e623852b151927ee4fd8c97184d365e2c083f32565363634e95e098c73dbc7ea82f31d352ed616b8348964b528cb6945b583fe16d24fbc083067d030e16b80c293e3123420683af24ee276c42185410ffa10924edc3af23ee49da4ebc523161510863128243057a0dbc37e890f25ae218421049d186e21abc16e8af925a62204370467d8d460b5c33e49bf8c7609541ba8217252a2ed4a9680a9056926d600c8206935b022c92d499f8c06118cb2149978c224372479c2d711e5262e1b790df20ea4a5a4c4c24d294125ee01e80df20c524b60a7892c92ef0384a1d497586ba4cec34882ed1aa125ce290925092cb5114211932492af01640eb8d30929b15d43538694928f4a543558187157a253456c8365128d253635581710cda19dc4678a80928f01f42958ac6928700fc0a880e30e4d031e10f931d0e9a031c007801118c504de0838136924703548b68b16923b1a9c360491b87fa110ca5c49178d4a449c9b495bd0d7e2456202891a8cff19fc1a5491386ca1492487c2430c4a0af4af7826491f316ac15195c109b523a6adc874a919f10349c191a09143559c45047d58faa513a466c0a701892286295852715b622848838ab6914314a42958a98913b184c33244b58d9a59ba258c69d1b6d098613084b50961162627c968a896b22842c484b5132e181c34c8d8d1086204c6d089888b1312d44c4899f113a162438d890b23b2243c16781f319c9228625a89890d36368491a962490ef100424047ffac8e1582263c36f21be224c3e187290dbe19cc83644b1919a0984467869b008600fc43b9281110e203c25895a7164a139424488a12d9a092426391fb13b5131e28f9161098e431c9bd898b0ffe26b243bc69b008600fc4748b25101e21da474c9472b5e250a467c69b10ee010401f8d9c914325d44b9851f09f24deca2d84c690ef221c940483f910e1b723ffc60d1b2e1e9e87486dc8f4b1a6c6d045898d36368491a9298898f010c6d19006896b183446784c684c323a413088f8885300f4021840d0c0648a46d0426184c210a401e8041008600fc2c485e70c3a185430c8923121e247434f8c7524ee16dc48b883b10861474b2f90c3107e204c4958915096a219a2c4c717244d10a613087171226187491342619cca1e9c4c4968f137e00f402082bd04c21e843ce87a50fd21ff42c4842920ce188c4da84f313ee547437e89652b8e25da3d3ce650f4e267c15e8717007a010402182610f421fa47099655132d1e9e01e80410086184443b92930ff21ffc40787a71b421a8c13082bd12ad21de01e8041129a21dc93b88450f4e098415e89d71142216c4bd48778e2e148cb4285e92442274443b8976929b184438b803d0082090c13387a10f3a1e943f484830ffa49dcb2a89d113e21474214894c9ccb148c45542cf88f60b3c33445898bfe1622709c69f269937fe1b890fc885300f4021840b0c0611642144dbf821e54ea263c03d00864a4a25ac4bf098e12d26dbc041007e58624a6c94d136a0b5cac1959e8b13010402185b70b1136be30e86f49b4b1c244394da3807a010c01f8e13035a3aa26d0c48d2b4d367e17d91b904cd) (ReplayFast.packedGroup 6 0x1af412e870708c206cc0d692dd088e0a9c6fc8e871cda3b2478b81e9070a09b47f74461a122069c13e8643284a0a0c35b86bd036606b46fc8e871cda3c5c7f487bb070a3b4c7f7804f08c237c23ddcef522f6257472347859f8e0e147f741e99d223d8477a8fa103d23e2a30fcb191e2d128e00b82832de2570200bc63f2122190ca12801684db151432b40178d6e1c1c5b08ebf1b6a1c2435e825d0da636fc2518f43036e149430f827f04da17ec14d829f2afe1074a2380170f761e144758e4b1c4a38f471781e91c811eee58d8ba70f76170c0f2967721511eee7368dd9217d005e6e58e6d1bb21eec6f580172769187e38487071e8606dc29286bd1b6a1adc848825d1d3a37e4af6849f0c3e4e5cb72969b1bfb0a9ca474df1a0c61dec45dc545038d187e6e78e6d1bb2511c30f88bb1dca37a40688091054e1e1405b87410e6a38e47cf8f3a9bd337f48a983851fc922ee73690be8c3f373c73f8e1d117639b475c8b1b174e013c30f8de921c637c27a1d0912b89128e6da931f21221b4c1388def0946142c7a14e0385360a7cabb8d0c8f0b1e1470144a39bde517c01984a29e7f09fc8dd4df99bf23cfc7ac82291f4542fe85f8fad11c542fe7d686569e8757140db4e999c3623ac7304b1996323a647f74f179e2e3d1a75fc6d3072d39e62de85c1159d0e5e20195c107725bc41cb8270966702146f748bb91763d0c73c8ebf099a2cca83ad0750d2217ac83883530e0d41d636986951ed60d54a9c870687bf15e42f983de9c8b18f49a5969a9c2338447964dfd9c723a347228dfd1f7a41d4765502d94ae16dc52a500d84660862802c5e30bea0a4a5d3cba717d22e9c22c8bc09db3179c9314e778bc25842736ce6d1ced09c6138925896c3058c8a34b519fe24caa143cb6108ba2d42139c28704e53a762f395ba9ca70f6c1ce90c69c133a7480690151db2394c70483ed20e93f767b990150b0240127cfc3f307da40b2745c15102ae3a2a74cce99217d3a560a881571d293cd679a8fdd1f3d3a663238e989fbb0e141c18fdca2df1f5c3b351019fae3a741798f729e1f0bcc7f74f09836e09f40dc4e799e1239e230fce750c3e3c3a859c60126fa4c3a784cf1f05e63c2239bc1510e6d410e01791009bb300fc021803d1bb137bea2f92fd1bdd0ac618a82b10d293f8611a83150431373e6e7916e9d77410c1f390349c53014c7144e779d7639ac0a68e769e333eb453e4ee580a6013c7724b1b8c862c9c22e8b1a9d330e0c1c28fe09c3b45bc8598e991cfd0f7e1ef969a9bf33cfc78c47859bc237e43c28e1c9b9f038c6e7516f9b9e039c06f8df29bab00fc020803d1ba945760189564a14715148274ff1aaee428c7c2c1db063e0bba686c44b07fe3fc266ccd0d19b2288a7b4cf69044e08bc7c251018066062a753c03f00863a9a768c14b02ae3b42230c46708c229f208ec11d19ad431e2bc91b09b3b1b4cabb8d9c9e9f0394027814b290a51ba761c2bd14413ae675c86471d853c5e78b86471e9d38467088fd69d333a648c44ff18c7a24de227844b082e0f7a32bc0e5038e1de43bd87350cae24da764c04f1d913fa6071916e9f7303948634e7f9cfe39e27b1cf6322dd39b60a88e6c9ed71b4c1a886949ec7039c8ae4f3f845a089411583d31ed53cee1c28ff09c6f0af44754df18c8637c479f86471e76509423e80ef086238dc04980c922021d2a71ccf631c713ece7d98fb907ce3f027d9c3f307da3eca7d4c0d3090e373a78cc3d31e313c9e79381fb1bdf15ec34a43d384360f4c6f74f6387de0fdc7dc4f19844e08bc7b14e7f9cea191c73f4e9988aa3fa43238f189d173a2c3238e989c230e147d44dfb9e92062a3c2c1571c2237946fd94d1020e0c1c9978784a3170fb45b3494992921d24a275189a166302475f4ec980a601447644f3d9e7a2f027b4cf6904523fd28c3c0590466023a6f4d29d1bd1461613e967f06d218fc119825506f20ad25ecc0eb17b1460e081942a9eab08a41118f54a2eb03840728df4a1533eb45654e2d81ca45d26f5d0b31c5a37ac3984ebb82a605440a48eba9bb701546ed4fb59dee38044f98fba9c733f241f98fb4854b42a41524ded9bda414c1f690449bdb0fdc1f490489b9f373c06e80e51bf9373e6f680e11e2537366e68e3501aa37b26e5cdcf1b9638e27d6c46308ba29d26e5c0e101b6372a71ccdf301aa38e26e7c0dd01ca035c6e74f9f9f3e0e047d6517d81ae515a78ccf131e323ae41fb8c08961b2c343a64e6d82ae052c736517b8a8a3f1a8bbc05501d2023a8bac0d71cc545be95e92b91c89373606e80d71b9919460e481cb011d193e32885cd0c9d45ae7d28f1b07023ec28b1c0cd01f93fce7f983851e953b060a88ec0a2bb036471c51539da20e1475f51478da6512a8a1c0fd011d450612f8a229c5301347144b7d84be2df2897c5b7144944b606c80df1b9504ce08081329d8305540a48ec09ce3052c0ac8e709963014c658511981de435a88ac113028144068b29318a0ff0af483f4fe99cfe30247614db58c364652681cb0d0e812d9e027803f0e4e1d7c5b385028d1b1a347f48d030a8a36d2879c6430e393fa636a86d10a7e14927c8c6d30bda179436886650e391a3636a86d30d1a17dc2f6853f1d0a3fa426e816d1f2214fca294fe98a7e057ca2986d50da617dc2f6853f1f23)))) (q (q (ReplayFast.packedGroup 6 0x11f483e942306a6281c72284d30d2a06dc1a986430e3a559c6fd4fb989fa4d3c0db86430d6e1b44374836508fa41f4320956a9f6729ec543852b14f93e8e07180e51f8d3d861c28ff50c8e3fba765c3672585164e36883bb07821a542c98f61285a48da746cecb1d1a3ef48c58fc89ebb1a147ae4fa18bda17dc2294e379cce3f4471b8e209d5f456449e4c6f98de3aba774d23f28b6138a757ceaf25463ba27cfc403292d3d8690293071ec11f567108eb51cce3bb43ea886c9f3317842f482ae924b24948b54ed381de5bf21eec5af07b93b360ed85ae9d2f112c8d98df98be617ac22743d387a637e2748c6d724e5391e1c28e469c9b16f439a4e479da6393474b8ff51f323faa4acce471d223b347df8fb312b13e661f6895888c311843be4b0d9f42391c7488fc71f9e013495d803f161902aeacf80ab0a2d3e567e584331f853c067808e9d2d913a562fc81dd19bd3a2e7458e949f1706dc0b6855b28a53c0674e828f0be2112277ec5790aee17cc2f596989deb3bd477e42c78bc217a415642c5858e0b140474ef59dea191c7804b4586de0dc45a24f7f82a23a5a6f2d3ef162e37927b1c41b293909d613a92c283e707ccb784f61ade207cc14191429cc339848204f5987c241427a1c6a50ddd3cee87496ea9e6b07c42cb497b87da25ea78cc19f23cd3c46ae0839704e24cda787d03f0846388a705d0090846382a777c43320c9390630094ad2c4937367208dcc9da3152c23e4ebf87e60fb48184017802e47ea730c43b1cc13af643992189d7705bc2814eb981ae03746e84eb7a25e288a73fc3e11e69394e042833e8947195ca3884a31d75392e19787570a9133de34286910d1e33da720c0e3225938f67778ecf0c8e3baa71ccfe91ec5031e7e380c701b23982717c2211f2938a635292869c4b1b0408794e89c3b0f0428186a722b5382603b8918818f031c7e34e0381e624626fece011c46191c70f4df19d263adc3238eb09bd318fc3814d0d9a1a41426cec6a51b7d266635280f313322462686cfd10c8e41625e6c3e1179931be7bf8f0f1d5d03b60768918979b3fcc7e543dfa14e3c6a00bc017179a05a431e86d30e221adc2818c6f2dc9005e00b85570c8610146f48486802f005c5e6863d0da6190c3848df10a9a343404586b70e0e44241ce80a92ace0a9cabb83df2602062c20c8d9d1c8937c600b8bcd0c7a1adc383910905120e7415395772d2e112420c8a06873b4e5c503844e802f190c6f494250e221c245e6863d0e0e005c686808b0c7a190c292939708325a8c722839d1bf9005e5e6863d002e37a4ae281b7258658cc0624deb880a121a6f4c711212134362a685032dca10642924bcd8e222f32063cee91fde3e64730814d018d028e05180c4979b005c8488643263e0b4435e96fd1e862f3400b870922120da2648c6372aee083c15380fd1ad92d861bf8f10823b1a44347811c850f042cb154017850e005c12e86d30c861c4435e9091263e50945b081a1035e4d5c37f8c9125ba2f34a2094db05360f847968ed11f72413c7cc93151efd32460b48d6d0d6e1124637c5f31b7d2d8638886432122509435b86bd050e005c36993570dfe2d846da8f431bd206746488e030da65c549808d0d054e4424abb8c6e9a1b113c6869309218a55da6f4c0170e22190c848942526ae3d0c64887110e121bfc6f491090d6e559c15381b90a4a1064b728d9d2d3537a69cb85250371324600b82870e221af43219091284a1adc9ab86d30dfe2d846da8f43179a536c1f091011fba28f2637c2892bf25a5c9b94b61ab820e5c97242878e220a1a4aec3e11d310a1e143816921224c7c63780170c7e1c1c14f8d6d0a0610145b086b704ba1b4c1f0895d1b7d31be00b9091263e18fc383828702d235b4281840516c21af40e68bcd9c220f867d68f1908b22a3a143d0910c86509414340c7860e031a143c017263e18fc38387090d6e1b4c7a181b5037e14942868bcd1b6a0a1c9cb829f18dd0a1e5e680170e123d0c0da81bf0a4a11142868181030e05c4848931f0c7e1c1c35b91ff050e0ffc7f883e0850f36d431f870706d61c243698c912ace0adc4ad869505a60a1c7044c919b6a31be6f7828a979b005c3848f43036a06fc292850f0c7e1b4c84b95c096c3112cb4d829f1db12c6635b86d31b7d005e3888643002e424458c942504fa06cc9ee4b198e22005c2f587070aee15e4b4b81ef26ea17cc34785750d0a1b4c3219091263e57b467c8def053e423cb7e85251b8636ccb828ba692bb31bc4758c908f77013c71444a38cae3e7ca38439788065512136c053009e3af200bc711002e066c136427f880648fa136c6d3002e4c7c35b90910c8618fc1259109284a0e5c2518db504da1eec13f957f2ad51eee31f87072212559c35b8e9d2dca113cb4d82a71b39128e00b909123fe190cb7e863f0e0e0dac35b86d32602559c39f91090496065c0b8931f0e1209741cb8db504da128c15b827f0bf655ac288850f0d2a0b4c74c8287979a190c25c8b1b174e0d2c350848324621f3cae18286894742448ff86432dfa064435b86bd0da6067c6fc8f1709460ffc72944a39bb239b485f8de888c30fa41fb8fc08513541c8ae426d850a09c46f785112ad507a60b19114802f18fc35b8b610c86424400b82750da60a242fd9425034e128c141827d0d6e) (ReplayFast.packedGroup 6 0xf2a07eccdf20d102fe05481ab12ca02a432180bf09aa135c07e83df1bd611f404280ef1f422524352913725ea471a07ec64309f602a423093a5017e135c4b281b1097637ac23e80d301de10c407e893292932d942924933929224cc7008fc31f762ccc72449499c46412481f8b331cd124ce6ec8ebf045a24cc4a481511bba3aac7138b338ece024c979494980c61cd484c87270e9a1fac06487671cb124ce0318ead1c2e39740a8894881fb135c7d095c10d4e03f4360446192ca02fc26b80a9036213ec25d81b31bda37c40a8803f1bfa373c2308b3312663f2c7ca8fc30a8a014c0e394710eea16fca3a4b33a0a6412478785450772071c1c787750fd65222499c22d0c8e41149898741057a0e0c7f993f9204a557c75444619bda37c40a88dfd1b9e2ccc4998fcb1f2a15142304b33a0a641242a28804926708b4323904500a641fa481c5c3076502fe054819f015225940d884fd09f612ec05f8ec50c860f7c9d289031de239d443687650e9e3ea46f5847d01de10c495d8e34920737d406f89331d023d4c4368149045a1d945b38cb107e63d14a2d8f40817f259432184fb017e240c0698486920702a40d8864309f602fc9d28902817f02a405f81b31bf9240e27e84fb09762d444814959979a2562481cde31c02379c0a58643020e4f2c3b2874f057e37747118b6712060fb46e88b331c2d2d4627e84fb09762d446328ef712b3190c6f5847d01de10c44ac4c6589762f340a58643057e0af47828e7316ce23ac1f68e3116663bea5e6c10727961d848b282bd27f12d463218deb01de3b3c15e88eb1c552cce2218ed2817f0f7c25d8ea9166638f40a5810702621d848b280bf27f12cce71e814b0f7a041c09884631d5d259605481ab12c9283608393ca92cb259436986b709fa2834ab39640941b02a43758a0d09c612642924a0d92ca02a43758a0d0366067c9ab852510f313f427d8c9110f12c66b028d44941b02a4375819f141a2c3683c8524941b02a43218ed093cf2414b4e88ec93ab4754570496581521bac8794963949614c452e495dadf229f24accbf31c9125163698163268a3c9248bc96d2bb2325c54c47858d2627520c5c51f0315187e30a8916826f056409b44218c0610822c9c537128904ce0a4813289b3054473844a589f24dea24dc23903e9111e2ab84a485fb1a4417e43dd82be44c21e9c05519490e6e20b849a863f1824acb431780661362152c6032d5506261ba818884eb03744b1423d8d3a4a820edc6d51a85062e36a8d3882232fb422c8bc8818f126436a85131a62541c2f78c8103b60f7465540a981521af468684fb0c864e9405486bd1b8a02a435d86bd018e371c6df40c781521af46e380c709fa4d3c05486bd09f603f47108f511d6a3f4482c80dd02a208b47768e3716ce110c1f6904681fb1aec27e9683062e5902063c6431da602a435e8e36817f0af47e540a9815202fc0d195d2817f02a40d193a70c8602a40d180bf16321c7205fc6d1274e3672054c0fd0152066c6328f910c861adc05481a709f602fc38e8f17018e508c0888693093a134c74b8e4500aa4b0c13a8cdf054e0a0c0ee4111a8464f747b5811109c6259485e4111a7ba508c77a81a70316028422380e92ace0444152418b8862069c78b8e8b1f463d8458640c787c21e1205fc0a918ca02fc269818b0152069c05f84d51cda134c27e8c650d6e13ec96e87bb1c72494477483e1240a3c5c1e98ea71d1a128c8519239057a3ada05fc0a918ca031c26b80bf03173b2c22540bf98ca02a40d386b709fa1c2437480c725ba241c7c884fb24a20d942c992051e4e39fc4ac837d011e31ac4b280bf19ad031e6328709120e1ba427e80a9034e3e4435b84fb09c63b2c7749205018e0f546fc83650c3e0df432080a71ac9031e765890707c249441b28f271cfe25641be808f18d602fc66b8695063e031a07ec0a9034e574a054cc650c8602a424c907d01fa14540578191179902be24c95072dd2144c28a80af0be61b5427d86b70e3a4c047488d6516a2594c85e40fda26e03f435280a920fa126436a8c6509f61c2448385132a0e17bc2f980af1aca1a549808e9119560bbc766839a81fb05ec054c0a901fa0644ae940fd836e515471b40a98c8602a44ae8365015303f41b484fd047a03f46328f910d6e13ec37489e70322410c8ae8dcf0772549c1e981fb166602a40c58113141a4c02599c6410739279e38484fd1f2212ec7c581b708963a5c0e684d728b6021491b89e6940f0df40588d6493cf3ecc6678ec308c631ba11ec643047a0d944aed1090e3908f607e836901fa319411e495993ce0df211ec70907c23f1c7c68ec281fb0d8407e8c651f22190c35b83670e3a4f7431e8f11047a4c04b48839c847b13f46da8f911f1606dc227844b039a3a742698b3281fb0d8427e8c6527ba09747c886b701fa59044b28cc112b903f627d84fd18ca0d9c9ee86430e3a09747c886b712ba06449808a071b9e3c5c0c58025015203f4047861f0d6e13ec7748c6527ba3e4437f8271047a3e1485084d31c8e25624aecf8b12b933060c8861e99474a14b204c6598ca13f49a795d298cb13ec32193a509fa4d3c9d38dfa941b4dd42ba8cd90aea15dc9d58eb718ca39b42ba85772756283473c8ca316ce33026fdc4fd269e06dc32186b709f63ee438e86d32602)) (q (ReplayFast.packedGroup 6 0x2a548948ad68ddb1a6c89241f38dda07cc8e18b0103e62a7c3748aa90a622a22580c1f30dda470c5dd81f316022f1c565869b174a0dc4aee8a52974b29f430681f30dd22a3c31686ed24761abc5298b65174a09ea5e3cb010dda2eec5348acb14fa0dbc34d89d10c1a1b6c529919b158d2eee5668b0183e61ba458086ed178e2eec37484990a625ba453a8a330daa0d840c38a191a2e007c4a68a90978f2eec34d853114c229d41b789d1220a258c8cd8a92977714c454b4ba58d6e585a5c8c5e70bde1992580c6ed03e62b8494088890ff62a1c3068b010dd22a62580d64b2cc20e8c8f98ad483e71bb40f98b0113ca07cc1b286ed03e62c045c88b9589fa13ec56092811102419c6238a8d0c66474455e90fd06d60dc4528825521b20ab4066820d00452e4637681f3160214ac24684e515962cc634d9281110e29f440784af07460ebc8f98ac496032aa41b28b90868f0e8c8f941f3868e07cc4f2ca9f111f14ac54e41f3868e1bb427d81f30c2a1c544478b31160227945f04b318a6e2794547488f8dda0d1c0f9888f0a621c5430a89e51519223e295834683e7217455c86cb09fa13ec272853703e521762958c4715822a34533928123a20dbc440888f15790d1e55486ed09f62e5430a8715068e2e9442e8b30974b27945f3485d8e2a0d9c1cb862b9e0e3ecc5228a2b0c562b521a3c7150c2a449c1a38b97184e217461f4b958dda2e465668ac309ca1234570869b2502221c40784af074647cc56a8caf150d2dce6198bbf16a32c1c59b801f18592c0638a86a506ce0e5c5a8836f0a6e2cd461084f116012d4629b8b86967b1c541b3839706852cc65f689e58c66198a42ec4110d9e1c543528367167a2c2c1cb8bc905ae090c61d86112b12483a315c61116610d1e30a8715224e0d9c1cb83470a521b3c6178b07177e30b4315885c868f14a45c741f3891a07cc34d9281110e22044079067095e0e8c8f9834706de43f44f291d1186927965d283af17d10d1e5c88b7283e72f1c5ca89e517d618cc8e88c3d0ade18a435583471872184c0f9866508ee023a1a3c48d0d3e0ebc3048f370fb212bc1a384b510212d2e5dd83af185107ce0f983688ddb02a4376871d0dd6259483e8b4a8ddb02a45a886a512ca148437685e716c92e9e4888ad696a325643748b4b95be281e56489998a622a524b2c0a912b125762958ade929325245644959957e2b7c2958ac8872f45243538613072e4ffc48e49518c0e288a4a4c52b157d229e541845715291f56308840d091a3112374c94920f90e76543801f15a90e5e48586a723e648dc92040c7a32241ca054c0c70152190c1ce839703de416c3848ebd2e150e5e06380a9073a2d441cb86bd0dd61ba46fc907d1d960a7c63287d5000e31cc2118fb28fab358467e83811b211ba606385f316ca245a1cbc0a9018e2d44b898396873b02a4063971316a217cc00383a3073a15d41cb86bd09a6358c6e18db32e0a2e9c6fc969b053a306426b8d3718e64abc6688423060e2d2a269c19f12b10e76321871d072f36e400383a30aea1a1427d80ed1bf2452c5d340c7872e02a41b286d10d4a36741ce86eb0dd2031c320907d09a63194ab5896489a702a41cb839d018e44a432087090da21a941b28b5108963a5c227805b09a60f542fc841b1aca403445340c7872e0e743758b510e12241c36886a509f61f549808917018e562a3eac397073a1bac384817b122d0e7605483970da21a9427d836516a226643ea968d0c8213ec076844b1d2e0e74227805b09a60f641ea80b10bf224645038d49010a086415a40ed80aa03b23eac64301520e5c1b384fb0d4a1f544cc86d11b3a2d448fd8951033e5be4872903d14f925460db8521122d1f5607b8e092d290e5e1cb89512846190c38e8b510faa066c0cf907d0c823e7c81e8fb28fab1f541cb89512846190c38e80a918ca2d444ae829d179a5be48288f511f363c0c8158eed01ca0c24a0a4bcd961a0e5a4aec39720f21f540548c650a4a432c4b247d5872e2544a1186430e3a10c45a884bb0896135c4ae819b033e065c3ea495d872e2d4422583d90c862544a11871d01523194320844f179a17e463e9295201a0d7a4a8c0a9053e190c5a8839712ba1c7436986ff0d6e02a46329397089e3a5c8c28dbf0a4a0d444a881b692bb02a463284bb0c820a7c9cb844f0896102426b85252df2399c7768f5112ba2a7c55c8acb258e180c47349659e1255ea1cbc0a90c86259424c83970d6e1c74b74907509f613f45d4c2c506d10e5e4b28b51015231941f08f4b09321414b028b6522360e5c81b8f591cc612ec0cf81b11dfe3ac404d92c702063bac0bc84d70ede411479d916e92cb02a448b82b712ca18845d48707053655da4b2c3e112c931960b691309753188c3138a9292cb24ec54b8ac10a522b2a088c965022211745d44bcd929241f4857844b09ae5be4828895d159a2b2c54f8ab914d211947a88eed0d365784a0a969e96cb1264af64b518c8602a42029320852f0a5c15085fa92771804a5688e0817f18943118ada815302a405f868f0be624ec599c6eb2bda14924acd5eb0a4924ee05480bf15ce101432193a5035624ec0cf84bb19ce31dc683895919a924ee05f8ae70c8610142f585f312764d2a4b2c463022104a61f481288ea30fa43a8493381de37aa230c39107ce) (q (ReplayFast.packedGroup 6 0x83e10785ae8b57552c2d545d1ad9a0dbc2e8887d21a219fa6aec62d098d350e35584c69a730e8cb074d25911220d442486ab0b4a10ccb1c4d0da01e130c76b4cd7857a24ea33fc67f2b01335620f841d0ad600e2660d01b09863b7a655c69d1ed9275635189d4994b1ad416e88708ccf18d41648666992337dc2118f709903179c2f7866098fb382c80a4c6f8d0e1b025f6cbed1f4d319626c8ec11cf5313e75c80d51c75311e47092811549311682d8369252a4862620cef327ee37ca61fcaa514362a8c51a9535154130f650a836d142530e6115822d1fb130d699189ad1ca6121a619c65f21ad30668ee86c4914f3eb44534bed9ff23dbc8a08e0497d7100491f465d8802551214cd1e10cba0a625f4ccd3291d2f3607c909c978f0a54018947a97771bd438e4ba99cee530a5d2c5e90be219925cace3304f200bca6c4b619e522d8478e4b8d8d720584a254b73adb63eaa5b3c65f0e392cf6081949b0a912cee25f83eb09e90ace30d8f3480070f041df808d2831000615980010e4e1d3400192b683f336d40fc4b31883211f21ddc641212d044608883ba965f0b9c4a640a381ea028a580c69b0d321a7459749518c1e2542498cd7d1dc6357448c89311b5e01245348ac9159a281e53e8421144127962b686cf05ae553483949e38d4a4a124eac2d72ba123ce36788f2937729945598a79084228724d4c37d1ffd26665318a6b075e297a4cac36f14dd1f0630086250f8125860888c40926324c438e901c92633b8c6ae893092b307c44854931923229a448c8931159a2b2c1b78fff06fa466c5638a21129318a430787c0926324647718d31049a18ac6d18acc923340642a18f3092271a1c35f48c99192150c2a2904a91933d342a08f4689fb194c27e48798452365a42ec24d00711ba6273924c8d6f3d442a190568c6308b4831462b8daa440a27ec65901ea2332269c0d722da4aea21ec0ef2cb10bf632982fc878b115c21e43bb97a6115c5fa4357845a089410f8f5684bf0bcc12f8ae285fb19642fd421d8c66114a057c00707e60f9c6d6407f80fe1a3cb7380af00fe0874165c52107890876057807f015208747ae88ab0e12252401d421d815e01fc34284fb0dd6087448c8d24843b01fc34780af03de15d434586851e4e001c0548d231b92160456841f39376278c1d78994815f07cc05784fb00fe0eec2f585e30152087416586bd05fa19949a893a685fb001c02185752e26319432f93eb1b86358c7b48d012e0a055c02e89e125650b2e03f8dc5043b01fc2f984d283e701fc2f98b65015e01fc00380430d1e1a2c2ba8685015207cc1b08f27043a1af438782cb18ca197c292890705fa347c6808f691b86358c14d805d02ae34dc0288d96843b01fc34781f306c215d434586851e4e001c27e84fb0a4a0d5c02b805900b601cc96080152b8a347c69b8d0119a236ac659821d02960f9c5b3435783e643dc0f9807f1ae2149434785770af21a1427d82cb01da319448a8e031bf206dc86588c8859701fc01d80af13ca14ac5ca41f3815e01fc0f9870f10ba00ea0f9c07f0a4a3712057c2cb00fe02a41ab80af03e600ea1abc93105950b368848958859701fc16585f316c90b2e0548ac901522a94580895880ff01fc16691c305950b3603f96e900fe0b2c1ab86e9030e13ec16641f38dd2281a03fc07f06ca07cc54f81f3157213940f982cb091a2cc40f98aca872f1abc1b882d5189d01fe0f9807f05960d5c352871511ca13ec48c435790f20b2a1aac05500b6112a10ac21500710b2e31881f385960d940f942cb85961ba40f9818712c213ecb7482cd96ca345c2f385ef2b161adcb6342cb92c207cc271807f03e631944b082cb0d6e197c32a865b1332241c1668c970dae36fc1b084fb292e58d48f981b7227e0d5c1aa817f0bf63a5c14e8e94859b258403f82cb0cbe07cc32a84fb122e2aa41b0949723e618aa165c07f03e6319427d82cb05ca244c1cb90cf059a5be407d8d26872f26a40f98961122e13ec1b0839723a20dac4ea8aa115464aac55349d593aa14ac7d98abb1472007c50f49a983e60d8427d8961072e2aa4315c62b16e50b2e4b082cb00fd0b367a88ff7070240aa165c4fd09f60b2c16694391ada54a48e34999922607ca4b2c70921ed25860f9896101520d04887496183e624c6884896483e707cca5a81f31262251638491fa926301fc27e84fb12625ba45d4493183e602a45808aa483e725141b381f3128a22ac290893103e6251427d86a50e2a0e5c4b0836f0a562aec50f84f1147125862958a66926307cc4a284fb167a01fc0f989451332185415b84fd09f60b2c166808f1262090c0478931005200ac35289612a4e26a47b3914493331c5435284fb117e24661668918928b07cc43cd15100fd217642e888e8cc70b2c166808e83e707cc054896515be148483e899883e702a403f84fd09f623dc5d4407f83e652d403f863181522b22271c70f21ed02be24c8b3b0d6e41d203fc07f221207ca03fc1f3015e1c24b2881f3015e01fc0f980af2d1a02a455f8529152902be0f980a9015e18c4a5a8aa4815f07cc24c94b50dd22d9423e85ef0e021c1c35b80af128a067c0d981ab10f2138a318c1f3171a18c438786630c2e0da25c6c1f301522c065c68add14de2c04ab38a5896034a044438abf05ba1a6c246852924d2) (ReplayFast.packedGroup 6 0x3c9e190cb193e001c6808db319c658c4639400f8002003c0d88c1c801f002c00081b119fd002e007800b1a01003e67c93d30022001c021857500ba002c9e18dbd1a3e370c0ac82290b022784a38400b835e00060f9800f0002002c00882cb037e001c1d1868f0d1615d43428d350022002c000800f03e625c49e280cb193a3024165c5e306a622ac3848cc3133a0b2c77193c52abe34cc6ca435383360d4c3dc8b670cbe559c61a41f39b8a003e000800b033a477c00781ef0dd61c5459991dd023b3504003857518d2344c5be8d82801f00440058001001e17cc2bd85790a4a3464467807900e611fa007c57b0af214946618d18800300040dc80011b8a002c08e800f1a010476342865f108e06da007c0010af606dc690805d000e0e8c2ba8dbd1966338c6a58dc307e212ac0818cf12e0a26f4b314001823a33d400781ef0bc61a1408e86ef16661a2c005804918321a3c2f581b5258600449d2808d135a0cfc15891a305fe11f421880070746504462f800110aa45546b4400180ba0004645411d801e1a1437586be801f004434786910d0a41c4292400b802233e400793c3023a38bc003857503e6002c07f84f71b7904766f3800fa7c604742dd819d001d16ee0cf811da7c6311408e8cf918be001c0219713036631743998cf718c2468c88b411da7c60472000c04d000e010c3938749000232e208ec11d0b764f4c0da85f5176617ac2f1828d194104765eb80110b7606d408e89f8966715ec24d411d800e15d406081f3023927e62ba857715922b145638c3f14fa188c761954e8b77477c00883d38be61a3c59942b580ba33f40738cee802350242dd8010825b059caba4011997617ac2fa80112abe2ecc1e982b4802314fc62f8011198e04b465d8d79037e5c4c00a93c501962ffc05789f91ae232b427a881b0ef2071c6804d7198be35c26bcc5750af625c40cd92ad278a032c0578c08998f04b48ef87171976331c0df83530f7317d42f193d30f71331e096800707461a3c34585750d0a331c69ac2391bdd331e65d897100224f1406580af033630221a9c3531a6904b609680109977502466385bb802214fc2ba857723be154486593c501962ffc05789f919762abc55885bb1b85331e8ef80110aa214fc6f34c9d9b52001a008d409193a059caba8011193a331c29f8cffa196327c00383a319ea2fc4634817d19b9331e0088c9d035e35f265dc015193e35c264ec0110a7e3274007ccf9000e35e46ba8c69001e32a264ed3d3193a25c40088cf9033a302227bc4f71965302600a80070746360c6548d13198e3a841148c08993b004429f8c45800e35e465493df19b90ac618c82b08023502464e80111b821c6c38b8cf90a7e4f4c0cb81b1219633fc622825d19760a7474c8dbd1a0231cc7f18ce29977327c00a91a3197e35c264fcc9f197535c6003804328e2340267fd0cb002a065c9e98cf9000e010c1d185f50aea178c2bb857b051e33641b48c9f252a48949c8821b1c6932760d6801180225022399ccf9000e33fc67e87331939323e029804d191d33e600383ef07e236c2650d2c3055d004629f8011194233e269acd711a3701dc03a833e99f3001c1d193eb1c5d0d4e3488d7106a6433a650c0110a7e066c6f34011800e0e8c6e093eb18be1c5c29f8043033e06cc67c971318ba33dc8d18c6100a200446508cff1c3e453a008ccf7000e0e8c9f58c5d2e26317c17f801099ef1a2c02c829d176633da008c00707464fac8d1801118c1317ea00940c98bb001c02e8f5b19fe33f4399c00f18b90046028800700861cc439991650f2e080c63680111a36511462f4d338076001c2ba836f133133e60d9800707464fac02185770af6373c67c939127ca31840288ca119fe327470f8e22994315dc2bd939118c2014400380431c4131860038c611a6a34cc0078ca099f306cc19d8cf9251e0da271accbf28e138be0038dbd1b6632cc0078c729c4705548a74e21a80251c26e0c569036215a429f81b3000e37041f880071b8236e465b800f18ed387e00383a322bd32ee67f814f197532fe028804f197d3486141849a99e308b411293d31a41330e03c8073090d229e4538cf1029a32ea453c14b02ae330a1f0c8a707c109b6029804f1dca09b42a38ee6804b00bc012802d04a2354270dc3fd27410d6634483592c9136a61f383f11b51385e86d920503ea00dc1dc43e187c22b22705c0a9002d38261118cb09c0b11cc2af4dfb845e38ba6fbcdf702ae3dfa6fbcf2302a639f26fac4dd1be21a4c68a4df38a8e3ca2593cb271e5d319626c8c649a1f138402d8d0e9be31a1c26e4ded88724aea6f5ceb320aa12ac81d4de7800e32cc67193df1b79378e4fb8480908f211c3624ddd9cc210cc21c8e5a9b5f150478a4c659d8231940a78e6a9b5b36bc6d6904d07e640ca6d7c3f507de0fdc81c4dad87e20fe481a4d9d86e21abc8b893709b2307bc6c84961846a4332088c11112c1365e1fa84f4964f150c2a08f2c96372c6c5934d91849e187473b8ed90bf52c6e29f8b1b24e927de04289f697cb05547374b9d977a115c5f244bd897a2e726b0c1e70c16099a30fc7150c5e187a60ace1f0dd6386a5eec4bf099a3b6a467c05500b6087243ec87d0a6e14d45ee487d97ca14e460a471982e2233a022c6b500890856a8c92f107ae085233fc7192e11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d45484b7d8a6e298c5528a890c4a131cb5d91070d562a8a5b3cb450a6a43ec44488810ace1fec8338455296e0ebc5b38a5913a229ba5a2ca4d13a2298a5a0ca8314ee2d145a04b478a462b845438aa90c1a1b8444487fb0ace1154a5b83af23b22b52348d28f168e148c3488a8514ee265e5418a4906e22d02348cb470a4610342b3845516fa2a9c3488add112e189430187fb106a1934212842b132e0adc1d780b3145209549bb8ad296fb159c30684550a6a10345ac90fb111222043fd9067084a0ebc5b38a59072e29025b3d51d149e2954353919696b32a94526837129ca2d3e34e8a34968f4a3c543852315c22aa428f852323a62b7c306869b0ace1154206848d14ba291498782d51112221c93487fb0f5e2b6c21292cb075e077c5a34b418d3653945244b3386de19f23dec7bd1c012c6e0f3800a96332f7468645938b262a324c3c9872c5d2c3607791fe804b14dc54b400180020092584c00128910a66000829895cf00045c649fd80025a2217ec00105f918ae000862a93f300049c649e38002278a27ec00109f90a5e000829693e7000474849f18002328a4f2c001289527860008f3e93b700047124273800209ca138c00104e1270e0008fae919b000446649bd800236fa4bec00112f9029600080a4933b0004643426b800209aa4bac00125e925c60008d6492b70004ac54953800259024a5c0011aa124d6000910a862f000418b40ad800202b2493c0012afd230e00094f8906f000441b40a78002029a220c0010881229e000930090fb0004a364879800251aa423c001287d200e000947c8f7300049a2473780024a12087c001021d17ee00085fa8d2b000434a47338c1e183457a470d8a6a2e4a377c62928991bae53889fd15b11a4656e86250d1f4dc452d468b951a357453346858276343a33fc391079518ee401846a8be317a42f886608beb18d4b1f45f3806200dc20e88848bd7106483440af8c2e093c05745e3956a14d456045c9957a26fc52845bb90e62d3a2bdc36f14cd15e69858a6c8aef17bc20f8d2b0b5d15d620c930489ef092460143d3aa3a292a1e2c69b2bb61be43568ab086e70924554435396b2437a199c6a113c90c7e20583c485971a4c58c40fd86aa03f215ac70d0cfd097e0598c4e83ef03ec61941f381aa55420f7c63b041d078e0268f0c834f1a7c18f41a38d1236da0c4c03b23b101ee0ac807a823b00fc7c4410d808221e2057c6d712e901fe34f89f080bb08cc664401589420622007c3eb1ba5002e34f89da800f03ec2028d268003003c00089b7000e002c6be400780160004007816d0a9e44c400081a9034a17d42ba85e30af60a4403f81fb000d003e0079408800f256c00383a31a8232a46898c6917e2097c6ac400f801635f4000816b23be155489880010352002c2fa85e305222ccc08e400b801600ec000816d0d0a003c360855b21220732007c00b0d7a003c6e2400b80021a1400586c523be05ac2ae934e801700040d1800b000206ac00383a32e2615d40d38dbd1b8636cc6398cb32e0a108c2558bac801700040d180010d0a1b142f185eb0cca4f4c0d5800b0bea0a3c00381911b7a352c6d993dd19c632cc6398d0b01be33c449384ab2305003e0d580008017069c000c00b00ba02bc00092c11296016402b8575259e46f449a895306e6360a000c00b1afa043400090cb00ba003c0d78199088e017405792af168232fc96791a3114e00540058cf5000e010c1d193eb0e6a1d040038d7518d227cc66e410d8002003c02e8447015e0174967800b237a1a4400383a30bea178c2bb857b27d604340dc8d3b037e25c412e90b51a3e37dc69b801519310436057805d259e002c8de810d03de01240f1829f1bf22c6c6ba41ef821a149434886850d1e15ec2bc8d1920e1078e1998cf4821b0004007805d0016140427f854d03c654ec016810d03760b14ab041e3858a34ea065c54b161a2f6a057c001001601fe35e8d8680bb0004007800b0d7a5c52007cd87001715dc2bc800100765a5c03f80af0196111c35e805d035a002cb89800f032e001c6808db31ac63da46398ce302ae108c13a405d801e15dc2bc800100765a5c065800b2e26001c021807f0d7a078c848931f03de340468f8df71b86017443c86431c161c720f7c1ef11560b420f1c0cb00fe000422386bd001e15dc2bc803b2d2e002cb89853f000e010c1d18d011b6637dc7b486568197000403f86bd001e4e9a03fcdc5001f06c4007403b89f201fa008c3af15a1003e0008685001e1b042a683d2801f067c000800f0a96101403f8eba801f00049e986bd0aee15e4007807f2d2e2ffc0d9801119ee468c00380431a0e36e465b8ce718ee05447c4401197fe000435e85eb0bc619840038043074617d42ba82b5051e2b9c66c80111a4637240e18878802317d42f1828f000e0e8c9f5857516122f1461b89c30b920ebc2c081e30e6e32d2007c0010d7a17ac2f1866127a6001c1d185f30d1e15d42bb85790d0a13e427f88c32d2e3bf428d803b10fa06cc5738cf701da07dc79d914b17dd000600094088017323c14e8c8c8003003c005800127a6059c865812b278a03fc0658bff193a327c00a8dbd1a3e370c6688dab123e1d94a10400f8002002c0d881af27a640148ef811d0476197ca97400b8002002c0cb8d7d00020664005c0010016) (ReplayFast.packedGroup 6 0x5a48ec49d0ac521768e489e4907f043ca7447cb8c1e4834a7a82628cdf015c8e744fba8b63ba427d84e08bef221c40788890ff64644246860d0d360ebc93b90b918fe52dc94984af04520fdc33744538c1a1a6c16b8675107d11261d1945b084a10242299119089106264b286a50e1229a42fb83671476288438684f1158a48840c4968d0a422ab4547853315711c361b587048bef1c24b2d8f428bdb2eeca7042278842089a2f2c3670091113e15e8a1684eb09d41b2807d089d0856a8c805b0429113e53e852f14f109d652f844f14f21ab42f285ed1646438444b88350d4a17dc62c82748bef179453c844f0bda2c8c35286ad21c2226c39688930f86225c41a87a31272089c13acae306ce25cc03e8b1d0a4e2c7a113c6250c0a090c48782bd10be2dec1c3864d0716089c1fb815704e917b62f288ab0a46148458f852b163917962278a790d4a19f435682d70bda176c2498bab0a4225cc4558aed0bca2ec4a808bac8bdb19f435286a1175a17944b985351755179657689112ae21f2c5d7444f86e20dbc52f95c714910f7e1b2807c84ff1c6c8f9894d04fe47621eac36f177d0f165ce846308ba2e8a162c371142509465828017160d07be128885c82fb511c80840cd87aa4a3c06640ed8a6a28da066c53f0dd6084c2a6854b09f213fc28083d50a3e21cc16284e5130e18040668aa90d36305c36e8887101e12bc25983a31a12362c0a8819f036633a463c918f02f903362fb85ed0bca1a0c6dd85932d763e7c22784490d36369c07680cd078658946aa808f1112191c0f790831092219c3868b4a858b21cc17f86d9130e18041e28aa90d361b74440882307be1aec67589e501a60b1476f8f33282a383c54343df89ca2a1c55b924d123a2b521e2c873078a33ac98585930c82033449b42c586d2067c0d9825d058a37f41ef8ea929da38f21e2c3c5188e22044f691e720ce438416286ad13750f1636c836903660b142c99163124a023c1b581ef07890f5628f86eb042613e41ea801709ca1b244cb8b4115862a1c55b8aa9249a43ec246869b15aa221c3d78a45065e0b5494f82f72a822b6a5a0c3d92d75265e4128a5c87ab1bac109851f09f2261c27983d4930f2afc4c38ade87ab0f5455f49878a6a2aca412ca510a6a293a1e2c3c52d751bae375850109fe152c38d86630cd116d691f894c8b27529c2da85928e1b219c29a8ab08dd71c6c345c49d0ace11ec23c8ceb0d8d127610994b50a4612745708523093a084c345871b004a11cc2b3468b893a147c2918ac089b7337cb5a8038893b084c38d851f093a136c345468f8cf6199a345cac30d1e159c239868a8d1f1abc52844db893a084c38d91490a3e159c239847906fa19ec34784db0a6e2a445258c8514c11a3e23c84730e36529c1e986bf121a37c4363816128a119ee46191e12279136e8f9890b07721b1c01b849a893b084c38d851f0ace11cc23d84790cf618d424e861706c2538c164950325ba261a24ec4db093a1a3c35f81ef0d8e23ec6f885928d1f12741e985928cf7084c38d856708f211ec239851f0cf61afc0f786c711f637c42da467b87a616d638694a687a747349c983d289b7184c8f99545126912a61b88a50893b2efc5a88c0488eb1a9c30d961e87b31a6c60d421384261c448fd821287ab2a542998ab287a743d41fe94a922224732109c5230a3e084c56082130a3e2afc1e982130a3e189430083d507b2299c1b789d10db629449858abc87b319b434d84c717010f56312851f153a29ec87d888120ce4dc49478a5087a7084c28f8ac28427147c29184750aa212a42da8213154e123456e8a710c4a14d455a836f004a0f541ec8ad90dd61aac1e9889287ab0dbc246868f14b6224c35783d393aa290a109c67b0a6a084c5a08a8314be29e4312853714ea0f6454086ab2899084e33d85350d36474c29f860d0a6e084c5378a95156627441b78a590db60f6456b4213a1f6220483385370c1a14d434d82132616189487d888910921fec8c88881110e5a7c0b885370a6a279c1e9849d14da2a4c2108a250d22265c682882507aa136a4cbd5a103be07c493b8ace904b00e4687810b18d51a4606080cf1ec51276312880f1b261834206869b091a15bc35594a510e2513404e81d3021205dcb3c876f074a206c25784b72cea055427a43d394ca350c55842138d220f4ca8e875b0db6295c9bc92430426127233dc537168a298c5528a890c4a131cb5d86ab07b22a8a2dac5230a3e12a433d8aa723a62b743128535156a4a3c246868f14b6225429b87b7152e290c351929f2dba16d456c467b8952147c29191d30cf620949478996904b20945208397251e2962412d0fb1102221cb4f81710a6e183420685350d361234412928f21f6220483383d30d2254748948a56904b419c2b786ab21fa5294438836b047e5692348d51d149d19ee9478b5887b318e4921937907b219ec24ec49d19bd12a61b984758a3e148c3488b4708ea2a1429f8aa7091a2b7453886250c0610842548a7106de290c35182d70bb61aac9858ad8895329c41b7837d0d1e296c79c90291b32225c44986af05ba05643fd88252a4a554c25493d7252511d623a8b4114ee1a6c29a8a8314be29e4300853706de1b6c53a9107150111d65b38b7d21f622243fd856708aa52dc1d785370d8e1afc19e833b0d4e)) (q (ReplayFast.packedGroup 6 0x2a7c34d86f9137e2b1a0fccacd15960f6454f41ad82e2061caa98ab8826707e424d40a58226495a014c0291caa06ac73340299caa326c71d80a500524b0471340a580ee3ae40718e2d002609f4052402980ae38ac080803f029600a417f812f02661d92014c0291a36393a099c0571c56052402d8e5d00b2390c7048e688053016402b8e2b1272133c01481330992389a099c1331ba200f402d8e5d035a097c18383ed1cd10c1e267805900ae390c715814d060e041c71881971ca906b60d28e66826706b472a4029805201dc2758e3f03ea04cc1418e54826701dc01484eb1c7e07d4267805900ae24e472182211c56053402d8e5d1ba200f49608e2702661d9472a82770026037c6588e6889d70bcc7138e550362399a267c05b1cba015c2668e2a89934a94099430784420c1c603410d8722010c029822900e21f34b328463021902f6028921280273f4400984c880d703c4ae240139f56004c4598ef680273eac05e8013099e3f42009c97f1c0202540b8806b1f9a1a2c749810312a63b3c275801307ca10141ff8fcb1f863ed4a3987410e7a1d8c3a4876b025e50bc0bb85891c91004e0358fcd00261bac75d44eb9f4a3a4c0818e01012a1a2c275803d12a63b3c2e5897f1f76240ca1d83ab12461dbc0bc83af02e23ed47e58ae300d63f3400986eb0a0626b48f98ac50a4e2aba491c04f02061d5c3b187350a920cc409749038e82240c3b1892292a73a4c4bf817100d63f340e080131aaa058c4a98fa5132e2b8e275817100d63f3420283ff1f963f4c7e18fb520c21d024a9c1630d7621744a984d512e9265e281803b036925fe0358fcd0806004c3758e1c9207392c3a046eb80d63f3401d8faa89d701ac7e680131aaa13aa2e5c06b1f9a004c6aa85cb09d7039406e80d71f963804724840509d5172e7e884cf00d63f3434580131aaa3a4c01f810310fe43043a987590ed625fc2a28e491f96015407784052972110c7e184eb1c0202540bc852712064bb404781631d9d13ae27593a48b130db47d886eb1fa513b60859498817b06cc7e8406b80d612ec2618ecf288212fc7e1854309ca070405e8e0115da3bdcb6b8f191fa102f62a1868b00d612ec25f8fc3017a071c3bb875509863b3ca208e9309ca172c77b899710fd02f607280d71f962f1c724406b8a861a2c0358fc307d601ec27a80e501ba035c40b8fcb1c0239243f584ed25ba3eec218876680d7150c7e8868b0382208405e8ecf00d63bdc0cf858880d7133c74984e502062bb47008ae300d603948c08fcb09da5a02571c4e5099e3a4c0818ae295db3a4c08180dd15c743044cbd45b2d0102f605e8ae290431da43af88210eea265c27a4ae390da3a4a4b5c3071245059e0b3884e9247052c95f4903843632c47e947bd80a6010c1f3947089db004c81793af0c6613b23bec6c320d652aa009cfd1002613265768f1a88db08bc65840138a7e1a2c2368ef7033a3804491846d1dee070428f80131d9e5a4c264928f21f1132602b8163251e1272236c68b0a7e11b49eb84c888db11b474984cf83623eaa236c25d099e1a2c291853f08d9133e06e80d71c024b0c724446d88da132670081b31f5511b60e387750ed6040c08f825d02e207040598095036a05dc1a0836880272c047e880131f96152c7e684c31e36052c29f80bd1d2604047db875f0eea071c035892c817b06640d787bd1ded004e0098fd1035e38040098b011e3603940a58fd10a7e071c3bb916508da51147dd945b1f8625ac05e446d9fa2025405ec1991ded004e5808f1b01ca3f440a5853f1aa6353c7498101099238040e390c10eea1ddc3bd87490ebe45943aa87dd10124f2ca0389ff09160bfc35a82d52d0e1a8c3c18863101a2c5c7248055093a139425783ef08463d3ca2280bd0efa11b400986051206568a264ce9302022c0478d80e50a7e354c6a78b411f9a2c7ca7793950eea515c4b5941521821d2426484cf1f860b5435183ff0f0620342578f4f04360cc47d2816f22ee2b8a58fcb1f1fa12d06580845509ca159a58fc19d1ded2c067e88aed83563eaa571cded1c91248e4918e488dd7088c1538f8e8d17055c0a581511f4a3b3c7498667821653a22e5c19d1fa116268f3955f16e513b620095451aaa03d420088c3119a184ca6e44eba3c2230c96140018c2e00021e9c2812676337c88f42cf8a8a150c7f6427f85da05fc90d402b8c26242c8f986a70e3645248ec91db28d209fc8db802b19ca0b3c91b43d189f21c6c8cb84eb0d8e05ac1e885890976190c29f8df111f20f4c86586690abe36b490c82ff063a06a40d58667271231f4805868b0dd608a42e5884b10721e3c40e8c6d1f263a2425584ec8dd732447b9468b98fa3f742c08c9087a713e438d86c709d605ac1e944eb89f21c6c8cb868709d61a2c2b143d195c613e438d91970d0e13ac36383d10dd619a423c847b19d62472375c3d109f21c6c8cb868709d61b1c11d8aed02c234bc3754aed8e36465c34384f909b91bae375856887a313e438d91970d0e13ac3638aed01ee05ac11d8d2f011e3204b6283d114f614dc53a4aed89f21c6c363816b0cd20f4e23c847308f6334c337890d07a50f461e896b887a733ac1e94ae38e262a1a4f6c60d16021b724f2c03b0d89265e03581c6930f426c0eb94609273390c1838e2a926f1ee439f492589f2) (q (ReplayFast.packedGroup 6 0x8c6a445d580462f7a2d8c0231a8d16160118d4483b7008c0ed456b804633ea2abc0231a79005601180148317008c0c544e1804634c2242c0231a5d11360118d268897008c68e425b8046096a1aac0231a310d360118d16813f008c682408f804633b203cc02319d501de0118ce080eb008c43240738046337a02dc023110900e6011803880b3008c04740578a8a3f1202ac0472d1a296a023c6010c7a1b4c27981970e0e0dac02386e1111a1cb48948a4f00aa149cab68a51142610641dd8a4d14921ba452a405589e6065c300863d0e0e0de452386e11102120c443880f11121fec1b585270a8615145288a4d0d364aa402a834d247a2cf404a809f0856292202ac23f0486249c509861b2d962952023c6d309e6065c0238a13057a295c311893b08c62922023ca570c02292423188e111121fec41a899f205a0eec6da840926b100a62c28f12804f17fcb524023808e235402a8355004e016401480470a7e008c02d805709c215642a58f031ea245f477640598aae19ba023c5d50a72011c22685d4808f009c011851f2b3e232a013c1970046011c03a8355269e1754013852b11b9009e03a80270a4204ac4d081b8808f23fc02c85d500b622bc34e88b706e2539447b804711de427c463405980b2008c94a88be80b30d5402c85d5115e1a7416b88ef0d5658a202cc07300b6016403c85b1008e18e424240238baa1bdc039805900aa01dc011836b06e20dbc2b588b7117e0aacaae82d08047175437b807500e601dc03c87a911ba061c22587d500460df2225c35500e601e428f850f089611fa3eac05b00aa015c77090231cae133421d88d520fa232a3d4c5d50f521ee629581968f53016c02b87a9299223523d4c5350bab17543d44763ac26218a2eac5d50e221c3c66183548bab17543d48355296a01cc03c84f30901133e28f84ce8993182426445d586aa01cc03c87a9215e11fa2c1c28d03663a72225c07300f2233c243435590b6231c1aa87630b061ee447b844b0baa232a225c7d500b601542258f3b13711f5628f87d511b91ee63b191fa8ad701d4039807700f250f42b58e65126a0dbc45f45838ec6016c02a844b1e7652d44dc8583136614ac29787b88b0752d44dc83d10b05237e01d86be91672184b1d48998dfa218462c47638ec61c4442dc05500b6112c465885b032e2374b74852d11a9216e29481968ec71d8c48347d58a6e1f523b1c85b0faa016c02b8763299214dc4e6476390b614d43b1485b8faa216c44c853113b92266b7485310a5a273242dc7d510b627ac4e796e90a72272242dc7d511ba016c02a851f1bb91f5602a805b0896232a3dcc9af2dd226c23d4c07500e601dc03c943c8ec709244e3431b86361ee490e47498832144c0c996a28dd72b0c2908ae08dcb1834b2686e48aef189cb1e443f8aee10fa345c70924fd172e24c86d5129916261b691988b0b15146d744eb892e598a271c6a32981133eb2e851685db022c17644c9891a103491543d984261582183c3ed0b4626d41e540b1814e02c2176c1b9037a09f607881cc84bf0db453742018e121c120cdc715009218548ec8591226e00ec19e8502832f065c534819b04022b2402488ab0c3e0d9c2908ac71476288454f818914fa2ae416b86a304861f545664201833608040c48acc840308040cd86a5032e29a4471836f0c4a437c44b889311361e8c41a87c30e5a089c5108973153e2ae424689d51475089e312836f044e43ba100c201159a066c3558ac70c3e2b240cb8a69140e066c1008acd0d562b1c3578a530d5a2ab43528973220e5762100c189033506b6384870c83372b2c54f869b032e29a40cd81ad14424494ab38a52835b09740cd819714d228ec16b8acb153e1a6cab38a5306da0cbcb3387b50fa2422c1c380e3035a2b1c2b786b3234a0c44100814b038e1dec3d482c30c0248c4655848b28ad06b60cb8a69159628ec54f819b2ace294c197836d0d36599c3e88387211606b456481f98e1e545a0d6c0e31476294c197819714d20b5c5658a9f0d36238c46f86012d420afc444888723221ebc96582f903be048ca9e9471158a0eb42e085848337065c5348a3b05ae2b2c54f869b159a4b54af094df14a61aac9858ac6832f065c4b2819b09c62b220cbca9f159a07e4564819714fa097c0d6882b11325474ae38a5284bf239456681f91592065c42d8ab906ca1a9429a8aad2676345451d82ed05ca294ca7f8a212bb2187466f899c83f32a7c0258acb03f21a6c13e8a7d21f6220483388870f5e484456688e514a64dc412f862d015e2a3a13ec6d903f2061c55c817100922b2c54f969f14f907e65658a9f0d360d8451081f9159a065c5649299110e22043d7882304be06b453e425f944228ec13e890b158a079c12f427d9476077c12fd2cb252a294a0fcc361144228ec5658a9f0d361b2494c88870f5e07e452982d5065e4b2c64981df158a54f4353890b158e2b242b786b3253e5554858867509122ab41b58ab913e65b620fccacb06c2288454f92991102208c1bb929502e2061c55c956f28462a3a0cdc19722122b320cbc6f703f2294c17286251596190c54f869b11c6237c38e825f06d64a245109211137e4a5494794af270248340cd8a3b158e05c40c88197030e0fdc2df888122ea2ae44b68eb51046554c091954284bf1bdc0fc8a531596) (ReplayFast.packedGroup 6 0x221c46c840d00ce150422a83f509ca038401e86090ada1b3403081fd20ee0ad45078241229a1dc42de42b5856a488a0fed0b91086204c63d883b1046554c24686a10a7a2364206806707ea038401e93f70e821cd4505892f0bca5af45074061948a42e4421881318fe048463d883b1046554c04a83af091a236420686a100ce15041fa80e1007a18242b686cd00c209043b881fd27ee1d043a3880b08d610dc219817710ae1e04122872483fb1b342b6848d081a0ebc3048c7b148a1a8403390b91076210c46c83f50a82204c4119553012a31fc090806104821dc40f2821b0fd2221c22a857d04ba41dc0fe85bd0bda215c31084fb1ef6148c625871b1ef913ee2d58bf709f62fd22f6d5530bb7090c0bb45bd9046554c20686cd0b790906070803d10121d0c23580b7086e10cc42b87810482006a2dec43702ee090c42b453d891a0ebc63f8155095d13ee15a86150cc113ae12182d7075e177c7b3884110760dfcaf244b9891a090c16b834f0f9220ac284441bab42084489f82ae86cf25945548a9d0a560d9a1e9caa3137e29321b3c3df153d03b60768a38847b1ee455d4047a3f61c2453882a114d247ec38783670c1a1b24150863f2ace1c1c1b583d314ca29bc45e80472252118c536856f0c461acc20d8a67145e4a3449d869d26220cbc16a90b3110e0b0415f823d24d216f433a84ea883729b4ab38047086218fc383836b0dee141429e88310c4622e445e8a2f12764c4485982c1057e070c72643d3897229bc530862714c61a6c37294af074626646da8a1486cf0d74296835d0a4e47ec3878a6f06ba12ec31f86d3002e298c5338a610d36139c9269423083229ac1b586a7212e2854858832d0d890d760cb82a18e2247ea149d1071dc5030634f91e3095d01f603a81b480e701cc1b388dc80e70d9c03e841b04fe0d9c060933b052601cc93d42938836555c48b40c188360d9c36888e52aae0304ae386430bda06746c882b70c4a065c2958a7b02232944629963a81830d9c71488e50c86106c32585ed09f6093caab83670c3a1b4414981df218a0304924835d02e206746c882970542102408883d30dd6118c54343d3977e118c6134111849e0d740b885af0c9a2a747838bbf185a176c61740c189f6106c149800311ca190c32585ed0dce09fc1b386d105d64bf4b24808d010a08dc2438d910d8a03040d4931f00720e6c0888e1085272394321864b083617b4127955706ce1874a818293033a09fc1e989168dd72a7c61d8c71179119365548a8718e22b5227dc41b2192148caab8917083609fc93d807303e2436a20dc36711ba106c27d864b8a460dcca7044fb89f6106c47286430db21bac2f644fb88360d9c46e8aa906ce237420d8a4506ce237427d841b1e0e187412588e50f5219345bb8b9b0c06118c47f807f0de61f4c40882b70c951ea627d83670c3a237420d87a9150e1bcc56a47a986ce106c714871711ba13ec0cb8a87056e092c47283670c3a180c29487a901660a4c0ef807f15a91ea62318603081a10ac29387f70ffa120c434963b0bb2188c89188a116b62da48948b528de7092c93e828d0166077c63a44fb86ce38a438b819706ce237420d8a8706ce237420d84fb0a522a6227dc7a906ce237420d8a4506ce38a493d86f311ca118c301840d0c3a1bd446e85050c861b4435190db03be07c403987cf0166536c0d4842b1c221fe4196897d0f5e4b8490284fb17091f3e1b388e508c6180c206861d11ba49f415b92050746516c21292390ffa21a405f963a8f530d9c46e841b15511bce32e9204821f043c45381b48c97118c2648c7f0a86192a326c3670c3a23745c18b9704921bca2edc5b700cd119641a87fb0c0610ac491864c884f002440c441b91de24c448e8a7b04962a741b3861d1c521c5c47286250c06106c2318465112e1fec41a88ff2c760adc93e80b3211a109c21583a3081236d493d8be288cb5b4c37b836f21fa325c5288ee3220e2af220dc24b153a0d9c71487170d4a1bdc59a836f0cfa304c20d846516ba176c3d4889721fa308c88389168f532a7447283670c3a23fc8558c208bb71024205927b17c1119654e88e506ce1874a8e8915112e23fc610441b953a0dbc33e8c1305ae1a8c47286250da2119422c8be124f6106c20b85db16ba0cbc57c8b251b3a1f3cac345dba20e1ea461184890d56176a498c8ef123a299a491c0b3056e49f248ec3671c521c5c3dc49158c4a5b4c86988970bba42aa472c36700fa2392483c29b0519239647281969207343c77142cf859e3c842a08f1e91cb179447248ff875e46443fd9277210a109a47bc09f129917b61b3861d0bd923964728abf11df1a944b948e586ce23744ae48e3a6162b5a46ec7091c512356087812a919f057c9a748cb86f6467244cc62511311c0e23190aa8de318fc1bd87028c5f1c24378420f8c5e083a09ac14b22d204d22a8c16310b515362a885550a9a008a1ecc2dd0691008e01183d887a7008c1e948c7804624720f7c02303dd136e01184da893b008c24e42138046084a066c023019902be01180ae8be7008c2f940078046001a45fc0231be922de01190ba915f008c49846638046198a165c023059522160118e028ca3008c32848658046274a42dc02319791f5601189148f53008c4b846e98046356a337c023129518f60118d4c8bff)))) (q (q (ReplayFast.packedGroup 6 0x7842bf804105ae0974350857d0ada1b34082815b0f06125424b85070412103416b89ed069e222412387fb0e4a1094216874101c202da0adc9c5081a208c282867703fa27b4284888902e605d43fd8425085a0fdc070815b27ed041606089c5148a0184033800b150e1034411858103c215fc02082d704ba1a842be856d0d9a141424981fd0f0627b4265850911121dfc0b981750ff61c94212842d0e8203849fb40c1948a0184033800b150e1034411858103c215fc02082d704ba1a842be856d0d9a1234aa9878302e605d40608105099613043bf84c9095e204440787fb110e4a4c4f680e127ee283c9a9410581822914030806700162a1c411955302ea05cc16b86a10ada1b342468783081a16040f0857f008209742be8105099212bc1fb8811101e1fec443929313da03849fb8a0f02b71d043eb87250efe10cc2cf83cc820b0184005857f0b022a1c060840d0afa041421287fb111227b4570410580c20fe4522800b03ca010416b86a1020a048c29e815b102a1ecc17c41058a8213d440b87db0a76116c22c9479141627a41e889ca818301cc033400b950e0754411800b048a091c2ee85d3148a0b5c033825d0d4215f406089c5138208244f68889110e46443d7858b05f60bdc1d381530036041408185088037006c9fe40c18ada1b3424683af00fe31c493b8c750f06030442184c10ffa204c212853d01c2109c6cb42098a0a07f2005c57d0a0a002c2468a770412220413342098016123453b8609081a27044e28497092a291416b80610d4215f42b686cd0a0a120c42b81fd247a1b741a7888702ea1ebc64182fb045e054c09387530f1e1c7c39c859d06020822005ca4505ae1a842b686cd03aa002c3c141d580ce15f4282883b1102075493b826793da07f20eac6e300e62f52005ca8700c215f42b686cd0a0a103430488570b3607540fe83af00fe49dc63a800b10860fe426087fd084a038432284370c7507f60fe8c1083ab1824366856d081a215c3108a4510460b5c350857d13da14246cd8889110e05cc0ba91910f5e49dc2c582fb05ee271460683a702a6049c2d7875303fe075438f40b585b61ce2033c061148a1a842be856d0d9a019c1a1848d016a269c4d18af516ee182c0f382d704860a8c18291d72d6e099c11682d903e602e4091874105f6302c3c987b10f5a05cc8c884830f06162c9aa83a90e4a1ce418582da860b0b5c0f3848d0d421e843ce87a30f5e23cc241888905ee4d54196830520ee2d345ea91370e2a09245e98bc90b6e228216cc24305ae079c305848d0d421cd439387410f1e0ad409082d904ce1e843ce87e90f5e23cc24182f7069e4d540ba830505b6162c39d83a90e3d0b6e2d0820885b307cc05c42b584860b5c0f3860b0d42302c6cf817501710a8e24683f907e603020f9c095082a12e205ac57d00ce0d0c2468061148a1a842b686cd081a18241d781f30a7e28ac0f3801f0bbe31d4005883b108600f405a84e50ffa204c212853d08aa0a8c16d82d908aa261415a82430c8a215a16dc5c305690b662ef8843102631fc09086a10a7a182420683af0ffa109424681e700160fe463a80b518e2025401e883b0ada4cb4038876b101616f423586470bb63d9a151cba1141e0b5c1998841098241b20fdc0090e6107ce0fd8b0b03e614a457b82a30a0a2bf2151c6a522522c3c2db8b1100921c5446f41fb8c12079c03f84eb172d019e0338a8683e72bec5898caf1615069e30486dd2d3e222444381710ff6203c0d34067955201845228067125624bc1208b1303e624bc49583af0c121034350857d2aa631c479b8829104e07941fc87fb101e10b4212853d01c21cc48b280b7012e012c5ab898283e7019c5228061125624bc1208b1306ca18242be8171267607ec0f9807f13ae3dd20f9c92b125e09045898365075e1234304840d0d4215f42b686cd03e610b43fc880f18fe12bc17884bd15fe23e445190071c0e2c2c0d485431e5507ce0b8892b125e09045898365075e182420686a10afa15b436680b30546132421284e50ff2203c63f811f05e206d40de84bd0a462bfc58588bf11f214a45ec81f31ca10a8e04a81e506821a841fb80e1016e1d0439e87350ed60cdc091853d102a1ecc17c82db02ed09061d78609081a1a8436e969f1112221c8c887fb101e49dc21694b70a7a079404a83f701c245fa033c3af0c12103452286a10afa007c0f385df00fe31c463a8843108a05c405987fd10261ecc2128c7f2596047c033929516d9019e1b2933b037a07ec2918c9116c60a8c4f14061950e018452286a10ada1b342068aa9091a10a41d78c7b2172019c46c883b1086118c41188132aa631fc04a81212d7a090425f84c10f021e0c16b82d92cf227a450783df130909065548a45048201821b3c2030f2e2552120c48d11b21a84206806708c60fd485c8843102614f422c84f52b1a205a030ca450d42018453b8609048230445fc86dd11124644a8781df14ee1b7444487fb181e2bec164824b0c6a583405996d508aa530a120c0610afa14140fec36700e60d0a030ca87091a2914350856d0d9a10341d7860918f642e446c80671076210c1fa85411046204caa98c7f0a7a0254090806113d2090440e877109ea13045e8817680c3291485c8843102631fc0908c7b1076208caa98095075e1234350853d0fd2) (ReplayFast.packedGroup 6 0x13425d8cf31ae635dc2a383f501ca35dc03d8cf2809b01b4644804d00de0a1c653803f056a33cc6b980411aee151c07282051aae017c99a94c51b0101b615a8cf3040a355c14f806c80830ad467982051aae35cc2018d8102c60394037805f0ae615c411783f70082344411b80591bb603cc6448c67009a00f4996809303c21c7c07f8140808308bc037804103c207a41438cdb194e05960b281ec856b08146ab806f0ade15b415a8d77080601dc0f28d811bf608dc6948d1102260a1c65382f3264d044e020856f0ada044c0f084df0fe50ad607b815f040a355c6b985730ade0ad48c380591a52086c6c082092606212a15ac3f502be01bc2b8856f07f636046b7820910961fac1e584bb02850816037823b124101be1028d29020a01ba103c40101f623ea037c06f1aee081c151c3f91b01081e17f85730ade081469482070ada1e6441782798b8e3602133c3f102b507b62b9856d05e607b2120c2091b0108ce06e8c66841315bc2b6822f07f2171a102c3231ace0c746ab806f1aee0bfc02f856f0ada360411783f90b8e213441787e10fba1efc19c838106fe33cc69f90cb02be03dc1198ca700b20bcc688823104f2319c0ad8d6b07f610046b78d7300a625520adc5710ada12ac1da406f82b60814694831d00dd0816082815b8412081417f85730ade056c69482070f1e0144865844519e6329c01f816300be54cc01a81b928d235ac10a8d7301ca0fbc3934215880a4bea104c20505fe15cc2b7815b1a52081c3cc87f5219615c425d84d71ade52241e78d73086210ec64492dd161a06d2102c2ff0ae615bc0ad8d29040e1e643fa820502263602102c2ff0ae615bc0ad8d29040e1e4402890cb194e00fc2b889a519b6040c0fec723012a319c0f9c1a91af5056e18e83231aae359c0ad8cf303e6269466d81630ae215bc1bf8d3f1b0a03dc119855b1ada216c5ec8d6f1ae61d4464441f382b633cc1918d67063a355c8658ca7007e017c2b8856f0976135c6b7805303e635ac1f383cb0fd61c9c0698d7b0a9e57120f9c40303ca0dfc69f41e5846601da0f0c4d71ade014c02f811307da51da0adc3231ace0c741c08d56829b03940718d731a7e08cc42d41138ae215bc25d84d71ade0fb41e5410584463602037cd57045e3602036c3811acd019607288ba80bf017c679814b198a054465381570cce355a02fc11300be02946628149031a329a02fc11300be355c0a9814d194e49ac662405f99b607846538149198a05546bb810300ca017c03681470ae615c4037884b0f1e1c7c04d8c89020a056c694406f9b0201bc036856f0ada171a089c1131aee05540f24113822633140a481e5994e07860d28d7a83ab02540d3c1a118cd05d60c68cda82270bfc032805f00da15cc2b8856f02ea32240d380ff0226042c66d8ca70136054c3918d570f220c741038d28834f0bfc037806d0ae615c42b79385267a12ec6b783cb0fe61e5c10381a682eb01bc03685710ade03ac0ba9385267a12ec6b783cb0fe61e5c0ad81a79a520c746ab90cb02a6329a0bac06f00da051c2b985710ade00d4016813b02160344653843102a6355c18e8d29040a1e643fa83c91ade0ffc5f4415b8ae615bc102410581d608d418e933f1ada4e444b085ac81831c24875862f1c165bda05bc33703860e2205ac4f9004500160728433000902be164824b2c19025e52281e71455020694a817111cd019e061824305ae12342b686cd05720aec033884101020eb41d487b10f5a0b643d184830f06048c6b091ab069e0ad40f981730e821e4c05a872480cf0aec15c80c30c160dfc19b935505b21f1c1d6949e80c30dfc131404586da0cbc8b3400b9552019c05b8a8700161034039824f06c20114aa9817124360b940ba807315c101161d78829012e1fec8fa8a010c2e312a005c067016e09fc1b0824f00e62a1c20680610afa002c172921b02e2060caa98829012e47d45fb8617042a169c625400b815e29142468a870d420ebc0308067016e030425b81211b4201cc304840d001615b4366815b02ea2fdc0828b6d0c7244a416a85ad183e0f0c9bf80450d6a20ec3fb88270f3649dc94995530726078404a967882eb019c05b8a87148a123404b955302e2486c16986890d420ebc03080c1095e13946d083610afa572c35f8caf12d2315c99184c10782069c2fb90070aaa27a20adca450d422a1c0308067016e03046d0807304ba31245018240815f12345438a450d420ebc0308067016e030425b8361049e01cc206856d0d9a16dc057815b232247d493b861705e2312c33a88872489056e350857d0ada22243cd89ed05aa2db2057c0610b6e019c05b836100e62a1c8b986b3012e2d4c5b5955302e202ba060c361049e01cc1d78609081a1234350856d0d9a2044406880f23221fec8fa8823110e49dc94985e10c2e554c0ef80b302e20a2c90d906f05a60b943c1829b0b5e03042db86b316d5030687d8c48816f2a1c522806700e6002c5d08061130209744c28240812f15f4415888b13d9002e0338061148a1a84005857f0182220404b80730dba2f5204bc0c1110220343fb80610016160452281e50afe010416b806704ba1a842be840d13da082424692930a7a12bc21280e107f20414398916527ee02dc04b882c820b01cc50740c181822714522806100ce002c54384830b02)) (q (ReplayFast.packedGroup 6 0x35ac026800f27e600d4a9d400f809a001c6b58041198a35dc0428d7b072a35bc1f5800f034a1fd46798769141a01a2026cd73009a33cc07280071ad60104662805f0ae215140e387750fd63bbc036404d800e35ac0268d77080635cc0208cc5009e017c2b9857102da017466d810703e6319c01e80e1012a1c8c0378c8901d6016410d873107d201b2037c041198a041c037405d800e35ac0208cc500ba1334036405d808233140038d6b031a329c6b9806d0ae215bc094404d809a33cc6b9805d194e0104662807b020e05d203dcd73009a33cc02e8ca7010a01ec0c681d519b5021602084c3198901ee0208cc5009e15cc2b886710ec21c8c01e81a680df036c0038d6b00823314027805f0ae615c4391806f0ec210c421a81311ade12ec919406f8ae615c4904405d80822424662404d9ae6151c07283f5000e35ac0208cc500be071c3ba87eb00da003e2b8856f098a0f2a003c5710ada001c02e8d7707e2099c1d98ca7009a01746bb80071af6099c6538041198a15bc0cc8cdb020e0694679806f1ade003c29f849d05fe06bc119941480df508422880f6801f003c003805d1aee099c65385711af60104662819919b6041c021804f0ae6246c70d8c8918ce026c3918c50801f001c02e8d7704ce329c6bd81a519e60104662819919b6041c2b78431001e35bc48d8c8909862fca02ec05d1ae610140378cf302da03e42ac94bd0a0635ec0248193019501be0378d570d7a3612037c05d1ae60e140378d3e80bb15c42b6800707de0ecc2118c671af601740d48cf280bb360407285710ada001c1f783b30846319c0218041198a013c02f856f2922088c11682291a5234fc02e8d1080df111c6c240698332336a026cd730846319c0d78d7a800f01ec0268cf30fbe1d7c0208cc500de35dc0348ca702d2024c07180e5029a021469f8d731a52336c003896b1aad024e02187cd00823314027805f00e2024c0828d3e81270104662804f00be1f340218071043601bc6bb8069194e05a43ee885b1ae6024c6448d810b72044a049c06f1aee01a465381690fc61d043ef87eb0086024c6b780d901e6234463340938ae215bc0a1406980861f340378d770fbe1d7c3f58041198a013c02f85730ae215bc080871f00d201c409b8105191234fc0498c6701e604f46ab8007089a35cc1ff8d6f028710d41e4413d8082331411083031a520a6c6b34069809a33cc3f3878d00d2038c06e80e51a7e319c6b980071aae07b45ca8d10826f0104662804f00be01c40828d3f026e0a7c6b3413780823314a03830902270a746944105845a3602037c04d19e61f343ae8041198a01bc6538101095653aa07bc4c508c1021606e819518cd01be3ef804d19e601bc66d81991af501be3af8041026e3312026c7df008601bc0428d7709560134653408580f61f8c3a087cd00860104662804f00be02146b9811301a603dc07580f100e234fc6448c67020a0894a138d291a2209741184113810a35cc0b6807b0fbe1fac0218041198a0364a198d6e81b31f343f38041198a013c02f856f0ada35b410d807109be3602042c16d0fce01ec3f0856f0ada03e42028059043609e203dc3f31b0101be3e6875d0082331403792ff194d01be3ef8043009b0104662804f0ae615c40d0818d18ce336c04a81070e3d0106037816500de01340528cdb020601046b5805f0ade4a9c25d807b0fda11846b784d71aee12ac98d826680f701bc02680a519b6040c0208d6b008615cc2b887dd04ce35dc26b8d6f00a607f2026ccf3008235ac037805f0ade49ac026807b1aee503c92f84d7097635bc1f3867f032e1fac0dc87750a9601946b9407b809a01bc9358ca7008235ac02f83f10956056c3ee87cd10321d74277887f09760512026c04d0a8635da026c06f189a044c39f4041809a35cc03d80410a8a33ca020cd8100de4a9c03d926b194e00fc0208d3f009a35cc073822d03c215046bb407b809a35cc0208d3f0ade15b403d88391b0208b41fb86470b8901ee6c0881d00de01ec95384bb24d6329c01f80411a7e01346b980e700be08b41fb81e109ea35da03dc0411a7e31346798383070a359c6ab8d8512fa5262036d45b1add0136037804d1aee100497c873e809b10040208d3f00f633cc026808502c201b2042c06f24d6016487c80f5036901b61c28d56809b086c044808500f633cc20080411a7e01bc2b9857121f204f40a1926b19b600b407f81150976329c026803f1aae334c6c08d2907f2014403689431912026c38f407b8802010469f806f00be15cc2b8815f1a5a029407c821b19b64a9c92b926b097600b407f8115194e00fc0268d5719a6360469483f900a201b464480d901364222036c573052a316c6b7404d84363604653802d0976100462685710ade0fe4104884b109a1fac3c383cb03da35bc6888f0b062d01060378041080201b46ab804d19e634b410d82371b02344403d8d77041221343c381ed02cb49ac653407b82be01bc626807b0282044e43c8d84809b01040368d5700de01341438ca7022635dc2a881e9043608dc66d81651a21044e020806d00de07040898d7a828b051466d411389ca12740fb86c6809b01040368d5700f635dc026853f03ee361203dc551043608dc6c081131a2101b611d8206809b12ec02682a300be13d2026c81f0fc20902020c2b50082) (q (ReplayFast.packedGroup 6 0x1de2020c0091e660194002901b0a96407c1f680db000a406c00c80091e66071c3bc8031050e07a40644031a03e432c751803f20c202f47ed831d1f2d00160048f3302b2139402f90cb2bae00c480883eb097e2cec40b881d0fd620241e683c7071e4fcc0029016806341ac35f40198062010400c90cb2bad00660048f330062406c2a18019153d010608380091e6600c480d81590a8612ec02f83eb09ea205c3f58767078e402c1c780410976017c018901b07d6002479981590a8613d440b87eb079a2074404800581ca001423580718b7e407a032c0dd00ee3832018cd8b09aa058c0048f330062151480b840500c63f6c86584d72022407c1c28fab0aa203ec8c3938f046e3e5c8e285a3147d018e35d8975126d00c60cb801980123ccc8658ea302a200642b384d72022405c25d805f00123ccc03287750fd6522c0389458803314fc25d805f00123ccc01880e92036231c2b1821302b204e423c8473090a4d9410d900b00860fc407595d70032018ca3840eb935624fa074c54b2039036e00480e91e65017e07980091e6603ac01890cb01b612ec02f853f2036158c109847926ca402caeb83f11fcd03ce86580eb01b6017c21884d70a96404421d8e5525ba2c340de40eb81b6017c00490170ace10cc26b901081b7017c218800901d654cc06d8035202e511c219901081d7158c109851f0e26164a06dd0cb0012017c222854b0371032600481b880bf017c865843100123ccc0cb85450a86405c80d8405274211140da405f80123ccc02f901b00d3150c0cb405f8862135c80884330876405c21e8e5480834fcc80b403181ba035c706807b1ca900660ae80091e6603bc96e8b0d01a238340dd803101ba4fcc0cb900b0a96084c80d8485041e056410d94a90f7a4042004c04d00be0064004806920363a8c0aa84bb202e0fd42a084f51032459440e8103203a46040d495d71c1a1df4070800d27ee33349b280030b1a164200cc041119d002608980410226017c80d94411d46055401f92a705fe269477c90170abe0fd400480631caa026c06d843901921d3439a81a900da383418e80eb1f2d0026004900302264a9c908887300be157c80b85230352383400c88ad120a234c45e89d911f900660708113254e26949c2802d2bee10c402f901b07ea14fca208ea302aa00fc77c801900260dfc0948fdb229a0c7410f8f9680334a9ca208ea305fe269477c805f20360a747cb80f307ea055408e932d06ce402c3f5801928b653548084129857e0af40fd4009934a4e14089802d2bee10c4953805f2036405c1fa855f0a7e51047518155007e3be495a8323053e01b47cb801300a2039c0d4914d0e62383415e80088227017c80d88cf202e15040cb410babae197420090d708fe516c10e4107a8b6404202fc05f020b153c80e405f936e017a038d00b071e51a202fc10509ae404480b843307d2017c02984d50976362c39f893724d600d408a8ea307ba004c073810720161d9c3fa803f0d7630e47ed815300e1041e4a6954880d706a4706405f80d6041c08284d509ae4044706805f1df2432c751819707d202546c5810b0d7625d2085c03d1fb601b40a981e328aa3952083c9b7202d04160af813f134a3be40af802d022e042c751806b020a57dc8fd87491dc5041670680351caa0414a278431087605f2082ce0d1caa035403180330e9a1d2c08291651fb64fdc964825d09363332082c03f065a054c036873507ca140a07bd45b2bad03ce111901e81d723ac58b825d0e9a1e4c6368f770936073c80f8223040503a60a890cb1d45036672a8f97053a3eaa05dc19d2039021607c848700f6383401e8443202213340278d8b020e04c43b280851fb60a6400980df012711b480f408580ea407c009822d12f501ee96180850bc2186c96e85ab201601ec79981a9203901ee04292dd00f6004c05090ad1eee0894961861701d20b7c8088013070a3f6c04981971266150c80d40938026038c29f846f0f7a051c0a5815119a63b7c75184ed058d0216961824b1b1621f203dd2c304ba02840748d8b1c6609bc1408f7708820b2414e901f10ee0b7c7cb900b20220744a6892eb267101de6c580e501c6035c80b8fab1caa4b0c137828110f901be7998fdb02ae00fc39887550e4e1d7c0b18edf020227fc76f8f331fb6055c197812e80db3f6c117901e80bb0fdc80f400d801a407a026c1a5203900363f287f10f2a405c70680e100ea08ec0068f770452013402e901b1d46505c76f810b10aa06348018ef9012a01b480583fb202251041ad84bb0e0a27d439583071f2d01b63a19444801b383480b8075047601b41fd800d026600cca74406d8e86405c70680e100ea01bc201900b084601b2037d0111b1601d4203806f1d46276c2c7894e80df406c80b8e0d01c200f40aa8e091f2e407403781931df101be3a7947f053a3952036d43b00d33be402fc193203900363f2874301c23a8c1f283ff07f6406c80595d702aa108c42883b7076202ec2be800d04ba4fd485b82231f2d01763f280e100ea0f94114804d20360554134891f1caa01445b7404d87ca0ffc201901120160e442118fde8083154c80e400f846e01da003c00f194e0104662804d0fea1da443680071ad6516c6b78041099a3312026c0071ad6516c6b78d8107da010466285710ade13341e5400f800e) (ReplayFast.packedGroup 6 0x8a083c5431cbd041602f8abc8087079c0214101883e00e2026c641009903fe8f08934802b005439b40fb89c200bc1299603042217bc86187852bd903de38d80ad0d8d03ce173960a81d744741be40e98b6a0f02073c2ab29ae0ab2072c16b109d03862a780cc81b7153438e40bd817a2a1a06cc1010779035e09581bc81ab5b8c56f40d38bc62b82064c00b179d02f653c853514f502b605e871b01921c6c05e816b296a02b419d84850abd032e1f195fa815b02b438d80bd02d6244c1e892190cd209ec2a985130b2502b638d80bd015a03260d58004817b1c6c2b3847b08f201e446340bb88f21c6c33185010d8d02d627f86628033018c50b400f89fe1c6c2ac800f03ca01d400c85570be20772058c02d00661a12056c71b1c09024e1b48004810b5bdc2b4819680ff378470c84c51c2901ee05486b680ef57343344071873a28aa037c49f074101b616e895e80d707d489f8037077247ca032c6cf1949018e35795d480bf0a4c48b405d8bce160a029c3d10169013605680b08087182403f404185162fb201fc62d1a4900d636b89f08063002c56a40198d121b02006c52b2d7d002601d86c2800f197c8904005801a00d40038005198200340698007000a3b7c0048ea302924bb480e95d7032606a477c8e0d01c2035480b8e550aa6100400c400d800e406c0028edf00123a8c080803100823954021901723d6407400684e7032606a477c8e0d0ce21d843b291650e9e25dc22b944e801b001476f80091d4604040a48127000e406c0028edf0086405c1fa80091d46052401f804f0eb2418c03680051dbe013c0048ea3007e0524003901b0086405c1fa875920c600c480e91eb001a004c116901e80870104018853f000e406c0028edf00123a8c66085431e6603e408592ec8083001c80d80310a82405c07785431e6600146608edf00123a8c0808149007e013c33887610eca1d5402190630082575c093404188020102021c0072036001476f80091d4604040a484e9024d010610d806d02d60162018c0072036010480883eb00123a8c01880051dbe04044964041800e002401880f7000a3b7c00492ed1d4500c600380051981001e0028edf00123a8c08081491b12001c018853f00823ccc03280432182071c3ba87770ebe1d54436940713fe122c35182d506624dfc3d682f70452407a021c03100823ccc032853f000a3b7c0048ea3029200fc027947100ba03a480b4041820a00c60028edf00123a8c08081490082049c0189017000a3b7c0cb85451e66002475187530eb21d7c43684cd0a5a14bc80883ff009a010c51990af148901060189017000a3b7c0048ea30292013c020808d07ca100c1ff900b2022407c25384ad203a017c436940709a20bfc029806303263be40d48e0d023a08a41118f77130e3e5a031c0311e660bfc80f90112016405c0028edf00123a8c0a4803f009e362400380631f2e261c7bb8229021a128a031c149007e013c11185b909461d54086925d13fd017e80f9017000a3b7c0048ea3029200fc3b280531c12259c2368f971eee3f6c0eb8132801b06a4006405381ca03840358f32808300c480b80051dbe00247518101029201047bc84bb02621d940268043254501360028edf00123a8c0a4803f009e01d4009901f01ce0fdc3184043800a3b7c0048ea3029200fc0278fdb238a003c00980e70456017483140419e6600c480b8545032d00c60028edf00123a8c0a4840500623be402081c1036a4e84218807b1caa035c95d8bf325de1d3425d87570a920cbc75d8fda808326dc7994031806212ec0028edf00123a8c080814902621d943f8874f080a02ec7068b171caa246c21e901108621d9c774900a806340740ce8e0d032600c48088395201606747068f3301ba101410a8ebb203e3f6c0048ea3000a3b7c02783f3045e01ba018cf3301ba001476f840500123a8c0808149007e13349e587651d76024c7ed4019810a11fa004c04d1e66001476f80090a7e15142a19017203a406c202819902d2140c77c84bb258e395407789330092032a004c197003200240028edf099a40440208f3302960194027803128e2362c80f822f1fb6200ca744041808600f48058e0d072a06bc2b24031a03e0fcc1fb900b072a405a004c0051dbe3ccc0329457001100660028cc120363ccc0028edf0296208450680099df2066480e4005a196010475180091e66006480d81590062001402f80531caa57cc39090c080a7002400280310032014c2b38a9e80a7006400480ef00a6158c109847300f647fc0da40538062001454f4041801200d60328f32803300c4002801900123ccc8658ea300ca430408184451df100c600c800900623cca002c01900123ccc00280318a8a150c80b901d2036058c10a40058032017c0048f33000a406c0b1803521224c7c2818ddf07ca100c20290112016405c80f80530086039401881e901b63be432b84d3045a088c06c4035800a406c0048f3300ca01048658ea302a2071c3bb8755267a00247998ea302a20ffc00c8d8b006a03fc08a8117291e04944a68063218a4712020c0091e660194002901b02c6006402f901100a6010480b83e900ee0a1c0a080db1d4600d40e3803f0eea1deca3887eb101251a4235900b072201c41e44077a0220fa40048f3300ca00c60048f3321963a8c0a881c70062))))) (q (q (q (ReplayFast.packedGroup 6 0x5160be809500e6026c35281a10c86187c025919d06d62a740a28b7115de13c45dc41458916139c35281450d9e0b5c0d184f102b9068e24584e700e6026c5118b030d621f620d0c09b00e605f450f86a5013605740b290f717161c34278417d812a026c59b809b185a2efc0398b07003a079c0be8c3108c60af40099121227e3e0a0bec09b00e62c1c616804b171e13ac1a1409580e6026c2be817d0682068c0d081a7160e056404a41a7813605f40d181a10d5215f425d807302ba056412886be83431c2416b86cf00e6026c58382430e2a30c40d381a116be4c2c61784e31539068e0be83410346026c3848b36834f59cc39741a38c3201cc04d86d1166e16449028873034603a20d0c7a1033359cc5bd418381362b0a0bec09b02fa0d9484a8709158505f604d8b8f008e2dc20bac09b157d056e2978130829b119c2e08648828b01cc04d814500962c1458d8c2a828b01cc04d8ae916362e2209ec07302b50456350866a81832d8408a8381070a3e9a05cc6cf0c4e090c09e409b81361c24352801d032e053405c91c308fa555c0398521018248840a2414b84861b3c313845d057a577c302886310d61f0c3cf88590e5a217c1a482650816103c209838b05c60b849a9893c8137052c290955700e6053405c86a5115605d40be8a61152a286404d8a3282fb00740cb80b9029a01ccaab853102eb00740cb8a99145629cc56f8a450c4e11743b195de8297148400e819701721bd42f38513093205d40a58a9882eb00746d1416d808e297a0a6c14d06d602e4aab81ad0eb6148427086f5005e084412985e12a59055e12f8a58829b02e400e8365032e05341b7853114c1053600e81970d4a1b441b5820106ca1d6c05c80dd2bda2a6424c814b8a5a2ada06ec5f90bde107c20e96030bfe335425086948173148405c406589161a7c03240b981ba555c05c8a2e826300740cb40dd81ba02e40398a1081bb5a34455907d017203740988a4481bb290405cc01d0172148483e88ab2d1a035205cd68d0832148483e80b90c82037416b86cf0a4201cc5158ab7057a090c0b48a5d1552052c9aa834f06d605c428c81db0f0a186410b8ad52a6a2b6a0a5ca2b0f8e1f143d184e323ae2b6cb348ad481bb01cc098836f143a19f450d40b98172555c03980dd2d1a2baa06ed5570c86059453940b98a4241f400e81972aae14bc532409fabea061c1a64099857a18143128243121e226421092db26b6434ca8080990b860e1c3a2838a807b0af43028625013e0dbc121890f11321bf421092db26b60e2c1c38861013203740ab95df007a02e44cd8d02813f027cae38a6a813f2954a8e8897106a53fc00e82bd0c4a2ce4b1d8b2081370af40a58131065a2792042c09b010a05d452a408584ba1b641b4816d057a28f434e87cb03be021439b814d065a42c41b5886515764a54ad085350306027c55740858c4a0af451e869d1c821154987888d0e5a097436c836905ca02140a6c2bd02da28f498788890f460994424825d0db2189434e8e4106d20b943028375252a26fc1928187159e07fc55d81530b5214d42958804810b1a1c34e86d7065a27e435d90b1029a0dac0e0926d010905d6a8e88930e5223820b6c24314d605b404dc09b15a505b615e8625147a53fc34e8a551c824a5422a8191030e2aec29a823d00a62aba04dc6f700e60d94511817514d502560ae825d003a0254367824302fa488484a819f036606c40cc8605057a004c488912102da068454384631cc63bfc60a8eb1162e026c081874b0eda05e42068adb034b188ca5288b283430af43528421029609d419680088333097456f836f2ae244ac44d90fd174d05f6568809502ba05d653f842115a905a61978588812b057412e8169057a00140098a6b003a4484910819f036606c40b6809508c6297a04acc151d623bfc7418095020623a20b6d52321b505a65cf8b99244214842958b8a82cb1c2412e816482bb4d1c384825d02ba059615e8163802621cc0afd05b243243720aec15d02be14a4b468a9482bf148455f415d8e1222ac9108ad111561c2412e801d01820af4890801282830504793415b8c32056ca2d919482b716cc11890da82b301cc00e80490e2a47cc8ec803b263e100c70b41538ade18a425a41518b6e42e441e8026829b0af41c6414b86de466200ed0f1003905160a28b2316ea2f2c2788af2803b148c38b96850c3a22ac451801d2d1e00c41ef8535137505160a58a40803b01cc00e968f07be2a7451c8a1f14ce29ec2758aba803b007438b8f65032221ea00ec01d0289052e5528a2715a213ac53741458e2e3d9200ec7170a3a158c28087170a3a15942b184e100e65a3c0a28b0d003a094c8bc8693028207720a2c7170a3a1384aab968f00e6052c1be81448297094cad08211083644fc7cc85ef2c39051628e87170ac615943528a050faa227a00ec20b0039050e5378ab30cfa29020a0d38918dd01deaf183c129a601da09fd0fd147d04f6886885910c504de1248711155104d60bd811712b504c62108274825f0dbc4f7412b863621747c38b08824b04d4a0384c31d1d0096560802515c10476019802d114e016a08cc39b0071045e34982e7023216c2052d13307a2147c83e817b014a503c3ff90f8820f1514083411596c23f541c18f9c8227158435e8564821b064c144410b8c86) (ReplayFast.packedGroup 6 0x1af4388913510aa2c6403e898900063a8454d407da7124654176923e8067002c01680db00fa126c01994e926ae126c017837b13ee0394ad8407d805a1ae435e808d0016036c37f80930a9a1b5403e8979053e3b6408e94e9036901f62f986d500fa0474135949d03de00e414881d71f3101f636a850b1db2211c964807c8127153436a8273166206a4037408d801600b49ab80da80fb059c0da4077ab52002c01680db030e556a023c0471db6052474f4047829e2f92016c02d008e1c6c35e92c900dd00b635c871b005a011c5d28b9100ee01f40cb808d12f244ea046c6bd164d01f619e86d5063218d446182af11aa4b0c4bc81b480ef1af4387871b005a011c5d294f7067a1b5403b909d04fa25e40c68193010e2ea403e8499247e532c8f98ea11b460d0a03ec6b913f2211c18a911280ef1af438d806f964e065a034c22d04463b1a016c02d030e18f4016c9f7008e1c6c36a86b900d200b484e810e805b27dc36a802d0caa196c16488cc805b00b44fb8b910daa230c062406993ee011c31a806f005e01a4b1f80c480d30234037863500d24c8c38d870f0daa1af403b92190cb601d403e81610bf6143c28884dd115d01dea718635008e22749a182ad271208d410c807680fb4c8c4fb88b700f90236387837c80ef1c6c38786d50d721af44fc895b03ba08d4a28922502d622bc28681b480df01a431a93230e1e1b5417789f901d2127c03991f3007217ec9ce865b06fa44ec050875b008101a60238ba5264601d438d870f0daa1af42fc85e9052e065c3ad8ffb1be63ff2023c71b0d7a1c3c5e6804700de1d6c1be8ffd00d23ca2037c65900de24d2023c0470cbe1ae403c80ef00ee256c18a8313055501de023807901f203bc07a833d0ca6197c38d870f0daa1ae435e88af00ee211c15882aa80ef1284286967a80df011c38d870f0daa1ae435e8419083a107c23f80f913ee17fc4fc895b0a1622ba023c40123e611c404686530cbe01bc9c490c502660934023960080df1b5432c86530cbe0254049870f0e361af4043808b07fa4dec04a806f039a22ba037c3fd08021af49bd808b011a0cfc04a809900de1b5432c86530bf6026c03b851a81371b540c2850d0bfe27e204cc6d50116107420f85ff13f21284288850b01ad0256005808b011a0cfc36a840107fa197c35c809501320da4432818705ca1cdc12d831905fa077403940998daa3a74b06811d00de07ba04ac08b011a0cfc0d995a109c1024e27e80a7051a093498484e1033a016a03bc4710e361c3c12b8253007212844fd4073873e1284080406780162b72025c7112cad01260058092808f4b74157404386fa4c2cad0821106520abc19d807905a207c4065403d80162b045618a6713a2294200ecae100172514005400d866e55ca005c00b00e6026c50f800d003a1ee2006c00b00e628aa005c00b001a2514554400d8016003404d888e801b002c00e8a9e8017002c04a809b003a010c0068159007a2edc5c38b3509d6308201ec71501361854039815900ee012430f8a390d4a00f402384eb11be29e2023c09b02ba30b40978c28807b1a94039809b0da22dc45c483af03ce05047be400d801605d400580430136299c00580430096003401e816500cd00f604d8b712d1a090c5df83d50c4a1bf404c879d03322ee2006c00b0086012c04d8047001a26344c78b711746052c01e83d4808f026c3138a8c801b026c1e2800d16f21084aef8be710c61c24b3685ba801b026c0238067001a2e3a033c4210305011e02387090e0a0dac20586050171012e04d801d176e2e1c61284210312309a021c9650016012cae3809b0306010c5de8b4929fe2c72021c00b2b8e012c0c1809b003a010c6128b5d29fe2cd2021c00b2b8e012c0c1809b157e026c31282bd0221002e00595c70085002e098852b00ce29cc02180670262002c00e80c3033600c2061c24315be184420686cd057a069445040679b4a010a02bc2bd04860692021c1310a56015c098804300ce4d1cb4685291651019e0a281591685010e005813100861a8c24686cd00ce0574025861f02b229545cd8c4323564a7c3e24067801604c4021805702ba2b7a02bc05700620af432180730e12057c009405780ae1864321801d00e60af43848f430026382c82d92190d15015e098800b148a0af43548619081a123438187b10fa6204452e86a3065e4b2c1c681df0a86455c2cb400b801628c201ec70900e6113c0b140298052150c02b400b803a065c005804b02b614ac543400b812a29e452f800b007a019c02487150076476429580c880cf0b5c385885306d64d54352836302b900f601e852b17a606840ae403d848601cc227860502fa059401e81df04c61e742419571150d00f654390db0079002e0058a5f0d46007424686cd1786019c5e08159178a59cc039844f003a2bc42b7824305ae4704131832d0f42437443886ab1791019e00e899113261a940058a5f04860b5c351809514f215f430581e70186019c8e08f3d065a2f144f280488017297c00e81a30c3e04f45e28bc12a02062400541a38346187c0ae813d179e00f45e541a38c3e0686541817d82ca5404005c36f0015056e0b28a82828b002c59f40958262056c2938145012a01cc04d87150e1230c45838bbf185a118c54e920b245a20442eb88352bbd05160a2809b1471)) (q (ReplayFast.packedGroup 6 0x2a9455981571065024e38890f6812320d43d182bd0bba175c208841504ca577c59590ee811b16dc4cf90e72489022e21888891092464425d910714da16dc9a6886710ea543c3b3933118d9021e36280030d7d01fe09a80a480c3090c3078061190501f616a95be80db089400c402594b22a940338a6f144e055c34d806c8017002c01240778016034a03ac00b01b501ce00591d480e3002c47e406f80161c72035c00b156901a60058a9680c7002c52d405d80162b0202cc00b154d013e0058a70808f002c56c404380160da2020c00b148500d60058524805f002c5424029801628a2011c00b15a5006606f917e80071b5401489f90006006417395ed2c0a138428785848033002c35c86d5107e00a44fc800300320da435e932300461d6c1be802f06b200cc02081b3015e036a019c00b14c6293451a8aa71b1a2aa2017c0330771008e35c801900664c8c1dc800313ee1c4484e870f0d724c8c36a86bd006a067c011901306365b62011c00b0daa00a44fc80191e92000c4fb86bd0d7220fc99180330e221c3c84e8369004600d40cf96a301a236b41ac8e87065a2b9c63283db0f7618dc7f0800b0366372c0cf96a307c2065c1b4825d2bda4d5c2fc805d06d60adc1c380470fa61f4439a88350e523d54623864f15b900a6014802f067a05ac041808b0d721b5441f849f0932006435e83b900861c443878035806a065a021c75b06fa01040218aa88083409c81084ab1d4900d629f8487119100a6005802f02d6051c041808b093e000c00c8369094207bc35c86d5107e1264573825d0d7a142c28f819f0366065c1dc80411b6a37643879357090e1bfc6d689e104e2373c0148035054e4e5c1f0913904da011c39a8225045a3e02023c7410e9a31046f28106806b002c24f83b91b5a065c25084990d260774abb948f06ae016c07e8046805f002c24f800300320da425081ef0d721b5441f849915ce1a4c12e86bd005e06ac285851f033e06cc632819700821c3c9ab86ff13c209c48438dd5077e559c4fb932328a20cfc01a8c3517d255dc10d805b0bd6373c0148dad008f09b4048804726522a6c55a8a8b14f25aa45574047832e0f84665826d22fe01fa020c00b1186036a017c00b093e000c00c8369094207bc35c86d5107e126457386930d7a13840178035909e51440ee402f801600bc24f8369094207bc24c86930daa0bfc98595a1042209dc14281f105060cac4fe836b06f6332c7648035032214446328041118609c429f83730ac209841548beb1b9a010c0a1896f1bd6071c73c877528e21d7c15f812500d1010e0058a63146a2a9c4ec8a9a806b06dc28b95f70bde58ba00cc6d50d7200645738161093200d200cc1870031010600581970e3a0bf44644019a212002c001929526461ae436a883f0d7a0cb400c871d01b60dcc899959f110658b41b5835113f244e491c826106a6225c449889b10921ca439689e7070e0e2426c8041154a28d49878aa68083000c4418351264627dc35c86d5107e567c36a89f9227214fc35e80e3090203a46f5822d094500660059295264627dc35c86bd0e3618d40cb804308fe17d400c8aa915c22a640208a871a721b9200cc00b003229345448a35154e013c50d4019a6460cb400c80590c26242c9ff806b11390066005869f008e2a14524801914e901660058a9115a628f45118a55009f1a74031404780160ebc0238a5b14523d7c5214047875e4a0437288891466031c50c4043801609548098837124e184c020852f153628dc55a8a79143a007c557404180162aa4522807115c1000e00195670d7a000c388802d13ee427461a806e80671b5424f90c680471c4436a86b9186a11f442394228007002c35c86d5107e00b406d871d000601dc35e802302f6567c0de81b901e205ac2ae89c3015617cc28a85170aae1a4c2fc85ef03ba010c06e94508047002c016871d0006008c99195a10aad008e005802d0e3a000c03b86b9004604340c781cb00ea0ee403c85950eb60df40204023801604b401680db037e002c01680db0e3a01dc36a86b90d7a065401989f912b6127c57383b900463a8407a80790eb60df47fe90011d363b541fc80d88067002c01680db0e3a1af43499161022e378c0114003801600b403980db000607642704003801600cc01680730e3a14fc06d86d50d72229c11c80770d7a27e44ad849f29d22b9c4ab804700fa0cf4448930b04c201641f2800307fa42941f180231d4215d40c7829f14ee31f476e8ccf045a013c80c914f01b2375a001c00b0d7a00b411c80730e3a036c01986d513f21ae445394e900ee256c24f8ae712ae01f419e805906aa2c6427b80870aba101c4dd89890005021e00586bd005a08e4039871d01b600cc36a86b9114e53a403b895b12ae01f419e80592616008c0df8401014636d4046405980b21944a5d802280fb1d6c4d440738daa1ae401988a700ee01cc28689f92ace50da039c6bd0e2201cc48c819680e7559c0724033806605ec28a85172b3e1a4c25080730bce17bc20f94e903ae16bc82e807d011a07c48ca923f010e357a046c00b005a1c7411c80770daa1af40018ea1011a2b9c0058b19065613dc6008b2d16fe36345aa408d80160dac42a8b1909ee30045fd92ab17f901f6019959f0a2e05ec2f7851500e6075c2d7905d094253a42f386930472) (q (ReplayFast.packedGroup 6 0x32bc1d792df085901ee1b6845325c60c4201ec06900f6292c01e8a6101162a6404895e0811701ec025803d951201ec5258069007a2a5434d96251102419ca8e8093153101ee034807b01162a6494a8037030e164a048c69b1511022e1bb8de880f7014c3788a9880a72984519806913b200dc545403d95120f445458a7500d21a6c87d848b110e203c07b84e5249a12bc1a38a90806f001c01b80a5007a014c03d8537151101ee0038037014a00f4029853714960e5c51940538952294454e8a8d0d5e1a6c316807b247500f60038037014a44a401e80c121aa2a7201ed129000e00dc01e8053149a37fc1e888930e52311a029c6ab0ade1bdc365869b091a4a04443888110e2419c16990fd1bfe0dac3ad825506be05c4b4f8a48807b00dc52b8aa3072e28fa01bc08b00a644a4551869b006e02bc0458053225200f4540408b806e022c9858537152500f601b803d2616031201ec00709f200dc946853701220dbc058803d0d4e0f442e8817111121fec6c7888d0e5a221c40788350c1a1034b66912911da2a8c56b869b0c4a1f040508a250d2202741d194b7252612dc25782a502aa3f8c094838a813b0acc08c409194da44a45304053800e00dc29f86cb0ade1aac042805314c622f445c869b091a4a044448887101e21c452f840d0c1a054cb4f81d3013a0424517967901220e942574091acf205dc1d2876f096e0e4c40d81231675014e02990fd11261ca4016405385ca1b5c314856f086200f401b86cb06d6014c946840d0c1a220442b8823047e0d7c0b8850909122532029c2e5251202ac37d8007252a48440c883d100a6115466b8a82811700dc29b8599000e14fc54480c525020b9444488811046419c87e836b252a05c4a98969f07a22a549448091015502163148d42807b00f40428aa10116031a042c03d06de4aac064403d807a021453040c9819644a401e80c91545032e9858a92819300dc940888120ce0dbc87e8887101e1e944448849000e14fc37b84bb2252279c2fb8a80818f2a448948ace818b14dc5308a891526022e35586ee810b00dc00389bf07a258b41728947010a25a43038699111248ec41a836b0a6e4a2454a8a9326de02aa042c537152100f60039129011629ac55082e525022204833803d06d64a241e8921101560214568408b800e0bfc4b48699018a022c1e88a6e818b001c89486f712d2222442489e71102419c01b82e5007a0dac94480ab07a24a540b889691102208c4448d9b0a7e12ec61f85f72a620244541403d928e001c87e90e107a22b5a01bc037153a1a6c01e857b000e0f449858abf0df22af201bc007094a516c8998139219604ec27c84990daa00f42ab851f2d8a00dc597817b02e203147508191087e014a062ca632a222a8201ec0072b5e001c01e8a9c80f7183453d403d8d360bfc94a92110b9206441b0862901560f4455f94af08aa014a003c6f7032e001c36b803d005a2224440919120ce03141728c970f722a7408290fd06d64a2412a9295251e4844055817f032228e403d8a7b0bbe2aec309866f0422467c07f803b119101ee0cb806f00f62afa062c197007a325c0cb803d005a220483380c50a5612a4528938b157d0316016888120ce14ac8e880c1957a37fc528403d800e57740cb8007005a220483388870f6e0d0401e907900be0dc49c58dff0a62443c5498c551465017e37b8962807b061c003402da502499c51a4007800e031c4494007832e1bdc00380c500be1bdc295803c800f065c37b86d5093203241b5875b06de14c4530841920f2190406588c30092010c016818101e612643a496050182001c26d40cb80de57b400240c9a1fa14c4064869b2502220424180cb15262984af0930b1495032e83c912902e229b494b8a3e81932a8c8948a88818f1ca49408a63146a0dbc4ef40c58a562a742bd8abd21fe4a02061c32d0d8d02e64df8ab0815f0bfc1e98a81091a1c6494a406d815e28740558a2b00da149c299819709e62862057c0ab145602bc30089510dd2289a057c0ab14560d7450d80ab145601b437088870d921a6c2468529143202bc50980b924d2442416e8a14815f02acab38a2a815702bc50b860d0156287c29b840d14321b8406180c51102289483386ab21fa131c1628a150102286a055ca170c1a02bc37b80ab032e147cad7817b00fe285450881710d2e0dbc3c540c5a25202ba061c629017344a451240af942e287450d86ad0dee14d487d8a1f0a7222040558a190906065cb6f851f142a567c1b784c702e2581a055ca2b0156284c1628a1114360b5434e86af250222244438881111a173c3fd87af20ce1cb403e93712116129c2a285cd0bae109450b40ab8a7e28ac055806f000a14c42978a19143a10645b240ab945602ac2978a1c815702ac3558a2523a214c450c40ab942214c450c9079225257740b88a2521022852036ca1f2ace01b2053c171245d01b6509910906ba22944548a15187a0b740538a170c1a4a344448887110222343fd87af09061cb4ac783d902e2091c83c8a111436286434e832f2596003437283ab211a01b41c340a79426442450a8a1d15ca286a051c61b049e0bac12c81f1120e2622050c603066901962b6806480c341dc444888711021e8c3d7848300c24d5204dcb152341026638884ce80372ed41c482450386006a04aca5900ce) (ReplayFast.packedGroup 6 0x11c20e841f005e001c35585ff002e4db402c806b0fee03542e581972cc2008a00bc041003a013c01240038082009400e800306de005a001c00b0006001200bc029004a002c008801d002e0c9c1928059219619f4631806b0b96431200bc00500221a2417382e9007a005c012800b003a01bc03a807f00b900a6012800b0022005c00e802905ce0ba41908005007a01bc899805d80d6013e5998058807b009400586d5002200740588047025e00ac2ea80ba805300440058059004a005c00e867d000a01ac4ad85cb00464c2c02386290d5604bc4c5802b02e254fc017806f018d0096027800b030e4a54008400b803a009400580d500e5002e012805d00220074312802f001600a4210804f00b24a5490881710076554c0398829106a577c22a81910215002e008800b0fde013a005c01d06de0174012801700220164246800b220e011c35590fd11262754020402580d6017429a801c8023018c01e8011004601c402c807700d6122c012804080ef01640388011004600f4031801d00820094246805d2b5e065caf480538a62001a012c01d0d5e1b2c4378025112600ac049805280e30164031801100460074357837121c2224c365804110de0b5444a88970ff615b401e86750916017403595af2bd2065c0178045acc2001a008c011008a00a400e806329fe0102008c045007a018c008804080a700749b8862d000e02f420c80528023004411880c880a7005c00e837121fa01dc0059129008d004604e82550122007405680470c520e6415b801101ba035a022c053008a00f430d824f0dae005c13f80a30182001c03895ab001501c600e8531032d014e00b801d00c61abc1b890e111361cb444a87af007a010416a832f0c4a3674022861b000a0e641c4806f056e0b0429f950303be0bdc17a86a3100d01161b0803d802e018c00e83710d5e01c4027837d007a438444b889311361e8c41a87c30e5a089c015805301be008c30d801d009e1abc1b890e111361cb403888970f46224c3e18835044e00ac12582b7112a1edc3d782dd00820cbc18896dd03fe0ab40738641008a0a3c00386a303be14e497682f481bf005c00e80630d5e0dc401e90e111361cb40278071112e1e8c44987c3106a089c015805304960adc44a87b70f5e0b741be8041065e5b7435082f703fe077c16380de80a7018c01e801d0c4a0e64020403d803a018c02782dd002e0dc41be80e5008e18a487e90d3047e014c01e40e5803a1abc16e83710d021edc05681ff234a010206fc0e7051d004692a8010807b00f4008400f801e004203ac64300e9037607f801081b7232c00840d983f2004206bc89d002103561e8801081a71a3c00840d18cf60042000c001002103364ac8010819718ac00840c992160042063d36100210316a718010818319bc00840bd926a004205dc8c3002102d6a5a80108163466c00840afa3e60042056c90d002101be321806e81571c3c008409d8c6a004204ac6330021024e30b80108123184c008408f8c86416a045c2c90021022623b8010810711c4008406d8cca0042033c18722122b0c0b88aa92d3e2a1a02bc117059500962b6811480232a94033802d1102120c44388f111ea01b41a0869b0d92020c0ab8a5924c20f6416e8245048e004456b9269091a124424794f080230224041806700ae01b41a080252252001c541847500221b92041d56701050226033802d110e01b41a08ab3012a290416b955511c5020e03380570a7e2b7c01b80d480f7122c9bf406da21e015c29f82cd14dd015e0cb82a100ce1a6c56f803725022acc44085350d5a120c55f85390a3e001c0c596df2b3e17f4537899502e2581cb60403d86e2225444d87b70e5a384c1c381ff056e444a00ec017003900ae0368028801f0f4438d800500d200ac01e80f7136e19a4a5a800f017900f61e8871b000a01a401588c5118229e48a4853f1ea229dc34d92810916221c4078057002600f4b7980e3015a1aec18d84e520b23bb425984af045a05241f9947080af015c056816f0169015e38d800500d2015c38d8089010601ea034c1ab019900ae38d8005005600f403480890106072403dc0bb011d01a638d80050056015e01e80b501ed00f638d8ff700260e145048f5080571c6c8a480ad0d7605bc27f802b2b82015c334827b2df611ec2ac8cd300f25bcc4de94b50079015e3ea8885207900f69259255118655ea00bd5670c7e00f4031802f0c7e52d40338059192a065c2318017000e11f4294805d0e02000c02b8197296a019c020832f1fae382c0d582ce80af3fbc029c32f0081005ea5a8067005e016431f8063009e005c64a819708c60b7436786032252011c2b786b302a2008c353805300ba1034246805700520104351867524ba1fe40ef844924a5015e367860300ad014ea5a8067005e016431f8063009e005c64a819708c644a4023815100461b4c20c90970052010415e8168802f016416e86cf005e52d4033806b002e1ad424582a1032e139c29387d900ba008c3538086807b0de4383400d8c021e9c5004007800e003454c400780d200f40038da2801b44245198069007a065c5449281111a1cb44408483110e1edc3d788890ff61a6c0298a9914c20b5c006956714960db457283d9224a01f4ac7842f2116174c2ee8247143204840e28a7500f61acc54984751522)))) (q (q (ReplayFast.packedGroup 6 0x222441a884923221a7430086ab0b6e009c87686db0b4a161c01f845503fe0dac1e181df000e039c780401b82da29ca00cc03714c9005e001800f0a5e065a008c0b9149d00360b6800b8016005c00680190006004409b80850a6a00ea005c017004a0034005800315860dbc0088a9d15561a6c35695db001d005e012800d0016006403780170d06065c77189170d1a020c044807913ca00d46bf4017801a00940378019032e002c00b802b00362b0c00e80011d090076015809305ce0ba412580c1122d00062948007000200c406688f680370094005802f0031003600c88730036000c006801d0c4a131c35586ad003200cc01dd30b156100ce01b80028037003400d800300d2001200dc00b15862404482800d0032291400d82d7156e13e482b800324ce223439688870f5e1a7429f85630186070400782f9071a055415f82c12a3e416200dc49300061b24522869d05ae499c443957908d100360058ee30032002c0178a450006065c56192671102208c00d800d000a005c01586c91142245c5548031150e186c1dd860d2aa610340268417006617fc815803b0d4e04aca89890280670dac1a294a501a500be0cb800306de14ac51c869d05ae537c35581048037371c006c03500170064985800d032e147c01280030036002c9878881090600640178033000a41f401e402f80064c3c443860105ae1a74017804180061b2456d8ab709c62aa201ec51f02f603ec0b8836b252d00ce00880030016180400d869d026e00be1b789d90db62ac2006c00b004a14fc0378005002e00ac125801b0daa00641a0800d000e106432083bb13c209c400995a1006600bc82f934107ae03ac1aa80cf00b500be00186010d3a02fc017809b23262a1a019c003261e222441a86010d3a191c985802f004e464c56a402f85ae000c34e8adb13b20dbc0198ab0801b000c34e8531150e4c2c0068adb074602346da8ad4804b559c00c400b8032005c015802506f6022c00540258006009400d80170056024c001869d0496249c0038531150e18348d088890ff6592c1d180af1552593c56a401b80320d04001801b01b629144a08a31251a220483380b1027d006e00d800311c2220483380190a3e1bc40018601068229144a090e10cda19e435692312afa28da00dc00311c2220400c803d003619b4339936d005d00f600c836f005d006e00188e11102120c00c801b02e20d2c33c95db005d006e0cb8019003614bc017d5671489006e0cb8019146e559c83c80531489006600b802b0006008c00c836d05ba599c400802f0dbe10bc9178889110e22040b887fb0f5e120c891823f0ba617642ee801b0a0a02640cb8043007a249c5188007211a23ac18f83c30a5a28dc9bd804101520362021c4832246091412385d90ba6599c43187d10f6a0b741b686c9065e422c05b807d259612c41c380e3020608940bc876f0ee61dc43ab87890f56049c0f582c300f60534971906300a20c32020c7fb146200f44938007211a115c0598465018900f62f3861b2bd628f451a8065146d006e017835d0006006401186df1102120c89182470bba174c16e836d245e599c3e88017007a59ac00d8a3700061b7c44386c90a52001c8948a3f0a0e49a200dc0190006005c011836d2cce1f4416e922f0dbe220424191230ba61774123803d02e659ac29f88870f5e22243fd842f0d920cbc845807d096207040208043118a29e4294800722522a0435992690cea125400d40438a8a56ca020c11f02e202cc01a81b6807b000c36f88870f5e22243fd8a3911ae236c197908b016e01f4965838701c6040c11292df02f21dbc53d873508be10aa017c00300460064af0802f156e424c2458aa8805f00641b680030046599c3e895e1148a0cbc1c382b706820df43da82dd002e00ac01780070496190415681ff061e1acc8948ada8067029c83c402f80320db400180232cce1f44af08a45065e0e1c84580e306820b7400b802f0a0a02940cb8033250248bc444888711021fec3d7848305f2448c54381030ba64b7c846402f886200641b680030046599c3e895e1148a422c0e0891709f204dc4634019800628b400c8a5d13b200a601b8a4e8033005c01580d90682012c0cb8a2d002e000c300930f00aa2224440888d000e4d5c3fd883509061cb41b596450aee2ed411685dd048e02dc52480030c02065c45888b5149a42340508018804b003c0cb402380061a6c5a740178046000c00b8197005200bc01b80250d3644942978a4e805f000c55486ed14b900a60018029006e008c001801704ba0d040248a4500de01840f381df01922b52014c0230006005c0cb80250d364a04443880f00520dbc55b96ad0746008c001801704ba0d040248a4500de01840f380af15a900a600182430c1e48f40148023148900a600b819700061f044a4852f01622ac2012caa90a5e2a6a011c023146a000c34d91252ace28b2011c25d0682000c00b81970092183c83b8889110220d4241935506d602ac15e85772846001a00bc003003a1f0400b401d801e000a00bc13704ba0d040244011800600dc09b400b8daa027404980d100d9000e001800b002e01ac5b2801d002e01ac00580110832107420f8007005e17fc22c80590b96008c0a8930b008d007601283410006010c125804105ae00741b7800b0daa004405880bb0196) (ReplayFast.packedGroup 4 0x16001800d22120044522869d261e221c3d7801514ba4b2c0ef82d5000a0d840158097057a2b5400986a72a7a023c02092190011005600680110006019c94a4011801a44240018011002a00dcaee8ee2802b008c0018011032e5894297888120ce547401440118c4a00340018011006e008cb129381002a220401590672a3a56d441240158022000c006862527021fbc0154011801a00cc00a801100321ab451b40118006180434e95db29ca1b6c3568010802b00cc00a800d00060dc41b5869d0c4a006c41282e5252a484400e80032512064401595c902150076006837100060dac00d882524224a541728891041a44242c980e1088a0c9c0c8844b0225006e432800c803318940018601002a48ec34d8a34802b00340018371145a4c2c01b8a3f01da16dc00a86a714790036001800b0036065c0068a730a5e006200dc003001628bc987888120ce0074523951d00350076001800b145e1a7400e80e109fe249427c8a7314ca14d4356853914ce576c003959f00ae541c1b5864120f6046c448930b042224a401c401d80161bc4539801d14d61a9c001800b010e299c29a8018803b000c0058a2f261e222441a801d00564dbc2bc401d80161bc45398003145e4c3c44488350c0200942db8021003900960058578803b092c3128003261e)) (q (ReplayFast.packedGroup 3 0x4b2c0018005001e065c006800104aa5774493805e801300ac2978008801b001c0068023000a000c007819715522adc94084e7110e203cb5683a3015e2b549268a86800f000c002800f032e003401b8aa92502221c3d788890ff629140058a730002008caee8a5d150e4b2c0ef80c92bd2011456a4001801a008c0028003001e065c005802d110e203c3d7801314e629145548ac300221b5c2948091015e032435380070746077c04a96ad25962adc52e82e50ad600042fd873308120202009c003000a003c00680371dc5004600680311585003600280b48013000c53c8aaf003e2a6a002c00d22120044002813700dd) (q (ReplayFast.packedGroup 1 0x1c00680030002005c5324003801a001c0028003001e065c2978a3680030034003800100460014001800f032e00b444387af013e002404880c903be) (ReplayFast.packedGroup 0 0x50016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34404 : (runProg 6 (evenMask 217) (s34404,get4 s34404 0) p34404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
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
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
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
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h47 h64 h78 h79 h87 h90 h96 h102 h106 h116 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34404 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R (R Z7739 u30 30) u116 116),(R u1 Z4 1)⟩,⟨Z926,Z4706,Z926,Z926⟩,⟨(R u68 Z1857 68),(R Z5759 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R Z6828 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3873,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1118,(R (R (R Z4997 u15 15) u79 79) u102 102),Z1118,Z1118⟩,⟨(R Z2079 u102 102),Z6046,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2929 57),(R Z7081 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4117 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,Z5165,Z1346,Z1346⟩,⟨(R u124 Z2287 124),(R Z6334 u46 46),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3258 u111 111) u123 123),(R (R Z7393 u46 46) u116 116),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R u78 Z632 78),Z4417,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1612 32),(R Z5543 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2576,(R (R Z6561 u30 30) u116 116),Z2576,Z2576⟩,⟨Z3481,(R Z7555 u116 116),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3732,(R Z7772 u46 46),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R (R Z4914 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1928,Z5817,Z1928,Z1928⟩,⟨Z2806,(R (R Z6880 u46 46) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),Z3958,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1164 87),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u121 Z2128 121),Z6118,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R (R Z7133 u30 30) u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z450,Z4170,Z450,Z450⟩,⟨Z1379,(R (R Z5357 u90 90) u102 102),Z1379,Z1379⟩,⟨(R u78 Z2384 78),(R Z6394 u116 116),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3318,Z7439,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z689 78),(R Z4498 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1706,Z5586,Z1706,Z1706⟩,⟨Z2622,(R Z6614 u46 46),Z2622,Z2622⟩,⟨Z3530,(R Z7639 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R Z7819 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2007,Z5849,Z2007,Z2007⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6965,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4073 u15 15) u79 79) u102 102),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u32 Z1202 32),(R (R Z5034 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u47 Z2195 47),Z6186,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u124 (R (R Z3100 u116 116) u123 123) 124),Z7197,(R u124 (R (R Z3100 u116 116) u123 123) 124),(R u124 (R (R Z3100 u116 116) u123 123) 124)⟩⟩,⟨⟨Z543,(R (R Z4276 u90 90) u106 106),Z543,Z543⟩,⟨Z1447,(R Z5411 u90 90),Z1447,Z1447⟩,⟨(R u47 Z2459 47),(R Z6454 u30 30),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3375,(R Z7467 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4585 u106 106),Z758,Z758⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5687 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2678,(R Z6686 u64 64),Z2678,Z2678⟩,⟨Z3589,(R Z7671 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3826,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1097 u30 30),(R (R Z4968 u15 15) u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2042,Z5978,Z2042,Z2042⟩,⟨(R Z2906 u116 116),(R Z7023 u46 46),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4094 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),(R (R Z5056 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6270,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7261 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4312 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1534 78),Z5492,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2502 u111 111),Z6510,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3424,(R Z7508 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z873,Z4651,Z873,Z873⟩,⟨Z1816,Z5725,Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z6758,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3633,(R Z7703 u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R (R Z7746 u30 30) u116 116),(R u1 Z9 1)⟩,⟨(R Z942 u23 23),Z4714,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1871,(R Z5773 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z6842 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1122,Z1122⟩,⟨Z2083,(R Z6061 u30 30),Z2083,Z2083⟩,⟨(R u121 Z2934 121),(R Z7097 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4126 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,Z5174,Z1358,Z1358⟩,⟨(R Z2320 u46 46),(R Z6348 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3291 124),Z7405,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z645,(R (R Z4473 u102 102) u106 106),Z645,Z645⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5560,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2583,(R (R Z6567 u30 30) u64 64),Z2583,Z2583⟩,⟨Z3491,Z7567,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R Z7790 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R Z4919 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1947,Z5823,Z1947,Z1947⟩,⟨(R u53 Z2817 53),Z6910,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4051 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1175 87),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2150,(R Z6130 u30 30),Z2150,Z2150⟩,⟨(R u121 Z2977 121),(R Z7148 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z464,Z4182,Z464,Z464⟩,⟨(R Z1391 u123 123),(R Z5369 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u47 Z2403 47),(R Z6409 u30 30),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3331,(R Z7444 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z693 78),(R Z4512 u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1720,(R Z5662 u102 102),Z1720,Z1720⟩,⟨Z2639,Z6634,Z2639,Z2639⟩,⟨Z3548,(R Z7646 u30 30),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3789,(R (R Z7832 u64 64) u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1044 u23 23),(R (R (R Z4954 u15 15) u79 79) u102 102),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2024 u111 111),Z5868,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2880 u64 64),(R Z6981 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4078 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u87 Z1212 87),(R (R Z5038 u15 15) u79 79),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u47 Z2202 47),Z6202,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7220,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4286 u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1469 u30 30),(R Z5446 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6474,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3382,(R Z7477 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z797 78),Z4596,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1788,(R Z5692 u102 102),Z1788,Z1788⟩,⟨(R Z2691 u60 60),(R (R Z6710 u64 64) u116 116),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3595,(R Z7676 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3831,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1102 u30 30),(R (R Z4972 u15 15) u79 79),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2052,(R Z5990 u30 30),Z2052,Z2052⟩,⟨(R Z2910 u116 116),(R (R Z7036 u64 64) u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4101 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),Z5107,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,(R Z6292 u64 64),Z2253,Z2253⟩,⟨Z3199,(R Z7279 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z587 68),Z4350,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5502,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2506,(R Z6534 u30 30),Z2506,Z2506⟩,⟨Z3430,(R Z7518 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z885,Z4671,Z885,Z885⟩,⟨(R u4 Z1825 4),Z5732,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z6779,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3641,Z7712,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R (R Z7753 u30 30) u64 64),(R u1 Z13 1)⟩,⟨(R u87 Z954 87),(R (R (R Z4905 u15 15) u79 79) u90 90),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u53 Z1885 53),(R Z5788 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z6857,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1126,(R (R Z5006 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u57 Z2093 57),Z6078,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2943 121),(R Z7114 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4142 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,Z5189,Z1364,Z1364⟩,⟨Z2339,(R Z6361 u30 30),Z2339,Z2339⟩,⟨(R u124 Z3296 124),(R Z7424 u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4485 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1663 1),Z5566,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u116 116),Z6578,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3500,(R Z7586 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,(R Z7802 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R (R (R Z4940 u15 15) u79 79) u90 90) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,Z5834,Z1977,Z1977⟩,⟨(R u117 Z2834 117),(R Z6931 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z225,(R (R Z4061 u15 15) u79 79),Z225,Z225⟩,⟨(R u87 Z1179 87),(R (R Z5024 u15 15) u79 79),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2158 u46 46),Z6150,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3013 57),(R Z7162 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4188,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1396,(R (R Z5381 u90 90) u106 106),Z1396,Z1396⟩,⟨(R u47 Z2409 47),Z6422,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3351,(R (R Z7449 u30 30) u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z697 78),Z4524,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1734,(R (R Z5668 u102 102) u106 106),Z1734,Z1734⟩,⟨(R Z2662 u116 116),Z6654,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3568,(R Z7659 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3797,(R (R Z7839 u46 46) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4958 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2028 u111 111),Z5935,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2885 u64 64),(R Z6993 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4086 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1234 u96 96),(R (R Z5043 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2209,(R Z6218 u46 46),Z2209,Z2209⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7242,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4291 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1474,Z5462,Z1474,Z1474⟩,⟨Z2494,(R Z6490 u64 64),Z2494,Z2494⟩,⟨Z3390,(R (R Z7485 u46 46) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),Z4625,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,(R Z5701 u102 102),Z1796,Z1796⟩,⟨(R u53 Z2724 53),(R Z6730 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3615,(R (R Z7684 u46 46) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1107,(R (R Z4977 u15 15) u79 79),Z1107,Z1107⟩,⟨Z2062,Z6010,Z2062,Z2062⟩,⟨(R u57 Z2917 57),Z7048,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4105 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1296,(R Z5131 u102 102),Z1296,Z1296⟩,⟨(R Z2265 u60 60),Z6306,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3207,Z7295,Z3207,Z3207⟩⟩,⟨⟨Z599,Z4368,Z599,Z599⟩,⟨(R u32 Z1560 32),(R Z5524 u102 102),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6542 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3446,(R Z7523 u30 30),Z3446,Z3446⟩⟩,⟨⟨Z897,Z4677,Z897,Z897⟩,⟨(R u4 Z1833 4),Z5742,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6785,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3647,(R Z7721 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R (R Z7759 u30 30) u46 46),(R u1 Z17 1)⟩,⟨Z967,(R (R Z4910 u15 15) u79 79),Z967,Z967⟩,⟨(R u117 Z1911 117),Z5801,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2784 117),Z6869,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3885,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1158 87),(R (R Z5011 u15 15) u79 79),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u121 Z2121 121),(R Z6098 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R Z7126 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4158,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z5339 u90 90),Z1372,Z1372⟩,⟨Z2346,Z6374,Z2346,Z2346⟩,⟨Z3304,(R Z7432 u116 116),Z3304,Z3304⟩⟩,⟨⟨(R u78 Z685 78),(R Z4490 u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1694 65),Z5573,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6597 u64 64),Z2613,Z2613⟩,⟨Z3506,(R Z7619 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7810 u116 116),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4944 u15 15) u79 79) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u47 Z1986 47),Z5841,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2844 117),Z6940,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4065 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1193 32),(R (R Z5029 u15 15) u79 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2162 u46 46),Z6170,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3091 124),Z7190,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z529,(R (R Z4267 u90 90) u102 102),Z529,Z529⟩,⟨(R Z1418 u60 60),(R Z5397 u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u47 Z2418 47),(R Z6442 u116 116),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3357,(R Z7460 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z701 78),Z4552,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5681 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2669,(R Z6670 u64 64),Z2669,Z2669⟩,⟨Z3581,(R Z7665 u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R (R (R Z7851 u46 46) u64 64) u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4962 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,Z5962,Z2033,Z2033⟩,⟨Z2899,(R Z7015 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4090 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1244 57),(R (R Z5049 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,Z6246,Z2230,Z2230⟩,⟨Z3158,(R Z7251 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z564 4),(R Z4298 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,Z5476,Z1495,Z1495⟩,⟨Z2498,(R Z6494 u30 30),Z2498,Z2498⟩,⟨Z3417,Z7501,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),Z4634,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z5717,Z1808,Z1808⟩,⟨(R u53 Z2729 53),Z6740,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3621,(R (R Z7695 u30 30) u116 116),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,(R (R (R Z4993 u15 15) u79 79) u102 102),Z1114,Z1114⟩,⟨Z2073,(R Z6028 u64 64),Z2073,Z2073⟩,⟨(R u57 Z2922 57),Z7076,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4113 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1311 u30 30),(R Z5148 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2274 124),Z6318,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u47 Z3230 47),(R (R Z7361 u30 30) u64 64),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4398,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u87 Z1594 87),Z5534,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6550 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,(R Z7535 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R Z914 u90 90),Z4690,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1838 4),(R Z5754 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6800,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3674,(R Z7733 u30 30),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R (R Z7740 u30 30) u64 64),(R u1 Z5 1)⟩,⟨(R Z938 u23 23),Z4707,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1859 68),(R Z5760 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z6833,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3874,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,(R (R (R Z4998 u15 15) u79 79) u102 102),Z1119,Z1119⟩,⟨(R Z2080 u102 102),Z6050,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2931 121),Z7083,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4118 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,Z5167,Z1347,Z1347⟩,⟨(R Z2290 u106 106),(R Z6336 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3259 u123 123),(R (R Z7394 u46 46) u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u78 Z633 78),Z4418,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1614 32),(R Z5550 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2580,(R (R Z6562 u30 30) u116 116),Z2580,Z2580⟩,⟨Z3483,(R Z7556 u64 64),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7778 u46 46),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R (R Z4915 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,Z5818,Z1937,Z1937⟩,⟨(R u53 Z2807 53),(R (R Z6883 u64 64) u116 116),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3971,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1165 87),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2131 u106 106),Z6122,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2956 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z456,Z4173,Z456,Z456⟩,⟨Z1384,(R (R Z5359 u90 90) u102 102),Z1384,Z1384⟩,⟨(R u78 Z2390 78),(R Z6398 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3319,(R Z7440 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z690 78),(R Z4509 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1712,(R Z5655 u102 102),Z1712,Z1712⟩,⟨Z2623,(R Z6622 u116 116),Z2623,Z2623⟩,⟨Z3531,(R Z7641 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3782,(R Z7821 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4950 u15 15) u79 79) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2010,Z5856,Z2010,Z2010⟩,⟨Z2859,(R Z6970 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z268 78),(R (R (R Z4074 u15 15) u79 79) u102 102),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1205 u23 23),(R (R Z5035 u15 15) u79 79),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u47 Z2196 47),Z6190,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7200 u116 116),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4277 u90 90),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1459,(R Z5414 u90 90),Z1459,Z1459⟩,⟨(R u47 Z2461 47),Z6462,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3376,Z7468,Z3376,Z3376⟩⟩,⟨⟨(R u32 Z777 32),(R Z4586 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1765,(R Z5688 u102 102),Z1765,Z1765⟩,⟨Z2679,(R (R Z6694 u46 46) u116 116),Z2679,Z2679⟩,⟨Z3591,(R Z7672 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3827,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1098 u30 30),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2044,Z5982,Z2044,Z2044⟩,⟨(R Z2907 u116 116),(R Z7026 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4095 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),(R (R Z5076 u90 90) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6278 u46 46),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7270 u116 116),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4322 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1535,Z5493,Z1535,Z1535⟩,⟨(R Z2503 u111 111),(R Z6518 u46 46),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3425,(R Z7510 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z877,Z4652,Z877,Z877⟩,⟨Z1817,Z5726,Z1817,Z1817⟩,⟨(R u117 Z2738 117),(R Z6763 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3635,(R Z7704 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R (R Z7747 u30 30) u64 64),(R u1 Z10 1)⟩,⟨(R u87 Z944 87),Z4719,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u53 Z1874 53),(R Z5778 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R (R Z6846 u30 30) u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R (R Z5003 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z6062 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),Z7107,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4130,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,Z5177,Z1359,Z1359⟩,⟨Z2326,Z6350,Z2326,Z2326⟩,⟨Z3292,Z7412,Z3292,Z3292⟩⟩,⟨⟨(R Z651 u79 79),(R Z4477 u102 102),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5562,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2585,(R (R Z6568 u30 30) u64 64),Z2585,Z2585⟩,⟨Z3493,(R Z7574 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7793 u46 46) u64 64),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z4920 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1948 u46 46),Z5824,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6916 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4058 u15 15) u79 79) u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1176 87),(R (R Z5021 u15 15) u79 79),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2151,Z6138,Z2151,Z2151⟩,⟨(R u57 Z3010 57),(R Z7151 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4185,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1393 u123 123),(R Z5372 u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u47 Z2404 47),(R Z6410 u30 30),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3337,(R Z7445 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z694 78),(R Z4515 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1723,(R (R Z5664 u102 102) u106 106),Z1723,Z1723⟩,⟨Z2658,(R Z6638 u46 46),Z2658,Z2658⟩,⟨Z3550,(R (R Z7651 u30 30) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3793,(R Z7833 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4955 u15 15) u79 79),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z2025 u111 111),Z5871,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2881 u64 64),Z6986,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4080 u15 15) u79 79),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1215 87),(R (R Z5040 u15 15) u79 79),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u47 Z2206 47),Z6206,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7232,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4288 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1470 u30 30),(R Z5448 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2491,(R Z6478 u46 46),Z2491,Z2491⟩,⟨Z3384,(R Z7478 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z799 78),Z4619,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1789,(R Z5694 u102 102),Z1789,Z1789⟩,⟨(R Z2692 u60 60),Z6716,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3596,(R Z7677 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3832,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R (R Z4973 u15 15) u79 79),Z1103,Z1103⟩,⟨Z2055,Z5998,Z2055,Z2055⟩,⟨(R Z2911 u116 116),Z7038,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4102 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5114,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,Z6294,Z2255,Z2255⟩,⟨Z3200,(R Z7282 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z589 68),Z4354,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,Z5505,Z1553,Z1553⟩,⟨Z2507,(R Z6537 u30 30),Z2507,Z2507⟩,⟨Z3441,(R Z7520 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z887,Z4672,Z887,Z887⟩,⟨(R u4 Z1827 4),Z5736,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z6780,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3642,(R Z7714 u46 46),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7754 u30 30),(R u1 Z14 1)⟩,⟨(R u87 Z956 87),(R (R Z4906 u15 15) u79 79),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1887 53),Z5789,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2780 117),(R Z6859 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,(R (R Z5007 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z6082,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z7117 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4149 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z5192,Z1368,Z1368⟩,⟨(R Z2342 u111 111),(R Z6362 u30 30),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3298,Z7428,Z3298,Z3298⟩⟩,⟨⟨(R u78 Z682 78),(R Z4487 u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1680,Z5568,Z1680,Z1680⟩,⟨(R Z2608 u116 116),Z6582,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3501,(R Z7592 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,Z7803,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4941 u15 15) u79 79) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u47 Z1982 47),Z5837,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2835 117),Z6933,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z228,(R (R Z4062 u15 15) u79 79),Z228,Z228⟩,⟨(R u87 Z1180 87),(R (R Z5025 u15 15) u79 79),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2159 u46 46),(R Z6154 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3014 57),(R (R Z7168 u46 46) u116 116),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,(R Z4254 u90 90),Z517,Z517⟩,⟨(R u32 Z1399 32),(R Z5384 u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u47 Z2412 47),Z6426,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3352,(R (R Z7452 u30 30) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z698 78),Z4528,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1735,(R (R Z5671 u102 102) u106 106),Z1735,Z1735⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6658 u46 46),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3570,Z7660,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,(R (R Z7842 u64 64) u116 116),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4959 u15 15) u79 79),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z2029 u111 111),(R Z5947 u116 116),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2893,(R Z6995 u30 30),Z2893,Z2893⟩⟩,⟨⟨Z334,(R (R Z4087 u15 15) u79 79),Z334,Z334⟩,⟨Z1235,(R (R Z5045 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2217,(R Z6226 u116 116),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4292 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,Z5463,Z1476,Z1476⟩,⟨Z2495,(R Z6491 u64 64),Z2495,Z2495⟩,⟨Z3412,(R (R Z7488 u64 64) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z828 1),Z4626,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1799,(R Z5704 u102 102),Z1799,Z1799⟩,⟨(R u53 Z2725 53),Z6733,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3617,(R (R Z7687 u64 64) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3839,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1108,(R (R Z4978 u15 15) u79 79),Z1108,Z1108⟩,⟨Z2064,(R Z6014 u46 46),Z2064,Z2064⟩,⟨(R u57 Z2918 57),(R Z7067 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4106 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R Z5134 u102 102),Z1302,Z1302⟩,⟨(R Z2266 u60 60),(R Z6309 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3208,Z7301,Z3208,Z3208⟩⟩,⟨⟨Z618,Z4385,Z618,Z618⟩,⟨Z1566,(R Z5525 u102 102),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6545 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3447,(R Z7525 u30 30),Z3447,Z3447⟩⟩,⟨⟨Z903,Z4678,Z903,Z903⟩,⟨(R u4 Z1834 4),Z5743,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6787,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3649,(R Z7722 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R (R Z7762 u30 30) u64 64),(R u1 Z18 1)⟩,⟨Z970,(R (R (R Z4911 u15 15) u79 79) u106 106),Z970,Z970⟩,⟨(R u117 Z1913 117),Z5802,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),(R Z6870 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1160 87),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u121 Z2123 121),(R Z6100 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R Z7128 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4162,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R (R Z5352 u90 90) u102 102),Z1373,Z1373⟩,⟨(R Z2347 u111 111),Z6378,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u124 Z3307 124),(R Z7433 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4491 u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1698 65),Z5576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2618,Z6602,Z2618,Z2618⟩,⟨Z3524,(R (R Z7629 u46 46) u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R (R Z7813 u46 46) u116 116),Z35⟩,⟨(R u68 Z1013 68),(R (R (R Z4945 u15 15) u79 79) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u47 Z1995 47),Z5842,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6945 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z251,(R (R Z4066 u15 15) u79 79),Z251,Z251⟩,⟨(R u32 Z1196 32),(R (R Z5030 u15 15) u79 79),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨(R u124 Z3094 124),Z7191,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z535,(R (R Z4268 u90 90) u102 102),Z535,Z535⟩,⟨(R u124 Z1429 124),(R Z5399 u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u47 (R Z2426 u15 15) 47),(R Z6446 u64 64),(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,⟨Z3359,Z7462,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z702 78),(R Z4564 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1761 u102 102),(R Z5682 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2670,(R Z6672 u64 64),Z2670,Z2670⟩,⟨Z3585,(R Z7666 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4964 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2034,Z5966,Z2034,Z2034⟩,⟨Z2900,(R Z7018 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4091 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1245 57),(R (R Z5050 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6253 u30 30),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7252 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4300 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,Z5480,Z1497,Z1497⟩,⟨Z2499,Z6498,Z2499,Z2499⟩,⟨Z3418,(R Z7502 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z851 65),Z4645,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z5718,Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z6742,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3627,(R (R Z7696 u30 30) u64 64),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,(R (R (R Z4994 u15 15) u79 79) u102 102),Z1115,Z1115⟩,⟨Z2076,Z6030,Z2076,Z2076⟩,⟨(R u57 Z2926 57),Z7077,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4114 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1313 u30 30),(R Z5156 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2276 124),Z6322,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u47 Z3231 47),(R Z7382 u64 64),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4405,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u87 Z1597 87),Z5535,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6553 u30 30) u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,(R Z7542 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R Z915 u90 90),Z4691,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1848 68),(R Z5755 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z6812,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3675,(R Z7735 u30 30),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7742 u30 30),(R u1 Z7 1)⟩,⟨(R Z940 u23 23),Z4708,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1862 68),(R Z5767 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),(R Z6839 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3875,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1120,(R (R (R Z5000 u15 15) u79 79) u102 102),Z1120,Z1120⟩,⟨Z2081,Z6054,Z2081,Z2081⟩,⟨(R u121 Z2932 121),Z7084,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4119 u15 15) u79 79),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1348,Z5168,Z1348,Z1348⟩,⟨Z2295,(R Z6342 u116 116),Z2295,Z2295⟩,⟨(R (R Z3260 u111 111) u123 123),(R (R Z7397 u64 64) u116 116),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u78 Z634 78),Z4419,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1623 32),Z5558,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2581,(R (R Z6565 u30 30) u64 64),Z2581,Z2581⟩,⟨Z3488,(R (R Z7562 u46 46) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7786 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z4916 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1945 u46 46),Z5819,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2808 53),Z6895,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4049 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1169 87),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2138,Z6126,Z2138,Z2138⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7141 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4174,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1389 u123 123),(R (R Z5362 u90 90) u102 102),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6402,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3321,(R Z7442 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z691 78),(R Z4510 u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1717,(R Z5656 u102 102),Z1717,Z1717⟩,⟨Z2634,(R Z6626 u64 64),Z2634,Z2634⟩,⟨Z3533,(R Z7642 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3783,(R Z7822 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2013,Z5859,Z2013,Z2013⟩,⟨Z2865,Z6976,Z2865,Z2865⟩⟩,⟨⟨(R Z277 u102 102),(R (R (R Z4075 u15 15) u79 79) u102 102),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u87 Z1209 87),(R (R Z5036 u15 15) u79 79),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2198,(R Z6193 u30 30),Z2198,Z2198⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),(R Z7201 u64 64),(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4278 u90 90),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1461,(R Z5419 u102 102),Z1461,Z1461⟩,⟨(R u47 Z2463 47),Z6466,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3378,(R Z7473 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u32 Z778 32),(R Z4587 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1782,(R Z5689 u102 102),Z1782,Z1782⟩,⟨Z2689,(R (R Z6698 u46 46) u64 64),Z2689,Z2689⟩,⟨Z3593,Z7673,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3829,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1100 u30 30),(R (R Z4970 u15 15) u79 79),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2046,Z5986,Z2046,Z2046⟩,⟨(R Z2908 u116 116),(R Z7030 u64 64),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4096 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),(R Z5087 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,(R Z6286 u116 116),Z2242,Z2242⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7272,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4345,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1536 78),Z5494,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2504 u111 111),(R Z6526 u116 116),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3427,(R Z7511 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z879,Z4668,Z879,Z879⟩,⟨Z1818,Z5728,Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z6773,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3637,Z7706,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R Z7748 u30 30),(R u1 Z11 1)⟩,⟨(R u87 Z948 87),Z4730,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u53 Z1879 53),(R Z5782 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R (R Z5004 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z6070,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),Z7112,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1362,Z5182,Z1362,Z1362⟩,⟨Z2328,Z6354,Z2328,Z2328⟩,⟨Z3293,(R Z7421 u116 116),Z3293,Z3293⟩⟩,⟨⟨(R u78 Z679 78),(R Z4481 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5564,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2605,Z6570,Z2605,Z2605⟩,⟨Z3495,(R Z7576 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z7797,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4937 u15 15) u79 79) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1949 u46 46),Z5827,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2820 53),Z6917,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4059 u15 15) u79 79) u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1177 87),(R (R Z5022 u15 15) u79 79),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2156,Z6142,Z2156,Z2156⟩,⟨(R u57 Z3011 57),(R Z7157 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,Z4186,Z493,Z493⟩,⟨Z1394,(R (R Z5373 u90 90) u106 106),Z1394,Z1394⟩,⟨(R u47 Z2406 47),Z6414,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3339,(R Z7447 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z695 78),Z4517,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1726,(R (R Z5666 u102 102) u106 106),Z1726,Z1726⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6646 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3563,Z7654,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3794,(R Z7835 u116 116),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2026,(R Z5914 u30 30),Z2026,Z2026⟩,⟨(R Z2883 u64 64),(R Z6988 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u87 Z317 87),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u87 Z1218 87),(R (R Z5041 u15 15) u79 79),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u47 Z2207 47),Z6210,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7234 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4289 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1471 u30 30),(R Z5453 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2492,(R Z6486 u116 116),Z2492,Z2492⟩,⟨Z3385,(R Z7479 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4620,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1790,(R Z5696 u102 102),Z1790,Z1790⟩,⟨(R u53 Z2721 53),Z6719,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,(R Z7681 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,(R (R Z4974 u15 15) u79 79),Z1104,Z1104⟩,⟨Z2056,Z6002,Z2056,Z2056⟩,⟨(R u57 Z2914 57),Z7042,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4103 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R Z5128 u102 102) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2263 u60 60),Z6298,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3205,(R (R Z7289 u46 46) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z590 68),Z4362,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1554 32),Z5508,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6538 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3443,(R Z7521 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z888,Z4674,Z888,Z888⟩,⟨(R u4 Z1828 4),Z5737,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z6781,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3644,Z7718,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R (R Z7757 u30 30) u116 116),(R u1 Z15 1)⟩,⟨Z958,(R (R Z4907 u15 15) u79 79),Z958,Z958⟩,⟨(R u53 Z1891 53),Z5792,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2781 117),Z6863,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,(R (R Z5008 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u57 Z2100 57),(R Z6086 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7122,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),Z4153,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R (R Z5317 u90 90) u106 106),Z1369,Z1369⟩,⟨(R Z2344 u111 111),Z6366,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u124 Z3301 124),Z7429,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4488 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),Z5570,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),(R Z6586 u46 46),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3503,(R (R Z7595 u30 30) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7806 u116 116),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,Z5838,Z1984,Z1984⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6934,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z244,(R (R Z4063 u15 15) u79 79),Z244,Z244⟩,⟨(R u87 Z1181 87),(R (R Z5027 u15 15) u79 79),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2160,(R Z6162 u116 116),Z2160,Z2160⟩,⟨(R u57 Z3015 57),(R (R Z7169 u46 46) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4256 u90 90),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1405 32),(R Z5390 u90 90),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u47 Z2413 47),Z6430,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3353,Z7455,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z699 78),Z4529,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1736,(R Z5675 u102 102),Z1736,Z1736⟩,⟨(R Z2665 u123 123),(R Z6660 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3574,Z7661,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3800,(R (R Z7844 u46 46) u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4960 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨Z2894,(R (R Z7000 u30 30) u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4088 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R (R Z5046 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,(R Z6230 u64 64),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7248 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4294 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,(R Z5464 u106 106),Z1479,Z1479⟩,⟨Z2496,(R Z6492 u64 64),Z2496,Z2496⟩,⟨Z3413,Z7495,Z3413,Z3413⟩⟩,⟨⟨Z833,Z4628,Z833,Z833⟩,⟨Z1802,(R Z5707 u102 102),Z1802,Z1802⟩,⟨(R u53 Z2726 53),Z6734,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3619,(R Z7688 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3840,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1110,(R (R (R Z4991 u15 15) u79 79) u102 102),Z1110,Z1110⟩,⟨Z2065,(R Z6022 u116 116),Z2065,Z2065⟩,⟨(R u57 Z2920 57),Z7070,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4107 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1309 u30 30),(R Z5137 u102 102),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2267 u60 60),(R Z6310 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3209,(R Z7339 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z619,Z4389,Z619,Z619⟩,⟨(R u87 Z1590 87),(R Z5528 u102 102),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,(R (R Z7527 u30 30) u46 46),Z3469,Z3469⟩⟩,⟨⟨(R Z911 u90 90),Z4686,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1836 4),Z5749,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R Z6792 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3651,(R (R Z7728 u46 46) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R Z4912 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),Z5806,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),(R Z6872 u116 116),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z3926 u102 102),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1161 87),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u121 Z2125 121),Z6110,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7131 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,Z4165,Z436,Z436⟩,⟨Z1375,(R (R Z5355 u90 90) u102 102),Z1375,Z1375⟩,⟨Z2377,Z6382,Z2377,Z2377⟩,⟨(R Z3314 u96 96),(R Z7434 u30 30),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4494 u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1700 65),Z5580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6606,Z2620,Z2620⟩,⟨Z3527,(R Z7633 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,(R (R Z7814 u46 46) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1018 u116 116),(R (R (R Z4946 u15 15) u79 79) u90 90),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z2000,Z5845,Z2000,Z2000⟩,⟨(R u117 Z2846 117),Z6953,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4067 u15 15) u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1197 32),(R (R Z5031 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u47 Z2190 47),Z6178,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u124 Z3097 124),Z7195,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4270 u90 90),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u124 Z1430 124),(R Z5402 u90 90),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u47 (R Z2427 u15 15) 47),Z6450,(R u47 (R Z2427 u15 15) 47),(R u47 (R Z2427 u15 15) 47)⟩,⟨Z3372,(R Z7464 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z703 78),(R Z4567 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1762 u106 106),(R Z5683 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,(R Z6674 u46 46),Z2672,Z2672⟩,⟨Z3586,Z7667,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3808,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1076,(R (R Z4965 u15 15) u79 79),Z1076,Z1076⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨Z2901,(R Z7021 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4092 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R (R Z5052 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6254 u30 30),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7253 u30 30) u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4306 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,Z5481,Z1498,Z1498⟩,⟨Z2500,Z6502,Z2500,Z2500⟩,⟨Z3420,Z7504,Z3420,Z3420⟩⟩,⟨⟨Z859,Z4648,Z859,Z859⟩,⟨Z1814,Z5721,Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R Z6747 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3629,Z7699,Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,(R (R (R Z4995 u15 15) u79 79) u102 102),Z1116,Z1116⟩,⟨(R Z2077 u102 102),Z6034,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2927 57),(R Z7078 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z384,(R (R Z4115 u15 15) u79 79),Z384,Z384⟩,⟨(R Z1314 u30 30),Z5157,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u124 Z2278 124),Z6326,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3233 u64 64),(R Z7384 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4406,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5538,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2560,(R (R Z6554 u30 30) u46 46),Z2560,Z2560⟩,⟨Z3475,(R Z7545 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R Z916 u90 90),Z4692,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u68 Z1851 68),(R Z5756 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,Z6823,Z2753,Z2753⟩,⟨Z3677,(R Z7736 u30 30),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R (R Z7744 u30 30) u46 46),(R u1 Z8 1)⟩,⟨Z941,Z4713,Z941,Z941⟩,⟨(R Z1865 u116 116),(R Z5768 u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2758 53),(R Z6840 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3876,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R (R (R Z5001 u15 15) u79 79) u102 102),Z1121,Z1121⟩,⟨(R Z2082 u102 102),Z6058,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2933 121),Z7087,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4120 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,Z5171,Z1349,Z1349⟩,⟨(R u47 Z2308 47),(R Z6346 u64 64),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7399,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u78 Z635 78),Z4420,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5559,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2582,(R (R Z6566 u30 30) u64 64),Z2582,Z2582⟩,⟨Z3489,(R (R Z7563 u46 46) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7787 u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z4917 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1946 u46 46),Z5822,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2809 53),(R Z6900 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4050 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1172 87),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2145,(R Z6129 u30 30),Z2145,Z2145⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7146,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4175,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1390 u123 123),(R Z5366 u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u47 Z2402 47),Z6406,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3323,(R Z7443 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z692 78),(R Z4511 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1718,(R Z5657 u102 102),Z1718,Z1718⟩,⟨Z2635,(R Z6628 u64 64),Z2635,Z2635⟩,⟨Z3534,(R Z7643 u30 30),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R (R Z7829 u46 46) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4952 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2016,Z5862,Z2016,Z2016⟩,⟨Z2878,(R Z6978 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R (R Z4076 u15 15) u79 79) u102 102),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1211 87),(R (R Z5037 u15 15) u79 79),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u47 Z2200 47),(R Z6194 u30 30),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),Z7215,(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨Z546,(R Z4281 u90 90),Z546,Z546⟩,⟨Z1464,Z5430,Z1464,Z1464⟩,⟨Z2472,Z6470,Z2472,Z2472⟩,⟨Z3380,(R Z7475 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4588 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1787,(R Z5691 u102 102),Z1787,Z1787⟩,⟨(R Z2690 u60 60),(R (R Z6700 u46 46) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3594,(R Z7674 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3830,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1101 u30 30),(R (R Z4971 u15 15) u79 79),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2047,(R Z5989 u30 30),Z2047,Z2047⟩,⟨Z2909,(R (R Z7033 u46 46) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4098 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),Z5101,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,(R Z6290 u64 64),Z2243,Z2243⟩,⟨Z3196,Z7273,Z3196,Z3196⟩⟩,⟨⟨(R u68 Z586 68),Z4346,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1546 78),Z5498,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2505 u111 111),(R Z6533 u30 30),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3428,Z7514,Z3428,Z3428⟩⟩,⟨⟨Z882,Z4670,Z882,Z882⟩,⟨(R u4 Z1822 4),Z5731,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z6778 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3639,(R Z7708 u46 46),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z7749 u30 30),(R u1 Z12 1)⟩,⟨(R u87 Z950 87),Z4731,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u53 Z1883 53),(R Z5785 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2762 53),(R Z6852 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R (R Z5005 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u57 Z2091 57),Z6074,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2942 121),Z7113,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4141 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,Z5186,Z1363,Z1363⟩,⟨Z2330,Z6358,Z2330,Z2330⟩,⟨(R u124 Z3295 124),Z7423,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4483 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1659,Z5565,Z1659,Z1659⟩,⟨Z2606,Z6574,Z2606,Z2606⟩,⟨Z3498,(R Z7577 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R Z7801 u116 116),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4938 u15 15) u79 79) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1950 u46 46),Z5831,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2833 117),Z6926,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4060 u15 15) u79 79) u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1178 87),(R (R Z5023 u15 15) u79 79),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2157 u46 46),Z6146,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3012 57),(R Z7159 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4187,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1395 32),(R (R Z5376 u90 90) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 Z2407 47),Z6418,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3341,(R Z7448 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z696 78),Z4520,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1729,(R (R Z5667 u102 102) u106 106),Z1729,Z1729⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6650 u64 64),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3566,(R Z7656 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3795,(R (R Z7838 u46 46) u116 116),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4957 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2027 u111 111),(R Z5915 u30 30),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2884 u64 64),(R Z6991 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u87 Z323 87),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1224,(R (R Z5042 u15 15) u79 79),Z1224,Z1224⟩,⟨(R u47 Z2208 47),Z6214,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7237 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4290 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1472 u30 30),Z5456,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2493,(R Z6489 u64 64),Z2493,Z2493⟩,⟨Z3386,(R (R Z7484 u46 46) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z811,Z4624,Z811,Z811⟩,⟨Z1791,(R Z5697 u102 102),Z1791,Z1791⟩,⟨(R u53 Z2722 53),Z6725,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3614,(R (R Z7683 u46 46) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R (R Z4975 u15 15) u79 79),Z1105,Z1105⟩,⟨Z2061,Z6006,Z2061,Z2061⟩,⟨(R u57 Z2916 57),(R Z7043 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4104 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1282 u90 90),(R Z5130 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2264,Z6302,Z2264,Z2264⟩,⟨Z3206,(R (R Z7292 u64 64) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z592 68),Z4366,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1557 32),(R Z5521 u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6541 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,(R Z7522 u30 30),Z3445,Z3445⟩⟩,⟨⟨Z890,Z4676,Z890,Z890⟩,⟨(R u4 Z1831 4),Z5738,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z6782,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3645,(R Z7719 u46 46),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R (R Z7758 u30 30) u64 64),(R u1 Z16 1)⟩,⟨(R u87 Z961 87),(R (R (R Z4909 u15 15) u79 79) u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1909 117),Z5795,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2783 117),(R Z6868 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3884,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1157 87),(R (R Z5010 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u57 Z2102 57),(R Z6094 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2946,(R Z7124 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),Z4157,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R Z5326 u90 90),Z1370,Z1370⟩,⟨(R Z2345 u111 111),Z6370,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u124 Z3302 124),(R Z7430 u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4489 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1692 65),Z5571,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6594 u116 116),Z2611,Z2611⟩,⟨Z3505,(R (R Z7596 u30 30) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R Z7807 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u47 Z1985 47),Z5839,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2843 117),Z6938,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4064 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1182,(R (R Z5028 u15 15) u79 79),Z1182,Z1182⟩,⟨(R Z2161 u46 46),(R Z6166 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3090 124),(R (R Z7172 u64 64) u116 116),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z523,(R (R Z4266 u90 90) u102 102),Z523,Z523⟩,⟨(R u32 Z1406 32),(R Z5396 u90 90),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u47 Z2415 47),(R Z6434 u46 46),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3355,(R Z7457 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z700 78),Z4550,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1738,(R Z5680 u102 102),Z1738,Z1738⟩,⟨Z2667,(R Z6666 u116 116),Z2667,Z2667⟩,⟨Z3575,(R Z7663 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R (R Z7845 u46 46) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4961 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2032,Z5958,Z2032,Z2032⟩,⟨Z2895,(R Z7005 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4089 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R (R Z5047 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6238,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7250 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4297 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1481,(R Z5472 u106 106),Z1481,Z1481⟩,⟨Z2497,(R Z6493 u30 30),Z2497,Z2497⟩,⟨Z3415,(R Z7499 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),Z4633,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z5716 u106 106),Z1803,Z1803⟩,⟨(R u53 Z2728 53),Z6736,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3620,(R Z7691 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3841,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1113,(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),Z1113,Z1113⟩,⟨Z2066,(R Z6026 u64 64),Z2066,Z2066⟩,⟨(R u57 Z2921 57),Z7071,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4108 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1310 u30 30),Z5147,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2268 u60 60),Z6314,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3211,(R Z7342 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4397,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1592,(R Z5531 u102 102),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6549 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,(R (R Z7530 u30 30) u64 64),Z3470,Z3470⟩⟩,⟨⟨Z913,Z4689,Z913,Z913⟩,⟨(R u4 Z1837 4),Z5752,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z6796 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3671,(R (R Z7729 u46 46) u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,(R (R (R Z7768 u30 30) u64 64) u116 116),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R Z4913 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),Z5816,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2805 u102 102),(R Z6873 u64 64),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z193 1),(R Z3935 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u87 Z1163 87),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u121 Z2126 121),Z6114,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),(R Z7132 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,Z4166,Z440,Z440⟩,⟨Z1378,(R (R Z5356 u90 90) u102 102),Z1378,Z1378⟩,⟨(R u78 Z2378 78),(R Z6386 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3317,Z7438,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z688 78),(R Z4497 u102 102),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1703 65),Z5583,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2621,Z6610,Z2621,Z2621⟩,⟨Z3528,Z7637,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,(R (R Z7817 u64 64) u116 116),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R (R Z4947 u15 15) u79 79) u90 90),Z1023,Z1023⟩,⟨Z2004,Z5846,Z2004,Z2004⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6958 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4068 u15 15) u79 79),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u32 Z1200 32),(R (R Z5032 u15 15) u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u47 Z2194 47),Z6182,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),Z7196,(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4275 u90 90) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5407 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2454,(R Z6453 u30 30),Z2454,Z2454⟩,⟨Z3373,(R Z7466 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z704 78),(R Z4573 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5686 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2673,(R Z6682 u116 116),Z2673,Z2673⟩,⟨Z3587,(R Z7669 u46 46),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1088,(R (R (R Z4967 u15 15) u79 79) u102 102),Z1088,Z1088⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨Z2905,Z7022,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4093 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1250 57),(R (R Z5053 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2239 u123 123),Z6262,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7256 u30 30) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4310 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z5487,Z1499,Z1499⟩,⟨(R Z2501 u111 111),Z6506,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3422,Z7507,Z3422,Z3422⟩⟩,⟨⟨Z864,Z4650,Z864,Z864⟩,⟨Z1815,Z5724,Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6749,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3632,(R Z7701 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1117,(R (R (R Z4996 u15 15) u79 79) u102 102),Z1117,Z1117⟩,⟨(R Z2078 u102 102),Z6042,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2928 57),(R Z7080 u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R (R Z4116 u15 15) u79 79),Z387,Z387⟩,⟨Z1341,Z5164,Z1341,Z1341⟩,⟨(R u124 Z2285 124),Z6330,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3246,(R Z7387 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z631 78),Z4414,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1611 32),(R Z5542 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2573,(R (R Z6556 u30 30) u46 46),Z2573,Z2573⟩,⟨Z3477,(R Z7553 u46 46),Z3477,Z3477⟩⟩,⟨⟨Z917,Z4702,Z917,Z917⟩,⟨(R u68 Z1853 68),(R Z5757 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z6825 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3679,(R (R Z7737 u30 30) u46 46),Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34404 ok34404)
