import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s29311 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026919677798285319) (lf 90117) (lf 90117)) (node (lf 11879653543) (lf 1008901980485697582) (lf 11879653543) (lf 11879653543)) (node (lf 16443482329) (lf 1022435875017654328) (lf 16443482329) (lf 16443482329)) (node (lf 2023543) (lf 6789122477532624715798) (lf 2023543) (lf 2023543))) (node (node (lf 2885787659) (lf 1135030259721961479) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672361) (lf 131948912148534) (lf 62125695672361) (lf 62125695672361)) (node (lf 16980386013) (lf 7969687071156861091852) (lf 16980386013) (lf 16980386013)) (node (lf 3260681) (lf 8191327230915257237530) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 125351036895260) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 1135039055815114828) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 108203214782563297027211302) (lf 7969669057857863204878) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391821) (lf 6789194543922755797030) (lf 3391821) (lf 3391821))) (node (node (lf 6375563287) (lf 94563234922540) (lf 6375563287) (lf 6375563287)) (node (lf 5973286983) (lf 15234875406) (lf 5973286983) (lf 5973286983)) (node (lf 16175177901) (lf 6789077440436839301140) (lf 16175177901) (lf 16175177901)) (node (lf 8925921287) (lf 122060286967896) (lf 8925921287) (lf 8925921287)))) (node (node (node (lf 1204363) (lf 136348368306230) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 1026919677798301748) (lf 12550791339) (lf 12550791339)) (node (lf 14564253847) (lf 1022439175163199568) (lf 14564253847) (lf 14564253847)) (node (lf 13872496543863466164312) (lf 7674701301061115166742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81000833945388945089052676) (lf 1135033558995271782) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 1080990361923141686) (lf 3691421747) (lf 3691421747)) (node (lf 53332690018385) (lf 6789140486433576091660) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408159) (lf 8191147090228696973344) (lf 3408159) (lf 3408159))) (node (node (lf 5972893719) (lf 125351037075484) (lf 5972893719) (lf 5972893719)) (node (lf 2072757) (lf 9371972933313251541088) (lf 2072757) (lf 2072757)) (node (lf 108807751456828358694338600) (lf 6051252710184853962766) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375457) (lf 107763951239216) (lf 3375457) (lf 3375457))) (node (node (lf 6509830161) (lf 1026915279751987244) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 1022405086678351898) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 6493974571253223391252) (lf 17114718439) (lf 17114718439)) (lf 123154228576284))) (node (node (node (lf 1105927) (lf 8926117964) (lf 1105927) (lf 1105927)) (node (lf 11879686309) (lf 1144013269854945332) (lf 11879686309) (lf 11879686309)) (node (lf 12691900407449987383320) (lf 6493893502061884063756) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1040507) (lf 7674566195271317061658) (lf 1040507) (lf 1040507))) (node (node (lf 1187857) (lf 1026915279751708700) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 1008908577555464250) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709890896033) (lf 8117423153333391573004) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408175) (lf 7674737335355692335136) (lf 3408175) (lf 3408175))) (node (node (lf 14564139161) (lf 1117015860944044060) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 9372081021903331885156) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052578913616040) (lf 90169483231246) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3441003) (lf 8191246185913173721150) (lf 3441003) (lf 3441003))) (node (node (lf 88253503491431971867082756) (lf 9298239971626505338924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939109294114897932) (lf 1022425977802244128) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1085498367919390896) (lf 7010591491709087449108) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 94566925910060))) (node (node (node (lf 1253511) (lf 138547391594574) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169870) (lf 9150666023434607001652) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136904298930377) (lf 7969660049559096819724) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310257855) (lf 8191183115727181119514) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11879456909) (lf 1135002771930857500) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 9371981919621785370682) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 107598678076773038304280612) (lf 5682263785514463297550) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309881) (lf 127554087092256) (lf 3309881) (lf 3309881))) (node (node (lf 51129237020685) (lf 1144050653250650140) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 1022408384273760268) (lf 1613893) (lf 1613893)) (node (lf 1859787) (lf 8117423154432903200782) (lf 1859787) (lf 1859787)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847))) (node (node (lf 8486285992611741450374) (lf 1135002771930923054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750395921) (lf 1022421580158320678) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 120956211920916) (lf 2007157) (lf 2007157)) (lf 95666437734446)))) (node (node (node (node (lf 548871) (lf 1116991671687872519) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 8855446057362144362542) (lf 12416524453) (lf 12416524453)) (node (lf 16443449493) (lf 1022439173955239998) (lf 16443449493) (lf 16443449493)) (node (lf 8523800679) (lf 8117288050842128351254) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476770955) (lf 1035953267681312868) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 131948912164918) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 69825498701903) (lf 84671790792716) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 127553684439066) (lf 3244301) (lf 3244301))) (node (node (lf 99516071190675) (lf 139646432886812) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819325083) (lf 1117015860944044110) (lf 12819325083) (lf 12819325083)) (node (lf 128108608413863) (lf 5903651735997144842254) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457359) (lf 7010591501604692099110) (lf 3457359) (lf 3457359))) (node (node (lf 4228046863) (lf 1135001672419295276) (lf 4228046863) (lf 4228046863)) (node (lf 7047028805) (lf 1022418280415428628) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 5903651739295679725588) (lf 7584211047) (lf 7584211047)) (lf 95666571690012))) (node (node (node (lf 1597587) (lf 139646903238710) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1144013269854765108) (lf 1417261) (lf 1417261)) (node (lf 16577519767) (lf 1022438076188426328) (lf 16577519767) (lf 16577519767)) (node (lf 136905775456473) (lf 104463671476246) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 79174300680324) (lf 1144046255673950320) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959873587) (lf 1144046255204073526) (lf 3959873587) (lf 3959873587)) (node (lf 53332555800609) (lf 6494001588452941152268) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277089) (lf 7969822190140798730272) (lf 3277089) (lf 3277089))) (node (node (lf 3825475609) (lf 138546787221532) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 9150666047623862812768) (lf 1564735) (lf 1564735)) (node (lf 132506789404873) (lf 7674566188674247294990) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375461) (lf 120958090969136) (lf 3375461) (lf 3375461))) (node (node (lf 15100813457) (lf 8855446056262632734764) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 1022418280818081818) (lf 1663171) (lf 1663171)) (node (lf 62129454063665) (lf 7674566191972782178324) (lf 62129454063665) (lf 62129454063665)) (lf 136347495137285))) (node (node (node (lf 581639) (lf 126452763508812) (lf 581639) (lf 581639)) (node (lf 15906218149) (lf 1116991671688085556) (lf 15906218149) (lf 15906218149)) (node (lf 2040025) (lf 8117206980551277395980) (lf 2040025) (lf 2040025)) (node (lf 1711436586065756268) (lf 8560009910810986151962) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957263) (lf 1135001672419213340) (lf 5435957263) (lf 5435957263)) (node (lf 12148170901) (lf 1135009369000886330) (lf 12148170901) (lf 12148170901)) (node (lf 1013431976714764448) (lf 7674737324360576057356) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211569) (lf 7969930276531855818784) (lf 3211569) (lf 3211569))) (node (node (lf 12550627475) (lf 1080989262411497500) (lf 12550627475) (lf 12550627475)) (node (lf 1564857) (lf 9372063008604333998182) (lf 1564857) (lf 1564857)) (node (lf 909387) (lf 6789194530728616263694) (lf 909387) (lf 909387)) (node (lf 3375473) (lf 114361960628286) (lf 3375473) (lf 3375473))) (node (node (lf 6641602578041397330052) (lf 810743594062610478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 43435743043599) (lf 1022439171941974048) (lf 43435743043599) (lf 43435743043599)) (node (lf 958515) (lf 7969849205141493235732) (lf 958515) (lf 958515)) (lf 1008900883457245228))) (node (node (node (lf 1253509) (lf 1026943869269082208) (lf 1253509) (lf 1253509)) (node (lf 105015240155279) (lf 9372080995515052818484) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832722075) (lf 81373255860236) (lf 14832722075) (lf 14832722075)) (node (lf 140204243140798) (lf 7674701303260138422298) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14027202705) (lf 98961147199516) (lf 14027202705) (lf 14027202705)) (node (lf 11511025036863824265240) (lf 9372062984415078187066) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134705812644005) (lf 7010429358823966933006) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473723) (lf 8560036937906308562980) (lf 3473723) (lf 3473723))) (node (node (lf 2214813719) (lf 8412499018511429255212) (lf 2214813719) (lf 2214813719)) (node (lf 11953940561512800755716) (lf 1022431474018287628) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941613) (lf 7305793436785970806798) (lf 1941613) (lf 1941613)) (node (lf 3441021) (lf 122059079008326) (lf 3441021) (lf 3441021))) (node (node (lf 1384489) (lf 8264979110216524578862) (lf 1384489) (lf 1384489)) (node (lf 101553310987325458780586000) (lf 1022438072832983078) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566565) (lf 6125012669280108625942) (lf 8389566565) (lf 8389566565)) (lf 1080959577006932014)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263507337270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 9371972905825460846638) (lf 15637881001) (lf 15637881001)) (node (lf 134155184308420) (lf 15235317828) (lf 134155184308420) (lf 134155184308420)) (node (lf 16712130791) (lf 7231871356900223533078) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624270987) (lf 1117018059967332359) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 1080987063388209206) (lf 16174686383) (lf 16174686383)) (node (lf 1843423) (lf 6789122472035066576908) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 7674584212968361459744) (lf 3178773) (lf 3178773))) (node (node (lf 810731505810817156) (lf 1026922976333217820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1135033558256894030) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076843046387410583718) (lf 6789095451536813932558) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260753) (lf 104464745218086) (lf 3260753) (lf 3260753))) (node (node (lf 10551960966120767406094) (lf 8412553061706957799468) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 13490512069) (lf 1022435872601735188) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 7010456383720266088468) (lf 8523735143) (lf 8523735143)) (lf 102263507337244))) (node (node (node (lf 106501) (lf 102263507501114) (lf 106501) (lf 106501)) (node (lf 11068262641749675245580) (lf 8486340042399976734772) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 135254427353238) (lf 1044959922884509788) (lf 135254427353238) (lf 135254427353238)) (node (lf 136904835801273) (lf 120956346138646) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5301985295) (lf 1144052852743716988) (lf 5301985295) (lf 5301985295)) (node (lf 12148170899) (lf 102259816497210) (lf 12148170899) (lf 12148170899)) (node (lf 12986944728738600517664) (lf 7010555458514021908492) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162407) (lf 8117423164328507850784) (lf 3162407) (lf 3162407))) (node (node (lf 10805780631) (lf 126450682937372) (lf 10805780631) (lf 10805780631)) (node (lf 4228341807) (lf 9372063005305799114848) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803301) (lf 87970459942926) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539301) (lf 107764488110136) (lf 3539301) (lf 3539301))) (node (node (lf 11476967587) (lf 8486529189186280128556) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 1022438072027676698) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074449) (lf 87970862596116) (lf 132507192074449) (lf 132507192074449)) (lf 138546786828293))) (node (node (node (lf 1630343) (lf 139646903238732) (lf 1630343) (lf 1630343)) (node (lf 26941189349415) (lf 9298167918430513791028) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101272217) (lf 5903624713299868942348) (lf 15101272217) (lf 15101272217)) (node (lf 16980484317) (lf 6494001596149522546714) (lf 16980484317) (lf 16980484317))) (node (node (lf 3288604689) (lf 837765192095219740) (lf 3288604689) (lf 3288604689)) (node (lf 12148056213) (lf 9150593969139103825978) (lf 12148056213) (lf 12148056213)) (node (lf 843875) (lf 8560226075896518934540) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 114359947362336) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236557) (lf 1080990361923141660) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515697) (lf 9372081028500401651824) (lf 1515697) (lf 1515697)) (node (lf 109412288176133264657432618) (lf 96766553096206) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3482023) (lf 120959030493246) (lf 3482023) (lf 3482023))) (node (node (lf 8412526040113757855876) (lf 837765192095285294) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 100949364644900102929465358) (lf 1022413883442593828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 7305793440084505690132) (lf 811059) (lf 811059)) (lf 1080958477495304236))) (node (node (node (lf 1384593) (lf 1035951068658057312) (lf 1384593) (lf 1384593)) (node (lf 131404458745999) (lf 1026922976333217846) (lf 131404458745999) (lf 131404458745999)) (node (lf 14765605018) (lf 7010438364923710062604) (lf 14765605018) (lf 14765605018)) (node (lf 3416479) (lf 8560145018799807512602) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 1080962874132037660) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 138546787237964) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003074085041039229092) (lf 8191020979543525720078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 96768029491236) (lf 3547567) (lf 3547567))) (node (node (lf 2214780943) (lf 810742496027377708) (lf 2214780943) (lf 2214780943)) (node (lf 12027628456416746422278) (lf 1044959917515800588) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584194605) (lf 108861181181966) (lf 7584194605) (lf 7584194605)) (node (lf 3359103) (lf 118761215164496) (lf 3359103) (lf 3359103))) (node (node (lf 7046766631) (lf 9297996778346138517550) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353681) (lf 936845486160740400) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712114405) (lf 7674539171474529533974) (lf 16712114405) (lf 16712114405)) (lf 1144009971924451374)))) (node (node (node (node (lf 1597573) (lf 123151745204231) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 9372026949020989390894) (lf 3959808043) (lf 3959808043)) (node (lf 134155184144532) (lf 1044959921408114758) (lf 134155184144532) (lf 134155184144532)) (node (lf 2023655) (lf 7010555464011580047382) (lf 2023655) (lf 2023655))) (node (node (lf 1155085) (lf 1080990363332509798) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 1080989262411497526) (lf 16174686377) (lf 16174686377)) (node (lf 1843297) (lf 7969714092754625363980) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 8191102054232423186464) (lf 3293461) (lf 3293461))) (node (node (lf 1253401) (lf 1135009369000722460) (lf 1253401) (lf 1253401)) (node (lf 2072763) (lf 1135043453861691470) (lf 2072763) (lf 2072763)) (node (lf 66527500755045) (lf 7969687072256372719630) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277145) (lf 8560118009296671146032) (lf 3277145) (lf 3277145))) (node (node (lf 2214830105) (lf 1026915279751970860) (lf 2214830105) (lf 2214830105)) (node (lf 14027399365) (lf 1022401787874983958) (lf 14027399365) (lf 14027399365)) (node (lf 7449731119) (lf 8559982885914686996500) (lf 7449731119) (lf 7449731119)) (lf 8926117916))) (node (node (node (lf 1155205) (lf 1080966174076698682) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786243596) (lf 1008905279020564532) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1549304248956297288) (lf 5460875833932270125068) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9187586568371679461560) (lf 6125039693076896153626) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 79174434898054) (lf 837764092583575580) (lf 79174434898054) (lf 79174434898054)) (node (lf 1482805) (lf 1080966172667117626) (lf 1482805) (lf 1482805)) (node (lf 123710025179297) (lf 7010591487311040937996) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 7674728328156437577760) (lf 3440941) (lf 3440941))) (node (node (lf 12416393365) (lf 139646433083420) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672815) (lf 9298240002412830916708) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150666052579048063144) (lf 7231862345302922264590) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457383) (lf 120958627840056) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 9371972904725949218860) (lf 1351717) (lf 1351717)) (node (lf 51132727140365) (lf 1022408385615937568) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789224625) (lf 7231871355800711905300) (lf 132506789224625) (lf 132506789224625)) (lf 139646903238684))) (node (node (node (lf 598041) (lf 126452763508814) (lf 598041) (lf 598041)) (node (lf 26941189316623) (lf 9371972909123995729972) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711950553) (lf 6789068428839538032652) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529086) (lf 7010555466210603302938) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715087) (lf 1026916379263352860) (lf 10805715087) (lf 10805715087)) (node (lf 31339772698647) (lf 8855464078357723643962) (lf 31339772698647) (lf 31339772698647)) (node (lf 1859747) (lf 120955675049996) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 8191345248612301635616) (lf 3424567) (lf 3424567))) (node (node (lf 51129237069837) (lf 1117024657037197340) (lf 51129237069837) (lf 51129237069837)) (node (lf 104465954111648) (lf 1022399588180606988) (lf 104465954111648) (lf 104465954111648)) (node (lf 1941675) (lf 7231979438893234110478) (lf 1941675) (lf 1941675)) (node (lf 3424633) (lf 8191246189211708604484) (lf 3424633) (lf 3424633))) (node (node (lf 88859811084653856798556166) (lf 1026916379263418414) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434573) (lf 1022431475628900388) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023651) (lf 8117504222524730900500) (lf 2023651) (lf 2023651)) (lf 810743599364210734))) (node (node (node (lf 1646761) (lf 1117015860944044039) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1144016568389681206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332555702301) (lf 6125012663782550487052) (lf 53332555702301) (lf 53332555702301)) (node (lf 3383707) (lf 108861986488346) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 102258474139676) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424494424216) (lf 1135030259721961548) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1892455) (lf 5903633721598635327502) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 107763145932836) (lf 3162439) (lf 3162439))) (node (node (lf 6375612431) (lf 9150395803058917769260) (lf 6375612431) (lf 6375612431)) (node (lf 1035937878814244998) (lf 1022413881966198798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389500973) (lf 120955809267726) (lf 8389500973) (lf 8389500973)) (node (lf 3473791) (lf 122059750096976) (lf 3473791) (lf 3473791))) (node (node (lf 3825606697) (lf 1080959575597350958) (lf 3825606697) (lf 3825606697)) (node (lf 131956429430928) (lf 11812167728) (lf 131956429430928) (lf 131956429430928)) (node (lf 2072821) (lf 84672461881366) (lf 2072821) (lf 2072821)) (lf 98964972617780))))) (node (node (node (node (node (lf 90119) (lf 1035926879268028468) (lf 90119) (lf 90119)) (node (lf 12416524455) (lf 1116988373153202222) (lf 12416524455) (lf 12416524455)) (node (lf 14832836757) (lf 1022438074040942648) (lf 14832836757) (lf 14832836757)) (node (lf 8523817079) (lf 7010483406417541988374) (lf 8523817079) (lf 8523817079))) (node (node (lf 5033271307) (lf 1144037459580928096) (lf 5033271307) (lf 5033271307)) (node (lf 62125695672337) (lf 139646433067062) (lf 62125695672337) (lf 62125695672337)) (node (lf 2072797) (lf 8117261023746805940236) (lf 2072797) (lf 2072797)) (node (lf 3293449) (lf 118757591285786) (lf 3293449) (lf 3293449))) (node (node (lf 10182728842672787832836) (lf 131948911968284) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104749883086422042) (lf 1144046255204073548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 131407277777095) (lf 8117243010447808053262) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 7010555472807673069606) (lf 3457357) (lf 3457357))) (node (node (lf 4228079631) (lf 1008900880973873196) (lf 4228079631) (lf 4228079631)) (node (lf 7047028807) (lf 1022401787740766228) (lf 7047028807) (lf 7047028807)) (node (lf 16980484325) (lf 7010438369321756573716) (lf 16980484325) (lf 16980484325)) (node (lf 123154228576263) (lf 122060555403356) (lf 123154228576263) (lf 123154228576263)))) (node (node (node (lf 1335435) (lf 138546787041285) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 1080962874132054068) (lf 11745452171) (lf 11745452171)) (node (lf 16577667223) (lf 1044959922079203408) (lf 16577667223) (lf 16577667223)) (node (lf 13872496543863466164280) (lf 7969849206241004863510) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 81000834017446539126980612) (lf 1144040758115811430) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1144040757645852726) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018337) (lf 7231862344203410636812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490079) (lf 96767761055776) (lf 3490079) (lf 3490079))) (node (node (lf 2214797333) (lf 126450682920988) (lf 2214797333) (lf 2214797333)) (node (lf 2072749) (lf 8855473106447699329120) (lf 2072749) (lf 2072749)) (node (lf 132506789404901) (lf 6493974567954688507918) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408225) (lf 108863462883376) (lf 3408225) (lf 3408225))) (node (node (lf 53328528777233) (lf 1135001672419491884) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638143177) (lf 1022407285701640218) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 6789122476433113088020) (lf 16040911023) (lf 16040911023)) (lf 125353251864604))) (node (node (node (lf 122887) (lf 123154228576332) (lf 122887) (lf 122887)) (node (lf 11879686285) (lf 1008905279020580916) (lf 11879686285) (lf 11879686285)) (node (lf 12691900407449987383320) (lf 7010402336126691033100) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007675) (lf 7969714100451206758426) (lf 1007675) (lf 1007675))) (node (node (lf 1140973581) (lf 1035922479140667420) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741415444) (lf 1035930175722340410) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709622460577) (lf 8191210129628363997196) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440943) (lf 7969885240535582031904) (lf 3440943) (lf 3440943))) (node (node (lf 7969822190145161576596) (lf 1135030259721961500) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325167) (lf 9298240003512342544486) (lf 17114325167) (lf 17114325167)) (node (lf 909421) (lf 7674593210272011567118) (lf 909421) (lf 909421)) (node (lf 3457387) (lf 7969930293024530235454) (lf 3457387) (lf 3457387))) (node (node (lf 88255274378863047984037892) (lf 9372026947921477763116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 52232238784583) (lf 1022431475360464928) (lf 52232238784583) (lf 52232238784583)) (node (lf 1085498367650955440) (lf 7969822183543728963604) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 837764097616855084))) (node (node (node (lf 1384583) (lf 138547525812302) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 9372026952319524274228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136904298930329) (lf 8117234002149041668108) (lf 136904298930329) (lf 136904298930329)) (node (lf 140203773386943) (lf 101165404979226) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14026940557) (lf 1144009971319816220) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 9150666026733141884986) (lf 1515577) (lf 1515577)) (node (lf 107598678076771388835266596) (lf 5903624714399380570126) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 7010510435711887654948) (lf 3359035) (lf 3359035))) (node (node (lf 10478164982626875818004) (lf 1144052852273938460) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 55530505150531) (lf 1022418279878557708) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859755) (lf 8191210130727875624974) (lf 1859755) (lf 1859755)) (node (lf 3375485) (lf 127556503011396) (lf 3375485) (lf 3375485))) (node (node (lf 1035920284480454790) (lf 1144009971319881774) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843418129) (lf 1022425978204897318) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389599349) (lf 122055723565076) (lf 8389599349) (lf 8389599349)) (lf 1008901982968873006)))) (node (node (node (node (lf 155659) (lf 1116991672695062580) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 9150593962542034059310) (lf 15637749925) (lf 15637749925)) (node (lf 14832672917) (lf 1044959920871243838) (lf 14832672917) (lf 14832672917)) (node (lf 8523800631) (lf 8191075027137100775446) (lf 8523800631) (lf 8523800631))) (node (node (lf 13624254603) (lf 1080989263820882020) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 138546787237942) (lf 11879702701) (lf 11879702701)) (node (lf 6510338127) (lf 6051252709085342334988) (lf 6510338127) (lf 6510338127)) (node (lf 3260685) (lf 6125057710773940551712) (lf 3260685) (lf 3260685))) (node (node (lf 10268876947) (lf 102259682131996) (lf 10268876947) (lf 10268876947)) (node (lf 12550824091) (lf 1135030259721961550) (lf 12550824091) (lf 12550824091)) (node (lf 135805189808295) (lf 6051225688587089690638) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490127) (lf 8560118003799113007142) (lf 3490127) (lf 3490127))) (node (node (lf 6375530511) (lf 1144008871808253996) (lf 6375530511) (lf 6375530511)) (node (lf 5973352521) (lf 1022421578950361108) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 6125012668180596998164) (lf 8523751535) (lf 8523751535)) (lf 98964972404764))) (node (node (node (lf 1597603) (lf 139646432886791) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 837768491838160948) (lf 24741897609229) (lf 24741897609229)) (node (lf 135254830153926) (lf 1022439175700070488) (lf 135254830153926) (lf 135254830153926)) (node (lf 136905775456441) (lf 8117504223624242528278) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 94567463469188) (lf 1135043454465704056) (lf 94567463469188) (lf 94567463469188)) (node (lf 3959840803) (lf 1135043453861691446) (lf 3959840803) (lf 3959840803)) (node (lf 53332555735073) (lf 7010510422517748121612) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227941) (lf 101165807632416) (lf 3227941) (lf 3227941))) (node (node (lf 5972959257) (lf 139646433067036) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148527) (lf 9298240000213807661152) (lf 34638576148527) (lf 34638576148527)) (node (lf 132506789404841) (lf 7969714093854136991758) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391845) (lf 122057602613296) (lf 3391845) (lf 3391845))) (node (node (lf 123156108083344) (lf 9150593961442522431532) (lf 123156108083344) (lf 123156108083344)) (node (lf 1663115) (lf 1022421579353014298) (lf 1663115) (lf 1663115)) (node (lf 13577312605488510992464) (lf 7969714097152671875092) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 136348368306204))) (node (node (node (lf 1171591) (lf 131950321729612) (lf 1171591) (lf 1171591)) (node (lf 15906218125) (lf 1135006070466002996) (lf 15906218125) (lf 15906218125)) (node (lf 1777817) (lf 8190993956846249820172) (lf 1777817) (lf 1777817)) (node (lf 1711436586065756252) (lf 87971265249306) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2214731789) (lf 1144008871808172060) (lf 2214731789) (lf 2214731789)) (node (lf 12416622757) (lf 8412724206189379584058) (lf 12416622757) (lf 12416622757)) (node (lf 1013431976446263456) (lf 7969885229540465754124) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244337) (lf 8117504229121800667168) (lf 3244337) (lf 3244337))) (node (node (lf 12550627467) (lf 1117018059967332380) (lf 12550627467) (lf 12550627467)) (node (lf 1564849) (lf 9372081023002843512934) (lf 1564849) (lf 1564849)) (node (lf 909355) (lf 7305703364793423233038) (lf 909355) (lf 909355)) (node (lf 3408241) (lf 8117540274411494113342) (lf 3408241) (lf 3408241))) (node (node (lf 8412490009117514285188) (lf 810743595539005486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 52232104501263) (lf 1044959918857977888) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007735) (lf 8117423157731438084116) (lf 1007735) (lf 1007735)) (lf 1026915281966759980))) (node (node (node (lf 1384581) (lf 1026943869403299936) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 102259682132022) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966939803) (lf 5682272791614206427148) (lf 14966939803) (lf 14966939803)) (node (lf 140203706269886) (lf 7969849208440028119066) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1204243) (lf 98961281417244) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750364184) (lf 9372080998813587701818) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 128108474179749) (lf 7305577264003856629774) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 91270471270436) (lf 3506491) (lf 3506491))) (node (node (lf 2214813711) (lf 9297942734051098345516) (lf 2214813711) (lf 2214813711)) (node (lf 15369543875) (lf 1022435872064864268) (lf 15369543875) (lf 15369543875)) (node (lf 7584194661) (lf 7674728318260832927758) (lf 7584194661) (lf 7584194661)) (node (lf 3473789) (lf 127556637229126) (lf 3473789) (lf 3473789))) (node (node (lf 2751782949) (lf 8412553062806469427246) (lf 2751782949) (lf 2751782949)) (node (lf 101553901350691461298454544) (lf 1044959919260631078) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566517) (lf 6493947550754970746902) (lf 8389566517) (lf 8389566517)) (lf 1116988374025961518)))) (node (node (node (node (lf 1138821) (lf 8926101558) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 9371981913024715604014) (lf 1400875) (lf 1400875)) (node (lf 120960776175764) (lf 1022431477910601798) (lf 120960776175764) (lf 120960776175764)) (node (lf 2040055) (lf 7305658333195195957270) (lf 2040055) (lf 2040055))) (node (node (lf 11476885643) (lf 1135032459349426276) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833321) (lf 1117015860944044086) (lf 132503030833321) (lf 132503030833321)) (node (lf 17114603743) (lf 7010483400919983849484) (lf 17114603743) (lf 17114603743)) (node (lf 3195157) (lf 90170691190816) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 1035930175722176540) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 1117024657037197390) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076870067985174806694) (lf 7010456380421731205134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 8191291208715307974694) (lf 3342673) (lf 3342673))) (node (node (lf 10551960982613844508694) (lf 8486340038001930223660) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14027399367) (lf 1022438071625023508) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 7969687075554907602964) (lf 7449927727) (lf 7449927727)) (lf 8926101532))) (node (node (node (lf 172037) (lf 1008908580038639674) (lf 172037) (lf 172037)) (node (lf 11068532859376786292772) (lf 9150422829054728552500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 135254830006422) (lf 15235514460) (lf 135254830006422) (lf 135254830006422)) (node (lf 1121531563521933528) (lf 122055857782806) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 81605370723237347941498886) (lf 783720896249823260) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 1008908577555447866) (lf 12550824099) (lf 12550824099)) (node (lf 12986944728738600452128) (lf 7674638245168773726220) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 8191210140623480274976) (lf 3309863) (lf 3309863))) (node (node (lf 12416393367) (lf 131948912164892) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 9372081019704308629600) (lf 69823216705583) (lf 69823216705583)) (node (lf 136905372803273) (lf 6125057700878335901710) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359079) (lf 8191291218610912624696) (lf 3359079) (lf 3359079))) (node (node (lf 12013838499) (lf 8855464070661142249516) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688525) (lf 1044959918455324698) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507191877809) (lf 7231862348601457147924) (lf 132507191877809) (lf 132507191877809)) (lf 138547391594524))) (node (node (node (lf 204807) (lf 123154228576334) (lf 204807) (lf 204807)) (node (lf 34637904994347) (lf 9371954894725486215220) (lf 34637904994347) (lf 34637904994347)) (node (lf 16711885001) (lf 6051198665889813790732) (lf 16711885001) (lf 16711885001)) (node (lf 139104597410012) (lf 7010510430214329516058) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 5436088337) (lf 95662612267036) (lf 5436088337) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 9298167921729048674362) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876195) (lf 114358605185036) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 8117540257918819696672) (lf 3473717) (lf 3473717))) (node (node (lf 51129505521691) (lf 1117019159478976540) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515681) (lf 9372081032898448162936) (lf 1515681) (lf 1515681)) (node (lf 1958125) (lf 7305739393590442262542) (lf 1958125) (lf 1958125)) (node (lf 3506545) (lf 122058542137406) (lf 3506545) (lf 3506545))) (node (node (lf 1368103) (lf 95662612332590) (lf 1368103) (lf 1368103)) (node (lf 100949364644899552838074382) (lf 1022418281489170468) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023669) (lf 8560172037099036901396) (lf 2023669) (lf 2023669)) (lf 1116987274514333740))) (node (node (node (lf 1646737) (lf 1080987064797626464) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 1080966172666970166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14899822746) (lf 8191029985643268849676) (lf 14899822746) (lf 14899822746)) (node (lf 3482023) (lf 104463939911706) (lf 3482023) (lf 3482023))) (node (node (lf 10403094675) (lf 1116991671687872540) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 139646433083468) (lf 16711622837) (lf 16711622837)) (node (lf 8707908163813707907236) (lf 8559955861018387841038) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195205) (lf 7674674287159932289060) (lf 3195205) (lf 3195205))) (node (node (lf 4228128791) (lf 8264952087519248678956) (lf 4228128791) (lf 4228128791)) (node (lf 12027736542807803314182) (lf 15234859020) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8389501029) (lf 8191291195521168441358) (lf 8389501029) (lf 8389501029)) (node (lf 3383707) (lf 8191345275000580702288) (lf 3383707) (lf 3383707))) (node (node (lf 3288670245) (lf 9371783754641110941742) (lf 3288670245) (lf 3288670245)) (node (lf 131956429430984) (lf 1022431476434206768) (lf 131956429430984) (lf 131956429430984)) (node (lf 2040053) (lf 7969687076654419230742) (lf 2040053) (lf 2040053)) (lf 98964972421172)))) (node (node (node (node (lf 1138823) (lf 125353251864630) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 9372062977818008420398) (lf 11745468587) (lf 11745468587)) (node (lf 14967054535) (lf 15235334214) (lf 14967054535) (lf 14967054535)) (node (lf 2039929) (lf 96767089967126) (lf 2039929) (lf 2039929))) (node (node (lf 42334217674763) (lf 1117019159478976517) (lf 42334217674763) (lf 42334217674763)) (node (lf 16174686353) (lf 1117018059967332406) (lf 16174686353) (lf 16174686353)) (node (lf 53332690051161) (lf 8191075021639542636556) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162391) (lf 6789194540624220913696) (lf 3162391) (lf 3162391))) (node (node (lf 1677910037) (lf 1144016568389681180) (lf 1677910037) (lf 1677910037)) (node (lf 12550840493) (lf 8486529217773582450784) (lf 12550840493) (lf 12550840493)) (node (lf 66528037642343) (lf 8117261024846317568014) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293529) (lf 101166881374256) (lf 3293529) (lf 3293529))) (node (node (lf 2214830097) (lf 1080958476085723180) (lf 2214830097) (lf 2214830097)) (node (lf 14564270277) (lf 1022431474689376278) (lf 14564270277) (lf 14564270277)) (node (lf 16175194343) (lf 84672327663636) (lf 16175194343) (lf 16175194343)) (lf 5234720775))) (node (node (node (lf 1220741) (lf 1116994971095728186) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 1026919677798481972) (lf 97318390292621) (lf 97318390292621)) (node (lf 1549291054346862616) (lf 5682236762817187397644) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 1121531562716496056) (lf 6493974574551758274586) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 783705509597364358) (lf 94563100622876) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638464533) (lf 1116994970222952506) (lf 31339638464533) (lf 31339638464533)) (node (lf 123710025113761) (lf 101164465455116) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 7969876233336327274528) (lf 3457325) (lf 3457325))) (node (node (lf 14563877013) (lf 1026943867054456860) (lf 14563877013) (lf 14563877013)) (node (lf 8523341879) (lf 9372026978707803340900) (lf 8523341879) (lf 8523341879)) (node (lf 8855486620552901755048) (lf 7305649321597894688782) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260777) (lf 122058139484216) (lf 3260777) (lf 3260777))) (node (node (lf 55528357437477) (lf 8855473077860397006892) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132458639373) (lf 1022413883174158368) (lf 51132458639373) (lf 51132458639373)) (node (lf 1085498367919587536) (lf 7010555462912068419604) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 139646432673799))) (node (node (node (lf 79791760605869320014184452) (lf 131950321729614) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 8855473082258443518004) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101272217) (lf 7010429357724455305228) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902398014) (lf 8191147086930162090010) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456911) (lf 1035923578652311580) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 9371972912422530613306) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876069) (lf 122055186694156) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 8560280130087163756576) (lf 3473719) (lf 3473719))) (node (node (lf 18143888187405) (lf 1135039055815114780) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1022401787203895308) (lf 4765294659) (lf 4765294659)) (node (lf 1958115) (lf 7305766415188206534670) (lf 1958115) (lf 1958115)) (node (lf 3449251) (lf 8191291225207982391364) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120685952419553286) (lf 1035923578652377134) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192783) (lf 1022435873675477028) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023603) (lf 114359142055956) (lf 2023603) (lf 2023603)) (lf 95666437537838))) (node (node (node (lf 7379454317793767374980) (lf 1117015861950873696) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 5235114038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 68725987057693) (lf 6493947545257412608012) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178761) (lf 8117504225823265783834) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 5100716060) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1144037459110920268) (lf 1531963) (lf 1531963)) (node (lf 57731273252903) (lf 6051207674188580175886) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 8191291207615796346916) (lf 3227975) (lf 3227975))) (node (node (lf 6375858209) (lf 9371756731943835041836) (lf 6375858209) (lf 6375858209)) (node (lf 1646665) (lf 936826794463068174) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 122055320911886) (lf 7315497005) (lf 7315497005)) (node (lf 3506559) (lf 127557308317776) (lf 3506559) (lf 3506559))) (node (node (lf 7046832169) (lf 1116988373153185838) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069898621072) (lf 1022421581366280248) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007269) (lf 6051252714582900473878) (lf 2007269) (lf 2007269)) (lf 1008905279020367877))))) (node (node (node (node (node (lf 155655) (lf 1080962875541815348) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 1135002771931119662) (lf 15637749927) (lf 15637749927)) (node (lf 16443449541) (lf 1044959920468590648) (lf 16443449541) (lf 16443449541)) (node (lf 8121147495) (lf 7674566193072293806102) (lf 8121147495) (lf 8121147495))) (node (node (lf 9597722763) (lf 1144037459110920199) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 123151745400886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16980386013) (lf 8191048000041778364428) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 120956614574106) (lf 3326217) (lf 3326217))) (node (node (lf 10182836929063844724740) (lf 136347495350300) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124557991190806554) (lf 1144052852273938508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131407277777063) (lf 8191029986742780477454) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359055) (lf 8560081975002093977638) (lf 3359055) (lf 3359055))) (node (node (lf 6375563279) (lf 1026915279751790636) (lf 6375563279) (lf 6375563279)) (node (lf 5436416069) (lf 1022405086275698708) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 8191029990041315360788) (lf 15906676909) (lf 15906676909)) (node (lf 94566925828124) (lf 127558113624156) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 1597579) (lf 138547391594550) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 1116991671687888948) (lf 12550758563) (lf 12550758563)) (node (lf 14966907031) (lf 13959454800) (lf 14966907031) (lf 14966907031)) (node (lf 13872496543863466033208) (lf 8117423158830949711894) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 81000834017453136398098436) (lf 1144040758250029158) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3557187619) (lf 1117024657037197366) (lf 3557187619) (lf 3557187619)) (node (lf 53332689952801) (lf 8117306059743079727116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 7010591498306157215776) (lf 3211553) (lf 3211553))) (node (node (lf 3825410069) (lf 131948912148508) (lf 3825410069) (lf 3825410069)) (node (lf 16980025517) (lf 9150621011627589025888) (lf 16980025517) (lf 16980025517)) (node (lf 136904835916005) (lf 6789122473134578204686) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490145) (lf 114361021104176) (lf 3490145) (lf 3490145))) (node (node (lf 10625756950164750401552) (lf 8412724198492798189612) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1663051) (lf 1022408385213284378) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7010483405318030360596) (lf 17114718383) (lf 17114718383)) (lf 125353386082332))) (node (node (node (lf 188423) (lf 123151745384455) (lf 188423) (lf 188423)) (node (lf 15906250925) (lf 1026919677798498356) (lf 15906250925) (lf 15906250925)) (node (lf 1843417) (lf 7305550241306580729868) (lf 1843417) (lf 1843417)) (node (lf 2072701) (lf 8117288053041151606810) (lf 2072701) (lf 2072701))) (node (node (lf 2214731791) (lf 1080958476085461020) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740181) (lf 1080966172667134010) (lf 101716973740181) (lf 101716973740181)) (node (lf 1013431976714764496) (lf 104463000387596) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457327) (lf 8560181050895361425440) (lf 3457327) (lf 3457327))) (node (node (lf 1269787) (lf 1144037459110920220) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 9372026979807314968678) (lf 140200551866543) (lf 140200551866543)) (node (lf 892971) (lf 8560036925811680657422) (lf 892971) (lf 892971)) (node (lf 3539307) (lf 8117504245614475083838) (lf 3539307) (lf 3539307))) (node (node (lf 125906229436579) (lf 9372062976718496792620) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535523106831) (lf 1022435873407041568) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085497268139327664) (lf 101165002326036) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 94566926090284))) (node (node (node (lf 1646727) (lf 139646903238734) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 9298276004821570879540) (lf 97318524510351) (lf 97318524510351)) (node (lf 14967087307) (lf 8191020978444014092300) (lf 14967087307) (lf 14967087307)) (node (lf 140204243271902) (lf 7231979445490303877146) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 11879587985) (lf 98959670804508) (lf 11879587985) (lf 11879587985)) (node (lf 31339772813353) (lf 9298239979323086733370) (lf 31339772813353) (lf 31339772813353)) (node (lf 130307766132933) (lf 6051198666989325418510) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803))) (node (node (lf 10478164982626875817996) (lf 783720896786710572) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55530505183301) (lf 1022421578413490188) (lf 55530505183301) (lf 55530505183301)) (node (lf 1663147) (lf 8560145012202737745934) (lf 1663147) (lf 1663147)) (node (lf 3391869) (lf 114362497499206) (lf 3391869) (lf 3391869))) (node (node (lf 1035923583082487942) (lf 837765193303277614) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192777) (lf 936839988602601510) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131109) (lf 127553281785876) (lf 8121131109) (lf 8121131109)) (lf 1026916381478387758)))) (node (node (node (node (lf 548875) (lf 1135006071070359604) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 9298167915131978907694) (lf 12416589993) (lf 12416589993)) (node (lf 16443482261) (lf 12751495230) (lf 16443482261) (lf 16443482261)) (node (lf 7986798647) (lf 87970996813846) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403045515) (lf 1117018059967332357) (lf 10403045515) (lf 10403045515)) (node (lf 132503030849709) (lf 139646433083446) (lf 132503030849709) (lf 132503030849709)) (node (lf 8523620447) (lf 6125039685380314759180) (lf 8523620447) (lf 8523620447)) (node (lf 3326221) (lf 6493992592248802672672) (lf 3326221) (lf 3326221))) (node (node (lf 12147925139) (lf 102259816349724) (lf 12147925139) (lf 12147925139)) (node (lf 12550758555) (lf 1144037459110920270) (lf 12550758555) (lf 12550758555)) (node (lf 9076870068535266394310) (lf 6125012664882062114830) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211601) (lf 101166210285606) (lf 3211601) (lf 3211601))) (node (node (lf 6375858199) (lf 837764093791649836) (lf 6375858199) (lf 6375858199)) (node (lf 7047094345) (lf 1022425976996937748) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 6493947549655459119124) (lf 7584211023) (lf 7584211023)) (lf 98965106622492))) (node (node (node (lf 7158066364012550996100) (lf 139647037456438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 837768491972378676) (lf 26941055082509) (lf 26941055082509)) (node (lf 122060287819926) (lf 1044959922616074328) (lf 122060287819926) (lf 122060287819926)) (node (lf 136905775325369) (lf 114359276273686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 94567664820356) (lf 1144050653720461432) (lf 94567664820356) (lf 94567664820356)) (node (lf 12550840499) (lf 1144050653250650166) (lf 12550840499) (lf 12550840499)) (node (lf 53332287299617) (lf 7231871351402665394188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260709) (lf 7674701306558673305632) (lf 3260709) (lf 3260709))) (node (node (lf 5973155865) (lf 123151745400860) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 9372026976508780085344) (lf 4228341815) (lf 4228341815)) (node (lf 136904835915977) (lf 8117288046444081840142) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424613) (lf 127555160834096) (lf 3424613) (lf 3424613))) (node (node (lf 2617548835) (lf 9298167914032467279916) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 1022431474957811738) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577312605488510992432) (lf 8191075026037589147668) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 136347495137287))) (node (node (node (lf 1237127) (lf 136348368306252) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 8855446060660679245876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101272265) (lf 78074720927756) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065690716) (lf 7010501423015074758682) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3288473613) (lf 810743593928343580) (lf 3288473613) (lf 3288473613)) (node (lf 12416622741) (lf 8486511182484352008250) (lf 12416622741) (lf 12416622741)) (node (lf 1013430876934635680) (lf 7969930265536739541004) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309873) (lf 8191291205416773091360) (lf 3309873) (lf 3309873))) (node (node (lf 102264984453258) (lf 1135032458745249820) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564833) (lf 9298276037806919712880) (lf 1564833) (lf 1564833)) (node (lf 811051) (lf 7674638246268285353998) (lf 811051) (lf 811051)) (node (lf 3441009) (lf 8191327250706466537534) (lf 3441009) (lf 3441009))) (node (node (lf 8412526037914533249156) (lf 9150395804158429397038) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929465414) (lf 15235022880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974947) (lf 8191210134026410508308) (lf 974947) (lf 974947)) (lf 1026915282100977708))) (node (node (node (lf 1646725) (lf 1035951068523839584) (lf 1646725) (lf 1646725)) (node (lf 105015105904783) (lf 102259816349750) (lf 105015105904783) (lf 105015105904783)) (node (lf 14899970250) (lf 5903633720499123699724) (lf 14899970250) (lf 14899970250)) (node (lf 1148553160883421374) (lf 8117423161029972967450) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1543675923) (lf 1008905279020367900) (lf 1543675923) (lf 1543675923)) (node (lf 94300641405253634983526424) (lf 123151745400908) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 134705543946405) (lf 7969660050658608447502) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522875) (lf 6789194542823244169252) (lf 3522875) (lf 3522875))) (node (node (lf 4228128795) (lf 9371729710346070769708) (lf 4228128795) (lf 4228128795)) (node (lf 1026930679425286276) (lf 1022438071088152588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389533805) (lf 8191237152325639897102) (lf 8389533805) (lf 8389533805)) (node (lf 3506557) (lf 8117540284307098763344) (lf 3506557) (lf 3506557))) (node (node (lf 3288670247) (lf 8855274920576303972398) (lf 3288670247) (lf 3288670247)) (node (lf 101553901350691461164236816) (lf 15235072038) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852564533) (lf 6789095455934860443670) (lf 7852564533) (lf 7852564533)) (lf 1135002772535476270)))) (node (node (node (node (lf 1204357) (lf 8926117942) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 9150666020136072118318) (lf 3154485291) (lf 3154485291)) (node (lf 134155184308372) (lf 1022435875957178438) (lf 134155184308372) (lf 134155184308372)) (node (lf 17114783975) (lf 7674593214670058078230) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624369291) (lf 1144039658604183652) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 1135030259721961526) (lf 16174686381) (lf 16174686381)) (node (lf 17114603743) (lf 7305631306099873546252) (lf 17114603743) (lf 17114603743)) (node (lf 3227925) (lf 7010510433512864399392) (lf 3227925) (lf 3227925))) (node (node (lf 10256632912558071889926) (lf 1080966172666970140) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1532085) (lf 1135039055815114830) (lf 1532085) (lf 1532085)) (node (lf 1908841) (lf 7305604285601620901902) (lf 1908841) (lf 1908841)) (node (lf 3211609) (lf 120957419880486) (lf 3211609) (lf 3211609))) (node (node (lf 10551960982613844508686) (lf 9371783753541599313964) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14564270279) (lf 1044959918052671508) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 8117261028144852451348) (lf 8523735119) (lf 8523735119)) (lf 9060319260))) (node (node (node (lf 303109) (lf 1026922978548154426) (lf 303109) (lf 303109)) (node (lf 11068532859376786292748) (lf 9371783757939645825076) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1777753) (lf 15235530846) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933496) (lf 127553416003606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 96216999387275) (lf 810742494416699420) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550824083) (lf 1026922976333365306) (lf 12550824083) (lf 12550824083)) (node (lf 123710025212065) (lf 8117360102938608271372) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375405) (lf 104464342564896) (lf 3375405) (lf 3375405))) (node (node (lf 14563877015) (lf 136347495546908) (lf 14563877015) (lf 14563877015)) (node (lf 8523341883) (lf 9298194966416557129828) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803241) (lf 6493992582353198022670) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408231) (lf 114361557975096) (lf 3408231) (lf 3408231))) (node (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140421) (lf 15234973722) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507057856721) (lf 90169885884436) (lf 132507057856721) (lf 132507057856721)) (lf 138546786828295))) (node (node (node (lf 335879) (lf 123151745400839) (lf 335879) (lf 335879)) (node (lf 26941189349391) (lf 8855464075059188760628) (lf 26941189349391) (lf 26941189349391)) (node (lf 16711884953) (lf 6124985642184786214924) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 8191102050933888303130) (lf 2089087) (lf 2089087))) (node (node (lf 5436219409) (lf 95662746484764) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930791) (lf 9371954898024021098554) (lf 34638441930791) (lf 34638441930791)) (node (lf 1892579) (lf 8117540246923703418892) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 8191327234213792120864) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 1135033558256893980) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 1022395190134030348) (lf 1450145) (lf 1450145)) (node (lf 1941731) (lf 8560117990604973473806) (lf 1941731) (lf 1941731)) (node (lf 3252619) (lf 127556100358206) (lf 3252619) (lf 3252619))) (node (node (lf 56628003282983) (lf 95662746550318) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712209) (lf 1022421580024102948) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 107762072190996) (lf 2007267) (lf 2007267)) (lf 1135001673023848492))) (node (node (node (lf 1384601) (lf 1117015860944044037) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 1116994970222805046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1810525) (lf 82472767504396) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 107762474844186) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 1135006070465789980) (lf 12013707411) (lf 12013707411)) (node (lf 16711622825) (lf 1080987063388209228) (lf 16711622825) (lf 16711622825)) (node (lf 9003056068993060733092) (lf 81373390077966) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 8560118002699601379364) (lf 3227973) (lf 3227973))) (node (node (lf 6375612439) (lf 8412526040109193527340) (lf 6375612439) (lf 6375612439)) (node (lf 15503794375) (lf 1022398488803180558) (lf 15503794375) (lf 15503794375)) (node (lf 7315693613) (lf 114358739402766) (lf 7315693613) (lf 7315693613)) (node (lf 3408255) (lf 8560280156475442823248) (lf 3408255) (lf 3408255))) (node (node (lf 3825541157) (lf 95662746730542) (lf 3825541157) (lf 3825541157)) (node (lf 123159329702032) (lf 11811971120) (lf 123159329702032) (lf 123159329702032)) (node (lf 16712114357) (lf 8117261029244364079126) (lf 16712114357) (lf 16712114357)) (lf 837768495663366196)))) (node (node (node (node (lf 1204359) (lf 126452763508790) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 9372080992216517935150) (lf 12550774955) (lf 12550774955)) (node (lf 16577716441) (lf 1022435876628267088) (lf 16577716441) (lf 16577716441)) (node (lf 66528305946681) (lf 7969822184643240591382) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 42334217805837) (lf 1117019159478976519) (lf 42334217805837) (lf 42334217805837)) (node (lf 8855234388183685070992) (lf 1135032458745249846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332690051153) (lf 8560009903114404757516) (lf 53332690051153) (lf 53332690051153)) (node (lf 3490077) (lf 7674638256163890004000) (lf 3490077) (lf 3490077))) (node (node (lf 2214797335) (lf 5235114012) (lf 2214797335) (lf 2214797335)) (node (lf 16980074677) (lf 8855464099248444571744) (lf 16980074677) (lf 16980074677)) (node (lf 66528037642341) (lf 8191048001141289992206) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342681) (lf 104465416306736) (lf 3342681) (lf 3342681))) (node (node (lf 6509830173) (lf 1144008871808434220) (lf 6509830173) (lf 6509830173)) (node (lf 15638012101) (lf 1022435872735952918) (lf 15638012101) (lf 15638012101)) (node (lf 17114734831) (lf 6051252713483388846100) (lf 17114734831) (lf 17114734831)) (lf 9060335644))) (node (node (node (lf 1351813) (lf 1135009369605242938) (lf 1351813) (lf 1351813)) (node (lf 11611234469) (lf 1080962874132234292) (lf 11611234469) (lf 11611234469)) (node (lf 1549304248956297240) (lf 5903597691702104670220) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1121530463204868280) (lf 6789122479731647971354) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 95667176464518) (lf 94563234840604) (lf 95667176464518) (lf 95667176464518)) (node (lf 11363716797751741530148) (lf 1135009369000869946) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890961617) (lf 7674701295563557027852) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 8560172043696106668064) (lf 3522861) (lf 3522861))) (node (node (lf 12416458905) (lf 1035951066443415580) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 9298276031209849946212) (lf 8523341871) (lf 8523341871)) (node (lf 9150634525732254580904) (lf 7674584203072756809742) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359083) (lf 127555697705016) (lf 3359083) (lf 3359083))) (node (node (lf 55528894308389) (lf 9371981911925203976236) (lf 55528894308389) (lf 55528894308389)) (node (lf 100344827939109294114947140) (lf 1022418281220735008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1085498367919587504) (lf 8117360107336654782484) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 783720902088310828))) (node (node (node (lf 1106053) (lf 136348368306254) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 9150620987438333214772) (lf 34637770711055) (lf 34637770711055)) (node (lf 16711885001) (lf 7231790286609372577804) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544365527102) (lf 96767358402586) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940559) (lf 1080959575597105180) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 8855473085556978401338) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 57731139018789) (lf 127552744914956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211577) (lf 120957017227296) (lf 3211577) (lf 3211577))) (node (node (lf 51129505521685) (lf 1144046255204073500) (lf 51129505521685) (lf 51129505521685)) (node (lf 13356277955) (lf 1022405085738827788) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 7674701296663068655630) (lf 1958091) (lf 1958091)) (node (lf 3473785) (lf 8560226106682844512324) (lf 3473785) (lf 3473785))) (node (node (lf 127005338427555) (lf 1080959575597170734) (lf 127005338427555) (lf 127005338427555)) (node (lf 62127843418185) (lf 1044959919126413348) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 8117540251321749930004) (lf 1859763) (lf 1859763)) (lf 837765197128482862))) (node (node (node (lf 1138699) (lf 1135030259721961477) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 123151745384502) (lf 1450033) (lf 1450033)) (node (lf 68725718491165) (lf 6789095450437302304780) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 8191291202118238208026) (lf 3211529) (lf 3211529))) (node (node (lf 801725406134829203) (lf 5234933788) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11585104751532957909034) (lf 1144039658134208588) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108203214782563847118798918) (lf 7010438366023221690382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 114360215797796) (lf 3342663) (lf 3342663))) (node (node (lf 1812127759) (lf 837764092583657516) (lf 1812127759) (lf 1812127759)) (node (lf 4899528773) (lf 1022431474152505358) (lf 4899528773) (lf 4899528773)) (node (lf 16175177957) (lf 127552879132686) (lf 16175177957) (lf 16175177957)) (node (lf 3539327) (lf 8191345279398627213400) (lf 3539327) (lf 3539327))) (node (node (lf 7046897705) (lf 1135002771931103278) (lf 7046897705) (lf 7046897705)) (node (lf 1080987069898621072) (lf 1022425979412856888) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16443547829) (lf 6125039690877872898070) (lf 16443547829) (lf 16443547829)) (lf 1008905281503756340))))) (node (node (node (node (node (lf 286727) (lf 1116991672560844852) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 1144009971320078382) (lf 11879653541) (lf 11879653541)) (node (lf 14564237461) (lf 15235219512) (lf 14564237461) (lf 14564237461)) (node (lf 8121147447) (lf 7969714098252183502870) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 1035953267547095140) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 125351037091894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1826911) (lf 8559982881516640485388) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 122056126218266) (lf 3195149) (lf 3195149))) (node (node (lf 10182836931263069331460) (lf 138546787041308) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819325107) (lf 1080987063388209230) (lf 12819325107) (lf 12819325107)) (node (lf 135805324288167) (lf 82472901722126) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408207) (lf 96768163708966) (lf 3408207) (lf 3408207))) (node (node (lf 6375858203) (lf 1080958476085542956) (lf 6375858203) (lf 6375858203)) (node (lf 5973286981) (lf 1022407285298987028) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 82473304375316) (lf 16980484269) (lf 16980484269)) (node (lf 95666437472284) (lf 127558247841886) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1335443) (lf 139646432886789) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 1135006070465806388) (lf 12550758539) (lf 12550758539)) (node (lf 16577716375) (lf 15235416144) (lf 16577716375) (lf 16577716375)) (node (lf 113643491687329514818043960) (lf 8191210135125922136086) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 774698310208405636) (lf 1135039056419192944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 1135039055815114806) (lf 3557187603) (lf 3557187603)) (node (lf 53332555800657) (lf 90169349013516) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244321) (lf 7674674284960909033504) (lf 3244321) (lf 3244321))) (node (node (lf 5972893717) (lf 136347495530524) (lf 5972893717) (lf 5972893717)) (node (lf 138550948823212) (lf 9371981940512506298464) (lf 138550948823212) (lf 138550948823212)) (node (lf 136905372803303) (lf 7010483402019495477262) (lf 136905372803303) (lf 136905372803303)) (node (lf 3514795) (lf 118759067680816) (lf 3514795) (lf 3514795))) (node (node (lf 15100813465) (lf 8486511174787770613804) (lf 15100813465) (lf 15100813465)) (node (lf 5302231115) (lf 1022413882771505178) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 7305631310497920057364) (lf 1974385) (lf 1974385)) (lf 126452897726492))) (node (node (node (lf 319495) (lf 125353251864652) (lf 319495) (lf 319495)) (node (lf 11611185293) (lf 1080962874132250676) (lf 11611185293) (lf 11611185293)) (node (lf 1777865) (lf 7969633027961332547596) (lf 1777865) (lf 1777865)) (node (lf 14020088513050675347548) (lf 8191075029336124031002) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3288473615) (lf 1116987273641295900) (lf 3288473615) (lf 3288473615)) (node (lf 12148170917) (lf 1116994970222968890) (lf 12148170917) (lf 12148170917)) (node (lf 8302034753247350751392) (lf 107761535320076) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522863) (lf 108862389141536) (lf 3522863) (lf 3522863))) (node (node (lf 3959660571) (lf 1035953265466703900) (lf 3959660571) (lf 3959660571)) (node (lf 139650796044462) (lf 9298276032309361573990) (lf 139650796044462) (lf 139650796044462)) (node (lf 909411) (lf 91268994875406) (lf 909411) (lf 909411)) (node (lf 3285391) (lf 8191291221909447508030) (lf 3285391) (lf 3285391))) (node (node (lf 125906229502117) (lf 9372080991117006307372) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232238784527) (lf 1022438072430329888) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 7674701299961603538964) (lf 974965) (lf 974965)) (lf 94566926106668))) (node (node (node (lf 1187973) (lf 1026943867054456837) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 9372062981116543303732) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967087259) (lf 8559955859918876213260) (lf 14967087259) (lf 14967087259)) (node (lf 140204243271870) (lf 7305766421785276301338) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14027071633) (lf 837768490630152220) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136309) (lf 9372026955618059157562) (lf 66524279136309) (lf 66524279136309)) (node (lf 130307766132901) (lf 6493920524759159963662) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440955) (lf 7674593222366639472676) (lf 3440955) (lf 3440955))) (node (node (lf 10478164980977407000588) (lf 6862972516317008347180) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953832472922519257092) (lf 1022425976460066828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071986468854513834) (lf 104463134605326) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3416479) (lf 8117540278809540624454) (lf 3416479) (lf 3416479))) (node (node (lf 1035923583015338118) (lf 837765193437495342) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192721) (lf 1022431475763118118) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131061) (lf 5903651740395191353366) (lf 8121131061) (lf 8121131061)) (lf 1035923580733145134)))) (node (node (node (node (lf 548883) (lf 1144013270325116980) (lf 548883) (lf 548883)) (node (lf 15637815465) (lf 9371954891426951331886) (lf 15637815465) (lf 15637815465)) (node (lf 16443285653) (lf 15235268670) (lf 16443285653) (lf 16443285653)) (node (lf 17114800375) (lf 6125057705276382412822) (lf 17114800375) (lf 17114800375))) (node (node (lf 11476787339) (lf 1117018060839911524) (lf 11476787339) (lf 11476787339)) (node (lf 11879702697) (lf 1026943867054456886) (lf 11879702697) (lf 11879702697)) (node (lf 8523604047) (lf 6493974566855176880140) (lf 8523604047) (lf 8523604047)) (node (lf 3162383) (lf 6789140497428692369440) (lf 3162383) (lf 3162383))) (node (node (lf 12147957909) (lf 1008908577555300380) (lf 12147957909) (lf 12147957909)) (node (lf 105015911276699) (lf 1080990361923141710) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870068535266394278) (lf 6493947546356924235790) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244369) (lf 7231979452087373643814) (lf 3244369) (lf 3244369))) (node (node (lf 6375858191) (lf 8264979109117012951084) (lf 6375858191) (lf 6375858191)) (node (lf 7047159881) (lf 1022431474555158548) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 6789095454835348815892) (lf 7584210991) (lf 7584210991)) (lf 8925921308))) (node (node (node (lf 1089541) (lf 102263507484730) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 8264979113515059462196) (lf 59926672416781) (lf 59926672416781)) (node (lf 135254830153878) (lf 15235481688) (lf 135254830153878) (lf 135254830153878)) (node (lf 136905641238713) (lf 118757322850326) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1171471) (lf 1144050653250650119) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 1144052852273938486) (lf 12148170915) (lf 12148170915)) (node (lf 12986944728738600517712) (lf 8560036924712169029644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309861) (lf 7969849211738563002400) (lf 3309861) (lf 3309861))) (node (node (lf 10268893333) (lf 125351037091868) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 9298276029010826690656) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904835915945) (lf 8191075022739054264334) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457381) (lf 104465953177656) (lf 3457381) (lf 3457381))) (node (node (lf 11208532131) (lf 9371954890327439704108) (lf 11208532131) (lf 11208532131)) (node (lf 51132458688581) (lf 1022435873004388378) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577312605488510795824) (lf 8560009907512451268628) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 136348502523932))) (node (node (node (lf 1368199) (lf 138547391594572) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 9150593965840568942644) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 5682263784414951669772) (lf 16711950553) (lf 16711950553)) (node (lf 14020088513050675347548) (lf 90170288537626) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5435957261) (lf 95661135872028) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 8855446063959214129210) (lf 101716973625493) (lf 101716973625493)) (node (lf 827491) (lf 8117504218126684389388) (lf 827491) (lf 827491)) (node (lf 3375413) (lf 8560226086891635212320) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236565) (lf 1144039658134208540) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308721) (lf 9372063014101892137072) (lf 12819308721) (lf 12819308721)) (node (lf 614443) (lf 8560081961807954444302) (lf 614443) (lf 614443)) (node (lf 3457393) (lf 118760007204926) (lf 3457393) (lf 3457393))) (node (node (lf 8412526040113556504708) (lf 9371756733043346669614) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364581849158054887438) (lf 1022408385884373028) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974899) (lf 104463537258516) (lf 974899) (lf 974899)) (lf 1035922481221517356))) (node (node (node (lf 1253521) (lf 1035951066443415559) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 1008908577555300406) (lf 105015105872015) (lf 105015105872015)) (node (lf 14899970202) (lf 6124994649384040972300) (lf 14899970202) (lf 14899970202)) (node (lf 3260675) (lf 8191210137324945391642) (lf 3260675) (lf 3260675))) (node (node (lf 1812111379) (lf 1026919677798285340) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289750265880) (lf 136347495546956) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9003074085041039229124) (lf 8117234003248553295886) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 6375612443) (lf 810742494550982700) (lf 6375612443) (lf 6375612443)) (node (lf 1630279) (lf 1022439170599796748) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 107761669537806) (lf 7584194637) (lf 7584194637)) (node (lf 3539325) (lf 8191327260602071187536) (lf 3539325) (lf 3539325))) (node (node (lf 3825541159) (lf 9150422825756193669166) (lf 3825541159) (lf 3825541159)) (node (lf 132506252353737) (lf 1022418282294476848) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980582645) (lf 7010456384819777716246) (lf 16980582645) (lf 16980582645)) (lf 1144009971790233646)))) (node (node (node (node (lf 1335429) (lf 123154228576310) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 9298239972726016966702) (lf 3959791659) (lf 3959791659)) (node (lf 134154915709076) (lf 1022438074980466758) (lf 134154915709076) (lf 134154915709076)) (node (lf 2089207) (lf 91269531746326) (lf 2089207) (lf 2089207))) (node (node (lf 7453250302387237781643) (lf 1144039658738401380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 1144037459110920246) (lf 132503030833297) (lf 132503030833297)) (node (lf 2089183) (lf 7674566187574735667212) (lf 2089183) (lf 2089183)) (node (lf 3277077) (lf 7305658338692754096160) (lf 3277077) (lf 3277077))) (node (node (lf 83573018345606) (lf 1116994970222805020) (lf 83573018345606) (lf 83573018345606)) (node (lf 1532077) (lf 1144046255204073550) (lf 1532077) (lf 1532077)) (node (lf 62129454243941) (lf 7674539167076483022862) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227993) (lf 127554489745446) (lf 3227993) (lf 3227993))) (node (node (lf 1318945) (lf 1008900880974053420) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 15234924564) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 8191048004439824875540) (lf 8523735087) (lf 8523735087)) (lf 5234720773))) (node (node (node (lf 565253) (lf 1035930177802911802) (lf 565253) (lf 565253)) (node (lf 11068532857727317475340) (lf 98961281613876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769369) (lf 15571116136) (lf 66526963769369) (lf 66526963769369)) (node (lf 1121531563521802424) (lf 6051252716781923729434) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 783705509597364358) (lf 94561624227868) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 837768498751226002) (lf 1035930175722324026) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025179345) (lf 96766418878476) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 7305793446681575456800) (lf 3391789) (lf 3391789))) (node (node (lf 10805780629) (lf 138546787237916) (lf 10805780629) (lf 10805780629)) (node (lf 4228309039) (lf 9371981942711529554020) (lf 4228309039) (lf 4228309039)) (node (lf 9150666052579048063176) (lf 6789140487533087719438) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424615) (lf 118759604551736) (lf 3424615) (lf 3424615))) (node (node (lf 12013854883) (lf 9298185928430976794668) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 1022407286104293408) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057660081) (lf 7010510426915794632724) (lf 132507057660081) (lf 132507057660081)) (lf 138547525812252))) (node (node (node (lf 598023) (lf 125353251864654) (lf 598023) (lf 598023)) (node (lf 34637904994343) (lf 9150611980239078457396) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101272265) (lf 6493920523659648335884) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529118) (lf 91269800181786) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731956877) (lf 1008901980485435420) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930775) (lf 8486529196882861523002) (lf 34638441930775) (lf 34638441930775)) (node (lf 1859779) (lf 118756651761676) (lf 1859779) (lf 1859779)) (node (lf 3408183) (lf 118757993938976) (lf 3408183) (lf 3408183))) (node (node (lf 51129237069845) (lf 1144040757645852700) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416589985) (lf 1022398488668962828) (lf 12416589985) (lf 12416589985)) (node (lf 1941707) (lf 101164599672846) (lf 1941707) (lf 1941707)) (node (lf 3408249) (lf 7674737355146901635140) (lf 3408249) (lf 3408249))) (node (node (lf 56628540203047) (lf 1008901980485500974) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412365) (lf 1022424878559035428) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 7674737328758622568468) (lf 2007219) (lf 2007219)) (lf 1144008872278605868))) (node (node (node (lf 1646745) (lf 1117015861816655968) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 1135009369000722486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 68725987057741) (lf 5903651734897633214476) (lf 68725987057741) (lf 68725987057741)) (node (lf 3547567) (lf 8191246166121964421146) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 1144013269854748700) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 1117015860944044108) (lf 16711622809) (lf 16711622809)) (node (lf 9003074083391570215076) (lf 5682272792713718054926) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342661) (lf 104464611000356) (lf 3342661) (lf 3342661))) (node (node (lf 4228128783) (lf 8855247897879028072492) (lf 4228128783) (lf 4228128783)) (node (lf 15503777987) (lf 1022407284896333838) (lf 15503777987) (lf 15503777987)) (node (lf 8389501005) (lf 118756785979406) (lf 8389501005) (lf 8389501005)) (node (lf 3441023) (lf 120960238452816) (lf 3441023) (lf 3441023))) (node (node (lf 7046766629) (lf 1008901980485681198) (lf 7046766629) (lf 7046766629)) (node (lf 131955422724240) (lf 15235153968) (lf 131955422724240) (lf 131955422724240)) (node (lf 16980549861) (lf 8191048005539336503318) (lf 16980549861) (lf 16980549861)) (lf 98964972601396)))) (node (node (node (node (lf 1597575) (lf 131950321729590) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 1008905279020384308) (lf 11745452195) (lf 11745452195)) (node (lf 14967054487) (lf 1022438075651555408) (lf 14967054487) (lf 14967054487)) (node (lf 66527500640313) (lf 101165136543766) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 80999653353768227677749252) (lf 1135033558861054054) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1144039658134208566) (lf 1466419) (lf 1466419)) (node (lf 53332690051105) (lf 87970325725196) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359007) (lf 8117360113933724549152) (lf 3359007) (lf 3359007))) (node (node (lf 3825410071) (lf 123151745384476) (lf 3825410071) (lf 3825410071)) (node (lf 1482925) (lf 9150612004428334268512) (lf 1482925) (lf 1482925)) (node (lf 66528037642281) (lf 84671925010446) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 7674728336952530599984) (lf 3318163) (lf 3318163))) (node (node (lf 6509830169) (lf 1008900880974069804) (lf 6509830169) (lf 6509830169)) (node (lf 14564335817) (lf 1022438071759241238) (lf 14564335817) (lf 14564335817)) (node (lf 16175194287) (lf 6125039689778361270292) (lf 16175194287) (lf 16175194287)) (lf 123151744991237))) (node (node (node (lf 1613957) (lf 1144016568860000314) (lf 1613957) (lf 1613957)) (node (lf 11611234445) (lf 1116991671688069172) (lf 11611234445) (lf 11611234445)) (node (lf 1549304248486395928) (lf 6051171644292049518604) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1024123) (lf 7010483408616565243930) (lf 1024123) (lf 1024123))) (node (node (lf 95667109314694) (lf 1008900880973791260) (lf 95667109314694) (lf 95667109314694)) (node (lf 11363716797751741530132) (lf 1144016568389828666) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709890961569) (lf 7969849200743446724620) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359023) (lf 107762877497376) (lf 3359023) (lf 3359023))) (node (node (lf 14563942553) (lf 1080987063388209180) (lf 14563942553) (lf 14563942553)) (node (lf 12819325103) (lf 9372063007504822370404) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579047833768) (lf 8560027918612425900046) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391851) (lf 7674737351848366751806) (lf 3391851) (lf 3391851))) (node (node (lf 55528894341157) (lf 9150666019036560490540) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939109294114947084) (lf 1022424878290599968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8892402629997261095088) (lf 96766955749396) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 810742499852582956))) (node (node (node (lf 1187975) (lf 136347495546887) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 9371981916323250487348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16711884953) (lf 7674512144379207122956) (lf 16711884953) (lf 16711884953)) (node (lf 115457101795695841518534718) (lf 7010591495007622332442) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805715085) (lf 1116988373152940060) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 9298194943326812946490) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 107598678076773038304280644) (lf 5534689832924518449166) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277113) (lf 122056528871456) (lf 3277113) (lf 3277113))) (node (node (lf 51129505521677) (lf 1135043453861691420) (lf 51129505521677) (lf 51129505521677)) (node (lf 1017924579749298371) (lf 1022407284762116108) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1958059) (lf 7969849201842958352398) (lf 1958059) (lf 1958059)) (node (lf 3187075) (lf 114362363281476) (lf 3187075) (lf 3187075))) (node (node (lf 783718705347707014) (lf 1116988373153005614) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62128917192781) (lf 15235055652) (lf 62128917192781) (lf 62128917192781)) (node (lf 135256306630834) (lf 118757188632596) (lf 135256306630834) (lf 135256306630834)) (lf 95666437718062))) (node (node (node (lf 1006739467) (lf 1135030260326170720) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 125351037075510) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843421) (lf 7010456379322219577356) (lf 1843421) (lf 1843421)) (node (lf 3227913) (lf 114359544709146) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 123151745204252) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 1117024657037197388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214782563847118798886) (lf 7674521152677973508110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375437) (lf 120957285662756) (lf 3375437) (lf 3375437))) (node (node (lf 4228079639) (lf 94563100704812) (lf 4228079639) (lf 4228079639)) (node (lf 5436416071) (lf 1022435872199081998) (lf 5436416071) (lf 5436416071)) (node (lf 16980517101) (lf 5903633724897170210836) (lf 16980517101) (lf 16980517101)) (node (lf 95666437472263) (lf 120960775323736) (lf 95666437472263) (lf 95666437472263))) (node (node (lf 11342766245) (lf 1144009971320061998) (lf 11342766245) (lf 11342766245)) (node (lf 14832836805) (lf 1022431476971077688) (lf 14832836805) (lf 14832836805)) (node (lf 2007221) (lf 6493974572352735019030) (lf 2007221) (lf 2007221)) (lf 1026919680013271092))))))
set_option maxRecDepth 524288 in
private def p29311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a841c3510b791aae3aa86aa912f225444b807aa0ff113c217504385360a6403d501b851a3ffe2cf827894c311ec0ce84b294af169482147438c2a1684333473d8c860cbc39246598cb219e45194659947e19641d38a488cb3196453285570e7a121c29c473d8cb229942bf8a610b06295c51f8a4907b216342b484cf0b0e25e410b86430aa21cf43b987490b56145c52e85150e861d443bc85550aa6406c1b7850d0c0218547ff50718aae14e280dc58d07b2154483883cca02303a403d46e58de21bb232cd01b0cb225e451f85810dca299c808907f0ed61d943a887670e121c8c2438a3f14c2124c52783f314920f5c25983a70b1a3ddc1e8846702d639fa808c4770926293a372d01b090e19644bc858514ae17a42c08a610c8615a42c590110dca195a80dc65912f24234533901b20fe1d8c3b987712022420a847c28b04e9420e2c08a610b16420a846c55320c5422e3a88738a037155c23a846c8cb3155c84587730ec61964533907f08ea28fc23b8a4f092611b232cd01b21161dcc3b182170c8615a432485c70b9217a417e8a570dda15f43788a610efa162c32c500f8aa2403c374508b8dc6422a806c643065e4032845c217144a422632182a9065a0bf2843c7710dc6421632086590b9e0bf2841c64120361962840cfb90ec541fe32185690c99416e3b387228cf319e4533849720b541e63b187058ee61c12817c6090b22195a814c0db017119e6817831914ca190483f90290ee219e43b19078a09b15842385029a09a40a283fc595149140be18c902f14c941f623c857b013a3eda83dc39d00f541e63268577147d41de340805aa0eb15942385073816235ea838c73f0ece1c1a837c71b0dc31c7c370506d8a1214f2835c58b0cad41a62cf85c0a0cf1d0c2a850658b3a199282dc80720b60c5c4bc814b11e6413451f80ab013a336a82dd05b209a202c40390331f6a0c4c5248a3f062e0cfc47989790156273405f809d0162312a831c6170cc940ce15982b5206611ca338c6710ec941861ec85aea0bf08842b3505d886a105282dc14b075611ca32ec6410cb9416603980770355415e2ca865ca0ab02c46b147258c16196a33ac6750e49414e2c58fc0a0a317e420a50458af2411432b46bf9ff21afa826d04d14ce121c30b83410cd140be8178a3ea09f165c320860b06721962826c48f1491191e320864720974064824c6410c12164432c504789a21402822d0190c99410e1a28666a08308140ff84f0a07f135426c81e0a07b19e439e8550a077193c81cc5510ec61dcc39e5037875640ca81ac095029240ce1d4802ca06311fc237502f88fa23ca816c51709fd1cde39b8776a057135c26c802c8e071d443815029a022195a813c5ad0eca1d9c3a550259f1a1d22811c6410cb1408626985f70b0613c280fceb51b9e056c662501d844209e280dc32f144940667fc8770a02f13442a8873f0ce21b0439a877504c614041e5865e8dcb1dc4363c6790ec61922339c4d10dca1ba433886730d821cd43a182630a020f242a846778cee1b1a361c6c30e6f1d6c39b50158432097a809c21504fe097a7c9cf930aa140463058a24a01f1d443a1500d85520bf2805c21905520c12804c135022d401e2b690058c7e1922801c5f92003120c3294fff94ce195e32086569ffb12147fdc5f90ca53fe63b987629fef1d443624ff583be168c0f14ff3809e077c2d18fca9fe30bbc02d86df0d031d1c3404fef86ba0de27f6c03d03fe06bc0e640a78072090c0534feb81ea177a7f4c39307ed3f9e2ed842a9fcb12ec2e04ec3883a177a760cec11d860dfc7644fe3871e0e2c7674ec187020e2c7604ec5807604e403d4ebd89a6135c1b64eb79d6e3b141be8ebc9d6f0e0c1c48eb69fc308742b34001801a00041b34fdf83f607dc7464fdd81e60442188c14d06223f6e23585669fb303cc09c81109faf0e4c1fd4fd580a20e5c03d4fd39dc216a47684fd1848e3f327e7c30902993f3601c80a69f93013c7e44fcb83fe013c0d781e29f93078c00b807a8df31d7c37c4fc78c1e3f12350c6e50ece1a827e2c5a50686199a7e1c3310162065217ac2f505ee01ea7e0c6410c160cec32f4fbf8c820cd47ce8fad0cbd3ef62398fbb87520de27dcc7730dc50fe658784ae87e70fcc03983f89f6f0f5c1d383be9f6b15942394fb387ae12ca7d3c57b1f4d3ec632083330b2e086432e8fad06013e8e26785ed0aea3e8a7d0c4d309dd3e763208335028e3e6610b8300961f3e343904a5b88ea11c24ddc5eb0af2192218dcb451f322d143208fa115ba2c3c33c876306322d0c7ce864b0c9a17ac2bc8a5b063626ea587c771161e2d127d0cfa116863ebc4a84fa98c823ec27cdc6411f5219e43b18f9b0dca19c43ba8fb18cb619742e385430c913e6e17f85c91f353ebe2468641028e11ec7d486790ec6192c2e385c90cb60bfc7d6c7751f571d9c3724fa98c821b8c3b882ff0b9e196a7d0c6411f421b943388775161d3e9e04e8236961f1234320865d0b2a2c3a7d2c2a305f93e8e0df84e29f433e8418082ff042e0a8c4dd832514b53e860a389509f3f0f5c2574f9d88f625427cdc3010a8a19227ccc33b15413e5e0ce84b09f2b15443ba8f938ece1cfa7c8c5e30aee19227c7c2a906053e363b987709f1719d43bd4f89813a059229cc48308d914de29b80790a71) (ReplayFast.packedGroup 6 0x1b1601e8039043a206c3f987db0f8215cc0df82150d8a08cc3ed805d00d6005c0ef803d0c92095c77546c58c7e1af4378876f1375192601e8ef683ab0174035801703be3a2c01f84ef0c36075401f84ef00d6005c02e803d007208740ef8e8b06824324194863f0c921f943ff87cb110e085415081d71376165c305876b0ed21d8c3a8875b0ee61b1436c877104c643841704649807e13bc035801700ba01a401e8039043a077c74583412192182c00a81170026019c05b83290c7e15cc2f48ce510da1f64401859703ae34cc65687510ed61922656c215099e00e401f86c50e72097c27f822d09ba32b2436c60b0026019c02e80b7065200f415081bf1a6633ec3f385970c2617a42b9863f0be61b3c3b987710cbe121c246907f10d933ee150860b065216440eb86130bd215cc31f85f30d9e1dcc3b8865f090e33ea367c4cf0e521b3c27082bd0a2a0b8c31a4cfb891a41fc3f14ce58bd215cc305801300ce017405b83291d1618fc01e87bd0f7e1f3c2cb81d71a661924280c2a1099e1dac3b487510eb61ce436c850109fe0b741b7851509ba0aec6dc4c3f8bd21e062b9900483ab00f401c821d002a01a402e81170026019c05b806b002e077c01d802f003200fc036881b0f021fcc3ed87c1103a06fc69981d5102a0de40588d3919f634ec672834d0692046c1be8c3f1fe234da870c18b0cbd432600a806900ba045c0098067016e01ac00b81df007a1fbc407889510521f5c45181bf03ae34ca745c4d5219134ce7078d33069a05c4745421d852a087412650df8c1e374286ec4cf0e521ad427082330a2a09f42de46bb8ea21aea86cc45908253e960aa8ba09c7738ec6d08155191d38e63c7847b102d192e31f864a9b3f08647d24c8d9c7232340aa8d9ea193149c3088ee4a16b3fe40e9827d04bd421e6d8900f993e05547254ff98a4e166c2de4a27837e3bc2397c6491ff2421a384c7510e1118a62b984cf0bd618fc41f86290fde086415182fd0dc61dcc394876309be193c1d788508d8f1b1c3714629907e1fbc10c82a305fa164c807434f807e13bc44984cf069e1454293889f0c5217542ee85630ab61b4c40685ed219243441488fc70faa22c42ba81bf0c12164427087290ee61b8c39990d909fe074c13a46d3807600f485a4629869e149c44f8515007e13bc449806900ce00ec01e8a270c52167c86887d505223f1c2e088b121c2437c2c886090c8215d426785ed09c21ca4396872f0ee61d6c3a886e30e661ae436990d909fe074c13a8213044220f415190dca1c301a4033803b007a06fc86fc80d0bea0bcc16985db0c6e431626181aa8c53289c1a78527113e145401f84ef1126133c01d805d002e00f403587ed03c2164c86288250c1a075c27f87330ee61ca431485f505e60b4c156834d107a0cac77146298a2a00fc2778893099e00ec01c8015002e00f440685ed09c215d43ea8295049a17cc20b821d0c520adc2ef50dd860608dc16081550f6543161a78527218a227a86dc64304320cac17e50c38efa4122513c34f0a4e227c28a803f09de224c26790c90b3e43443ea857505223f1c45886090b22430c40685ed037e1384394872f0ee61d4437187330da613fc0e990d906b209d41718221057a289c41e50d9867e209441e90d7842e4032861cfc711620c5441e87b321863efa86ac2bd21a71cbc3a886d2a1a300e401e828d04360932864d0c900d601741a78527002e07843f6889f007a2094867c1d71dd5433611990cb8e5a1d6c35c50c9869e149c44f87ed218b164c28a803f09de224c267803b007a432440685f505e60b4c412831f062a0a7c30681d70faa20f427f82150c860cac86250c9869e149c44f85930a2a00fc2778893099e00e401e81bf0faa0a541268213043a20f432182a3104a18340eb832b218f13fc862d09d05f9430e2478860a17b157c2e0434f869e00f45ef834f007e13bc4498c1109ba30da6e9c1eb17d530fe6e98039007a30fc0658d209ba700e401e90bc9ba316743334db9807600fc6dc8dd109f6374a860c7730dc60bf285fc039007a16f42af824ca17b03140618c8aa1770a5412643c9842a15d40df83c8869f17cc1a74ee58b36143a1a7cee51162183c2ce86350b7a0d3c3334ee590c23b94244887f0c2642e622786329dcb3b9485bc59f052216f2772c5950fda3b94412860b052a42da772c03f09de224c02e801700d61f54772889f0c22166c0ef850e9dcb01ac02e801709f20784036801906f218242ba87ed042a004c03380bb0b2a190401e88250672075c1e48673037e4034406831510790f2630485950c820ce40eb8d331dca0f2480b44ef89a613ba85bc039007a0c7c406824d0c82084c10e883d0666197c15187751f560bf2277c5f10a6213ba85ac2f305a542ce224842aa1631d4439750af88b2105a33fc7550cfe016a1f5c3eb211b423402d50ad8e5a1d6c3b450ab826601ea34dc75f0d3542a68528103214f1c54349c7610d2542961c38442a1471a9c0d2446388c6425e1f8807a94ef29dc84b8aae944f0a8c1548a26a1431d6c36c47178eaa1c5a347c75f0d1d427e3048591086210bc243836f0cbe1cdc27e509da1161ba284dc32b155d1a1e3b08686a1330cbc84bc33313c14256073807a90d721a4435807aa127110c340c05b0d021c62846d08d0cfd424638b908d8eaa)) (q (ReplayFast.packedGroup 6 0x324c6d281611d6119ce23084cd08ce132a1a7cd631e8e0f147a041d59c8a38240be8d2c817717cc22e863280bb01b4035806700d20174148859f0b8242dc29380bb1f8e43441a7803f09de19cc2fa82f30da60a7c2ed863703aa1b0c41a881b110e225410b832f201a1bb437890c28d8715e47e3863f0bd21b0c10b87390ee20cd417e47718bd21b1e31f86c68e7318fc41487390c9e1b8e3b187730dc6422239cc03b007e1cd2361c57900da01ac033806901763f1c148883f0d8643141ac46c3807600fc19490af19c9075601f84ef0f9e1f0c3e587d70f8217a40ea467380da01ac033806900ba42dc29380bb1f8e0d3c01f84ef0d8615e433988350ffe206c4438895042e17ac19787808ce7019c0358069216e149c0368fc90522167c05d85151f8e1ce413a82130aca1dc441b87850fe60cbc33947858bd2133c2bc863f037e0a8c27090dd0e5a1dcc3ad86e30ed21e1418148378bd2133c2bc863f1052203c0df84e121ba1cb43b9875b0dc61da47c787858c9e051452d47398bd215e485b85270a2a167c7e3863f06521ce43b8c5e9099e15e43fa8837107e20440df859109c220c4394848f0ee61dc47e046738af218fc2f486730e73085c39c880f10061e062c8872e8e73085c0df82a321824372339c03d0ce61fd2361c06d00d6019c034805d216e149c05d8fc721a20d3c3df87cf0f861f5c2f587c103ab0cbc825803f09de1e043e540bb8522167c110833f1f9209d202ec34f007e13bc02e801700d6075405d85f505e61b4c14f85db03be0c7c31a8e8b0a2a1ce419490df0e7e1b0c3b287db065e1fba3b2c333065620a239fc7c10f7a0cac3e147398c7e00ec01f83c90af21b0c10b82fd0dc61ba43b987510ec61ce43b2873f0fc91d963b2881b110e1b1626886c48ecb18fc01d803f0e7f17a4327873588ea1062362c5930c1a33ea361c5790c7e20d43ee8811106e133c2f4821503ae164c30684ff0e661cd43b987670e521d8c39f876509bd0f263e787c10f7a1f0c26885930c1a075c10c90c681770d3c0ea803f09de02ec86f83c90fb21ffc3fa880f0ae614062f482190c910f2605d90df069e075401f84ef0bd60f242bc85010fca20d444a82150c930ccc3c24501869e075405d83c921be06fc28086c30fba1fbc19786488d871b0c3624501869e075405d83c90fb6437c28086c48ecb193c2a883af105d1b1601e8673837e3bda1e4d0df03aa18fc01f84ef07921f9441a87cb112a0a5485f83330b2e3fe428a8d9f110e1ba426886090ea21ce427f81d710350f262f590df03aa00e402e8017007a01ac2b983c903be3a2c33987bd0fba1fbc3f38295049a0cbc2c882130e5d19ce0ea86730d870cac19c883e8ce70174035801703be3a2c2b985eb03aa18fc01c803d1a650f261e487da8c53416c3b243c9a1be07541e4850190220ccc41443c98ae617ac86f81d5007200f431486c50b2e0a5412682130e5e075440840bb869e075431f803f09de017400b806b06521b0c0ef8e8b01761f643ff87f5100615cc10c82a905fa075c30685930ce61fe205dc05d00d6005c1a781d50d86077c74583290c7e00fc27785010af202ec3f28835110e08546cf81d70c1a164c339885681770d3c0ea86c30a0215e415085eb065218fc01d803f01761f7410b82fd0dc61dcc3b18cac81770d3c0ea86c30a0206fc2678017002615e42f5805d00d6077c74583290c7e019c00c803d00da085469b8d9f0dc61dcc39486b50ec6437427182370c9e16741dd80bb06f2212442083c910a134de0df8e8b007a433c41b450180ba01ac00b81df1d160ca40ea863f007e13bc28087e5106a1f2c4438d9f052a13440eb860d0b261ba485f87510a2a1ce427f4501854217ac19481d50c7e00e401e85730a021ef43ee8295049a084c3c382fd0dc61dcc3b1864f08fa1f7a280c5730bd60174035801703be3a2c19481d50c7e00e401e85011a6718a43628295049a084c6998d371b3e1b8c3b987630c9e11d436c4d378b2e182c41b882f1062075c1d390169a67165c2b985eb0e5e339267dc1d709fd339641b88330f2211ec323450180ba01ac00b81df1d16075403380130c1e419405b84930ae60ca431f85010432367c67287cf03ae18342c986730f8d33962ce806700da0a541fa85c08a030054034805d022e15cc2f583290c7e00f441b883303ae18342c98d330a021e4423d864e8f0b165c397c63f0e5d1b6601d803f21b11b0e0ea86c28d8b17ac31f803f09de1ef43e187cb1b3e15cc36346c38fe60ca431f803f09de17ac408881b0fb6367c2b986e30ee61d8c3c7864f08fa204a314c03f09de22543eb8295217e3fe428a8629114507560ea85f5055a1b4a0eac05d00d6005c0ef8e8b007a00e410e803f09de075486f86c500ba01ac00b81df007200f401f86d90f0a182c67287d90ffe200c2cb82150672133c0eb8f0f1dc632ac26e822d09fe1b0c12f4ce580ba01ac00b81df007600e401e8ce50fca221c19c81d71dc632ac6db822d05763c0c1a88f0899cb15e40df82a10bd60174035801703be00f43248ce5057a0b547754ce58c7e00ec01f86d50de21dbc656c64f08ea21b62f984188f0b00f43f7880f112a228c0df81d7066e3b8a36cc63f007600e401e87bd0fae1efc3e587cf0b2e0ce430585eb0ae6075c7718cab1b6e140432781610f09) (ReplayFast.packedGroup 6 0x114430b842f02620fdc26550df8922404e5488aa1075a01d40378f41154a14fc8098a91218e2aa481787750ce21de4858844b21b22a9c2fc90010906437c80150738ece2a9a822c5fb1f41404e86390130cd6277405e90731511404e30b8fc515122a844ee81e5017a02c46a38d57208a35f27a0c61300ea115431d8d9f0c6d0eb61d68f4121da19ac55490131f7a2a943358aa9154240bc3ba86712152431455385e31f1643c67c18a8121df11f44814f8b88ea3e2c3275013a1da404c7a050ed89223d02875c4810ca543a60469028a1cf023405c50e581ee0532871c0e707ed404e3099012a1c310ac08b80f70ea9437e208856915320d842f2851909bd19ae1a185a50cd540062fb858320013e260ce8f889a6734cc3274a738632240c7df8a729e832a445508a891e822aa441b8aa521be2a9c8018583153214dc1f98a810a320f5c7bd50df954a2a44863902f21bb1dd433890d98bc6434654090cf88ee43262bb864e9e830eb425ec6171f890eb61d68f411512431c5488487091e2aa483186170aba12f2863c48b151143162c18ffca1532a945508a990a6e14647c34f419e820eb41ea89dd15422a2405890a91552430424a8d7aa183037405e44bd88da11cc25e8f749e833d0486083aca187039c0d550c1954a277455083fb151201c406e80b103ca14fc6ab8d471afa35ec822c61f09f635dc20d8d709e830eb41ea89dd15423d048228aa921522a227a0cf41075942be33a84ae9e832a444ee83fb1512039c06e80b11e8234c2854c33d0c1202c438583a7150141fe2ae8664875b0eb430b907f090e19942ae8a8909162a4484fc47f08d941fe1d6849720cf277454480b11af602f405f80d90042023476f81171d0e05a4719505b9a6205cc6835057832e0d62825c20f0a75411630b84952027113c215878106f2402e0148116875b2aa41d68fbd891e2a227bac42f0e9f03dc08b43ad906e2a944ee8aa9067a2a843a787750ce21de43208f750ad20eb45538f8f8bc640127bacf7520062a9a7bac837154a2774554833d1542178c7c78f749f3319f436682889f1f2774554833d15421d3c3ba867109223e3c7a94f7595222a042bb84770c8d3c3e248846c9dc715cc3234d9f8be214ea699c47b120533ee06d80bc8ee73cec30f8f80875b2a948588aa10b2613442b485830b0e14dc54c8a81130e179428c821509be1cb41d783ad09063dd23b3c3190646240c5398fbf130d1b3e2f686ce87931cfc1e447618c82427a3afc0491e1d1d6e31f90448123012c048475989a633ea231c3ef08c51d560288fbc8ea31344771474f8c8234ca39cc15d0e711d1e3218d9e843b160410e47458c863e623a0c58f20251cee195900a8e4b19043924733810e3f3a180c6430601137e26784de89fb134427e41c3806a070a0e0c03503810d9e01b8366814700c4051409f8062027a050c0310141029601880a4822b011408a410580660412059c0430165076602381d8820f00cc0834369806e0da20edc04703b5040e019810286e701241b9437180920dc232dc6410cb513fe26884fe8d6f1d9c35b47018ece1c02395c7670e551c9e3b987328d3f1dcc34f40118e8e0042356c7470d591a2e3a3868a8e231d1c39d46fb8e8e1c4237ac7550de91a563aa86948de31d5437d46d58de21b5235ec6f10d791a8e39386a28d3b1c9c34e472d8ea2419a38fc7510e9d1c763ad87588da31d6c36846f78eb61cb2377c6ef0ded1c4e377871c8dfb1bbc38946f38dde1bf2366c71f0d991ace38f86b28d5f1c7c35746b18ec21bca342c75f0d6115463a285508d071d042a8405b8d0a016a33ec68300b519ee33e805a8cdf19ec02d40118cde0042816c58909a240b2820c64120ad0bf632182fc860b190c18242ff8c860bfa181c6430605193e31f864e8c9b18fc3264f918c7e3e4232fc6410cbd138626784e089c7133c2714fbb80a23eea6dcc04b1b71402602690088da717d43695029809640a2772c4d51dc9406e10d901a9fe707fc7f94ff5809e3fd2053c0e1014d40fe26990409fdf01447f74fd980763f627eec03b1fb93f460438fd083bf013c0ef41e1809e07820f1c04f03c5079e02781e686f301441bc41e5809e07920e5c03d039502ae01c80aa815300e4054435f89ae0d7a088c03b022102fe02580be8a27135428940bd809602f205bc04b016d02e602580b8815b00e40564117809a045a278c4d309e113d626984f48a231354288450f89aa143a286c4d50a19072601e81c883a300f40e841cd807a07320e7c03d039d0db601f836c937718fc4dd44f389a613ca27bc4d309ed39160258e4489df15f427750178b0243427e4c04f207d3af601f8ebc9f1f18fc1a38317062a261c4dd8a229f1715dc5404f41833a240a787c37f07d5024605b808f0122159a784c5df01fa3bae2b18eea9e07049c01b90a89dd7158404b902a9dc7164427f470b8c8216541e8865f1f161c2a722c0dd1b71372e2ea85d90c6536e604880b89b6f012c02782769a7317c42988632846715d40df82329a6f01442164d338b26182432f4cfb89b2158c0e6824c99cb0e9c1eb83d0995b359c12c8f10990739740a88cb694b737140a78e62906f184c2f98785889218da3c0c613085d18f62f990ae8c7718ec2e9863c8ee333046e5815b1d611ce60a7815b19051bb62f985de8d87))) (q (q (ReplayFast.packedGroup 6 0x4160768104a36b161427851b38266080c17c51b1819600c402280ed0cf61a4c8d745b58b6a16c42b351af82b6040a358c6870d62028c1b4822909b607428d6c0ef029e040a8ccc39d233146ae2be853ca35317f427b51a7872e14241bc466d8b4219b28d2c4ad1f01468e07183faa343174c20a4f878b523e1a8cfc6310a7d467607b9008a04f15b4813519b870619fa202c4050bbd4666272836ca32f062c701519581f6177a8c9c0ed020546460ff81dea31f13ac2a0518d8c620be28c5c68b0205462604380a8a30f185c33340b380fe02ca8c2c08501ae02e2842cf8d1f7242122e8c5cd0ba2460e81191819f5a0bf28bfc0e30151409e813864ea0f700fc83d43eb871612b406983eaa2fb17fc20b516f8b9e0bf28b6c0c7018a3a728adc0d30192348a6d9c033006e00d46d951558716308a8a5c71d0eed270e32e8b0f096526a6241847f1351270680c864c9353270c24b8475062a0c5c4e08b2b149a26a489c87631f1a45bc1d649c1862e11d48a5895b162a2c044e0907d0dfe3e348ad514ba2961d8c7c6915494c7037c05649c3892e2cb45a88475062a0c5c53189c322721dac381916ca2f7036405e517981ae02b28bbc5970cbd45d60be8d26a2e71b4415f517183ee41da8b7cb2d22522c1a8b6c95d16062c5c83e89c2868b0d141108a570bb60c4a8b5c5e30c951a2e3458696a2cf41dc8b351698c06196a8b3c719087d45962f78632a2c715dc3265161842a44828afcac507ae2ae28aec55f0625456e89483aca2b3180c8a051578bfe177a8aad14f0759454e1d18540a2a306fc2f684e0a29f0cec392514d867a165c32e514b933619328a4c21b04f1451e0df82bc933715dc4cd5145947a0f5c52351438616177a82ad01320a9450632790190cb544fe227912ea27b18642ef513b8bfa3e8289cc5eb226144de2bb8af4a26b183c3345133810a00b2877c5a521dd44c62bc864ea25f184c2fa512d8bd6193a895c60b0c0e2d3a894c5951f81449e30785f58bea0bcc31b5125825e045a0e3c1c709e1266e2bc899aa2470cb45735089842e4222890c0b10b32098288fc16902da388a88ec0b10b32339288dc5e3219d446615482fea22f01c403a81aaa22b14542785113827a44460d5807105f1443e039836ca21b17ec885c39106d9442620a84130bf60db2882c06f07f943f60a382fe849309242b350f18262045a877c3430cd941c6246859520820f5c8388ce4a1bb071c863c58509ed3ebe19a8faea0e305dc2594fbd855a177a699c629096111362b985e90c9d0eb61d6844d14e62aa47de90711a6611348639104a0e30eb42268a7315523ef4699844d21ba2a9c24090710ca543762268d33218f11fc87841658eda1a740b24d339522431c22690fc95131d9c25845398a72155c8014a738c2a168433246f18de21c3a3b3c7230e4219c47c6864f0a86195a288c51506de1432226ca89092e2aa42269105090e14442488a908a2317842ca85f30bf62a9454c86030ae6195c3ba86711a651136544849715521654243844d154a180c288876714e62a9a3b3c44d154a2a2424b8aa90b2a180c24386570eea19c48778aa48a232a2424b8aa90b2a121c2268aa5152214443b38aa6a173120c20847678c061d9a288c5950c06437432b44538c2242e2226c3ad0c2213542ef851108a611242264f8ba0324012288c6110a4a18cc20d850d0a22154c2d1903f1f1511362268836a20f06cc0e451058bf22a9a857c477219e0f5c857876ca1ff401484082fea1a302c46ab50a982d238a205ac223016a09e2833c36d08213b3e10281de889b11341bb8ece9f1706dc0ef4ecf86da105c09c8aa19fd6288e1628110889b177c21880f922010eb687f8ecf075a01dc5448a23091e2aa422690630c2e15748684a23a1fe3b3c1d68aa120ce11345118aa9154a42a481787750ce2431455385e31f1611b4262855707320e4c1d08fa10ba610aa87fca91218e3b3c1d6807700e6240c0d5819d1dbd4346217874f08e51bbe1b386ef00b53f562c185f70ca53b3e2488fd5154e0eb42298ece9fab12445118aa50bc62a845488487092e2aa481787750ce24342511c3ad08a7207c309845300f201dc03985f301763f541ce8a229d9f2a245528a91075a01dc0398aa12006160c54083f3153214dc1eb8519120606ac0ce8ecea1c7023405b4a23882e10c40788116875b0eb45118fbd155143863388756944743fc51190630aba427a1d6caa121c22a9430290ff14460eb417190a920ce2aa481787770eea1c7433890c5154e178c31284351f16132487184c4a1c343fc51183ad089e4382881c0f7220304cc08b50e18c261e0409990e0a1ff2a448638a2321fb2a045488a8907e60f5c7bc50678cd62a244ee9067016201bc05e8d7aa1df178c540857721de193a86cc3d50799288e2488a2294e712045395073842214ea511c487075a2a84548849715521644304902f0eea19c48398a23154e17bc2418a738ca6161c5395073954240bc3ba86710c12164455290d920e543ee2f285190c45288e1798a230bd6434287cc5eb0c9529ce5398986a1ef121420a50f584f209ec10f81e2a1e71b3433e50ed8272044286fc2b700460532809c08d017d3d067f581108ee719f43668286875b437c80983ad00ea43b47a08451154a14fc3b98f86a1db2a24037848f1552) (ReplayFast.packedGroup 6 0x2da615cc2b183a128c6104c2b895a12946154b8f972212b45c752499786053c5d652478b7241ca781c14f01de3c0a918c947186d46fe2b591be928f134c26a894692a30bfc0b186eb8d3a1baa4a3d23112a2146c28e8946a45b04bc916480189a613644004b2389a6135449e851912752c6e9238b1b0a3a2c8a923c5190a362c72922c0210151490e5d48ba305762e0a5dfc4dd177d49062ec84d509ae0de4218523f986e48f6617861f180d254626984d512a214644a4523ba47612b42558c28a477307c2548c1ca473134c26c820b039903a6033807101c603a43ac478d8f161e3403d5237985e309c2568bcca46b0e641b6452180761482919cbdd172a0aec602523189a613544a589590a2e254a917c399234548963ba90f39f560bfa836c4d309aa0194031853a972741b45e38b6d02b605445c99217176141b68368b5d02a605745ad921716ad41b60af815902c22e8490b8b848d0330c40a986809adf078c13a4d41a1e60a1242fcfed04e9202607183f4900308240e647118bda137415e46f1977a2edc15d8b848d032ecc618815d02be2e545b8852181e6021c815450b89a6135403b80750a7513e62c586032045071e2fe81c6881f0e5c8364053808a014c68342ef8d0210ea101c2ef20de10fa02bc6f107d101562a9855904f1014e02480471ae2351c10185090a16103c02984210c65014e0248d71245e200426d885f008e351c8d98d57009235c410185091afa13e402b80550c3e1484388871900a5200642f80471a8e46cc6ab8b81009235c4101850b081e46ec2848d7d1fda35044008d770c3e202491282bb022233d2400c049084235c2207c0491ae2011c6a382030a1235f4285885f1702175c2f985fb23663fb46ab8d41081e35dc20284091ade200467a52298b0a3e82101c0471a8e01246b88b810406078c0db88af009235c40238d47040610846bb8fcb1a82217c2f985fb2366355c2078d7d072e14f2207c5fb0be648a430f8d6f1012103c15d8cf48407011c6a38fcb1a8201246b88203245f10846bb4203808e351c1018d57040a35f403a885f086a187c31d8809057633d4916c0f10221217e0248d71170217fc21491bb022e011c6a38b81009235c42ff88af036e108403a885f03c5014e0248d7100a6015c210843f1aed41b6102906ca453187c26e889090030aec26e8800915f10a42ef485f809235c42128d7b170210a48dd8d77008e351c284922914e635f442f861f2202355a42fc8af091e217a915c20303c548a6284850b0c654896097813319ea0aec6ab5223835e0722910c0e11f99144e2898ecf0a19487627b820b1f4127d61ef83db13e9485e09d8fdca3ff183c8ff51cd81b2438a8e2c5b70b66159a46dc48f091a2802469c5c306ae18ea466c2f500f614d431d465191aa485c46b922111c6488c2ca865108ea123c22291cd0ef21c2426284c907aa234c1d383cd08de0dbc0a481a7022e10b2328d21d11c24884471865111b6478446985770c9e1d8c7c6848f205d22ce30590228ca3194446e859b0c32135491088e30b2a485c46b921d11c2488c2478445085e10ac1b791cd0ef21dd43848671244a11d48e285ff119a26ec45985811fc20e9486c84c4a38b177c20a82ad056a4712912d1e10c9e15dc4695217a442238c24692250ec63e3490b5225862a233490e922511c147362ca91cc9f7b17fc7de5223862a488c46652278b2218249015223a43a238491187750ce248964dd83171165488e91088e3090e485a8abc4d50c32455a910c6170ca2237490fc59d23fd171682185c38b8a154c2e1521d8ca2237490dc57f200548662bc9004a42f453c46752158c9e484e8708620a423185c334520b804e077a83fc7270ec5194632888e3092e185c905847f20fe11b2907c76b0e3e16aa906c06f022d482e46b920b07b62352905c8d511ae194447184970b4e122c904c3f31ef140ce23983ab206547368e68656a14719fc8515207874e0f32902c55708d9471609781108ca3194424788d48ca3471446b865111c215b42c591e1239a480e7c58656a403147431051c5a39a162c24686570eea19c48e2831911c147fe1a08666a3fb1b943be9022a3f7124423751f991c219462fc8650a3ef408c2a582fca3eb188c8f9c71d0e9947c630c850c8ca3194446e90eb8afe43aa46cc5230b3616ea36ac59d20c51946469856f0daa237c8f090eb0aae161c2c186511166236428e831911a2085c19088cd054606fc27087291f720c0c8f7c14508e147b624986648dab121422c8ffd0ad2161c2c188b311b20c8446681bf082223648f0836109c6105439880ff0daa0b0415088cea3d70e741b651e98a4a18e28f3c361077947868f088e10bc6237c2f588cd23cb0bcc41b51e387ae0fcc7bb51e1a006160c46c85ed064223328efc58b0ade0f7c2d551dd842e0bf28edc6710c9946fe2c586030a3a46fc81149fb87520db24e5d1c50ada1934802847d0bc617ac4e589f7227e27ea8e7d1cf0ef14766248842aa3af1cac3a551d58bc617ac4e651c5a38a15b48e9c4770c99474623d864ca39f1c7c2d651cd8c16233a8e5cf8d0cad47262f59004a38f409432b51c5a38611ec46951c38ada19328e0c4750c99071e2c281c6a37f40942d5431b86362c8a8dec2bb038146ee07c85de843f087c0ee91b98b4609d28dbc02721e1)) (q (ReplayFast.packedGroup 6 0x4d7629185bca6b716641d3903ca6b3160412652d1a59e4b4423653578eea19c44dd53558b2a123c32b53538a321d429a8c51922a1411e2c890468c93085c2bc8648a69f15ac396534d86624afa9a5c0d901712be6100829c949b2be458583d9165528e65268a38a6934a4c2ae9328a68f17dc27853458aba4cf2526ca4d07b2290a9a1c0ab25ba022c2385065892e41929a0c6170bbd4bfe30b8497252611bc2b083ab25fd4cfe16385dea67b125c239533b8b4a461a99cc5971f154cde2cb9022a66b3b5c71781691d054cc62cb9330a667162c2b68f8a8a9b1b9c3bb91f68a8f15342a353318b2a280295cd2b90e8d417e2cf905ea58f167c963532f8c2e125c334532d9dba37840ad8cd8a657051c7255329892e418a993c30d0acd4c966b08e2502e23ac2991c5a10a194c8601f803d09ed4c7e06c8090a63b0eac055531b835e093298cc60714f14c5e08180aa998302741848cc0a06f40dc98ac5610bbd40de1579036a6274a942ef52df8be24b7a988c38721254c3e308850ca61b175c2ed8638a61715941265305a60a1f92978c58925e11d060eb8740a61306bc0f044ff8b12146c30284fea60f185c21553058b0a13ca2a4c549077d4c0e28d86050c454c062c685aca5ff46540a652fd8b1a4bee1ec85aaa3af475c2d546838dee1a0a287c5a10c2a143a97cc1d30a1d0096012802902994bde30c8ee48af702742bd8234a5eb15ec39652f39afe36b40c58ce2a0c3163483052f18a3616b25a1cb4d167214645a14b478a3a2d1a977c10301514bb607080ac8ee3016c37e83e88d871dc4361815d02be316a975c05106ee00b2974c0e31f991c9e3938748a5cf146c59b52e58aba3c3a971c30b08e148767f3900908653e8690e853f1f414b862b882349f6b3ed48198312a5bf13dc90e81c8a5bb021c05552dba07a1d2296cc29525af16042e046db83ae0b7412f8ff70db54b5628a85aca5a715cc2f484e0a06f0ac481b8472a5a30eac01652cf875211b2966c6e32009473e2c5856b09f214748e752cb8c1e199a964c5190d89150e3b1854b0a8542d685a8e8aa58f086c2c08566a58b401480c914ea58717b428e92baa523165c24780b12522197a960c5530ba6199a8fad1f50b59452e19c92bb229613e27c5cf8b2045425e1f79096a57f47248408746a57b0a8c87e51dd8546477295dc2e70c0e188a002c123000941be096906e840704b4101476189a21d82934c56d2575480e1be926887d704ac1f54f8988f23e228fec60b23f946c63019202a24b04748d845d181e244922a3c5470ba11d662aa8758a553168495e48b38b1622ca221c38f08854a3e09292a8a12b013484a40a3819a028a93cc20524f149de1d4928ea35f048c8d751bd83ea46f28cfc211233d26a624389a8a31b12348a750fb8c0a43ea88ec48b223945f6105918c821b04348be518f8416463a0a0c2110281498e1ce9262a2db081493b40e98aaa03a246cc57d11b102ce06180b2a2b703248b6512981aa456a4cdc56d1335437624791288ea318243a8473b8c861cea468c65111a1014e02180528cdb185433645fd8bfa43727ddc3931f753fce0d78ff29fdf0e447f751fd865e47f480652bd8c2a144a952c2b125494aee7c588b2a5731b943b7864aa56f183c83245439f720bf221ec4970da910e62a1854523050f4e0588599067a123c32f87791fee1c24131854f07a5016621c805908794ad607180aca56717ec27a518d873a463289dc1c92276072a958c0dd21cd4abe2c085be888704b430f8442801300dc37a867f00120d9a956c0e11f994aae06d90e2a5530aec0834095812a024c2b352a781ce0ff2952c2af00594a8e01581caa32306bc8c852a181ba0fd2886d1a1082a104c8868430a12b04c484a529f8c2e374294ec26501b602421dec3a707794a6e1c983788b9b104c20885ff1fb909ee2bf8ffc84e709ec2af82728b9717342e58550a5331df432e5291a522065294bc1310e9d4a5606c90e6a527125c23652918d461dea7ffc2911ffd4a3e0128029029a11c2946c3db25114a2e06f8fcd810e3f32944c0b11ae94a1e2b691c8a407178c90151938236464a942c229039d4a0e1dc816100fe030c0505281872a01ea93fc049214549f62d383f2a4f7037405c42f185760bc293cc50503c2167c29f518d89d614f20a0c141231949de28481e2a453072491481cca4eb037c054527381be3f32938c21100f549be298857d0b79466e024919a836706cc15b526d8026006c03d526b877602827f5c1110be63faa934c04906b61bba933c2110a7946b609191aca4cb0b347ec41038112022c2b340058066069435286a70d2619fc0028102a0df110c83782f0a4c713ac1b6522383fe488a925c033249509ae01c80df00f50996132826b0acd028e11680a2a4c301bc03b83f4847301d403b85090a7d08c611885450471463e1ce918ea4bf12d40d5525d89d23fb292dc04705d319f437082e8a14f049c08190a70875496622485f3082d495e01b838720ed0bae09482eaa4a302348154bad975e12b45d64b7d818a2df26e9c5a917852f769288dd317b9495609581231721492e83b86978d2e040a06bc0d72495494e06a80c716f949460fb81f1179d2c8e06580d316d1248e59189409243248c28c8920a49f006c02f80a8859f0b3c400524d984612b4616524b810a) (ReplayFast.packedGroup 6 0x4fa64ff83371505274e19d89d2a6a71dac3b4908b0e3a4d4c16a90fa967b074c59e53e79f1a413a97dc47d0899143628e92fa87a7166c97b850d03a60f4a8ecc5d323b14f960d6890687a70dbc1e9514d891a453232ed0190cb94f8e1988300a7c3282c9efd04f15254f7623984b508e14e6e4ef832f13dd45be32e865b0a9645ba90ac53d0b851b7e3bc914c8d5b1ab436f45cf828e3e2c2e790fea2830cbc54950e58b16197283fc21725994056305939a967b09f480a46678b4a199a570cfaf12912b7e302856d0a36485227fc56d09fe41fc3274add8a36145c59e4acd8be618da561c1771af12ade04690e492270cec8a04701956e2b845668ac309162b8456683d715ba2b7c2bb891314c21c0439153db81e64f66046814c95bb486c56e53d78c2618e256ecadd09062b845668913033a2adc23c83df1dba3ddc9ead059254d4f4e1b08410a79f18a4259468b8d16464a9e6c48f20814b9622c912695c3124423f93cd25ca2b82938c3a124e14f3623f8ac3091e2adc9e793cd15bd4f466bd81711c654f3e7fe84851faa155c2fc832124ee11c439e8fdd00ee116c83353cd92262b5e23e8f829327180c32b44f18bf613c2380c4770e0219c41de907d21f211341b0899294631124217499393262b5c2fe8a30a55b090c95653cb8482488a9e4c1170c2646ea9e3c5ef0ca54f1623f846f098e4f0e09b8fdca7830ad418953bf804201bc0884caf8a32075c6575385a27206fc9c287688a9315242d550ada5a642b422653bd8b3e086c14693bba6f209da9dcc0ed24954d462ba9350a6d7134c9b550478c12411a8a8c57522a1467e1d1919ea4b700d492d53b780e2150286ac57522a206fc86a4b3b8a322cea84ed0db213a4dba902c49309024814329846d0ba615748f6520589264812972d2e526514ed62ae846ca6470e7c1fa4fc38c2a4c8a350c19d028e122c39d86a11f854e362bc938ca75f01dc9d745838b064c829d9c51d27594ec629184f2a3e70f5c1de50af891642ba182c56b0a3a0c148f993aca75f01bc1fb50fd85520cb487e53ad8b1a0f6c2d553a78b1216aa9c7c51d129d4e2675781711abd3f9e30b85df08663f9c95dc135240f46ec08b42e183a60b8286dc2a921b5480624a86d4a1e7086417e50618ade418282ec28d255d3ece1ae836c96230f7c2b785ae94ab162c2d54a4788ea0efa522c3db160128de2448fb292e70f5c90349719f564af239ec4150832115c1b646e786da1062357c6430b2e086439646998bca0aa417381bf23ba4e14373454d8bce4aea182c5e524010b7e1ef8a36857f4b1c1a341d986c210620e1cfab271106b64b981ad03b21abc4b881c3063e1cf20d6c32f0552181c0ec854d0e3a4284368918305ce179c95d82bf057a0b7c16e81f1035a1a648c9830525791cf619782a911ea051c24693ad05fd070e197848d0e7a1dd47d59119028e23220d6c1ad038528ee7f7843092e70764431d0d7060b1b943be848d0e7907664b881d90d5e0c14528831f135a085c8fe859516150c1630386af03b225c4431847f060a0aa44b988f490c7181c4b881d90d5e11fc18282a910c5268e10d859f051a09d2431c973274d0c1610b91fd060a16442ca83ab07522c44525886110c64a948ab4977885e18647f74973863e268c46446b38b3e09da357c6070bc64e6a0ecc5e7275d070e35986af03b243ec0e14971865e151c3038323064225cc2f085e50bce120c4b8827b1faa29545238a45147625d42c5938e92e7181c19782a90a9a1c7436890f3090617e44b882e7057e189407f905c92e30c841918483065e181c8018fd50aae15fc182821712ee25cc4ba897107be46fa879c607065e0aa4190849909024ebc801827b0aae291c8798470a75f181c19782a90a9a1c7485086d123060b9c95d82bf057a189416f82dd03e203b408d838f035a10ec853871b0d6607642c8936494ab3f54329857f14a94eb6372877d0e7943ce3ba814521e53e7e2448f9ea757160485b4a4789f2408c2ca8a46a75315fc85b53a7a44a292a4d1d225134514a62cb8528a7370aa41978439200a4e6c9ce53a5843609da502c07100de0be2294c59514090dd629486190b360dd428653a385220d1a8b0c27f22c14e8630c842ea73f02c42478d62a68b4d14994539d88723e2a9cdc7630a963ee48065399828e43fa89ec4d5227947c62d191f0a72f0d841de5395a02635e42338d7aa727166c30c85230a19434617390d0a72316042de538ba7160bf29c7d2f50ef14e36844938ba102193a9aec59b26b94e260a2873aa70f157413b52698b1649a297cc5a10c2a4be29c2c6d105794e0e2b6864e827b04f40d55173a2e61da2182c32f055211b42388487028a0c1432d5381842e47f29bfc027029914461d385ab0a220f329bec76b0ed2422c38e937ba6060b5427f5379a30a09329bbd0b704e6081487a535d8afa4d729bac3a107e94dce24b9306a5eb190c10b83a725e90c167d68304a6e34674219536f83ae13fa27ec51b09f94db6301906aa6d7135429b8c36a19715ac13f9151219608ca869c08724e90b060df915121a60b02912c595028e0cd424792250cbd3e7619a91dc8dd70a448344167828e3e743758166a6d30a8c30191838666165c10c9182a6cf02540a65365828e0cd49129022a6c70c0c9b0cfb90e514d7e8c3855d2525)))) (q (q (q (ReplayFast.packedGroup 6 0x4d1ca07541d833a12044d7541b8d7a08daa0cd15126c24772a0bc3a328213e967d2941582b605445c1541384224d1aa08c20f14ad4ffe26984d527fe26e2103c4d309b2081a5ebcbd916be0edc5eb50e1a1c2193aa07c55b0aaa0d442e050838ab61554841540d80e602a287dd0170fad438687090faa8172d745dd822d176d2e9e5d18ba7045a2d6a7d2cfa5170950261d18a56a80f01cc0388a5697ab2fbc5e9822d16c52e2e5ea8bfb05762e2aa02c55b0aaa16f2a01c5d90baa18da8e9c57723a54ffe4e2851913794ff621a8416977f2efc5db53e38ac61554126828d05263f229e9c47527a54f865ef8bf7045a2dca9efcbdf180e0aec5cb53c589a6135403980710a75488626a84d724414b9e26a92e70a3a145c5a452e789a613549738b3ea73b16a45fb537189a613641208207840e072a6e9cbcb1ba62eea9afc51926d54d3e31b83a32095494607b9250a197085486553478742295a87bc5f921ed4cee5338a590a32297a99bc961129e14644ab5165889e459298ec5590abe16f2987d30f1c96056464f530f82a6057c6445047a08e36c40af8c68a08f05749874737a05e1cdc82353159d26327c1168ea2a61f058464f4f839dba3ddc2528f82a5a33b747bf84ad1eed4a467928efd045a334a940cb73172e056c5e6521d807600e401e8db5194e056c74951e3895612a47b851d9889218ca8a0c5770bc6146c90790c8a24314cc29a807aa093053401192d09fd335d47bac3cb1ec92b7e2f18ade9b3f3de47b483c51af52cc630b8b4e964b334c73f81551bb5264e2ca899295ef149c9874ad1964a2bdc5688b30969f01340288432969b367c31d4b31966212342478b0696632b445968b2f89162c5a568c48715a217fc5894b1f8bb64872568c48708fe1114589841508220ab48ab85d115a12c4e818847f213e111458f8415082617ec5894b2985160932592caf715ce123c5624b1f888a48b47ee93c5085a01bc7f44b13888a47ec4fd807707223f748ec841495ef2bfc24383958c2e29cc831855d267a009457b837900ee0e547ba4aff86824cba571c4a11d59285619e929093bf014494049bf86760cf44ef49ab95fe256650a8ae3135626fc4d48b1312b126fe59289bf16522c7c04e895896532c9496e931d08e52c7e58f8cda9627067459289bf12b202744d5847909322c4c1f983d7199e298c7654b25942a0c5c5714b1f9356122c5894a15942a26ac4ac8aff08f2120c57f89ab0932478c5894a15942a2d3c4d58b4d1f5e2562584d33d0aba461a57bc617154b4dc49b94a15954a12f450a4ad787ae11dc7bb4aa5962626ac55286a112b126ae4d582e495a33fbc2164a4f8b2e1cba4d5c47f1355282e19a81471f3526ae2488539169a4d245a789ab12b22b5c57f49ab891e2c4a43cc16b1ac50b961728ad127fa21e24a0c2e515a2450443cc87b165e0c8c43d8b2f10f225041728ad11356085c43d8b2f149e2ca42bf8af714162cc48ee86e90dca1aec3be8fa7209206e40df8b25163e148c9a34a4f90f62cbc98a8a0b1662162c1728ad1042e293a505c87b165e21e425e8a0b22422ca499b89ab04fe0b9456882190e8e1ba47fb8b08a66f21ec1918b2ea62b0c8c4d5512190f6486c5974b09a2422c22989c2a30bd64e2a549c5c9200921ee4a082e515a221ec57b847d0c9a1d8c7dc8a92a4af17fc2b083ab262547de98a8472a06f17fc24b8617206e4cf28c0c6090cbd41fe2bc907ea2c3133c9a75039899e15cc81c8c3ea0671d8c3264a93a1fa2a4a660c21927c5295e26a84d30a79293e8fe8a9290eb21d443dc57715ed21d659882e515a2450459888750b2a2c2243acb3110ea1d8c7c6939d20451cbe397887b0b92460243dd0230b8e1cba43ac875128121e61908a4e90ef182c8fb4875a2c219323a0c56d257d169610d85a48d7f084417c43eb8416072a112c2b3044a0c4a172c315149e0c645978317135626ec3b18f8d05ca0d0419f93e116610b9618a8a4f06322cbc18b89ab13761d8c7c682e514ae0fac2ed86010626088450593370c2e2cc21f5c315149e0c645978317135626ec3b18f8d0ed60fac5058ff714ae0c5c4d593df1662487c3a18b2915261d0459243eb862a293c18c8b2f062e26ac4dd87631f1a0b9452b887b10ee0884189834516624ffc2439032878332e40a88ea485cb0c24172416582ca44e2172ca930d7e2cc44a0814914ae0c5c4d5887910ea0c64597935f0af22bdc96e933b08fa027418a8117233a33045278119026204cc65f84670bd6423c6498cb900b2330c934876b03360b9438c848f0e060fac92b83c0a6bf25040a28a57062e26ac5978af725ba11f404e8cc108ce0c546618a4f02ea0594847533b9282295c18b89ab15ee4b7404e8c708d7f4a7c35f516188fa2bda35fd33b062a293c18c8b2f14162ca452b831713564d7c584847522c21afc89c4cc19282295c18b89ab15ee4b74660436b86d61062a00c1bf17a94ffe3928a9294af4ffc54983371416185c52b53ff96620cec549508f88fa15dc89645a58b4a423a9cec60b1525150e21c939d0a8640129fec32d15254fee2ff803d00760b4a9fcc4a51e854fde69581891c0d4fd66ab8e1f02e23aaa9f9c343230d4fc68408c3e8a1b163428653ef8b36144a910c39706f108ee11d9220a7db3c8426e8ef0a7d714742c7827f204d) (ReplayFast.packedGroup 6 0x22942698a9f0bca13545518519104e20ac0748bf7180e2f7c5f68bcd185e034409486f1155e15cc61f876b2162137c1c3925b037e3e62378c4d30de22a7a452c4d5039e2a8c30284d3153e179428c843517be18843ab8671187e2abc378c3230642262c0df8a288d8f135455184d3153e4d7c55641cf839e1a661a58c0e8c1b176426984d50baa4d3c31a42c189aa136410081e2839f158c2ad81cf12f6073c37881cf0d8e1834452833f069a271c30685630ab6073c6db82c101d2177426985d5064e45e416985d1138a1a64509891b129e232c2f4938d08ea4132509c147132a502c0b4815116b1271e0e7833f0d8e1834269831f146a296447b82a90ae617a49cc48a58ab6158c26984d503723f2c13a833f040e229418f8a3514b223dc969936121f9229607485d90ab6134c2aa84d90baa0fac31a85bd26d5183636381cf058213545a58a690c1a0c5418f8aeb12c6271c154821705fa1ba48458a1322f222940a38bab174e2d6c1a682d11f49229616081cf09aa2d2c30686c714d20c5457582a9063e271c10b82fd0dd2422c4528a1389a62d0426a8b4b0ab6158c2aa827703a6297c2de902d16a1229616086c714d2073c18f85630ab636dc07485dd09a613642ea89c505a60fac45246c7839e156c2b186c712f709dc52f8207186d1b1e16081cf142625ec36382b9028a158c2698555067e081c5758adb064e17ac2b9904d08ea193c3b590b109c206e49bc4a13839e1bc610386f092f70ae42b1855b039e36dc07484d509b225ec916869904ee078c52f80751fba081c5d94699938a2eac1378698938b00ec26c84d7011a03cc016497b8572073c07484d309b227144bd807500de07348739242938b03a42ad856309aa09dc7e58a5f040e48ca4bdc5630ab6073c6db82c101d225ec26a8117138a00f47e5902b011a1a624e2cb8b248626f618493d892f7461415c855b0ac6134c26a84d9002a008405c807103c607343ac827524860c2419348a5839e081c45246c78572158c2ad81cf0582155417d83270d8e229491c8a5f2775229607485d90baa501431a936a8de3156c2b1827514be302a363c1cf040f03a42ec85550baa145485b86351149073e160820709a6284450e85e90ae6073c18f8317139e27cc47186c72579073e10382c1143a134c50885730bd225b40e78a0f11c611ec37889cf062a27cc154821727151bc6103896d058228742698a110bd2238c0e78a0f08f644c43b590b10ab615548a885150b7a284a0e7c1cf040e03a42ec84d30baa25ec4e786f117a60b9c50d844f0c6d25ee103896d058228742698a110ae617a42b0831513e60aa410b938b08ea3c3a0e7c20712da0b0450e84d3142215cc2f484d9039e0c544f988e30552085c9c5847d13fd0b0619082c08de328440df896c85830b040748c068583303c2aa85d50ca60c644bd82a105ce0d2c1a684d90646134c0e780e90bb2156c2b185d5068e26f428a8a5f04ee45e416089c5119618dc201941d0de10b06269940b164e2b6c48d85ed0aea06fc160815b16bd2c9e2699419129e06742408b2094bf135426c820503c526f607485d909a615542ea8635216e2ba459f89c5114a50624bdc323040e156c2b184d509b2273c1a5834d12f645e413b81e300e202b24bdc8f7064625ec26c84d3039e502c0ce848114a51a665d28b9905b22ea2103c4d509b2093c0f38bed164e081c26984d509b2075c59b869906120c5418b834d14be255c0e789bd037e2f445db8ba304b205445bb917916bd2c9e103824f164e075c1a58698964f135426c850a840f081c26a84d9049e079c5938bec8d3313542698b3709b20c5418b8a5f137a073ca004207840e0aa426a84d321e61ba4372908b0ede1b1459b869906460c8426984d5166e26f4a0c8a5e8d3330fc5a5450b83ce2fb2103c4d509b2093c0f38bed0bb2175407485150c6a22942aa855b0b7a0a549ff82070b76093c2ee84d309aa142c0eb8b3b166e228c91e8699073e4cec821810f05a52c9e38081d713e503a60748c370c622c9c1a4835101d2420c5098b4597da2f846074a1389a613545098a190a2e284259dcb49155a075c50d4b278ab6158c1a88bce8ce719cc609463d8c7a2f02452d2e709a613544d58b3b168920b6416838f071a3072416d15518591fc626984d7246919ce61184fb17cd18f65dc84fb179518c626a84d92455142e41688a503ae1fc2265cc37182213745ef40e986a21354108941f0c62134c31e9073074203a41a982f300da41b49e2850b20f619cc3ac84cb248a43b2265c4cb099a126430d8467185e30445e68b971e062ed2339d41f09a6135431e9073074203a41a9834905e6158c2ee8b27064e19cc1894b2781d215547fe463d8c7a2c9ca07463da83e14cc318863d009a490231ed41f09a6135c29980e90ab60db42aa85c107e20844762863c979f0d2413a40e98692156c074856309aa136410881e306a209d2593c4d309aa0e8492340e9a83e18c426a84d90422078c269834905e60bdc91c8b2728420e848398bcf01d2508c60740e989a628443f780e917bd508e26984d5074241cc2dc8be184ae2fda5e7c4d509b208440f18bec964f134c26a8b271642283c54b8a5303ae2f845e7832b037e2b5418b89aea843507c3188353246d03a64e787f1037e2334074896ca83f135426985370422)) (q (ReplayFast.packedGroup 6 0x30440ad840b1729002e35382c11822002c44d815b08162e2244dcc110fe2002c44682c1019600c45a0882d169249fc5fe400b911a0b045a08c110d4e1fc4416800b1136102c5c8489b8582032c0188c1109a6135c30f910b0816424c0248b8c8017223416080cb006217642ea8639168230443f8882d02b62d24005861f0f5a428a005c00b182922361608b4118221fc44168c2b249a22345c7889b180207f40058c15084a44945ce400b83fa0b040ad80cb0062134c26c8049233619ec3448693235e041c947800b05722f6c942809e91370b0460886a70fe249344468b8f18562d0441684ad17fe07f423382c102b630443f880cb09aa2eb444d8fef1825226e077804924952236608840b0d4d1bc644d820711191a9e60887f117320b040cb8ba10d4e30a45b583b9099a1bc2353c2c11742034c60884d309ae2e641b68391073a0dec03b8b85247604ac21d87190e2e1a9c5d18ba516da057c0a98b6716b601247ee82d114d12db65b68c17006205440248bb120ee49940fe8c02974b034c0d24ba38582034c60884d309ae0db41ce8065007e1a040d24b6396be0b3c5b14ba19822134c26b8b9906da0e441ce837b170a0b0491d8c1d16d2308c609812b0062032c02482ef03fa07dc5ff82cf17b12e662ea8415209a493c2904b8b87160fa4848843a94d329a45b88b6b16da2d7c09584a903ee0bba5c3c16916b52df6024804717c52d060958b3f82523002534c03500622d7a51ac0d316f91bf60198035170d0b061608bcd182228d460886fd14d224bc60885d9096a134c26b836d072210aa534c4d309ae2d045c091850baa134c26b873d0d7230cc5b98159176926fe06f8ada905720ac17246fd98221fc437e892f880e0ffc5c246fd8ab6155475e839d0df91e762dd9230858326fc1608c1109a6135c3ce836d09aa3fbc1ce892f14d22d144a34a698bb202ea51ac4d309ae2d02497cc23078a3062472c8e5035a239a280c5750a011e763f88c10858326fc1608c1109a6135c91a8c110f3a28d4608479d969230642ad84d30aaa13544988a69125d1bf62dd8dcb24610b0660882c10fe2309a346c11b2771138e26984d50b72412a160c9bf07aa138c608836f09a6135c8f584d51262134c497855b0aaa2f2c31e851712660b042df44e3937e30442718561166e28d448e93dd07aa24b45a283df1265138e60889bf0d1a0dbc1ea84e30dfa0ffc2338a128dfb135449884d3125e156c2aa84d706da0e745348c3089c702bc608879d007e3bac37e8b85182202bc3ce803f1dd61bf42ec85d50bba3c242718c1107fe04c445e84d309b22cfc92f84b5222e03940e593e0967f0dbc50946fd86de176420380f10861138e269892f064624dc2f4857309aa24c42b185550c9e1dac85884df09c6145c0dc90bb12651a361bf89bf18222cfc37e868c970b134c26b85d506da0e6c20a46fd8ab60f5460884d30aaa135426b892f12621bf41b6891d073a0ee45b88a698a2e16ec49946fd88ea1584238879d0a42304423a856114d211b2346c4d309ae2e84346879d0a421bf41cd836c8dfb11d42ea84148d1b032426984d716ba0db403f83b901420e6c3468bc50dfa129c1f44b3f88ea15848f749bf982215844df8b3f171611c43f88bc30192010c26984d707fe102c5e28a35170a0db47f18127179600cc03980ad0452091c1218bbb1fbe374c7cc4b8b97422d747d2815908162f1a5bbd23f13562d2e61b939d184d2d2626a8fee968b156c2aa85ba967f26fc59f8c1109a6135c82684b5168341641b64b3f8bb217742ea91f69677156c269855509aa14dca0885c09427176421549bf937e30442ec84d51fde284c1ff842a966f134c26b8087221e02a2593c4b71637039c56dc13f035526fe4df8c11179a29a626984d714d20db2551c0df035529a62ea807300ee0e6c92f8414946b134c26b91ea937f30442ec84d309ae1754203840b0fe228d44df8bc5178e2f0c4e2852116ba0db41dc839d07222f2c5e09265078a2ef431c861f15dd26fe26984d706da101c03c837b073a416424c849301d202bc09b8fdd185e135426c81e30bb217d415c855b24ca0b441aa834d247e2f7487a906f137e2fea52cc5d1086128d62058a138ac211b24e3c137035527162ec897b809a01442184921809644ca452c137218520ae26984d516351b1e2aa86c6904f134c26a89208de312ac0af891e8d8f175432946b980962712356c0d903550bb610082671f91070617686ad0381029e04280a68d3317b42f589b68a1708149a342078a32145c4d541cf8a2a18d2074c0e9180e1a640e782d509aa136428581cf065203a41038c370c1b156c2b184d309aa297c13a82910c1a14da34cc4d3153e1ae4191898b0aea20ac34c827d06420c643788a2914f2454410b90cc8d731ae4514831514f2073c452833113c51ae645289e30d322abc36382951316085413e84d51546134c54f80e90bb217540df82330d721bdc96993510a2a209a452c69905221b1e34c80e90c1a1b1a415c4d51546134c54f80e90bb2175428a8519104f18d45564699839e0ca426a84d90d32079c5a289e28d3303a40e783290bb2156c2b185550baa09d452f86350b7a1b1a0e7c1cf01d220da0e7c4d5039e2a8c2698a9f155a14649b58c0f069a073c55686990ab615542d394050b82297c9a381e90416) (ReplayFast.packedGroup 6 0xf743108623025a0bba5b2c5490c062d9c0338039007a00fc0368b650b0617ec27b8b5f169215a42c283fd08ea2db442787c51096178c898858b204e1da43b1827d0e3a3e34948862109424db25b6c641007200f401f8b6d16d6229c115c58b07be334c77e8f5f184a16ac1d8822b25b52dae301803b007e178c88d87690e3a2daa5b6c7d50fa2446c2c583df241d2d964238b65166e224a5b3c54900d2019c01e803f00d601b428a92b3108e21a44478b6711160ff41ef881b035a20d418a87ff05f20b9c79a4b67807e00f49598869111e211c5b293a911252d9688d87631f1a15242468549229e206a5b1c48913252d8628d88868a9312f42a48850969300ec01f84188a9312f45a488a900d62d0403685490b0615044568b6716c20ae4456806900d620a417c82e71e792d862a484bd0642203a2a4c4bd169222a42b78b41115a2d9c01d803f1162178c5b2880f0bfe2d845b18419270617f423f876b0fae220c3dc87030e3e0f7c04e854896d74ff43104b6780d2019c01e803f00d601b428a851d2566225a5b2c4bd169222a45a088ad1162178c01e803f16c24e0c3b4871d16c64acc28a854d10512d8e45688b10bc622a45b093830ed61c7c2b788950a1a21925b0c8a9115a019c01d8039007e01ac0368475083217ec44a854110ca0fdc28e83d91eba0eec6684b49897a214425e8b5f169222525afc03d007e17ec5acc57d09ed2d2625e8b37116243ec01d803f169211fc20c85ff101e06fc3dc8b55807200f423e809d19492cde01d803f0bf22cda5a4c4bd110643ec5a088ad00d2019c01c803d22361db434e87b90356067404e8f891916051c0df883f062a203a36cc47f0db12d0601f803b24b12cde2418418964714549594af99b5632640aa8e4294d306140be8e0a946b34bc0c08cf8925f00ec01f85ff0831248671f91751c0522962f890c6913b04a46e1489b8c2e10ba448c8350b0620f2416c5730af21f2a400c81510ba0b9c3fc47f1904a203417388aa8dfb027465046f3899e40f435a82328bef00ec01f84450825160e2fb85828de3036c57c439187223eca353c4090bbd19ee9f2895e878b245c30183c50cb512de48684b7121e19ec48d84890be6245c4c985fb0bf21dd448889190ce230fa33dc67b122a12dc48785f3122e17842fd85f9122224642b986a727662432353c74b0ce2433c485467b8ba6419225bc4b7123619ce2e9863188fe124c9da91ec896f12dc2f9891689c715cc8d844d788fe132225bc5fb122217e448c8573121a165424791b0878b0cec47c42ed85da3d6c1e28f5885db0f2c1e38f568583158417682c1096e12ec260846c896f0bb40608adb05821754176800b06c2229420b4443827e10fe25f81aa85830bb416080c1248a10fc1aa925316f203245f9443f8072136426b892086e3002c1b085d5082d0b061b882c1014f1764053843086e30dc45b942c18582030456d82ed801e2f32160cb73019e0b041764371819e309a160cc270bb212dc160843285db2dcc06785d908620b0461342cb80160d842ea8410814f0e4c9204085826e497a007c0cb018a02145918b55001e2d649588b86801f032c042800f1646081c5b880c516aa0bb45b082c116ce13ec165804b24a2029a165c00b09a6135401e888709ba2d7a053c0cb010a003c0628b5516462d6c0b68b6504d24302042c00f010a029c51a4085818a2e04042917e8583135426b929a840f0e84271410786b60dc2007c0d117ed002e608892f1822134c26b91eb001e002c08382cb1001041e3188bdc801f3044353840b001e2e4416092550016110c4488c110fe23074069882d111a2ebc0838b3716d5041e00782c118221fc4416925517223074069800b08862244019867b0d2644948d78b9d01d64402007cc110fe20b0437882c1040e12b40058c110fe220b422188910256134c26b86fd006619ec02d86930de61c4c1b68073111a10fc5d6861b001e46245b4400f9826056c8d79125020e003c5cd82b906e646cc33946fd8582081c60886a70fe2102c5c74207801630443f8882d08862244160812b05c61bf4103889b05dd081e3538c110fe220b4005844308161bf444882c102562cdc8c28207170605ac5ba489b806600d40188b6316ad22463188b7c911b053c44846fd98221fc416086f1818228d459180850151110e5a48c10840f00cc177400b98221a9c3f8882d0582134c26b8b41111a002c6168c23249a034c2058b9506da00cc1c882071831002e60886a7111a0b045a087f1105a134c26b840b001630045ff8b89095a034c019836d07222ff4103c04905dd002e60886a70fe2102c378888d00160b045a0882d040e1a9c608840b0fe20b0437e8c1d17222dac0698b37088619ec5d6869323591bf63538c1108161fc416081970dfa12b45c78b69166e46149248bad146a2246077924a8dfb1a9c608840b0fe20b0422180d3146a46145b446f18bb2175431c855b09a6155426a80330dfa2e449b8861f0b7e1bc2103cc11111a002c2ec85d50c721fc42ad84d30aaa1354021889b0c3e224444e85bb040d226e5b5918516fd110e1608c110cf6016c349871308862e445b591ad166e2eba446c88d03f607f40fb8bef26e22f4a446c1e909aa136460281ef03c62faa005c88d0582032c60886a70fe220b4005889b081600145ca489b8582))) (q (q (ReplayFast.packedGroup 6 0x94c10a85a7005e0ebc12f83bf102a224c5bf83e1113d1406151918287c300bc4558603101a165c41287f106720a8436d43bf805e097c1d7880d0462094c01e81bf1de20d2c19e8ef684bf08c42cb8253042a0ebc2c1802f06320efc3ff88910666477415186e923063fdc301860904be223c4348886877f1904118859704a608541d78319007200f401f8575077e0ecc0df86f3194e0ec477c43b3846208542cb878b0fea0ecc2bd43bf846208542cb87f7105e08cc1d9c333210a1ad21d7c32106cb08c41298215064b165c0178315104a47f441e4253805e094c3ea8581064a01744554325805e00e401e831d043a20f218ec603046200bc8c182a3063e2032129c32304a615fc11885970f7e0c643e1833304320a8c3a391830dd2180c3048ff70fa642d43e742538462165c192831d046f1f0c10c91fd0f8108c6115802f166e1fb2017c22b046e00bc3b18f8d0fbe413c409402f846211d48e1802e846f08c423a802f0ada08dc3b5864c846f019c0368283005e169c1fe8039046e0f7c5a08cd3007e3d7c1d8803d1dfa30942c5823108ea0c142b6864104561c7c39685ab0b5e145426e92b3111e1f9412984f8860b15b44e042378506195401d803f046e496443a4237850608ac3f1823108ea00bc2f193830ec63e34827881684630a0c01785a700d2019c035806d046e0ff41828b490bf615044ac8365046221ea1b2c47707be3dda182c03b007e21b211bc03b007e21b41418843007600fc2098435005e2d2442685fb0c06211c182884084631474435402f805e08c440285eb0a020d9443990cf0ec63e3411582370fd10d96017822b0fd20f742fb85fb08ea222c22687631f1a08de827881e846317fc115802f0fd214042bb803b007e207c82787750ce2470420c41018aee133c0df81011f4608c489c876b0d76293c3964231875e0eeca0d8550820315dc39487310dee40f435e8769046e0ecc89c402f96be19243e8850104561e343ec87bd0fca26ec0df876b21623e8c8a8836504561ef43ec89bb0ed61aec381877f0aee00ec01c802f007a1e1c04e847d1f4e2d5462982310a9e11fc08081fb077e1f8c1f087728f1b1f443c687cb187e1d8c7c6904f0f811e36324878d170226ec3b18f8d209e206a3c6c2150b2e1404320806900ce01ac0368c3f20721dac8588b7d013a0ec47d1878c96fb30fc3b18f8d209e1dac35d8501042a15dc11b81bf0fe5293e1d882368c9308ac5af8315170e1f442808b5f062a15dc2cb86490f9620d410a8b888c932d7c18a8a4f0bd2192461f87631f1a413c40847d184521f4401f85fd149d1f465c18b7d0b2e1f4428085771f16180c3058b4110412e0e2f485eb17012df63e8850104561f642f585810aee00e401e821d052a1f7412682a304261e1c23e938a8fa30cd41158039007a1f4410e87dc8fa30ce45be88108a0308ac01c803d0a021f4442587df0fee1f145c6833317052e365af88470ae608ac3ef8039007a4afc5c1c21d105d2df601c803d04392bde2cd8af68fa3140401e803f0fa22df48d48a4f84560c5418f8b79105a1ef439f8219149d1f46280831f0fa114065c1850110952e26199872e8a032d7c11583150a022e1e3f287dd0fb617a480a450196be211c280882e97072e0c4094b858bd63e2a5c1c03b007e4964115803d007e201c42687f713760a8417387690ec61b4438e8f8d057a153482781bf0a2a4acc3f248078bc617ac4034b8196be1ffa5bfc57d007a00fc9d84b7d8b021f125bcc31f062a1f0a5bad06b20324e0a5b6d3810fe52dae7dc8f8d091a0cd48b74b678b1616b2452c03d007e2292434c1d31d15205601f889309de229a346c0450d19200630887c98a4e18ca3d0c151029e31a23c9c5e9219d08ae5a0822a8f0709e47fa82728a9311fc23843dd88fe2d22115c22b0507111401d803f08fe104a115c3dd10860a0c1158549102606b441783150fee2cdc427878308f61e4a3c1c57305420b9c2f293850c9e1f143b490170e3a4b0c42543dd966e0f72388c2e705420af21eec22b05061f2428e87a10a92019c03683f510022d9c38883dd202e1e0a400c2830f4215242ff8b4908ea200488d87631f1a2d8c40a8315035a20c2400c03b007e218424493fd10d11c462a48069007a01ac5b383dd0faa21840df83d705f21fc477943dd8a3a152488d876b0ed21d8c85886d11f1a2d8c1ee8fa3102a2004150871096cf1fe44068b6596c6406488d47c98f42152414186030456136c5b287c916c61f1c59b886108ee2dac85685ff037e1fe25b2c06700d601b480b854107fa256601c803f19ba3d8c1db8f7a90ff06fc85647c992b22cdc3e487d48f4308ac1418b3710fe214c5b287750ce21e825b2c549161f180c9aa47a1a5f61e824acc5e5007600fc3bb87750e3a19c4310844d086a250623a841290d33e7c58789928f931de43bb90b10e3a179401d803f22a2188421a84170bfe17e440647838646229a1eec85b202e1f1a141c84d0a9225041158b37115611dc22687631f1a12348a7882084572d9c2a4864100ce00e401e803f00da0a0c4a0888f109a17ec27b8b5f0ad216144ac83fd04561f4a141cb670a92019c01c802f007a00fc036860316ca1e0c43488430b0617ec27b8b5f10fe2d242c2887307fa178c23a87c90b16409c898827d05020a0c3b492910e3a) (ReplayFast.packedGroup 6 0x2fc41dd83b120750066033806d04260fdc1158039007a01ac11b87e907b2006414e92910f7900661158213046e1fa41ec858d166e1fb42bb83a700ce01b41fb8283043a005c01e806b0032121c1e782550ed61c2438f83cd0b560dbc28a82511f8607843f384fb1dcd0f3e01f8f5e84ab15dc8e44251845600f401f851509ba4c1200cc22b042608dc3f483d900ce01b41fb8283003229cc1bc82511eea3de2128c22b0026019c05b8d74846f0a0c109825104aa0f5c43983cf065202c4249806700da084c1fb8283002608ac05b8039003200fc3368379046e0edc62583c318890f3e128821304aa2cdc4538577043a4afc41c80b10506004c033822b016e0d0401c803f1ab20edc62142558426019c03683f7002608ac05b928884a3019c036821307ee004c11580b7007a0f641288255016234f212ac03b1bb6087415d8f35166e00e41a987b319a6056c76842518ade087431f85eb200a0f642b78599074e019c036821307ee0a0c009822b016e005c035876b0ec61c2438f85af0b56145412a83cf16f60dbc9ad8fc304a2153e0f08d4284ab0f642b7822b002e01ac12a825926b6077c5f24283843a084c59b802f045601a4033806b00da1fbc45888a910ca163c31f85eb0ada0a0c44183db10a20e9c867876b0e3e4eb42d7857504fe153c45687d7107e229410c9161112d15d6017822b0fde00f401f85150a3a225427988510b0a418413f87d68aa317ac9c1454f805e08ac3f7827f062e1f5a1d9c56d26990c962b6831d86564afa10ec21d002608ac03380b70ffa084c40287d900da0fec94687f8843b08ac3ec802f101e019c009801700d602dc3fc822f03c2200c05887f303ae351a109c213166e01742c08553007e13bc10e802f045601a4033801700d601b40ef8e8b064e47fc3f788b10fae225c42883251145084e10e806900d6084c18b82f907c22d7c017806900ce00e401e806b00da22b441487d70f72225c17381bf0dfa2142109c213043a0c745af881a863b2cdc1158b5f11261f9441a90db0f46211c372876f211d084e21e8213063a0874017883f04322cdc01788b10ae61ee41d9833126250ece59b802f116211f4428431d84561f6a109c21d0bda136c59b802f045600ec01c8017007a00fc035806d0542077c18e87ef0fda1f743f5857305ce0ebc86a87bd0b020a5485f824d0a7a084c3a192a914e60ca420d894127150ebe017822b0fde145428c850f0fcd0c7610e8b37005e10f4458883f0ae61d9495f421d966e08ac01c803d101a1f643f983af100e0c743df821d0fea1e2c86d86e517021dbc2b9864f08fa1fda18ec02f101e0ebc59b880d100e1fcc11587d9045215e410a831d07661fd41f0c341253d0ece59b880d04561f6401d803f05520cac39a938a875f00bc40787f30b3a2cdc406803f09de4adc8ff805d0ffe1fd42c085e90fee1efc249938d08ee1ff2192c63f042a164c080431d8bc2174c59b802f0456203c40687d90f7e487c2bc82150fe64b343fa42ed82b6053c63d423184622d8212fc5ed228d094e1158219042e1ef211bc2ed1ad635b41e18d688463147428c8898845f1254539402f805e0c8c01782310b2e08bc18c8236845f08c41178253063a0c94017825f042a15d40df83ae864b201413f87be863b00bc129831d0f7e0c641d987f6863b019c117822b00d60a74017803b007a0c747788dbf05763c6c1a483190e7e3c7218ec231045e00bc129825f00ce08ac035829d007a289a12fc067045601ac14e8583007600e401e888b0f961ffc13f8ef11b7e32dc15d8f1b06a61e8c0ad8ea284a70c84017c231005e094c18a883d04320c92129c02f101a00bc033822f045601ac12f829d04622094305850104a5097e18e825f007a3bc218ec02f045e229c118803b007e0c7212fc02f045e229c118803b007e097c18ec27f0faa0c5c41e831d24b222aa1dfc1551cb9097e1188597005e097c4068315104a20f410c91fc84bf00bc11883e10faa097c10c825284bf00bc11788a7077e0f843ea88a5112615ac01d803f0a9e097c3a48b6709ba375415d83511e61153e017822f114e0efc1f087d5114a224c2b582310b2e00f401f93ed062e16b441e8749066642121f0c3bf005e08bc45382310b2e19041158067007200fc0358229042a15c40df829d11263c8465b8bf50be20d943a5884f07623e4a1dfc02f045e229c1188597007600f401f88ab0c060efc6df854f07c21f5410a8325101a179c15d81bf23ea2c8c4494325864a08c21f0c02f07c222aa1dfc02f045e229c118855111260efc8e7455180ce08bc115806b053a00bc4538231007a00fc2c285fd09ee13cc40685e10a2a452c412454f805e08bc45385710faa0f8618b831d10790d9601e803f264213d42b492d484bf00bc11893e71049094e18b883c845f00bc129822f06ca203412f81bf16be224a1dfc3391049097e117802f0f66094c01c803d194e0274427422f84be094c118802f007600e4190822f045a31a418c83bf037e0aec4488cbb06660d2466243bf8462165c5b687f4845f094c12f83210462085401c803d194e08bc18c83af0f161fd490e8333069a3bda1d7c3190b0608c42cb83bf0f461e441d783330546421428085ef0c021b3a1dfc039007a329c01d8db502c2055477f8e4f08ce14e21d7c2310f224da43d5425f8462)) (q (ReplayFast.packedGroup 6 0x35e40b88edc863b05ac68143038892019a17ac17703123812171c47d21910b4e2e98430853b0c2c0a64283894e3b3212ac0f7241a438a129c5ff05a504ce0998251822e109c8dd4237846e33341c08cc8846f0dfc1c58cca8463004c17a422f802649c2052c0cb02be0292115c56b0ada2a7210ec1391445028e1db80a2842700c4067867c83c300c4061866e839f03dc399406d8c2642ca035c2ad22ad01a603980710a7d019e2f9841480bb00cc0188c50807f163438f870907b2144201ec71d2142181c173854d05ba145497c403b80762ccc23c8962807711dc23e89448073184c2f991d8805f00d48b8401987be0f645604017802601348554015806e0edc1c286ee802700bc00a803b0026078441f4013803200ec14f93fb06a20d24035822b002e077c5a0805d09b6005401c803d00da1d0c29e801305521f7441d8b790e0214640eb8caf1dd208b47824013803217fc009803f07ba38e201fc05d16820064410803b053e4fec1a48743103a0b8c00985e90ae6438201dc01300ba17a42b9822b007601a401f87db04320cc49c5403f807601740098c3f0ec63ee401f87690e3a019c171806b0456005c0ef85e921b6181c1d78622807f2d0411587eb21b6208201dc0690076004c226805c8077006400a8811168220ec303822b0fba00bc41f806705c601ac00b81df002601742f485ff007600fc3b5876921161c7496487010a1e14549fe862680cf00645a0801300ba17a42b98015005e08ac01c803d27f6176c033883f0fba204441d8b790f2201a49f5864f10721dac6e8908b06960d349648701045e20cc0ce931480d308dc00c406780320c7c009805d04a6019c00c93fb0bb601ac115801703be2d04009805d0bd2136c017806d06520cc43f787db0fd637443f485410a1e30fc9be87e680cf4fc417e405d802a00642ff822b00ce00e400b803d007e01ac02e87dd106a46a427a85fd0afa077c408882f0f860a7441c827f00d220ec29287910e0202740eb8ca880d30054115805d0fba00fc00c88350bfa1f0c01e91a90afa20e413f858f0bfe13d428a80130bc608dc813405d80320c7c1288019007a00fc10e806923521f2c40d90db0dd21b9438f876f0426223c02e888b0b1e09fc0e742139f1e004a034c251002601a43e587c10f8a084c3e990db21023e42109c0190f820aa401e803f0bfe13d428a8015002618fc1158525079101a610e82510432004c00c80690da60a7c109858f04fe073c3a58fab0ce21adc86d83030c9a08d40ac878e839f006436985db05e617fc0e785ac8427006400982510462436c372876f046e1932034c01304a208ac00b806b03be09543a5806904620cac86d86e50ede40142f18213111d08c640d857d103d01a600c85ff005e01a4033806b00da169c2c7827f0b5a0d9428a8897111e143c118425580263eac33890db200a178c4104251803208ac01e803f0fca46a42fe85690fbe094c11587db0dc6004c115802f0fde00643268f9108ee1fac97287e2846f11d4497421d8026006401e803f0ad246a44164213807a00fc00c85ff09ea14548d4857d002617242f190f313561ba4292908b103e1b1444c41e1855220a200ac3150031004e00c8315166e213c11587ed107a086441290db0dd21aec00a87d5002615ec3d94013966e00543ea822b0fda20f441290db0dd2422c01788b104fe229c5af889300261854307889f259222aa009cb37002a004c3ea4015863e0062009cb37107a01a400a8117002608ac03380b7109e1fb401788b1007209fc4538dd1069a1ecc0a6809d028e31dc63581711875017659b805c80330064141822b04a2084c10e823703c21f7a10ec03d007e13d496084f283c3084c00b806b04560a0c128874303c20c7410e4213850609443a18213002e00fc035806d0a7614fc12a92cb0aa64b7a18ecf5504ba3c5a11bc28304a21d0c11b80191092145c423421d84a2004c033822b016e359400b806b04560a0c128874303c2004c03380b7043a00ec01e8d451a7e33cc12b82bb1a9e0d446aa425180322cdc42783b100d601a4141832505f209441a0801300ce08ac05b821d063a20c4868883a863b08dc2b683b104a20c7410e43b180d601a4141832505f2087412882a1002a045c1a08329046e004c033822b016e2cdc3f687eb23aa1f742b682e721fe355c0be8e1e864b087412882a1050601a400a811706820ca411b801300ce08ac05b8213166e01b436c83fb064a1fb43f087e30fba17ac2b683db1c5a43fc0be8d74864b0a0c1288341046e006410e8b37109e0c94417425185060d0411b821d166e08ac41287db0766204211bc0190426212a00cc0190426216c11b83df10a6019c03683f7050601ac117885904a20ec442e853f0a3625621d8c213050608bc12a8017007e183c96f855323d9095601e803f00d601b445285850a7e13ca128c01910b2084c42d806700da0fdc035853b10ae145c4ac4237966e00644308577043a17ac109822b0fc2019c03683f70506004c05b801700d608dc3e38251062e20c43cc82a3043211f49c5832904b6095c3a1854e84a3006459b8861043a09443a5867104a9094600c822b0fc2084c42d858f166e21842bb85ae846f08ac00c87e10426216c2c78b3710c215dc10e85eb0c7e019c03683f7007200fc0358229042a09fc14e8cb31e3e) (ReplayFast.packedGroup 6 0xf6c577481b8c3210c240bd02523bd20566f78e3f02e2344a409c813030605b40bf8cf8902724840b5816919f9183e408860f02d205bc68248119022183c51a48119a12379c0c58e468d1734ec6a5822d1889027e345809e901f203c4088cd9076a331a408c3b707723d82407cf5f19a60eec7bb480d9b3e0f1c1e18d70900f07d40fc8ef080130e1400443bf877e32da402c1ad12b9200e1b091f28ccf0e641fe42ad855a199c19a87ff865a2422333c2ad0ffa0ca42ed86668ffb0cc419688ce855b0ab42ed88f9066e0cec4688fc512351fee76e81571b6116e610b857915260bf2231c5b907de0fc4231823105320d623fcc21b0fef134c2c285668feb085c39747f39f723e34154832f10ed1f9e2ff933e80030ed41c280cf07d21c3c38686f50d0e000493546e783620722093c127025604b46d144eb89d64a8c931469981c60e641fa462d875a0b9c4d5460f82d629a22f7cd911c7e056c63f445f8c1e1a620dbc1b703c51176195890880530c8418c85ef09061fac0148fd524ee18b422e863b0fce104222ec45f08ba3f74373462d9fb218b420a47f1822607540b481711a351fbe71982d71e751fb677d82bb1e6502ee03c83fc8053400c2aa84831faa0c8418c85ef0dda00a43f687e701760db23f6c4110832117c7f547eb8906400c2ab84708fd312b473f47e7a00247ac18c848324ed1f96195833315051a6634c89948fc705540a88da48fc336c46cd81691b0d1f7e7558f37095a3cd23eec0d901b60d623edcfad21c91f66027820500f51f5e6f1814f1dbd1f568d28f788fa728241ec8a008fa30f7c1eb89328f9f24fc48f83d912591f3619c88d08f830cd43e047cb8c2628c23e3c01922be2b3a00cc01915660f6c55847c59cba39fc2d48e888f831f0454b47c3830e06346fc47c1865a2b523dfc4a509463dc23dec33b067a272234cc967067225f2307c60f0d311ee601b80350062328a3d9c7b315aa2a5c1958a0e8f671ecc4f4833914dd1ece199832f13ad1eae198833d14f11e8e4f9833b13a11d768008afc856f0e048494029805200ac15b473b84da39142b3469993160cac4b6460f86660cbc4b244c389861a644c883090e76269481889990c1e1d743d189b68c1f183c4dc84c30652121c4d090410eea19c434c899122c60c644db473b8e761d744db860f137226642bb864d0ec63e343d5848913411eae26183290c1e26e439289848e771cec3aec6990632264234cc60f13721a644d287ab0c1e26e426183290d3226943ae89b30f221dd47d583210f791eae3d589b68ebb183c4dc87b90eba26dc30789b90d3226943d5cfaf11811a6630789b90f6625d43d589b70d3240544c247ab8c1e26e43d585ef0f711eae87587aa8f671ecc89f89b48f67183c3d989b88f7b25d495e88c08f57183c4dc87ab0f7326d43d9c1ad13091eae4d987ab0ef21c7c30789b90c261ecc4db9165133214542b78a5507b226823d9c9b30f561dd42618329076244fc4ba47ab8c1e26e43d5848f13411eae26183290c1e43944dc4791891a4392323c3a9075600b2261c98509862644154860f1372182c3d588c08987191c26189a48c8f0c644db8791063226dc30789b9130a182c3e686470d6e0c54243897513321a642bb89128c8f261430789b9067612347a884671ea5130e30789b9130a0cec18c89b708fe3d44460847d133111860d481a70c8e004c23084c30b89191e0d481a70c8e004c1f788d28b730fc41f782310c7616e41ac47ab8c1e26e491289a08ebb15fc24193c68e771e444db460f892e261453989b10cd625a42c981d70eba26d430791350cca0ca41a089a10aba2644058821904c61b047d5873b028a4cf23aec6d50cd625a453989b11366146c9b7908b0eba15344ba8315213a2642362c3a90d8918a625986290c991e8e23e88c08f33177c208836100151e4623d88c08f1f2aa454183df152d189617386070c491e3681f81de8f1701dc882478784160844129477f8ade0f7c9d347658892111417247598062033483b473f8aae157408192748e6b0ccc8bb47338c2214942f8863487270e4c95045918b224602174c12d05d11cc60ff93088e5317e420b46fd806e1fec7d188668de714c40e341c5838a27ea378c08702991b8e24884c88db7155c78746d9a23641e488e46318c1e18c20f3c1e503ce01e4369c02b06f1004e00991208d9f004c81b46c58026495a35ec01313bd1ade0098fb48d6b004c82445c580261712340c01325d519b600990968cbb004c84a464980264a92323c013119918fe00986808c4f004c3ac461580263c22231c01308c517f600990428bef004c81a45ed802640aa016c013005901ee009807a8bcb4e6c19c833314e907660ec800a8b4b15cc2f2844d26a6191a2c1c44f098915ee32e90068aeb004c1cf90108a9f416c0c481771c19040631f81008a771244589450d8ad6143228bc5812779144609881aa89ff178c27f410786fa041a287c2670de113d624b889a86870d0c2d244f3892e2cc226ec139027618ea188c0950621136e2f690d487f70cf49cf43f78bd64ae21eec0372405005616893ca80130edc00486890142000c0068014879f17fc92e43c987923ad476f818f1a610f261e48f5302ee35ea1e4c17b02f2359a1d8c6711f560a8c8e4854505f90ebe0a38cc086cb11ec3d343259c62))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8a41ac8351e912d1e2ef919505392d0603d86490f0d1f6e3ed82fe966f28147e64b35918e22e40d688b69663178c8034a019e4a3ca450087ce96473c7470d82d71e352c4e28481e695fb31b40b08d7e95df30f40b08ce295d331b41168dfa95bb3de40ba8e2c955b339c6a482bb1a692aa694a903094373de47c38f2a940332dc0b08dbe914725f44ca8161134113868eb84e08ddf1bbc74681f51d3517962f288a315d20cac55648a38bca286a44bc5530ab209d2434c0d3018a35ca323c30f068d16a6323847083c3225c50085a903c2228c0ad815d199d078644b8a010b5221a40f08161192d224e3248327044a224a549d1c70b5d29e623c847b13fa1f9455e4a239446392c70681811dbd29d606e90e29447288c0b4816f1c65215e9878edd19b2054474246b590ae1ad2534c3a31f4214da408c8111cfd293e0bc81751a0d027e8c2809e901b20347f48d9e947b032406a8d508b0f161c7fe4a35a08e4cb2518ce0d1dbe062c6984a279aa23cac0c78f1c81231cec04849d3819a033c79247a1a10e1e844e98d9a909331d40ad8d86907b20f442448119aea06147bc460f9022183c511cdf902ea3a1a455c8ab02a2053c62c496f9d0a37840aa8cd8800b0e0c002899491832304823896e9413386c0b98f1c9403411c7c2409f925e027c43085a9109927d618b831f21bd278e159802c93bf4ab41ac429d810e0a724b4ced119a6056c6ed48c19dba33647bb88c11bc11fee4ef87fb1bc2054c6cd42ed85da38ea4a0c92f0f8a25a40a789408c2b17542ee8614907b034441e49df8ff6053c0ae8e848ff71fec72547e18fc2403c3f0814f13a7056c64449c9823a04a470f49c19c6a386c2d48e2c906b16a47aa4689906a1a224dcc2db05b23cba4dbce291c2e0b5470f49b585aa3fc24acc9591be2345c0c48e6892b326d44ac8cfe936b060c0be8e20936735d473f817d1c5909a61348cfa936324bc3e28169108221742d48e34933326647258e0d02fe3ad24d2c4090d4d268665b8cdd0b52334a4ccc9991ce605cc6fc499982da42a24cacdbf1bca16a46ed499182d6359a4becf771e5216a47c2497584864bb2428c85112ea25f24c2c20b220d25f668f81711bf125d60b581691a0d1ce6823873892df1f3c42649419b7e16a46f2485d90ba3972458c7cf10811fc67688ddb029e39fa18ec9411d45075645887f1063a075239cc7391db925a63e2892f029e376a4acc17f1ab914be297807a928336fc0a78e5c925f3f4c7514921858e441a44dcfbd1135247670481891a59244e73d81691c55234e7568e0502fe3902466cdb908e506de7e581b704a5225e44b88ad919a057c0ae8c56915322a44698d9885db22b4176815118ad234e0ad8c869133226467748cd996a056c6de40fd8bba03f2460c15b0f9d22c63f88df490d321a476547398e7236540a88c62915b0bb46c648ab98fa056c6c748a9829e054463348a59f4a2d74a0a8b57029e2d6a353c8a50d4d229e2c28fa0914b0b2444d48a398be057c6ec48979d3e225c6d0489f85ae3fc242bc01b029920fe41f88568f9f169c3e787d107b6247244ecdaf193a05547244249847a092244dc13b1e8122660ad815d1891225e0b08c8e86d717ec1b548958046023c6b74893856a00b2448ca9507b62a2a447c5572615207640e82e4839b48a42fd81cc911b05e40b58e7c910f221c6d4488b95ba2d1c59a48879d4e0aec748487382462232429c85310e5220e0b981711ab9215e42b8d7f023e368a43dc87b02da05a470c487b9cb205cc6f548779b7211c216fc5a714720f6c16f4875808e01146fe485381a2214a439c85301aa033464b486d806600d40188c5290d70b5c15d896e902b35fc6d2818919c507662ea81d89027205440945ed983e127c61040fd81fa17b2434ce9f0b523b6a17accff05ea3882433c04510cd20d60688834902724844098d090312379a0f0c1e11b511a263448834909705a40b981751cdd20fe091884a8ddf07cc0fc8e8e8d13035441f467f806e19fc34483bb24d60034377468f83ea07f477741e19b4216a46d740b383c21a3c05948678092011c70948659aa239740be8e1a90c33a8c6a881711c35217675181691c351f562a78d671d6a05c471447bf8f7e1f52061c0cf018635d242dc127113921666f981731cd521364268ed090af0494091811b1c012056409881502ee05cc67b432d865a278a1c1c8571ef60e0c7b24857871a0dfc7b5485390a6032c0698cb290a7323c0678e9c9093212469180c3191d213e4278d2890a3392c698817d1c19213e17a8eac909b35d40b88e2c909704a408e8d80906b456c8948d4c905f20d44178cde9093032c0628c40908f12ac792484383023caa1aec39d06ba0e44292837886bf0abc15886490d020d7a03fcdc51c3e32ec03f8d56908339fc76881691c591f4e2d389f50fa627da41fc0c71a5120f606380cd187904560768114813f38d40b88d7c80ff01fc04f483b82f205c46c2483982e231ca41ac17102ee360a419c4d90aaa177489d82528ccf0374333483184de4642417c17319d120b68d1922f073e105a414c049008e3a5a412c825105207ec0f68f0a9053209478081f11e3120960f781fd03f23c12410cf0d03da3c6a33dc67b12310bc60fa82f08403099c10081de903f0cf44e9462d8c5a28f240ec9ab07be) (ReplayFast.packedGroup 6 0x3b4c76c84a11d950a0e24d8282970f3dcc2568f7c970703cc9b34b81a3c63b5c2538ed085072e041418ed48937126c24f849d1d912e0625484ab1edd23064608ad296ff34bc0c48e0a86bf17fc1af4b7d8aae15742e04b7b90564daa575ca1d21362baa5bcce6f1b9a05546614805900a26aa481cde319b6056c76f4805922a20144814b5b9d0e336c0aa8de2913322646964b4ba2da2d1e7f693931f952b2e5908acb035a2a3a5a0d3e512c523064608b3296372b4c56a870114de169456547d18fa22492567c61927dd2a465968acf035a2a42527ca4f1b5a326c0aa8e4695e723fc0d6890e95bb2c0c1eb8b168fbb0cd43ee4a6994d2095c12d8d0c94d3344c12c8e528fcb27fc3f28abe949f293c6cb815118c9293e0ad814f190925f64be92149463002c1dd83b516d1289e2ad8555167616ea50dc48d066a47747d691689403167496b49c18b3e4dda4dfc3a3073e16fa294c9ad166614a45699381152926c64d8817302e235824d8ce2502ee340a4bec3a3073e170a1c4c00b07120df460c49218ab6134c2aa84d926e20fac2df48c1835a2a5214bc6e525310a4e149829700f522c62bb847707ae18a2447c55d0756223c8bf85c0914f1b8417847359f5a1cd2451c02326fd1f7619e89ec8d232b9c1988a1884cb36e413243dd9dbe35ec0b58e86851f228c5ad83db15e50016002834b06a21a443ee902919f60a3c1ee4691800a0d2c1aa83c909ef107c3ea43dd888e112c936411582da3d4a04fcf83013e3b4424f8f78813f12742558ede812706146934005812600142d383f3169500162d3800501260ffc2ea855509aa11245344093914e00141ff844908020f7404f83a30b4e0d3495384f715b6445c06c806922a618643a191430bbe4654348846708d2024c8ce84330a12140c13987f703660454458845f0fa64a42458c893144d229e002844908020f7409f809f0b4e0d3456d80d900d2191c30c920691470f7c5ad4893995a095c12d8d468fcf06340c78d06822b38a408a8f528c9b34cc32647e19b9e33140aa8e72877f0efc6df46f99cd232f40aa8dc68c8f191c37c817f0306341a37ccd1f031237e2323cd671c5205f473944f7a3124b74038824b048e13dc8a9435f86be44f21eec00507ba027c1d184490806169c200844b07fe120c37c919f00d214fc29b8a69114e0d643ec80630aa615641849329004a0c9c3c38b41011a09dc32346f9800a0f7423386190d220234903840889cb06b44eb43dd800a0f748c2844b0802139442843dd87ba49f4002840310821f843e743dd88460f7400246a7927224d448681ad11f906ce3f381b28d37082c123892086e71be41b94691a32a450c0a6409fa4fa027a272c423240d027e002809f08460f7620092ba813f00144e0809f1436119c3e289b102fa05fc56d80d9069a359a04fc09f15b603641a6811486d705543e2409f82ea24ba03fc1f703fa20947f68eec800b169c00284d509a601fc5a584490a6d01fe00285a7073e112495386c70016134c26a85a717ee30cc5e6936b03f6003c415888b093e067c23b8c3507ba106c60d40058b4e1124002807f16360e8c04f89bf069a0dac56d911701b201a48a986190bf626948a184190bbe46548c784e50d6a0534500841f0126025412685050b460c9c55186910d2600643e9833119591a4e66981611bb51a463e782ad1e910dae237841d0b4e112400283a300fe027c4df834d15b6445c02f9153134a17ec2d3836b0832463c23885df111e0eac449409f9faa445c2a0407f800a11242d3809f00fe0a748c4807100d2454c2fd913c80ff11bc20e809f000a0e8c22485a700fe021c5a385fb0a8201c4054407f8b4e00141d1809f234610744d287fb00fd10265278a30813f027c22584090e9e11ba204c449000a49f404f85a708da155c34884090d4d1a4651a87cf15ba3b4204fd27d000a0e8c22485a7083e107404f89a50d22150403890e711811a462fd9143232a4f64460409fa4fa215c03fc41f1161001600289bf00fe107c002846f25ba03dc18b86f080ff0014223809f0b4e468a002c07f0896001434690c30ba2228a346c5d11469001603f8421083e108c2258005069a430c56d866914360364406851f927212344964005889201fc210841f24fa25f449788531436127c17289b102f603dc2e886b5000a0c2428f8f5480ff1a4c56d80d916f20d342258b7b00fe228c7ee80f3134a0c5420e86b480ff1a4c1a6835316f22b6c06c89c1018201fc50d8115831606346b3407f9382107420d89a50706265434691930d221a6c08a8b23050207e403f4b7b93821f140be817f1acd2de658d869296db322463a817f19892d866e78d9b02fe361a349d27d0d2624bc5b08a1a8d2749f44d08853083610744be892f02be0e0c4e0811d134a265489291930d261a940d284ab1ef607ec4234a4f949e4f425b0c17513812a8e7a88e31031235e24d8c92f0f8a26c40b7841f14351a9e20386a70c3229a2004c0cf001115ee2c5857a90b7048c42d42f1824a0bc2356c1310d59087607a821c820b046c082429d81f60a7208ac11b02291a3e0fc868e8d9f04dc55144eb841613aa279c4f30d9d2ca610d8b2887a718641e945cf866a173a0e0c1f503812d7e2c4914096b72c341ec8afa96af32241168e4e96ab0c241ac47db866a1f6a5a4c33d066a)) (q (ReplayFast.packedGroup 6 0x215c201840b068e093c428826f04251b264d5819d1521084e63189a103f20fcc42982850d961b3438b8213139231440b48e831cfe0e2c3f4843a842728647688875193e383408f8212836b0c9c63b85810d924eac2cf86eb16520e8495093a5036a2d2a364c34706b10a1e3f28bad173a3aa2001c26f0f72214c14387730d921a1c0014c79a45a214263bcc770d9e297e9168517a30a2142081c3472756167c375851714be040ca06880898ef03cc37840e581ca271a639d1130f410d0e9158343016e204a195c32b0d2131b60aa8da698d7037c09e47f98ff2488a136c26d068d1f76876802118d50cae3e087dd0655305601090ed182931ae50280a88d7b10cc35e842e80db49641ae806c98cf37340ad8eb28bd31efc2f44729a6ea1ca2632c0390a4e184c92c844914750b6e16d8f0c98c73aac73181511975317e79c8dc502c232ea52dca5b1d552ebe7418cd702aa377a4d9d3c30fd5140628089b290b7015442d4af9975e2be262cd2b50f7d315e6df8ea302ba3ca2454c1571a112276454889c84c3165c1304c5587ea170a4eac9d513cd224e4498f1d1e0e09746a8496588ce28d2394c5c326460fd41cc872884af3d4478a8f391e52336477f82d504ae08b44b249a78ab242f22d2c4c3130626bc4d685a5134d314e91687a098a337e40a88c74987310c41c88410836b06d498d4a7994f21eca53bc15f02ba30e23aac0e325dd192e216842f0c321d522f2c7b309661c8432585e51f1a178c53b4c1586e2040a575c1390d7d1c8e216842f0c320de2325c7230e4219c47c6864b14ef29dc60a8aeb209e27c2625c25b0ee52e265c48c8c989308fc1258566988f174c217485b8436216c1264c4587160dfc7b34c4183b23b0a11cc033006a3672051c0dd1fad01a611c850900d1000e02380450006383c6378e15014638425d7cbaf18c205446c94baf82b6053c6404b89971231540a88d8a9713056c0a78c789433286476483871d7128661c583851d75216e8a48ff304e5049e42d812717111f960958bae8f1f01dc08845018a0228e2195c7e50f661e3c1ef8ae7065628625c4cea9024a04a46d547d3988e1f4c69549dda37a34ea297d1911fe64072296c52d0a5d1f4e0ad8cec8a03207414787c70c0614040d687d313b90a3e1478b88987b01240218d5298770e2c1774a399472126416f9144985b37147318155197530ae09b8fea912322445534a7b87b629ea614cf7f1f02377c66b846702aa3a0a612cc9902c236aa610cddd1da6056c66a4c1f86660a5c8794a4587ae2912501c47b140518962f3862496eb180c2f18b748ad7053c67744e18ad6138260ec0ab277e02b260dc5e32705168e2d18278983328d490b8856980330047a84b43998a3d440b08dce9117222c5a14c15a1322baa608c24d064d280e4c9901922d527565038a03035a275201ec2a10079303e39385aa980f176c31b4c058bf242e2601c51d22a11cae53e83d9150900fe2b7803e8bd32a4417244df8bd21cac33884df27a6193a4cac6110be247a2455c8ab1329300675a815302ba057c7398dcf198a49944ef4bfd8b3e0a3496b4bc1a5ea130a3a3d34310ad1cd619987350e8d26866418ea28fc71b943b791c28bdf17bc3f18c93029e316a3ebc7d71d0d26566d18c9102aa38f23e2c7c5125e05444d0408ba31202a40458472816b3fd405a468f8aae15742dd41f380aa41a203fc68f00fe3bd40f98f18906b20d478e436b932a0dac4d04af588fa2bd25d4cba917823aca5fdcbd91c7e06346f34bf783de07e47834bf3852a4e425e7cbf31b4908e61cb82390fb101fe0fd807e812f089c04b48d3979e234a5f9cce30306362242cc8591c863abc0bf8e0697b7134c2fd919490bf2fcc42f8e2302fa357a42fc17f030634023dfc7bf17ed1fa63f48e4a8ff31fe410d885e8f7f1efc5ed4bf78f7e3b5a5e8cbd11a492eee5dd8bf71d5d045608a8ede97ef2eec72181831a552fce68c8e6b031237ca5f8c5570aba16fa5d4cbc117512fbe6b18e6f02fa389a5f5c413073244225f2cf49094e3d421cec39d0fb12e865d093f697c7095c0f68d4090f32f8c0b6887897c739bc0bb8d1c97832f044258df702f637ba5f0c56d226d2f76317862b0bbd2f6e76f84a11da12f660c081871c052f4e7258d3103063ad25e8ce3d03063a925e7cbcf02da05a47104bcf9cd205cc6f84bc182da05a47134859a23e21625ddcbbb1cd605ac6af4bbb82da05dc68c4bb99ea605cc71949b1907633c241ccc9b1072312a35ac41501e61ad248ec9b1123a4c925dbc47d17672acc57d81ad14f91f063e08ad5067629ba5d8c03b15f52ebe090812d1c012eb6094811d1c392eae0d688ce9753391c0bf8e0a8fa31f3c3e84ba386760cd447c4b9b8ffa234419e8b9a972b2e545d14ba78ada15c44644ba581c6462256ec073276d0a3e1478adc9747448c1d64b9586760eb23eec3df103d1eae19b87aa8d231f743484b8f972a2e3c25384a91d591cb604180810e592e860b981771a010cb619687a2973b047c70340bb8f16281405d82f897370cdc4844b9984420cfc7ff4b95971e3d0c2558eae968324645a0895e972309dc1a34b8f9e963d142568eb08937178c8ac42838506126a5c6c2a30fb52e261478b2c97032e049684b878be610422dccfab0ce216e224dc49b170e128c2528f6c8937) (ReplayFast.packedGroup 6 0x2f4c0bb816d1a3d001e03f81c9000e461418b8a6303bf02b4055806f0042045c42841c9800e01fc0e483172515072603f800703920c5c59b89de83930c2400340c396e62f340a88bb4816702cc16b82d518de37a40a88dfc81670b4c16c8cab1d2a0544729407f816648b403f80c3138e036420240c3816648b403f899900fe48b44288007067e140a059c0c3222e4164108807f000e0d541a680b30e8614fc0e489a9254e0daa0e4c07f000e461c2af855d25c60c4a059c007062e030c88b807f069a08940e4835306aa084461683bf0fc202cc1108313056a43c45b08b6d02aa37e45ab886b1c9d02ce1a9807f000e0c5c88b834d044a07241aa87e120b2077c059825713520f048788383056a45721e0d17b0c8d0e0e32e8427084a0dac289853e8167001c18c80b28687445c56d841b00be039c2d48401159e0ffc5ac897c823f047c0968e0685f30be40bf81731c790be6700816d1bd90b4e7018c7102a237ba13ac3c11cbd084603f8007042208941699059222e0d541a1864701b22b6c8bd934b2542167c1108275112a0be42e143438cba04c44d393c1022d0be68b6881a85a701fc16983510c4e1e82169c21100fe0d6414887a1245a140c3ea4211800e01fc19f834d018648b40e8c50310a1030e3d0807f80fe119c06193c303b106d652b85bc81872e4c16540b3816611e423d821081672ec419e89f708fa283203fc46705f24a5416982f906a60d5488b90592786001c184830b062e2d0c62f8053036a0e0c09692a701661a4c274838b05ca187c20a85fb087615040e8871900fe3cb43ac8cdc816704b40298de119b23ca46bc8f770066030c0fc825b071641dc0598c4b0e320f6c21d41b5964e06d4002880f0c590b4e233800707c20be494a800717320be41a9835506320c5c88b90592786001c18582d30b360d0c8d08413082a3fbc2fd84310a7a19742e14343964e3b0c2fd897c85a711ac9e1800706120c2c9938343082610542be839106864f0c88b81d110da169c82c848705a60cac40d851101822d0c62f838300a6201c09685430d2613a461d4543a72a3ca47bb8c4518950b4e88b90590cba0b4a1a1d3c3083e2c9c0da8aa31686203c1a1881f13fd0d0e19e833700762a0a17cc007061225949168fd906b243a43ea423f86b247145c04211960a0cf44fe40f581ea1b0c0bb818915fa247207ac89914ee2bba05dc7e91d05021e78889b91c51001e07a8087000e0a2c67d800701760d5407a922d0696204a07ac00701764f6c1aa834b245a1f5205dc0bb06aa001a05dc00712ea005e4b287a0800f001c05d8c6b0fba02ec0038a05015a125c00382f9140a0d0c05d8349047e17943fd854308ca0fcc5ca89410422050400b80f48bcb02ec003834905f228141a188090b8608448c2801710250be603b807905f1150e75a8dcf029e39ca0dac361001606d21a1c0bb0de203dc003918506921f5205dc0070a8604e488880bb000e150c7ec90ed0042009c3f5922d06921d0c1938a050685150e0038c73000e444c4b240bb800e444c2f28543000e1e841a480bb15d61f145ca86c91d6902ee00380bb0bcb001c88980070bca189e09c8a0515d60be403c8c548bcb1e842a1c00706a6001c7ec89648a0702fc9df80bc883301c49ba432b8b8646ac2e04007892e001a144d20b022d03d629f85411036140c3fb400788321fac0038419069a03d4124c0df0a22461432340f5864e001c88b8419069a03d412487e1185a4f54592854320b2121c1448475185215fc2a085850bf6105c8c78b29065515fe1b589ab0c3e337474481551bc9150e56d841f01b2191a20cc00721a61062280c9ab172a2a445f28f4e8833001c07a8249083113a6253869288330d34233802520b244243558b4287073dfc66b81611bbd092600383830492037c2889185080b0d343234249a4360922144d05924ee4422124c383000e416488b80f5090e0d341938627080a11d423282890a0209242cd917b0832170c29e917d09d2105c20f82128833065c20c450188ca0a2423a8581032e121c12689a708330f542f287e0880b11c414e8b7c8707001c869838324360c9a1c1c00701ea0e0c233858120b2445c96b89a70b86166c126917d0a7a13a420c4383800e0a76073905907e9040e6368c94810f1fac193400781ea040c2338a350206021c8bf854302060d6407a91850d12073c41f86f1053a119c01281d90a020c9c114824718ae46248868005083a106c2028bdb1b662b7403f8383000d150e0818359174a150c2bf86ca8a871c5c193410382060fcc081835901ea0ca43f585430fe11c5e2c086cb8dd60d1a081c0f50f420d643f583270b02091c08146ab800a2e52280c5f918824142144c5810b3e268c3fc8b28836b1074202400785123e6436586ab0092010c0038c3d13ba33aa07ad22d01ea05149e192171fba0094235846701e60534046835900ee1c5c19482cb090e49840da85008e2f17e47ea90668a032e0415fc325109a2ec43e38f9b149906d690d82bf064d03d60da89c701b21fac63b80f50a020d3442d83268a870a3c51c87c7103a180c2f381ad0546150c4484501826e271c06c90c3245a140207ac1b5026e044407a89c701b2017c8619059222e48b42e28b7d08e2103489e853d0afa1bac109c3470c8d06d63f5832704520d6463b922d036a))) (q (q (ReplayFast.packedGroup 6 0x2461341eb89a624ec2b9822f05ca152c10a82172362235c487834501d106d61179371040e1354269853704864f8c0f540a7845e134c26a84c31192231c46185e31dc5025e23f8097036a100c2e8855b0aaa029c2e041b5845e000c1694097812e11fc11783710ab615540da89bf0b7a289c52b80710e5106d61178003059d025e04b847f045e000c0da822f05a7134c26a853701f9025e04b847f045e000c07ec22f0ab615542de9230812f08bc1b883a314ae082c2ee878709aa134c29b841f0ac22cec0d1846701fa0b4c19392b5067e430404b42d388fe158c2aa88090499077611781dd24610b46117855b09a6155426a85c10a6d0b3e26984d50a6e48c2163c22f057f156c2aa879c83d7002c6138b7303d60022111c5630bba155415f82cf059a49941268222857f08bc2ad84d30aaa13542e0853716ed0abe005837d070a304a14ec5212099095e2ad85d5105a4ad44ba939083d72f7c0f58bec84a3094459f8bc48447088c193422f889217642ea863706e208bc1798fd8845f500c1b882cf0ac617742aa822f059a00a41a4835106263042117c3710bb21754319855b0aaa0bcc60a8139045e503c9e280a8845f038c927822e84a304b40958bbc84470d24189421381ee1bc2047c0311915000e04782230d9e000c047800704460b4410984d309aa14dc0058361063e0d5426593e10985088e00184d309aa084c29b808f000e445c0058361063e0d4c41942138006023c0dac55b0aaa0d5482c91170369084612192b483bf01940318a5683bb2f345cb814f02b62ed49568b728187119c061408f8006023c5e6936b033a20aa047c00303be001c18f85dd011e077449085d104a50776047841f0006001c18f85ff03ba4ad42e888a483bb17642ee84670f31023e00185d9011e077c0038315063e0c842ad85dd0aaa121c0ee892104a608442dd9417244210c2108c1df0bb23744074855b09a615542df860d2442084c21889bf14ae100c038904d017a0514108891c83bb000c053839f03ba0a6c1fa421385ca4cc456584e30a51077ea07941321050776001808f0347156c2aa85bd06b2504c2e0408f800615542ad834b0b7a170420c93468007000c1698007069a0d541a981dd01b245e482c91170a222b6c4e392a104264a5406c89c715b6144488b90590446068c05e808f0a7d068e0d181de811f46e4047934a844703644e38adb0a22445c00381b7252a206c0ef8c2d0a1215fa109c21322f6225c37542138b8606dc284881a83bb125c00380030bfe09440019117000e0d341aa8315042609cc12b81dd03c6228c32341dd84e617fc30c85a303ba088c40d85df05621a0212bc00306aa001c1a69117042609cc02a83150bfe3b0c15782b10c8e3fd49b342138006095c003834d06aa0c54169829d04261b3c16482d1026e430c15f84670c8d0afe15f911720b22a8c28091570a7e20d43d9845f094e4a4214ec257000e000c1a6831515b6001420e89a501be1a4432384671685095e001834d253e000c00385ff04ae0946098825084af001c169800306420c541a6835506a60a7488b82d703ca41642ff82c705b62df42e1853d04261b3c1688b5904ae102c2384257890e0514233825704220b945db85288427001c2ff821285b7001c2ff80e7138e084e20a846704250b1e003800306420c541a68355053a0b5c2ff8adb1d8610744d280df055e0ac4163834308ce2a8c53c8b42853b000c003834d06aa17fc30c859b0bbe0abc15882c921e20b6c40d8377053a170c4d385c123320efc20842db95b6106c07381f3159d0b5e02a89c0857f38bc6bb81891e9d09b66628ef7045a3c720efce831c5e05fc7a741a38afe30b20b3c8d90655047e2e887a0812b39cc75a81511989005e7a484ad1e9d000e0ef801700060d2c2e889988007077c003801705a20b241668095062a0c8416985ff06b209b42e8835901fe1d1c23a840308ca102c0b38851230a318c4d083f3000602ec420819d028e327c75f9315076e2632001c3f3100e047c194848705ca210499a81a30c3a000c460857b051d059e1ac85a710a246140b38c631342201c08f8003034721041c5933480070d1c127800282cf46143dc80070bfe2d642d3835907264a8486085b506f6093c8f8826f10ce20940b38c631342047c3b980cd0346327a0b3c2e51182169458d8bb30bc64e3404e8167152d08fe4db82d705b5084623c821083bf005c003831527b60b242ff84670bbe077c33085d10a9e30020efc007062a17fc00b82c90bbe10742e8846727b60514190848703be0fcc5c087c1057d077e00383150bfe005c16485df083a03cc2358467059a02540ef834b047e1f0460041df8bfe177c20e802508ce0d641a3859f06220e0c208401785a6005c1e0917908ce077a1e0d2dd0ff50efe2328567082e0e0e2be9199246a170a04ac2d3012a157c2ac9316812b15942af8559000e0c5400b85d1012a0b541c1929d10250e0e0038017012a0b341ac42d58abe15645c14095812a001c00b82c90bfe09b633085de812b15942af8559000e0b54166826d012a4a741ac409584da025416a85d108ce204a136c007012a0b5418a826d0ba2119c428411f8252047a16ac09508ce1e8204ac857000e0c542af8559012a05340798a3485a70c7c003421188f62af45828fb113f907265fb882080ff) (ReplayFast.packedGroup 6 0x117622e8dad19c606146c4445d88ba33c40b58d9688bb05e40b78ce0887f269c13b4115822a3a1a217cf3b1d5605d470f43339f720eba15fc2bf11c6117448d42bf857e23e419988ce865b3d4c75a81751c51068e3d5832c80832ea40d1804085a31604168441d97fa0d0c722901a883310ac94d900b085d0b06160890a880b123c01f4377804a095a138d0c104e20dda1fac3a70e06479a004c0090ea90f8e004931e85ab002416a43c1801231221dfc00918550eee0048f40876b002444d439f80122f721c4c00926cd06ce00481b281230024048438380124c5a1bec0091fb50dde004873a86e7002439f4133801204ca1b8c00926810d9600493c886b700247f343458012417a1a1c009258d0c46004919485b7002445742d7801246ea169c0090dd90b460048fe0859f00242ef42cb8ada2952163c5d100d90b0647d81ad124d0afe19787cc855f180c3058904853b195c2e3938284cb167c82e4257875211ca128c5cf0b8e17249b2423585e618ec2fa82f30bb60c7c2758252845f0cec45942238afa16fa108ca81035a2ae20f6c5e327061da438e876b0e3e15b456f84ff16be4bc4981804703da0f8c0968c3a8417002409c8aa117b9081e4d892f283d733ec00480db04c9077e18a8ba283bb162427e41d98caa2d2205ac0ad25da01c405a41bb83f63502020cba900822fec4258dee836b2a2c52582e7163102d68c280ab015a09cc01180b4834705ec5fd40938126068c0c3817b031e34220d1c09310f2391c0c18d2e8127068c0da80931c7d06d60b781791a25068e43c8eb281fb319c66140e98012450a070c7ff1235030e2c585951265029e2eb8c06812f0024317813280ff0ca403f40638b2e307a028c0fb13e9013e2308462808305bc5ec400b8af21fd2000c1610001002604b8009001604fc07490c2801300240208b44801300243638041018603a411784d309aa30dc4a3882b08f6222a020c0e9012e002c07e8ada801f2bcc172400b801208bc005836109a6135426c80e9001e018c027805103be01045e3863d179621c44448bbf03960c8c1b288a08083003c11784d309aa010405387a50f5e14643d340a7801e08bc0748003014d0106007822f01d20104053848703be017c00d800b01522dc40ee83bb0f29010611781df00a20e2402682c1009e0104004800b006e2e7c5f48c17186204740f8835b09f60dcc337400f801203a4061800f03b208bc005856101c206ec5ae83bb034606d20ddc00901d2030c00781d901c2002c0dd849f03ba06d41dd8b7283bb08bc0af800316dd06ee0748009045e15840dd81a3800611b2007c00f186d0386004829c801f03a400780fd26e9003e04b80c301d2003c5e5809703ba082c117800b01862f0c1da941701d2158c2aa80e12816093445d8997093a000c5e4400f8012002c007863f18460ed4255891e801f077410581e909a608bc26a83a324ce14dc2d3800903b204ec07e87d9282e003c00580e1034612ac2f68be717fe2da420d80470252057c157867e8347158c2aa824d1462003c0058037108a247c4cb815f17aa2da40948385211a068a070c22f09aa134c070853683bb08bca0441b5904e08bc49341a3876a0fb2070c009209a156c9a1918901c203f495740e98012158478740c3801230ca04bc2cb00130024030809700be10fc06140978906002404b80a68187271400440a78bb22d3a04bc0a70012006c04b917f0185029e0048475045e134c26a87b70f5e1e943d389c50bc611343028519086a484a04bc47f045e00240ef8003058d00260538355014e0d440748097001211fc117923f036a0b92074c097014e00241179411072e284a053c483014d025e2018096814f025c23f80e9026e430c04b80a70806088a074c0e9012e002423f822f0ab615542de8bcd080630d461b8c2f094620aa074c22f09aa134c29b81a301d20c54117855b09aa134c29b85550b82142c00485d90cca158c04b856108e61ae45c840e9845e13542698537012e156c00485d90aaa17049a380750bba17547ee91f6814f025c2ee85d50012176429091f6812f025c1aa800908fe029c11785d90ab6155433285bd01d230d461b848d1055029e04b847f045e0b4488b9346812f029c23f8009012e081c2ec855b0cca0d2c0ee8291250207aa0dacc35179a128c617409788fe002405382070ab615540da92b50b76025a0dac47f0012029c0da8295012d081e117941706e107ae0748b9b1812302c24681bb845e248a0dac0e3037503f61179406814f029c23f8009036a095c94080fc814f08bc23f8009036a4d1c10585dd0f0e504c0538323256a4f7c94093e11169029e11784d509a614dc0d1832908fe00240da9347041601c42ad85d90cca03a423a81bb0ac61554126928127c2029a0ddc009011506d62ad85550b82025e1178b7b186a309c2528bcc8013025c1aa809708fe08bc0018009036a0d442019371045e002c1b084d3247e132c4a541b588ce00240da8097042217640ee829905220dc42ba8135218218520dac47f045e000c15f8009812e08bc10384d3282e11fc005836100060d549b89237127600241918975117e247c5eb81bf064223b2004c09708fe08bc1aa94170006081c269923706a2094449d851504fa121c23a800b08ce250c2b9844d0ed642c435d92d3036a22fc0dd81eb046a)) (q (ReplayFast.packedGroup 6 0xba62cf843e8577129c5d0426f888a140a131c39f0d7d047e08f8a228413125c30b84490be60b4c28087ca83fb468420a8413085617ec1c841f7898a13249e18bea81f703ec4f1814c82df3ad4739816f1ea507c610b87e305f907a6247859501620f420e6c76b0ec61db43848f8d039319d483841c3838601ec53286591ff5070e03d848314c901ee0e48679146601ec249866b14e627345128a5d04320cc42c981d7149202c413186c103864d1203dca6703921264524848f092228fc03d89ab07b23de49d7847f0eca40c43a781b280f7292451f83a70aee299c2ca848f0cf228cc19a86430cb201ec85b89cd0432073452e84d11f2a16420e6c2190b2a0cd430c83d309a619dc2e5407b839228fc2bb84911492299c32c880b0a2a073452e83750b3614ac265807b08a2135a0e6c3a70b2a123c33c8a33066a13442c8877921164bd4357875112f227340e982950686167c5fe8e452749072647981c9139a0b9433c8a33000e19ac7d78a66839307244d5856d05ca19e451988f323a20ccc3b141c9887a299c172867914663ebc47941bd8dd21de48b741b3885a311c4bb8410834b213c44182f4834739bc1a68e4680f301cc03b80790a1504d60a387da824707640d14017802e3ad208eceb5132239ca083c0d9138d04161da8a5881e300a425589450632003a077c029017103b619d88fe81d7183c2e8845c819743c430b82d6818b108c08340b9864614e400180b9243624fa05cc48705ca000c45f84ab128a4db43ba8fab06420c644768f9d121d02968768209004e0732040c355000101f61c5812d0cf900060408ea30002386c0528e5d02fe01f2052c0811d46029494a8d50814b020475180011c36062403ec34d1e390036010878e800304c400081ab069a3c7494b8e5d01b2060c6a8400188fe47ec0528001252e386a000c0a50002397400684b51085003605c8f25001a28f44e980ea801b126405c80011e5200347938f2502423974089886500fa0ee4075407d871610ec38a8687230a4d2c65b807d02b20282006c0011cba12e4421400181723c9494a8d51001a3ca40008dbf023603b407880c4800300340008f210172101c24884c4801b4a546a884b50a4100060778dbf01da046c05c8f250196044c24c8123001a461465b89d300023ca425f8b8b1e4d003608980b91e4a03bc6df811b01da048c0658385006e011424c8d51147a0fa43b8870f0e1a07a434a86f5020a0da41b382b9037a003477886b1031632dc08e8f2a82474a546a883c71e5612d479480f1196e047617482ba81e305848c5928281df0d849e185ff01de3cac25a84b9082103be2438aa903163542065c3b7018b434c65b40b989763cac0c581811aa24a5472e40a581023a8a041cb35119502060cb80b91c36217443081751e5602048c28cb702be0312040c1970172217443080ef1c3605d479592b11e4a032c0468135008a282408e8bf917ea06cc7948847214603c40d28123196e1a9435483b90d0e1bec05280a107d20fb42b8808301024c042c692da836702e470d819710ba05d42338f2a824707dc0f88ef110623c1a078c0b9032e461443040ef806203ae8c28cb681970e2c1bf8f2708363c8a05cc0b91e5605e40b78d511cba03dc880808d032e2d540a640b9832e02e42e88c5708ce0c7205cc1231e4e03ac72e80b9095203162338f288173048c79384251e4617446df8033018a0e04024811d01720bba062c0cb018a14a465b40b9884e03ac72e80b901de3c6c0e481fd100e3cb41e782cf20ae0c3c0d940ef81724402075c123084a3c8c21380b902d605b46a88f1d220203ac29a8f270702012407781a110e503be793838101de429a075cf1b03d207240fe8807035e078c1378f2d0a0a144a05cc0f71cba05ac6a8819701e20c746df80eb0042048c79380b901ba3c94256838b214d048e20f8122826b030405c4123826a3cac0b7874f1cb9047608e81231c3614d62e88dbe8a5346146a8452183163caa174c1310a410aee2948dbf0066037c51e8053035612e4793838b06a63c6c7e8834d1de2201c59182bb05d114a62e891850a43434c43245198b1e146c607936e80f706a40d3807a8a230c240ea4357889e184c106c51112f618ec10685c307de0fc4118420d889e144431d820d0c2625ec17b847f0cda0d5a288c49108fe113c29985350b06132432e878086af18ec1ab84cc8a17045c35e445b892a111426b445788b6115c2fe410785ae402204fc403013d015e1bf83b700ae041a281c04d1a6d140616b82c7858e440498643d187a21c2436f44ff8c260b3a27ec47f099913ee2f186032665131e23f84c689d7122c53044e98672182c99c44e3891a0cd45b583b10ec61dd47d444d988721fcc81944d58c260b4a269c59b1dca2cf42de44cb8cda17f42e044ab892e14e2252c32311891276173890888c7127447188d108c6127447188d123c200a44709015119d127624e88d711aa122c21e88dd07b6125c904449f892640c4339847f0d6912768fc88d1092219448f087890ffa233c24e88e3068e06b493488df11ba11fc0278582893b1274900853a893b194446885ff227e237c46781ad08fe4bfc47144639756237a22fc5eb22e626ea22ac4850bf2194c2ab90c508b60c6419085f9090a152493b8fdd0e79004e2ff861305e617d431a84550025) (ReplayFast.packedGroup 6 0xcfc38f827d129a02bc2d585fb04e60154297911481a3071c0e4819f0f5a1ea402681f7055e034417241f788fe12643b2849103db0ed40fe40d18b1a12248e580d083cf11dc83841dd9f1a4d520e4c1c7009a16342b781c92361071e03d819f009a077c4b085e303ce145428e894f0bf63e443b486d103ba071c8da88f703721c4448441dd92c214744a781dd1f221d8c7dc87690e3a1b443b587030ade16342d785fb0bc60e9c465890903da23dc17382a10c4a117c15e843501fe08b4523841483db0c54844891a83cf01ec0cf8961009a15bc97e81dd8e9619c47c8419f83ee067a0e4c48f0099067e224819f00f604ac02681df03922514245803b0be607741b78613086244bc01d856f11ee48b42a8841707ea1daa0eec3a70b1a15bc1e691db0e0d07260cf85f3009a0e9c0ef81c908ea123c2c681dd0ed61de414e41dd8c261634384871f079a0b2c1b78515058d067e0ef804d025601ec0cf83908393019c2f9861309aa174461c83d3043a26520cfc47512c603c424487b10f6a186c2c6856f0392477c2d781fb120e182c19d82f513860e3c0d0819f22cd01ee104849714e601ec983861702560f640ef804d0b4e0fcc0ee90ef08c6254c0f382e480f7185c09583d903be01342d383f303ba43bc231895305ca257c2b7807b0866079e48281e703ae122c789407b8896185c877846300f61d3c584407b8682467448b84f3269a01ea0eec61705ae03c43cf893d03da077423a836f154a11ba16bc6170ade0fa421a84050a3618140ee92fd06de1d34219871d0c4217841b882d7163d10164aa85e3215d0fa61d3858d260e0dbc0ee895522361dac384848b0799077630281dc87b301340ef866b08c629cc30b844508b6069c8bd80b1083235d20eec56f0a36077439392fc8257120c014804d074e16340ef84ab06320c8c1908fd507b20fa445c88e7025624421f4c3a70b1a15bc1f4858d091e0cd48df8547178206f21f4c643119623dc4a78217099e1a0c60143d9922e231c0e189611296190c10b91610dd23e721e9ca3b08210b1e9eb821f885604cc218404d809a24dc202861b043e1a9c0268319126d087e02684ab126d01361e982c7126a077c026892d08ee2d7c498821f14e624e210fc2c7126a0134496911b0ec63e341f4404d87a60b1c1ec893911fa1a9c211821f08c60cfc026421f8e923e34117404d9272162c163893503be15bc16585af0a3609f4498821f213e01348184423858e24d4203c33909f50f66163893503be15bc3358a7308c624c428c88fc83ef113c89f81f6858f0f4c22484d50f9603e416343d3890e1e6c3cb8491092e24b449c80d11f1a463447e41df87b2077c1e984450f9d0f4e3e78939268a12541ea84f5252e131a1dbc5ff0195077e1ec8407126a108c1db87631f1a077c27c43b7884617fc1e983d9080e24d42f187cf2706111423a8491076d108e3e7841b8b4e14ea203c7cf089e07dc89f87ce880b00a449a43d387b224dc3e7848107aa11541e9832113661332078c0f112850a3663a8c4d02e2327a095c5e70a3a06fc270400b866a002a068c47716ea0f7c2b7858b0e421d2425784b30b5e16ac1c7812b01a207ec8b341c98e921d4c7c68705039106ce0d9922d03f907de23f849123f64b3c0fb421b851a086c9ac43f98052070a008c0110d2d0a5e7ce8335052d088e298822287db000c29c404f88f62a2201fc03f13e2013c25589f2809f00fc4f8921b007e27c41fc848113ce00fc4f8804f0ef20fb2027c04f13da1c7c7ea89eb0a1a27921fcc04f13da0fe4380851b13ce27a45b187790e3e1dfc4f243f993ce013c1fc89e916c61de438189e9007e27c4191846312ce41f44f243f98c320fb43bc89e713da00fc4f884811e1e27942ae840487db279c587804e87d312349b6403f93ca04bc4f4804f07d227b488d847707be1dac3b18b5f1f1a1c0430c89e716c627cc2d0848b007d04be2228491206211fc0d981fd025e1d3a1f4c3e913d2013c90089f30c06178c4f2846305c61d8c7c6935513cd0fa61f4843d13e50fa602783e90eea19c488d89e487d3013c5b189e6809f27bc1f689e7005227c410489f308b20d1c02789ed13a20fa486e404f8666013c27e43ed93de00a44f8820913e627a41f689ed07f21e441f4c7750ce20fa21f6c3ed13dd0fe610487a287db08244f981d9005227c410489f313d2279c24690410eea19c430984491a7227ac3c989e487d3272c2314135854604d21e9c45521ed0f4619a87908123037404843cf925212ac49543b986260d544d343b7882a0ed62e881b28723184c07dc0fb00710e1615482fc81f717cc41b820b0605006e00d80fa86eb006c22b40138036004a1b4c01b0a590d7e00d835e8527006c1494367803616a2027c01b009d0cce00d84608663006c2ba42ef80361b12137c01b0d6d09ae00d85c48463006c336411180361922032c01b04d5018600d907a80bf006c2fe404d803617da016c01b0059012e00d8230803f007c7a684ad1e8d007e25193f8803b38bc70684ad1c59006e030805f003a06ac00d401d803e006e00e801b009601344288fcf0fa9007e13784b509720bbc030801d0036053400f806522120c5408842ef869a0bba137c33100c2017c13781aa8663012c0268408863b05d4693430f8b162a4a17ac3f90cad0bbe025804d0c8d)))) (q (q (q (ReplayFast.packedGroup 6 0x8b454f9205153a124c33589d904560d041a58a7100024d3413f8a21063e130a116c23f144208f453882a31202051c11687da847f162c4808321153a08ac128831514e108f6480841b151e08f418c8a9c847b12340ce856d08f618a41ed8a86846308c41ab8a9a846308c411e8587153908f61188a9d150e165424789010c06130c7df831914e108c62f1822d14fe240417187631f1a264c543422d891e2a1a111ce4501ba0d1405e420f809a24aa070cba301c1081e139889308c5029630980390be61354224835d0416029208ec07f023903be077887c8367232423b88ba82b317443fd41578892184c52c830282870a4c96b404b809618ea09dc5a70f15043e1e383c31ab5042e0ac815718d104265348e5880bf4bcc41d8cdf02ea081a020c11b00820424020820f0532042c09d805f06620e8c347846c8217042c10783551469042e14a92ec82130dd4001404185320d5408d80410006083c2668231052a16dc95a85b3021e042c08483150712215a087c3550e720d440a180f70365042e1aa811b0082000c10784cd053208c42d982950b6e09ec085810f03670df41868388821f0d9c1a58225064d010610781b3041e11b414d85ff08221054087805f00820e64347420f841e0a4408d81fd255608761a583550791083e1aa811b03fa083c1a58092841f0a4467d41fd88fe000a0fdc11b06b1007e00f8eaf15c63aca0fbc2c11255012e19984fd07e20fbc02541f5a712388a0b8cc4318e205c464940d581aa033466941df89aa0b2418141dd862a0722092c1250ee5073619782a90c1613620e4c1c911ea0fe40e488f50632077c47288f68393072447581df11ee23a40ee81c306ae07d400788ef08ee07343c941dd91d2077c47b88eb0c06178c5b2800f092207dc0ee876283ef23a42bb864f088a11d40d941f58aee077c47b859506ae184c2f984ef0a62003c224863906c2122423b821f23e60dbc37f870512e5077e0ef843d11e1077e25e846311d602c40ef800f09160f6c24b81e98c2e418c3348f791af6154c13841dfa4020726478804d11d1071e494804d12b506c618c81b1033a00a405c41b1838e11e40148319017302e422a83211faa1fac60292770361071e3f58edd06424f0c7ea85f900520c6401285390e7a000a0d8c36d0bf201dc1cd8fdd082905a63e08014819f122c28f4057819e015a0b3c5e70e21021606c808482a315cc26f413d808e2f8a09cc557111d0486111816682370a6c41b804b0a6600e208cd38f12c103c63e381ad051d039e3f78f52810f08fc04340e59e5e3d3c30f8f54814b175c20b40798c261e12032c4c12185018627383ea80b306c411e83ea8083083c030402f84ce4aaa00ac0410c36019400a802f1bde011402c86cf138e039463f80c101ce036472c803112b2112442f81210716184c84983bf03f20bcc72f4059805e02948c2805900f10296032802f1bde364408d8033008a005482c80410c3631fc1a983551cbe39640fc80cd014a036456d8e6b0c7603c473381191ca60b647f8838b072639a208cd16d0a121b4a078c11b0066011415b40a58c8e00be020813d002b0194020800f002a17442f7918501e100560078e3f0332066c30d88131bde461463f85ef0062057c736802f04ea0054052837b2542100c469838b10b100560fc81f503de21ec72680151ca50296022909308062162017cdef008a186c206813908060b3420581c710b20e7c73280a51ce20e1c8528e4d005e1c62032c119001e01942f785d11d6a05a40a88c70838f176c16483ba833f17cc30983bb03030b2426a411980ca010408c813d826217cc1b24119a0b2186c007864701b2271c0d5813d15b6046495086f9030201140cf8c5b197232fc019838b06aa32c40fc80d52125067e022803102aa033c6e48dc106aa0e2c6dd81f9212506066c1815518e10196124918500ca03c602c809280cb174436788128083003c001800f008203c40c08093222e4164098806516f239cc0c28ce902aa310a0c0c041001e461435685ee81e301e48c287e08083174402089c701b201e65f78079030a060467e40799a26062c6f74059801e01e4409841f084a2eec07880030c36071c02c816d033205dc6708d150702110438d86e10be61354099930d0d36067c1788d0a80b32f3c30d8813083e2eec21284270be6016438d86e105a6087c986819f05e21a6c71b81831a41071e03c8eb5001e071c0a7816b19d1071e0078199033601e4001861b01e2204c20f8bbb084a36446898e670066010c1c09093083e17cc26a813327ae1a6c72f81f51c99067e5e8816d02ee3442078c07901a103b6076833b066e283a076c9d7067a2a5a068c7a1001d01e603c85f30c8e04c41b24079801e001c03c84270c8d01e62ff82cf056243c4323405581ae1e82028d32f2692125c10480b90c2e0d041bb8051268a29cc2ff831100aa0d6a028c49706820ddc30b8327268a29cc0288371080213d49b980f700ab01e41bc400f801e24fc026891e801f003c21e8944801f03b4007890f00aa23b406893cd1259034607887750ce226ec18b88be80ab003c18a890e801f0bec007861b066a0b9430985f30eca20dc01c880105ee145449e83650ec10136095807b01a2258c0cf804d074e077c2b7895f0cf6241c301858d03d24d54247833b08c61de418791bf0e16) (ReplayFast.packedGroup 6 0x4d543ba8671069e3e4448543c580f64804007407b878a246c03d843d122901ee1e2891b00f6012a1e2c3c7122e0d3c485911b0ec63e3424683c5078f24341a7890b0aee0f1c23b804d0b2a122432b87790eea1c0c33891f30f260d842778910878f013425b86010c121c0422487c8809b013448a41c78b4e071a026c04d12150efe1d883bb8eea45bc8408fa882a7057c0a98cc5255a39ca1d2c34b00010e3e2ff80c486cf45ec1a683fa8673440c9e09100860b3b745618f50856311fc51a4265a19e26ec45d422f80060e1a10dc2e7062a000c0e441f78006003a0d9c59f0b022ff4004821a809700f4535403f823649ba01ec90b007a2afc3058ab1007e1c040258ab9036600f455f85950562122423d81f7205e1d6c55d8775131a19c487c844d14561bcc55a404b845e1d8c7c6804a845f0ac42b691d1036500fe558803d157e0ac4485803f157208bc559848920a611ec182422f856215b402587750ce24a1c51585ff200a30fc2f18ab515761494229404b807a08bc55f403f921600f455f8ab1056200fc2938264807f00f455f890b15620ac401f860b0096099655d81b303ef1224501404b807a2afc4858ab10562165457b836f00962acc244847b0cae1d6c3bc898d0e120d0c13283a521b106ce0978ab2807f00f455f803f067207dc55c83671576242c308803d157e0ac445987750ce215b49438a2b0be6470c8e88c3f08ea2acc55a8459036626521b3c03f03ee2ae401e8abf080e0ac20fbc03d157e00fc19c860b15621654158812f1566408c3ba867106ce148c2938ab5089a11ec0fb4367807a2afc01f83390c162ac42ca82b1025e2acc81187750ce20e3c55a836708990e3e2be84f123224bda1b3c47b121500f6485843d157200f41b38aba807b10f455c803d252611d415885e327061db433a812f15662ac43e384ea86cf0d9c3188ab286cf2ac42d3849907b60fcc7e3803f016235d4809934481531124893403d807a111424f403d8aba00f49f9803e807b01440548ab10b4e1f1c054838f08ee15748c3861704120ca41778ac7145a446c5af8a6d0ed200f438040a98756093c05f85a707e61f1c058848b092e35ca010c10b0ff6037c054802300420d9a085c10b12dd0c760c5831c819f033c00742d98ba224720eac5d103a90b1616382a905b106ce16982c5082900a601481b2838f00a40e343b580522d020dac02903690e9e0148a44874700a4460439b805229321ccc029174d00ee014803a872f00a447043938052208a1c7c02915910e1e014895e86fb00a45954371805222021adc02911910d5e0148906869f00a448c4345805224da198c02912510cbe014895a864f00a454a432380522942190c02916650c660148962862300a44f0430f80522aba186c02915a50bfe0148aaa85eb00a45a942f180522c2a171c02914390b660148aa685af00a459c42cd80522c52165c029142d0b260148b50858f00a457242c180520c9a15ec02915e10aee0148b00856300a455e42a1805225aa14ec02913590a6e83a822508e20c4c1d483ab02df0ad4016411582de04540bd81871c9508ee245848d151907de014800f168211dc0fb4089934e022411d42998a222472149cd2d03aa346c2e8856a82bb0a4c0ae88a88527338c0a98ce082c330940ae815f18c1042e0858d9b02c2322205cc0b9025e260a05cc2930c2e02e483289868527262c24680291312260445b819d116225fa05cc02913020f6c4c480b90eda19d427588b6817300a44c4856d23a222da014c0b9005109ee8a881e884eb11e451b405980b2094a0ffd1971a4d043e1a7810f1aba0f2c79f410983fe0422133c57716050976151833505fd094619790d71f5a1c920d2c1a5171e0aec48e404b88b2012a015c5c3072e142410291a7065600ac93c42498ba21f8211fc0d9252a2332072c9ab0a7e039211ec23d17723b7a11ec18d02f638320dcc34d04dd06c694b919d09ad059e6618cbd094232fa095cdc91b8e12846e6411981e6094a064c8691d9a032469740c398b21e82014c23d0186046401483190581030e2fc83190186431490d812b023219540148323010504ae0078119091a030c11f83210392286c095891520424db428a8816825706e40078119091a08fc50d891526da1ddc368816711f1030e18c81b1001e486c08c812b047e030c4998949122a2d8c267877925ea12920d8c4810db6194a08cd001063206c4255891b047e0c840e482490052046419188ca8233253c08c82a3093a136a124d21b036212ac4ae41b18492120c0d8424989561d7418c824909562afa124c4ab049209ec322823d079d092611f8645079e2c0c1908a41028e0924191899c84930a8c601821726c508fe18c8029047e12ac4b08917243614e43f589ab090e05141908b8d039108fe05c823d80520fb205cc02909320c6424280b884631f44007422d935e0b944c181ad131d07fe5348e5104ba343a0d7c1af03fe1cc49ae81ca845700fc2728a0e83d307a454c822b24362a72115c22d14e208ac5478231153e3ebc480423183d210f454c422d84562a3c0f48a9914fe11dc8b1876b0ec61db43848f8d0cea08b41f08a9e845b41c4543422b83d22a64118843d153d07a61158a8f045a2a7c11e866b13b208b454f8a8707b6122c05881e8847b08b424b8a9e845708b454f84932422)) (q (ReplayFast.packedGroup 6 0x43c493a80f909aa1f8440240e7a2064a5c04a40e595fe037e24b8394818b100406240db805611ec57a40d3866a0efa015c0db0056122c166402b81be0b2401582cd0b2a0eb47e0877b0cea12441be832f033a0aec1be8275059100ae06f82c9059a16541d6812f0c160cec7e0837d0ef21ddc38490a1005611cc2b2855d07e60aec1d38e7d19ca44747a380af02fa0b2c1a5833f04ee0b14170402b81be0b241668595075a3f043ba8fab067605140159119058d00ae06982cb028a037c16482cd0b2a0eb47e0877b0d4604bc1be833b065e06740ca8193015e044c110812f067e3acc015911700520d4c82c85a30f960392069c145025e0df406f82c9075a182c16680d31429037e06f82c7075a04bc1be8617092e43bc16582cd0d420cba06fc617092e43bc16583ad066e0d0458490550599036e097837c81a7067419740c186aa00bc1ba847f0dc5029e0199092812b00bc1ac408f88920d4c82c9117169a01e2043cae91bfd018e02785d11445013e5548106809b0cec19b896c808f21bc442922706e101062eb8078805f0104027802b06a20d2c1aa8047062a00bc3ea811d255a0134233868c809b0834026402f83d615640178999044a0c4c20f8201056a029c08b806300ee4a82017d185005e4ac404784670d1a30640438b81152d023e0078909010e107c2338b8080c7000c0fb8961039224241738087083e1f7a026c11d08ce0c12023c02b00c6000c020804f1236011c15f828b063e257418c80e108c61d040e4404792360a5415f404180560d441a58355008e010404781fb009a0304160828b048a090c0ec8eb5203e02540f5815308ce0b62060d1e5011f0104023802b00060d3a020c02b06a20d2c18a8317011e010408d82910392003c231833d229a3cbc3ba867103660e1c10d8356811f0c5c18a802b090e09f4031800303ee0724047833b075a162c1cc8357014346c4482408f811e26ac19788c526ae45a2047c7910b161de43ba871f0ce22c440d9833080c70d4441b40478056023c30d8003035a180c19a82fb090e0d441a5835504fa3cbc75a81bd22d21c7c3ba8fab0142018c2c584fb0182011c27b811d1e9e051430f83010a8a2d9a023c5a71e5e04a413e850f03d63c442b4804703de16bc2d692f101a60e340ed8685072619ba031c27d090e0d2c1aa83351d6a02848b487750ce2018c2e480db1f3640140a2856903d6047206dc32f05220e5a050c335037a3fdc10c8fb102d60982031d1690eea3eac301806308720bf42a5821723620cbc14a82910541023e015808f045e0cd41a8834b1e5e0d5475a8129011e00ac0fd80a101b6067419780df05460aac15481c11dee09041ad40df890e0cd40de871f04fa0f442c587751f560bf42a285af07aa112400b40db81420d541a5835103f6023c19a802b090e0df414e90e5063e1dd40078971064502861aa834b06a207ec0158487066a06f46068eb51e5e023c027827d042e094406d8327033a068405040db842e0cd40de86bb1f3a0a5c11986e50b161df406d40a18e3e1aec32082eb0dba1a1c197858b0ae22c44970872d0141036e1e6873305ad023e06d83350056121c1df8f9b028e023c372916f0eea19c406f82e50386474c0e640df8056121c19a8f9b028e0efc17d80fb0391036e19a802b090e16e41dd40c185160c7c1e38462809f0d2c997402b8696087406d835521ce0452014c44506aa0d4c09f834d0892430c0d5911701b2037c1e7804f03e6030401583cb0006003c10384630c8e0794233859b15464b6401481af041a0cf4136402b83e6121c0158087112608ec4eb402b8b86079401585070865030620f842106aa0d3409f8445218606ac06c804f03e60d4c88b83cf01be03040028081101a039c144889311b6281a073c05319b63cec7a98f791ed235ec2e8803103f20dfc12d81251bc5013e1aa8445069a445c09f81ab01b20f3c8618449000a10d40cb89ab055a039c210880d12662c1c58b82cd091a180c2f1804e81cf0ab4222835306aa0d3488b813f035603641e78449000a26ac86183ad01ce2b4417d81ad172a0a3c7a442ad888a11240028435032e121c001800f065e0ab449243cf889212f490887430006079410343cd863616441644385901a0e121e5cf531af60624719438591262752196c565270d08f611e832c855b15dc23b864c811f1dbc3be8fa880c3170c03085c0806b00d404740fb8c2602a415680fb03e2257207dc613055a44fc03d831f01f602e410b833506ae0eb42b6858b0e5d03ee03d800f231a1dd47d590d701f60d6a156c315012107c603d890905520e144b0913f063217fc18f88cb041a07c415684fe870b0c642ff807b0bc60c7c465821724321dac3b4876321161c747dc8909070a4dec156913d12ad0f1e03d873503910afe4658909063209964b085e320fd083601d892a839b0c7c45d41b38bd6099207dc00f039a11dc43188ba8123083408d80fb057e167c8f283c70b022ff41a181b31ff23eec5a393a50122268a1e3d1e505810afe21e831906ae182c23191e50392003c03d848d0e6903ee21e807b078e118c15f91e503920fdc23a80fa878f08348f2859f02360f1c299852705822ff41a181b31f762d1c95093a4878f167c5f982c0841b1164106434f869e013203dc07b078b04bc007434f922e0f1448d8603121a) (ReplayFast.packedGroup 6 0xc9414380311fba03cc0fc815f00ee0e247cc8ed702520e041bc8ec6800303040004057824a09c40fb9012809f00741099185009e0d2420480e1092220dc001404f803a461410987d4808703940bd818f19f100860a08114803b008400e80728073204c0998358803b00748c280e1007211fc0108c790ff500e600e802114be0074160824b01c2000c0218039003a05f492c40398012054c01c404381c2000c00e82c10486008402181f70386015c22483470246005a021c48701c2000c30d82c1003a090c123802112821fec232918507821a244288097083e0d6409386630002296c02987f1008607e41f2819d1b6208e474988a70cf9010e070809300960c8c09a8320803b038401087a1245a00844288021245a00742438a22803b0084070801d00c6293a00ec02101c2215c01080e10086314c00e404388fe00bc07080030042010c02787a100da20da02bc21703ee1f041a38014809f1f1408a404381c20674025837101de066c0cc802f058208a401090c125420034127837b07420bb40dd889c803b11fc0708021003a4cac049401d804203843d0847f01c2000c0108403001a02ec00e817f002e0d2441b400da542003493d40218042013c1a680431a3e061c6b34043830a063c7394021809e038c0108353032e015c7308d1d0582010c11483550052068c72d8e810312096c0fc80c71bee0a1491681310d9a365c032803300fa39f202bc04f00420d347a981831af5013e02780d905820d3410380bc809f03841a980e301b2110c02b91850c760084160834d045202040278b5b0fc230b45d78187031a04b46cd8c891bf200cc066813100ca0da4592838b027a395c10291b703c5015e8c2834d01b2008407080570356041c0988b5b0f861f8202bc08106aa0b04114834d01c60364221802101c20d4c24c84c1034e013c06a8b5b0fc230b45928baf06d6061c096838b1b363224019813d1cae01a41ce8e791cea0f0c02b40e388de0086071834d035211fc01088770c8d008607080e308fe48b401040e381c20d4c41b800681a7011444f409380960c32039c4730756157481880e1058200bc07191850116091c8bf80eb012601cc03780ff0692050c069804b039a0c8c18688870fda051c0bc8d1681c7047c07040d3848e1264239808b0272038c00287be80970144070816f03a617ac02582a301a61f049cc857715f5012e56a85eb009615dc9628a6e83a728bc5058a5282df01440b78a53091e290a0b7c05101c2074c0b78ad5091e2b020e9c47d15da123c57d416f828e014487c87631f7243f412e8a9681c308c410b807b039208c40b78091025e003c27189611272038423186d91255038611881c900f605bc097800f09c6030404889610bd601ec15180e112120ec483f860705ce1b5c3ab88cb05ba188c0c981d30a2a0eac196927b03b505be119816f01220ed2119c091092e0ed2118c12f038e003c03d81c909c6083c0e4807b076612f423140918c260242117cedd1c6205cc7a842238e72092c004421d84f602e210dc4671159007e359801e811f169c047406180c2007a048c091003d0226044801e83f707ec00f42198446007a0a1c143003d085e21e801e84230ee400f420d85a2007a105c5a7275d081e20e801e8027004c00f420185d2007a060c0c1003d07de5fe801e83e70cac00f41218242007a0f7d3a3003d07b64d3801e83d7319400f40a38b4e028a01fc03f003d01a62d3806883cb169c33341db97e2007a0eccb99003d075e5be801e839b169c1cd41398272007a0e1ca01003d07062d392a6837b169c40e41af8666007a06dc0db003d068698e801e832b09ac00f41938686007a0bec5a7245d05be36a801e82d73f9400f41618a62007a0abc527003d054e2d8801e82a3167c00f413f8b3a007a094c59b003d04962c0801e823b15f400f411b8b4e0ff208ac5c3003d04162f185eb0385013602680b881f70acc0b740f1a59e4422036c62f00d9039e0b08c2081cb063418e40db81824c72008c033002100de01b931080db18ac105403d800e003a015c57909d1007e1d6803d003e0394097806d1356000c015892512ba003c5b2893280db007c03689a9060501b62f98613089218cc00f810506ba26a45c3403d875a00ac072801f090e2e5403687250eea3eac06d85450aee403401e406d80da184c169829f01ca2e54097802b165a2c0c58b8ae704ce257423d819d028e43f44a886e901fe1c0c401925881b701b422486130be618cc28a80e5172a007c243812f00561c943ba867102a2036c292831b0ec210948e0815681b700ac56c8ae1163901b60728b95025e26ac548802b00da06b41088b65158901b601589ab0bc62c0c573857705524e64402401f81ca04bc01583f3003e10d422489ab2256178c03682fb15a23de414782310676036c24d87671f2e2f82036c9ab07e62a4403680f11ef101b62468b2e803f04bc1f980e503da11d400f87cb274210b44d5831b06de01b41bb85e920b21c8a036c3f300560bec5688f79051e0cec24d87371ea615dc0eb833f13f1007e0f68475025e0fcc072802b0ba201b44d5801f05f62b447bc828f0676126c18b899a803f1744036812f07e6007c2f4929701ce11ca036c6130be601b431940e78aba15941aa823f069a09e200fcb950ba204bc1f9834701ce11cc00a83ab003e))) (q (q (ReplayFast.packedGroup 6 0x4a54097801d0652017c01dd1030479004600583150c361244003400f85c60cdc187400b802201a418c806b025e0114034800f00220c641c38603068a123c2ca865f0ef21c2403d801100d20c6402283870c060d1424785950cbe1de4384803b001607640578ce5066101ee231911d066101ae19d835680d3002c10b403b801602440088217076900461e28011091a002c32a803b00d6024403d8ba3055e196c3ba85b900d101ae0358033017101ae0088315039226ec3b587630eda1c247c6867511f6079c47e403b802212348a787751f5600ec03d803303ba0044246914f0eea19c40d9403b8022002c17d81ad21ae024401988c68023002c10b8045002201a4008807b04ca2422008c961007611fc007892b22361da438e8011121215340ee4011807611fc007896100fa10dc01988cb1256446c3b486d10ed61c0c2bb85e308ea1eec28a861f0106253c99b806b127207247db91f304be06fc161809b06c60a9c15280108107002c08e904506c247cc49c407d92c200ec23f800f1256446c3b4871d121218940ee403b872224e4097800f12c2178c03e846f125600ec2bb90c907ae1dac38183bd06c2020c0458435215d022e14192610b99020e49c800f032e033c041407d92c2178c0978939001e121c03e81971256020e01d90c907ae4f3a03ec48712c2178c0978939001e002c03e855708d624ac01d857721920f5c857876b0eda10d43818675077a12cc1b08411082617fc91681d500020864489407d825e24e4007847100fa2b5c495407d92c2178c0978939001e0f544959261007615dc86490af0ed610d438193970b9901de94a8073a52e015a005c1c7008a002c039800101be07c2039caff041d011630985f3106e1124052821e801715b4097800f091a002c08292c50089002e18a86550b1601ec00580698066020a00dc309004a000400d834904a5015e1e587e71ace062c7144053867a0cec188403d80ae069414c803d00a5019e53d8a7c80c7056428b8856805b3b040ad8236804f180c98c4023862615642af822107c50076097800988e6007401680090756095c88b835520b24d2c0dc800105de0dcc088864b076e455c21486130ba2008c01381e3065a048c1a38169021e059c09589d50d4e0554084402d805200760168a23003a0e3c000402d9446008c00e8001021a17440198235004611bc062801d000204342ff80f9004e174400483ab0aba15942ab802f005a032c82c934b069a27ec13c82db0f1a0e12016c5570aba0e0c3df80d080133914004401d84de17441d5855d0aae00cc1c181b9067e007405f927d0f421f3c408402384ae0eac01685d12202045c80490f100ee01bc930808b00c6000401180d080c70eac2ff811104a6071420b402383721efa004c0230aae157400492612186047a011d2612186157483180cf07b90076137834101820cfc00e84630046033c05880631af50076137833f062a03041a480670c1e174400e846f08e6174c062841703ae1a643d040678182018e86081d708e5017e04a834b16a900f621a80ff08ea019c20a85ff0079015e5d081f480a720bc40a404fa52e4f04878404b9fb24f0c5aa40458b1615b405040438f7a28a419b89ce80670c7c18b800080570c7c000402383ba118c49c88fd068a17ac18b802b117900760008341003a008c184834d0fad008e011812f11b5008e503848b025e283a00ec033003a00041a08309069a0c1c18b860f004611bc23f80c501862c32011c0b10b32122c0ae8293004604bc19089af059e085457d85fb02022c82011c47f14a50076000834b06120d3418b80eb004602c400e4033869a0004194834b0086165c5aa831700461234019812f150a0bc44cf860b0af22e12019c12f1485008e0758a4f256a032408a801d00663a8412c8e991d9e008c0554033806606740cc814f111a396c730825903f239543af8b131ced010e24780b106ce33c4184801d9a5e053c68e4001808611fc021801d000241642338029004a4a5c3914043800200a400e93c301c2011482c8042808b0004014801d27861244262802517d5010e033800301e100c623383028003010c0228053000200742048031009603dc8ce811702761efa018c057069220dc018805300ae3b7c02183491d56013c24581b4809f0c8c41b82e505ce0c9a018c04500a600c402780e1120605e4626815b19e901160298031009e00740708ab7008a017648181751091011600e804f000200c4021805706922adc41f82c1045201741d28e0d193e0334022806314ea028c0f2805f049e3adc0dd8ee080c70004021800501c200c4027805712d20e9400e8ab700a60d2421781f91c1a011464f80cd00ba20fc76b87bf1875017e1d080dd0235015e02983c900a6007455b823c80a700c4070804f12ca0072021c031009e0ac40704031803a485c01884fd003a3f7410580008063007401880e1000e485c2338b87005e3f7403b82d5009e0b04012836d0b0a093493184dc8063007407993d9245a1022000c00101820074160812501ee0e248818359027e05441a340018582013c00e80e100023f641a48207202603d4233805f0062056c0b88043107100c6018804316fd00c60ff80fc8003030400e82c106b2015c2048001009e030400e82c106b2015c41e812504520094070846700a630641468a3527ea) (ReplayFast.packedGroup 6 0x160108003000a00741848021000e001601a8021002e00c493e87bf003200143f840358042005c018819d006e00d49588408806b00840188017033a00d401bc7bf000a3b4201ac13b0e9d00c601880630042000c3468a35081208f407989bc8063018c010918500060f240e78408804300848f28022804300d401081810001008601880350ba20c5401081d0806b00c43d0918510a200cc05685f300de0d92018c02d005f0c24008402da3ca0002013c46700ad008e01980150581005e00b8023000600f2011c003002e174402882e5003a2adc109890300662ecc116809d193e05e462640178046000c1a6801d08124f648c2808d01e6017493d8a35002e3b42011c023000601a2011c0030479006604f87be80130074000838f0e9e49843df400580320ffc0048469088e00140118000800b00248ce8005005e00a41ea8409011a439c809835f00e205440f940178032007400b80238612001a00bc469028a005c005847505ca1f045d983a30aee178c32787631f1a3ee40119119005a13ec54b4023804e008a016c2e5075e1d1411581930459008e56a93551581008619f80108033000c0054017842e005c1ef8067002e4d2423a821707be0f6c15e8209037a306c3b18fb915fe006487e800a802f085c57f8019039a005c16f800b0e5643f4372876f166202a4172401795fe0ae40004015869a0046007830b09aa001e008802f001e001c5aa80110016000c007803b000f003c94b8011062a4a54005800700ad004624880110062003a008caa900e6003e007847f0535003e0058315003a001c016800f06a6445c82c80410046084432e8646801f007418a800b005a0304003800f002a0c5c00881fb0042005a016c02f062a0c5c007802d002241640e0402d8016003c00a819d062a00740038317005a0d4c02083130046089c3239273049100b604a8017028224ba008c00b256a17bc2e8800d1025003e01b8011008e003c06b807e801f00b457f812f002203b4007800b033a11ec019804d0af20c54021912d0eda19d401b8047003a121c25983e707ca12c421a80070652089434e802f00920ad4022861b003a002c98689851d9e00d407f85d102c605fc04340358dde00d4455812705da034c025842515d1012657f812f002203b40058037008e00cc0268315033a00bc1948313044e01fc05b80710dce4c52023caff0022003c09780ed006601342bc83150086002c23d912d0eda1a740ce8037028a05940b1809901fe259400880370652011c12a823c808f0ca41e4402d95fe00440078033009a15e418a8043001604bc076847b225a1db434e8047028a3e240164047825e0044005802f062a00dc194801d0006025402282b506260e7c0d04045801643b48808055102500de1a98047008a121c097801115fe00cc18a80290016001c31d8081008603b4007804d0a2a09fc943847b0ec621fc7c68049067640bc01b852513b5012650885f100f1011e022812f00222bfc1a98033062a00a400580070c76058402180ed001e013428a847b10fe07a419d8337142101160088329003a473402b803da52e007201bc0b9043a07a437b90cb0ed2272a016c81f27d100460088329005a11fc14d849106aa00c2016c02f002308841948011025e013c02f831500160ca40038068802304bc005831504420ca40298007008e00440fd833903d50046023800b025e0c5402980070c261124194802d0c36121c0198011044200dc2eb82b3056a0c2c319829b130a11d401e804502260ce42128117024e1bbc76080750f06470c05791790ec6214c03d869f0322016c024810280b708e48b3404b905226d45c4404580660ca44099179008900f6194813b022e266201bc00b062a001c224803304420c4c2338149006e4ac4974813b022e03d201bc221006e0ce41ac4037807a45e401b4047801604bc18a8053000e184c2248329005a00cc2e8819f086201d417b81fb0276135430d800b06520acc1859107261a234c42c8c1d05f21bbc8b6838b0166080a022c00b012a24bc3d0830b073d00de0059047045d00b6005812f062a014c0038033002208841948aff033a05b40bb80450bd601ac02585d1067207ec90c876b0ec642c47c6804722f201f414080070ba2107c03d819d0332066c30d8613084a020c01b837b07160e04950802d1bad00de01b84410e321c4c3ac80a700b6317462786fd10da13b4074408390aa221486e881880fb086c176407b95f2119c07340478bd6002c1108339062a001c0fd841f0ba215e40ce81990336186c2438aff04e6168c2978aad008e0a0421280b50d161f4c43682b6809704bc005831500a6001c194804b10260c2c26a404b806605cc194917900160c544cc804b109101ae05c833b135d014e09782210652025419c823c808b294c19d8a1e806306c411e4011825e0ca40188221012a0ce44cc8aff0022014c1948031012a0bdc0358315005e067c11083390296119c1858263008a076493d8114808b0ca402287d480d700c4194812f003a00ec04a403180620ca4110804f00d308fc02b403195fe0c541a9801100a60884194804106264f0c018405f84420d4c1aa80410626052c9a581d90b4604bc047405385ea0cec17f40458016461493d81e08023004457f800f80a6003a008c3290442004402283c9009e015a022c011003a)) (q (ReplayFast.packedGroup 4 0x9488b814d0222072c08c4003825e000a004c217000e003400480f30ba24f64204800d000204bc8f28002801304bc0048021000500260048409001a003c0198005068e05440f780071146023400d927b00c1003e11e8009800e1d3c037800d000204bc00280130012005a006c02f000f00cc00a8007002200b2003c34d001a1e8400a85f3002a001c000800f069201e2003c005002a085c0608007003a298c8bc800d0bfe0bcc18a8039068e02b400f92b500e206dc0ab8114802b006400a800d08fe042a00cca63000a030401180190029008e95a802a800f008c0028007256a0222003c007005700343d040238aca157c002802a800f001c00680228057083401540238abe001401182f301b600fc0208058800f005400380050182157c2ac816b0039001e00280c10abe003400a847f000e07b200ac00300390036006847f0061003600a85d1133200c400e81fd006e00ec201800d04d2184c01a8acc807700c400e91e503f900de2e88851002b00c400a8001006e100c8974037802a41640188403222e04dc0328355003a02142e880050c8e065410b8005068e054410081f30242103c40d4035800a01b408a4031803a04bc23883ab0752000c0ef84d501f6000200cc1d70a91001e39c8223256900160978021000a000c1a680770039) (ReplayFast.packedGroup 1 0x2c00680050012000c0198029069a0d4c0028007004a4a5c31d81af02c247ac000808d004e2e1a001c007252a0d3494b800300ad000600080071146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29311 : (runProg 6 (evenMask 217) (s29311,get4 s29311 0) p29311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h94 h96 h102 h103 h106 h107 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s29311 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4291,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R Z5261 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2174 106),Z6514,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2999,Z7191,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z181 1),Z4667,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1195,(R (R Z5450 u91 91) u102 102),Z1195,Z1195⟩,⟨(R u109 Z2377 109),Z6774,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3355,Z7389,Z3355,Z3355⟩⟩,⟨⟨Z452,(R (R Z4807 u78 78) u91 91),Z452,Z452⟩,⟨(R Z1471 u30 30),(R Z5703 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2639,Z6912,Z2639,Z2639⟩,⟨Z3672,Z7567,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5091 u91 91) u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1827 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2783 117),Z7042,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨(R Z3915 u91 91),(R (R Z7847 u64 64) u128 128),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4358 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R Z5321 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u107 Z2224 107),Z6662,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3073 u64 64),Z7259,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z250,Z4704,Z250,Z250⟩,⟨(R u57 Z1239 57),(R Z5499 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2459,Z6795,Z2459,Z2459⟩,⟨Z3462,Z7431,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4843 u78 78) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5842,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2690,Z6932,Z2690,Z2690⟩,⟨Z3758,(R (R Z7666 u64 64) u128 128),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z767 15),(R Z5142 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1863 68),Z6234,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),Z7070,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4022 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4470 u102 102) u103 103),Z88,Z88⟩,⟨(R u94 Z1113 94),(R Z5362 u102 102),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2267 u43 43),Z6719,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7301,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z334,(R Z4762 u78 78),Z334,Z334⟩,⟨(R Z1313 u30 30),(R Z5535 u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2495,Z6852,Z2495,Z2495⟩,⟨Z3538,Z7468,Z3538,Z3538⟩⟩,⟨⟨(R u68 Z592 68),(R Z4886 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1583 96),Z5862,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2718,(R (R Z6958 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3805,Z7779,Z3805,Z3805⟩⟩,⟨⟨Z885,Z5188,Z885,Z885⟩,⟨Z1950,Z6322,Z1950,Z1950⟩,⟨(R Z2909 u128 128),Z7119,(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4546 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1153,Z5412,Z1153,Z1153⟩,⟨Z2285,Z6743,Z2285,Z2285⟩,⟨Z3256,Z7350,Z3256,Z3256⟩⟩,⟨⟨(R u68 Z372 68),(R Z4782 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1367,Z5580,Z1367,Z1367⟩,⟨Z2582,Z6885,Z2582,Z2582⟩,⟨Z3586,(R (R Z7488 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z670,(R Z4902 u78 78),Z670,Z670⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u117 Z2747 117),Z7005,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3868,(R (R Z7814 u64 64) u128 128),Z3868,Z3868⟩⟩,⟨⟨Z966,(R Z5220 u91 91),Z966,Z966⟩,⟨Z2045,Z6414,Z2045,Z2045⟩,⟨Z2946,(R (R Z7169 u64 64) u128 128),Z2946,Z2946⟩,(R Z4210 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4303,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z5294,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2178 106),Z6590,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3010 57),Z7198,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4676,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),(R (R Z5460 u91 91) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2409,(R (R Z6778 u64 64) u128 128),Z2409,Z2409⟩,⟨Z3375,(R (R Z7397 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z469,(R (R Z4812 u78 78) u91 91),Z469,Z469⟩,⟨(R u94 Z1476 94),(R Z5735 u103 103),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2649,Z6917,Z2649,Z2649⟩,⟨Z3684,Z7579,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z722 15),(R Z5100 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1834 4),Z6126,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),Z7053,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4366 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5326 u91 91),Z1076,Z1076⟩,⟨(R u107 Z2235 107),Z6674,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3086,(R (R Z7264 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4718,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u57 Z1248 57),(R Z5505 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2467,Z6806,Z2467,Z2467⟩,⟨Z3472,Z7439,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4847 u78 78) u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1553,Z5847,Z1553,Z1553⟩,⟨Z2698,Z6940,Z2698,Z2698⟩,⟨Z3775,(R (R Z7684 u64 64) u128 128),Z3775,Z3775⟩⟩,⟨⟨(R u96 Z804 96),Z5174,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6250,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2878,Z7076,Z2878,Z2878⟩,(R Z4037 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4494 u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u94 Z1120 94),(R Z5370 u103 103),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6727,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7305,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4766 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u94 Z1320 94),(R Z5540 u103 103),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2503 u128 128),Z6863,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3546,Z7474,Z3546,Z3546⟩⟩,⟨⟨(R u109 Z644 109),(R Z4890 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5867,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u53 Z2728 53),Z6971,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3826,(R (R Z7786 u64 64) u128 128),Z3826,Z3826⟩⟩,⟨⟨Z911,(R Z5193 u91 91),Z911,Z911⟩,⟨Z1990,Z6338,Z1990,Z1990⟩,⟨(R u57 Z2918 57),Z7140,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4162⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4650,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1163,Z5417,Z1163,Z1163⟩,⟨(R u109 Z2330 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7364,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4787 u78 78) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1415 u32 32),Z5585,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2601,Z6892,Z2601,Z2601⟩,⟨Z3594,Z7499,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z706 15),Z5067,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1738 u42 42),Z6006,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2753,Z7009,Z2753,Z2753⟩,⟨Z3876,(R (R Z7831 u64 64) u128 128),Z3876,Z3876⟩⟩,⟨⟨Z970,Z5228,Z970,Z970⟩,⟨Z2052,Z6434,Z2052,Z2052⟩,⟨(R u57 Z2951 57),Z7175,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4314 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),Z5302,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 (R Z2183 u105 105) 106),(R (R Z6626 u64 64) u128 128),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 Z3027 121),Z7219,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4683,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1217 96),(R Z5490 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u109 (R u107 Z2428 107) 109),Z6782,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,⟨Z3412,Z7405,Z3412,Z3412⟩⟩,⟨⟨(R Z487 u78 78),(R Z4820 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1487,(R Z5745 u103 103),Z1487,Z1487⟩,⟨Z2663,Z6921,Z2663,Z2663⟩,⟨Z3692,(R (R Z7604 u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z727 15),Z5109,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u68 Z1848 68),Z6150,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),Z7059,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4378 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1097 u30 30),Z5335,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 (R Z2239 u105 105) 107),Z6694,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,⟨Z3098,(R (R Z7289 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z301 15),Z4730,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1271 121),(R (R Z5521 u102 102) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2477 u64 64),Z6820,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3498,Z7457,Z3498,Z3498⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4854 u78 78) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1567 15),Z5851,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2703,(R (R Z6945 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3783,(R (R Z7711 u64 64) u128 128),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z843 65),Z5178,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z6278,Z1931,Z1931⟩,⟨Z2891,(R (R Z7081 u64 64) u128 128),Z2891,Z2891⟩,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4510 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1130,Z5401,Z1130,Z1130⟩,⟨(R u107 Z2275 107),Z6733,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u94 Z3204 94),Z7320,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4770 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u94 Z1331 94),Z5569,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6872,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,(R (R Z7478 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z654,(R Z4894 u78 78),Z654,Z654⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5871,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u53 Z2736 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3830,(R (R Z7793 u64 64) u128 128),Z3830,Z3830⟩⟩,⟨⟨Z916,(R Z5208 u91 91),Z916,Z916⟩,⟨Z2001,Z6354,Z2001,Z2001⟩,⟨(R u57 Z2927 57),Z7145,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4174⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4656,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1175,(R Z5425 u91 91),Z1175,Z1175⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6755,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3331,Z7368,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z415 65),(R Z4795 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1420 u32 32),(R (R Z5661 u102 102) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2608,Z6898,Z2608,Z2608⟩,⟨Z3620,(R (R Z7511 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z710 15),(R Z5076 u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1787 u43 43),Z6022,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u53 Z2757 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3880,(R (R Z7836 u64 64) u128 128),Z3880,Z3880⟩⟩,⟨⟨(R u4 Z980 4),Z5233,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2076,Z6469,Z2076,Z2076⟩,⟨(R u121 Z2974 121),Z7182,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4343 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),Z5309,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6646,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u121 (R u107 Z3039 107) 121),Z7229,(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨Z228,Z4694,Z228,Z228⟩,⟨(R u96 Z1226 96),(R Z5495 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2454,Z6788,Z2454,Z2454⟩,⟨Z3418,Z7420,Z3418,Z3418⟩⟩,⟨⟨Z546,(R Z4824 u78 78),Z546,Z546⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5750 u103 103),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2668,Z6927,Z2668,Z2668⟩,⟨Z3729,Z7641,Z3729,Z3729⟩⟩,⟨⟨(R u15 Z759 15),(R Z5132 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u68 Z1857 68),Z6170,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2822 53),Z7066,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4006 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4406,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1102 u30 30),(R Z5356 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2263 u42 42) u43 43),Z6713,(R (R Z2263 u42 42) u43 43),(R (R Z2263 u42 42) u43 43)⟩,⟨Z3102,Z7294,Z3102,Z3102⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4754 u78 78),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1288,(R Z5528 u102 102),Z1288,Z1288⟩,⟨Z2487,Z6830,Z2487,Z2487⟩,⟨Z3530,Z7462,Z3530,Z3530⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4858 u78 78) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1571,Z5858,Z1571,Z1571⟩,⟨Z2714,Z6951,Z2714,Z2714⟩,⟨Z3789,(R (R Z7729 u64 64) u128 128),Z3789,Z3789⟩⟩,⟨⟨Z864,Z5182,Z864,Z864⟩,⟨Z1939,Z6298,Z1939,Z1939⟩,⟨Z2904,Z7099,Z2904,Z2904⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4534 u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1135,Z5407,Z1135,Z1135⟩,⟨(R u106 Z2280 106),Z6737,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3233 u64 64),Z7334,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4778 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1349,Z5573,Z1349,Z1349⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6880 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,Z7483,Z3575,Z3575⟩⟩,⟨⟨Z661,(R Z4898 u78 78),Z661,Z661⟩,⟨(R (R u96 Z1657 96) u128 128),Z5962,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u117 Z2741 117),Z7001,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3860,Z7800,Z3860,Z3860⟩⟩,⟨⟨Z940,(R Z5216 u91 91),Z940,Z940⟩,⟨Z2033,Z6378,Z2033,Z2033⟩,⟨(R u121 Z2936 121),Z7159,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4663,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z5430 u91 91),Z1179,Z1179⟩,⟨Z2363,Z6766,Z2363,Z2363⟩,⟨Z3341,(R (R Z7382 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4799 u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1444 u91 91),(R Z5691 u102 102),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2613,Z6902,Z2613,Z2613⟩,⟨Z3642,(R (R Z7545 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z714 15),Z5085,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1814 u103 103),Z6054,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2762 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3884,(R (R Z7841 u64 64) u128 128),Z3884,Z3884⟩⟩,⟨⟨(R u4 Z987 4),(R Z5254 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z6491 u64 64) u128 128),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4270 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4294,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R Z5265 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2175 106),Z6518,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3000 57),Z7193,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z182 1),Z4670,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1198,(R (R Z5453 u91 91) u102 102),Z1198,Z1198⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6775,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3357,(R (R Z7391 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4809 u78 78) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1472 u30 30),(R Z5704 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2645,Z6913,Z2645,Z2645⟩,⟨Z3675,Z7569,Z3675,Z3675⟩⟩,⟨⟨(R u15 Z719 15),(R Z5095 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1828 4),Z6106,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2784 117),Z7044,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3947,(R (R Z7850 u64 64) u128 128),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4361 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R Z5323 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u107 Z2225 107),Z6666,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3074 u64 64),Z7260,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z251,Z4706,Z251,Z251⟩,⟨(R u57 Z1242 57),(R Z5502 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2461,Z6798,Z2461,Z2461⟩,⟨Z3465,(R (R Z7433 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4844 u78 78) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5843,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2693,Z6934,Z2693,Z2693⟩,⟨Z3759,(R (R Z7672 u64 64) u128 128),Z3759,Z3759⟩⟩,⟨⟨Z773,(R Z5146 u103 103),Z773,Z773⟩,⟨(R u68 Z1864 68),Z6238,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2845 117),Z7071,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4486 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u94 Z1116 94),(R Z5366 u103 103),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2268 u42 42),Z6722,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7302,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4763 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1314 u30 30),(R Z5537 u103 103),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2498,Z6853,Z2498,Z2498⟩,⟨Z3539,Z7469,Z3539,Z3539⟩⟩,⟨⟨Z595,(R Z4887 u78 78),Z595,Z595⟩,⟨(R u96 Z1588 96),Z5864,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u53 Z2721 53),Z6965,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3806,Z7782,Z3806,Z3806⟩⟩,⟨⟨Z887,Z5189,Z887,Z887⟩,⟨Z1982,Z6326,Z1982,Z1982⟩,⟨(R Z2910 u128 128),Z7123,(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4548 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,Z5414,Z1155,Z1155⟩,⟨Z2287,Z6744,Z2287,Z2287⟩,⟨Z3257,(R (R Z7352 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z373 68),(R Z4783 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,Z5581,Z1394,Z1394⟩,⟨Z2585,Z6886,Z2585,Z2585⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩,⟨⟨(R Z675 u30 30),(R Z4903 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1718,Z5986,Z1718,Z1718⟩,⟨(R u117 Z2748 117),Z7006,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3873,(R (R Z7817 u64 64) u128 128),Z3873,Z3873⟩⟩,⟨⟨(R Z967 u91 91),(R Z5221 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2046,Z6422,Z2046,Z2046⟩,⟨(R u57 Z2947 57),(R (R Z7171 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4304,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z5295,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2180 106),Z6594,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3012 57),Z7199,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4678,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1210 96),(R (R Z5462 u91 91) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u15 Z2410 15),Z6779,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3376,Z7398,Z3376,Z3376⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4814 u78 78) u102 102),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u94 Z1479 94),(R Z5736 u103 103),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2659,Z6918,Z2659,Z2659⟩,⟨Z3686,Z7586,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z723 15),(R Z5101 u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1836 4),Z6134,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),Z7055,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4367 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5328 u102 102),Z1082,Z1082⟩,⟨(R u107 (R Z2236 u105 105) 107),Z6678,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,⟨Z3087,Z7279,Z3087,Z3087⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4722,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u57 Z1253 57),(R Z5506 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2469,Z6809,Z2469,Z2469⟩,⟨Z3491,(R (R Z7443 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4848 u78 78) u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1564,Z5848,Z1564,Z1564⟩,⟨Z2699,Z6941,Z2699,Z2699⟩,⟨Z3776,(R (R Z7686 u64 64) u128 128),Z3776,Z3776⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5175,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6258,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R Z2880 u64 64),Z7077,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4498 u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 Z1122 94),(R Z5371 u103 103),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6728,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7306 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4767 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u94 Z1325 94),Z5566,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2505 u128 128),Z6864,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3547,Z7475,Z3547,Z3547⟩⟩,⟨⟨(R u109 Z645 109),(R Z4891 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5868,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u53 Z2729 53),Z6975,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3827,Z7787,Z3827,Z3827⟩⟩,⟨⟨Z913,(R Z5196 u102 102),Z913,Z913⟩,⟨Z1995,Z6342,Z1995,Z1995⟩,⟨(R u57 Z2919 57),Z7141,(R u57 Z2919 57),(R u57 Z2919 57)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4652,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,(R (R Z5419 u91 91) u102 102),Z1165,Z1165⟩,⟨(R u109 Z2336 109),Z6748,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7365,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4788 u78 78) u103 103),Z387,Z387⟩,⟨(R Z1417 u32 32),Z5586,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2602,Z6894,Z2602,Z2602⟩,⟨Z3595,(R (R Z7500 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z707 15),Z5071,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u106 Z1746 106),Z6010,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2754 53),Z7010,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3877,(R (R Z7832 u64 64) u128 128),Z3877,Z3877⟩⟩,⟨⟨(R u4 Z973 4),Z5229,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2055,Z6442,Z2055,Z2055⟩,⟨(R u57 Z2953 57),Z7176,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4322 u91 91) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5306,Z1023,Z1023⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6630,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 (R u107 Z3028 107) 121),Z7220,(R u121 (R u107 Z3028 107) 121),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4686,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1221,(R Z5491 u91 91),Z1221,Z1221⟩,⟨(R u109 Z2430 109),Z6784,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3413,(R (R Z7410 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z493,(R Z4821 u78 78),Z493,Z493⟩,⟨(R Z1499 u125 125),(R Z5747 u103 103),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2665,Z6923,Z2665,Z2665⟩,⟨Z3696,Z7620,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z728 15),Z5110,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1851 68),Z6154,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),Z7063,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4002 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4394,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1098 u30 30),Z5337,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z6698 u64 64) u128 128),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R Z3099 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z304,(R Z4751 u78 78),Z304,Z304⟩,⟨(R u121 Z1279 121),(R Z5525 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2478 u64 64),Z6823,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3505,Z7458,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4855 u78 78) u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,Z5852,Z1568,Z1568⟩,⟨Z2709,Z6946,Z2709,Z2709⟩,⟨Z3784,Z7720,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z845 65),Z5179,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1933,Z6286,Z1933,Z1933⟩,⟨Z2895,Z7087,Z2895,Z2895⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4526 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1131,Z5402,Z1131,Z1131⟩,⟨(R u107 Z2276 107),Z6734,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7323,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4772 u78 78) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1338,Z5570,Z1338,Z1338⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,Z7479,Z3568,Z3568⟩⟩,⟨⟨Z656,(R Z4895 u78 78),Z656,Z656⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5872,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u117 Z2737 117),Z6985,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3831,(R (R Z7795 u64 64) u128 128),Z3831,Z3831⟩⟩,⟨⟨Z917,(R (R Z5210 u91 91) u102 102),Z917,Z917⟩,⟨Z2003,Z6358,Z2003,Z2003⟩,⟨(R u121 Z2930 121),Z7150,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4178⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4658,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R Z5427 u91 91),Z1176,Z1176⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6761,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3335,(R (R Z7369 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z418 65),(R Z4796 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1433 96),(R (R Z5662 u102 102) u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2609,Z6899,Z2609,Z2609⟩,⟨Z3633,Z7516,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z711 15),Z5081,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1789 u43 43),(R (R Z6026 u64 64) u128 128),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2758 53),Z7024,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3881,Z7837,Z3881,Z3881⟩⟩,⟨⟨(R u4 Z982 4),Z5234,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6470,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7183,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4346 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),Z5311,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z2220 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3052,(R (R Z7237 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z238,Z4697,Z238,Z238⟩,⟨(R u96 Z1228 96),(R Z5496 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2455,Z6790,Z2455,Z2455⟩,⟨Z3422,Z7423,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z548 4),(R Z4825 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u94 Z1531 94),Z5838,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2671,Z6928,Z2671,Z2671⟩,⟨Z3730,(R (R Z7642 u64 64) u128 128),Z3730,Z3730⟩⟩,⟨⟨(R u15 Z760 15),(R Z5134 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u68 Z1859 68),Z6210,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2833 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R (R Z4007 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4410,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1105,(R Z5357 u102 102),Z1105,Z1105⟩,⟨(R (R Z2264 u42 42) u43 43),Z6715,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨(R Z3103 u128 128),Z7295,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4756 u78 78) u102 102),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1302,(R Z5529 u102 102),Z1302,Z1302⟩,⟨Z2489,(R (R Z6838 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3531,Z7463,Z3531,Z3531⟩⟩,⟨⟨(R u68 Z587 68),(R Z4883 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1572 15),Z5859,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2715,Z6952,Z2715,Z2715⟩,⟨Z3797,(R (R Z7731 u64 64) u128 128),Z3797,Z3797⟩⟩,⟨⟨Z877,Z5183,Z877,Z877⟩,⟨Z1942,Z6302,Z1942,Z1942⟩,⟨(R Z2906 u128 128),Z7109,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4538 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,Z5408,Z1137,Z1137⟩,⟨(R u106 Z2281 106),Z6739,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3234 u64 64),Z7340,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4779 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,Z5576,Z1358,Z1358⟩,⟨Z2560,(R (R Z6882 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3577,Z7484,Z3577,Z3577⟩⟩,⟨⟨Z663,(R Z4899 u78 78),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5966,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2742 117),Z7002,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3861,Z7805,Z3861,Z3861⟩⟩,⟨⟨Z942,(R Z5217 u91 91),Z942,Z942⟩,⟨Z2038,Z6382,Z2038,Z2038⟩,⟨(R u121 Z2938 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4664,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R (R (R Z5443 u91 91) u102 102) u103 103),Z1180,Z1180⟩,⟨Z2364,Z6767,Z2364,Z2364⟩,⟨Z3351,Z7384,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z5692 u102 102),Z1447,Z1447⟩,⟨Z2623,Z6903,Z2623,Z2623⟩,⟨Z3645,Z7554,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z715 15),Z5087,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1818,Z6077,Z1818,Z1818⟩,⟨(R u53 Z2763 53),(R (R Z7035 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3885,(R (R Z7842 u64 64) u128 128),Z3885,Z3885⟩⟩,⟨⟨(R u4 Z989 4),(R Z5255 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2081 u103 103),Z6498,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7188,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4285⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4298,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R Z5266 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2176 106),Z6526,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3001 57),Z7196,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4671,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),(R (R Z5457 u91 91) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2386 106),Z6776,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3359,(R (R Z7394 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4810 u78 78) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1473,(R Z5707 u102 102),Z1473,Z1473⟩,⟨Z2646,Z6914,Z2646,Z2646⟩,⟨Z3680,Z7576,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z720 15),(R Z5096 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1831 4),Z6110,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),Z7050,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z3978 u78 78),(R (R Z7851 u64 64) u128 128),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4362 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z5324 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u107 Z2233 107),(R (R Z6669 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3075 u64 64),Z7261,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z254,Z4708,Z254,Z254⟩,⟨(R u57 Z1244 57),(R Z5503 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2463,Z6802,Z2463,Z2463⟩,⟨Z3470,Z7435,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4845 u78 78) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u94 Z1544 94),Z5844,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2694,Z6935,Z2694,Z2694⟩,⟨Z3762,(R (R Z7677 u64 64) u128 128),Z3762,Z3762⟩⟩,⟨⟨(R Z784 u32 32),Z5172,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨(R u117 Z2847 117),Z7073,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4487 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u94 Z1117 94),(R Z5367 u103 103),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6724,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z3158,Z7303,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z339 4),(R Z4764 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1317,(R Z5538 u103 103),Z1317,Z1317⟩,⟨(R Z2501 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3540,Z7472,Z3540,Z3540⟩⟩,⟨⟨Z599,(R Z4888 u78 78),Z599,Z599⟩,⟨Z1594,Z5865,Z1594,Z1594⟩,⟨(R u53 Z2725 53),Z6969,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3809,Z7783,Z3809,Z3809⟩⟩,⟨⟨Z899,Z5191,Z899,Z899⟩,⟨Z1984,Z6330,Z1984,Z1984⟩,⟨(R Z2911 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4550 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,Z5415,Z1158,Z1158⟩,⟨(R u109 Z2323 109),Z6745,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7362,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4784 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1396,Z5582,Z1396,Z1396⟩,⟨Z2598,Z6887,Z2598,Z2598⟩,⟨Z3591,Z7494,Z3591,Z3591⟩⟩,⟨⟨(R Z676 u30 30),(R Z5058 u91 91),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1724,Z5994,Z1724,Z1724⟩,⟨(R u117 Z2751 117),Z7007,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3874,(R (R Z7822 u64 64) u128 128),Z3874,Z3874⟩⟩,⟨⟨(R Z968 u91 91),(R Z5223 u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2047,Z6425,Z2047,Z2047⟩,⟨(R u57 Z2948 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4306,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),Z5296,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2181 106),(R (R Z6597 u64 64) u128 128),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3014 57),(R (R Z7201 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4681,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1212,(R (R Z5463 u91 91) u103 103),Z1212,Z1212⟩,⟨(R u15 Z2411 15),Z6780,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3380,Z7399,Z3380,Z3380⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4815 u78 78) u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u94 Z1481 94),(R Z5737 u103 103),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2660,Z6919,Z2660,Z2660⟩,⟨Z3690,(R (R Z7587 u64 64) u128 128),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z724 15),(R Z5103 u102 102),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1837 4),Z6142,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),Z7056,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4368 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5329 u103 103),Z1088,Z1088⟩,⟨(R u107 (R Z2237 u105 105) 107),Z6682,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,⟨Z3088,(R (R Z7282 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4726,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u121 Z1268 121),(R Z5507 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2472,Z6810,Z2472,Z2472⟩,⟨Z3493,Z7455,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4852 u78 78) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1565 15),Z5849,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2700,Z6942,Z2700,Z2700⟩,⟨Z3778,(R (R Z7687 u64 64) u128 128),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z814 1),Z5176,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,Z6270,Z1925,Z1925⟩,⟨(R Z2881 u64 64),Z7079,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4502 u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,Z5399,Z1125,Z1125⟩,⟨(R u107 Z2273 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7311,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4768 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u94 Z1326 94),Z5567,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2506 u128 128),Z6869,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3550,Z7476,Z3550,Z3550⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4892 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5869,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u53 Z2732 53),Z6976,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3828,Z7788,Z3828,Z3828⟩⟩,⟨⟨Z914,Z5205,Z914,Z914⟩,⟨Z1998,(R (R Z6346 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u57 Z2920 57),Z7142,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4168⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4654,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1169,(R (R Z5420 u91 91) u103 103),Z1169,Z1169⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z6749,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨(R Z3263 u125 125),Z7366,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4792 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1418,(R (R Z5656 u102 102) u103 103),Z1418,Z1418⟩,⟨Z2606,Z6896,Z2606,Z2606⟩,⟨Z3596,Z7501,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z708 15),Z5072,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1761 u102 102),Z6014,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2755 53),Z7013,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3878,Z7833,Z3878,Z3878⟩⟩,⟨⟨(R u4 Z976 4),Z5231,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2056,(R (R Z6446 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u57 Z2955 57),Z7177,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4326 u91 91) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),Z5307,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6634,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u121 Z3036 121),Z7221,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4690,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1223 96),(R Z5492 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u107 Z2433 107),Z6786,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3415,Z7414,Z3415,Z3415⟩⟩,⟨⟨(R Z517 u43 43),(R Z4822 u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5748 u103 103),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2666,Z6925,Z2666,Z2666⟩,⟨Z3726,(R (R Z7629 u64 64) u128 128),Z3726,Z3726⟩⟩,⟨⟨(R u15 Z729 15),Z5114,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1853 68),Z6162,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),Z7064,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4004 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4398,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1100 u30 30),Z5339,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2242,(R (R Z6706 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z3100 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z310,(R Z4752 u78 78),Z310,Z310⟩,⟨(R u121 Z1280 121),(R Z5526 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2484,Z6825,Z2484,Z2484⟩,⟨Z3527,(R (R Z7460 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4856 u78 78) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1569 15),Z5855,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2710,Z6947,Z2710,Z2710⟩,⟨Z3786,(R (R Z7722 u64 64) u128 128),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z849 65),Z5180,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1935,(R (R Z6290 u64 64) u128 128),Z1935,Z1935⟩,⟨Z2897,(R (R Z7094 u64 64) u128 128),Z2897,Z2897⟩,(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4527 u103 103),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1132,Z5404,Z1132,Z1132⟩,⟨(R u107 Z2278 107),Z6735,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3211,Z7329,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4773 u78 78) u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1346,Z5571,Z1346,Z1346⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6874,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,Z7480,Z3570,Z3570⟩⟩,⟨⟨Z657,(R Z4896 u78 78),Z657,Z657⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5954,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u117 Z2738 117),Z6990,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3854,(R (R Z7796 u64 64) u128 128),Z3854,Z3854⟩⟩,⟨⟨Z924,(R (R Z5211 u91 91) u103 103),Z924,Z924⟩,⟨Z2030,Z6366,Z2030,Z2030⟩,⟨(R u121 Z2932 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4661,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R Z5428 u91 91),Z1177,Z1177⟩,⟨Z2348,(R (R Z6763 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3337,(R (R Z7376 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R Z4797 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1438 96),(R Z5689 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2610,(R (R Z6900 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3635,Z7520,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z712 15),Z5082,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u107 Z1799 107),Z6030,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u53 Z2760 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3882,Z7838,Z3882,Z3882⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5247 u102 102) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z6489 u64 64) u128 128),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u121 Z2976 121),Z7184,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4350 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),Z5312,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u107 Z2221 107),Z6654,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3068,Z7243,Z3068,Z3068⟩⟩,⟨⟨Z248,Z4699,Z248,Z248⟩,⟨Z1231,(R Z5497 u91 91),Z1231,Z1231⟩,⟨Z2456,Z6791,Z2456,Z2456⟩,⟨Z3456,Z7428,Z3456,Z3456⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4838 u78 78) u102 102) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u94 Z1533 94),Z5839,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2677,Z6929,Z2677,Z2677⟩,⟨Z3732,(R (R Z7659 u64 64) u128 128),Z3732,Z3732⟩⟩,⟨⟨(R u15 Z762 15),(R Z5137 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1860 68),Z6214,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2834 117),Z7068,(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4414,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u94 Z1107 94),(R Z5359 u102 102),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z2265 u42 42) u43 43),Z6716,(R (R Z2265 u42 42) u43 43),(R (R Z2265 u42 42) u43 43)⟩,⟨(R Z3104 u128 128),Z7296,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4757 u78 78) u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1310 u30 30),(R Z5530 u102 102),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2491,Z6850,Z2491,Z2491⟩,⟨Z3534,Z7466,Z3534,Z3534⟩⟩,⟨⟨(R u68 Z589 68),(R Z4884 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1573 15),Z5860,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2716,Z6953,Z2716,Z2716⟩,⟨Z3801,(R (R Z7732 u64 64) u128 128),Z3801,Z3801⟩⟩,⟨⟨Z879,Z5186,Z879,Z879⟩,⟨Z1945,Z6306,Z1945,Z1945⟩,⟨(R Z2907 u128 128),Z7114,(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z4122⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4542 u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1146,Z5409,Z1146,Z1146⟩,⟨(R u106 Z2282 106),Z6740,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3235 u64 64),(R (R Z7342 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4780 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1363,Z5577,Z1363,Z1363⟩,⟨Z2576,(R (R Z6883 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3582,(R (R Z7485 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z665,(R Z4900 u78 78),Z665,Z665⟩,⟨(R u65 Z1689 65),Z5970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),Z7003,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3862,Z7806,Z3862,Z3862⟩⟩,⟨⟨Z956,(R Z5218 u91 91),Z956,Z956⟩,⟨Z2042,Z6394,Z2042,Z2042⟩,⟨(R u121 Z2943 121),Z7163,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4198⟩⟩,⟨⟨⟨Z175,Z4665,Z175,Z175⟩,⟨Z1182,(R (R Z5447 u91 91) u102 102),Z1182,Z1182⟩,⟨Z2368,Z6768,Z2368,Z2368⟩,⟨Z3352,Z7385,Z3352,Z3352⟩⟩,⟨⟨(R Z436 u105 105),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1469 u30 30),(R Z5697 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2634,Z6908,Z2634,Z2634⟩,⟨Z3651,(R (R Z7556 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z716 15),(R Z5088 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1822 4),Z6078,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2780 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3886,Z7843,Z3886,Z3886⟩⟩,⟨⟨(R u4 Z990 4),(R Z5256 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2082 u102 102),Z6506,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2981 121),Z7189,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4302,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),(R Z5267 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2177 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3003 57),Z7197,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4674,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),(R (R Z5458 u91 91) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2401,Z6777,Z2401,Z2401⟩,⟨Z3373,(R (R Z7396 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4811 u78 78) u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u94 Z1474 94),(R Z5734 u103 103),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2648,(R (R Z6916 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3682,(R (R Z7577 u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z721 15),(R Z5098 u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1833 4),Z6114,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z3982 u78 78),(R (R Z7852 u64 64) u128 128),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4365 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5325 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u107 Z2234 107),(R (R Z6670 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3076,Z7262,Z3076,Z3076⟩⟩,⟨⟨(R Z275 u78 78),Z4714,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1245 57),(R Z5504 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2465,(R (R Z6805 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3471,Z7438,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4846 u78 78) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5846,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2697,Z6937,Z2697,Z2697⟩,⟨Z3763,(R (R Z7681 u64 64) u128 128),Z3763,Z3763⟩⟩,⟨⟨(R u96 Z803 96),Z5173,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1874 53),Z6246,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2859,Z7075,Z2859,Z2859⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4490 u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u94 Z1119 94),(R Z5369 u103 103),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6726,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R Z3179 u64 64),Z7304,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4765 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u94 Z1319 94),(R Z5539 u103 103),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2502,(R (R Z6862 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3543,(R (R Z7473 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z602 15),(R Z4889 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5866,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u53 Z2726 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3823,Z7784,Z3823,Z3823⟩⟩,⟨⟨Z908,Z5192,Z908,Z908⟩,⟨Z1986,Z6334,Z1986,Z1986⟩,⟨(R u57 Z2914 57),Z7139,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4649,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,Z5416,Z1161,Z1161⟩,⟨(R u109 Z2325 109),Z6746,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7363,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4785 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1398,Z5583,Z1398,Z1398⟩,⟨Z2599,Z6889,Z2599,Z2599⟩,⟨Z3593,Z7495,Z3593,Z3593⟩⟩,⟨⟨(R Z677 u30 30),Z5059,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1734 u42 42),Z6002,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7008 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3875,Z7823,Z3875,Z3875⟩⟩,⟨⟨(R Z969 u91 91),(R Z5224 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2050,Z6426,Z2050,Z2050⟩,⟨(R u57 Z2950 57),Z7173,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4310,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),Z5297,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2182 106),(R (R Z6598 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3026 121),Z7202,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4682,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1213 96),(R Z5488 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u15 Z2421 15),Z6781,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3382,Z7400,Z3382,Z3382⟩⟩,⟨⟨(R u106 Z482 106),(R Z4819 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1485,(R Z5743 u103 103),Z1485,Z1485⟩,⟨Z2661,Z6920,Z2661,Z2661⟩,⟨Z3691,Z7597,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z725 15),Z5108,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1838 4),Z6146,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z7057,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4374 u102 102),Z35,Z35⟩,⟨Z1092,Z5333,Z1092,Z1092⟩,⟨(R u107 (R Z2238 u105 105) 107),(R (R Z6686 u64 64) u128 128),(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,⟨Z3093,(R (R Z7286 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z281,Z4727,Z281,Z281⟩,⟨(R u121 Z1270 121),(R Z5508 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2475 u64 64),Z6816,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3495,Z7456,Z3495,Z3495⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4853 u78 78) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1566,Z5850,Z1566,Z1566⟩,⟨Z2701,Z6943,Z2701,Z2701⟩,⟨Z3780,(R (R Z7704 u64 64) u128 128),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z840 65),Z5177,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1929,Z6274,Z1929,Z1929⟩,⟨(R Z2883 u64 64),Z7080,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4506 u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,Z5400,Z1129,Z1129⟩,⟨(R u107 Z2274 107),Z6732,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3183 u30 30),(R (R Z7319 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4769 u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,Z5568,Z1328,Z1328⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6870,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3563,Z7477,Z3563,Z3563⟩⟩,⟨⟨Z653,(R Z4893 u78 78),Z653,Z653⟩,⟨(R u96 Z1637 96),Z5870,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2735 53),Z6980,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3829,(R (R Z7790 u64 64) u128 128),Z3829,Z3829⟩⟩,⟨⟨Z915,Z5207,Z915,Z915⟩,⟨Z2000,Z6350,Z2000,Z2000⟩,⟨(R u57 Z2922 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4170⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4655,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,(R Z5424 u91 91),Z1172,Z1172⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6751,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3323,Z7367,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z392 1),(R Z4793 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1419 u32 32),(R (R Z5660 u102 102) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2607,Z6897,Z2607,Z2607⟩,⟨Z3613,Z7510,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z709 15),(R Z5073 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨(R u53 Z2756 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3879,Z7834,Z3879,Z3879⟩⟩,⟨⟨(R u4 Z978 4),Z5232,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2073,Z6450,Z2073,Z2073⟩,⟨(R u121 Z2973 121),Z7179,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4342 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),Z5308,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6638,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨Z225,Z4692,Z225,Z225⟩,⟨Z1224,(R Z5493 u91 91),Z1224,Z1224⟩,⟨(R u109 (R u107 Z2439 107) 109),Z6787,(R u109 (R u107 Z2439 107) 109),(R u109 (R u107 Z2439 107) 109)⟩,⟨Z3417,Z7416,Z3417,Z3417⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4823 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5749 u103 103),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2667,Z6926,Z2667,Z2667⟩,⟨Z3727,(R (R Z7632 u64 64) u128 128),Z3727,Z3727⟩⟩,⟨⟨Z758,(R Z5131 u102 102),Z758,Z758⟩,⟨(R u68 Z1854 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),Z7065,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4005 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4402,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1101 u30 30),(R (R Z5352 u102 102) u103 103),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2261,(R (R Z6710 u64 64) u128 128),Z2261,Z2261⟩,⟨(R Z3101 u128 128),Z7293,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4753 u78 78) u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1282 u91 91),(R Z5527 u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2485,(R (R Z6828 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3528,Z7461,Z3528,Z3528⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4857 u78 78) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1570 15),Z5856,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2713,Z6948,Z2713,Z2713⟩,⟨Z3787,(R (R Z7726 u64 64) u128 128),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z851 65),Z5181,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z6294,Z1937,Z1937⟩,⟨Z2901,Z7098,Z2901,Z2901⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4530 u103 103),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1134,Z5405,Z1134,Z1134⟩,⟨(R u106 Z2279 106),Z6736,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3232 u64 64),(R (R Z7331 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4777 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1347,Z5572,Z1347,Z1347⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3574,(R (R Z7482 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z659,(R Z4897 u78 78),Z659,Z659⟩,⟨(R u96 Z1649 96),Z5958,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2740 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3859,Z7797,Z3859,Z3859⟩⟩,⟨⟨Z935,(R Z5215 u91 91),Z935,Z935⟩,⟨Z2032,Z6370,Z2032,Z2032⟩,⟨(R u121 Z2934 121),Z7152,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4662,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R Z5429 u91 91),Z1178,Z1178⟩,⟨Z2362,Z6764,Z2362,Z2362⟩,⟨Z3339,Z7380,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R Z4798 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),(R Z5690 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2611,Z6901,Z2611,Z2611⟩,⟨Z3641,(R (R Z7538 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z713 15),Z5084,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u107 Z1805 107),Z6046,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u53 Z2761 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3883,(R (R Z7839 u64 64) u128 128),Z3883,Z3883⟩⟩,⟨⟨(R u4 Z986 4),(R Z5251 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z6490 u64 64) u128 128),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2977 121),Z7185,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4266 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4354 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R Z5320 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u107 Z2222 107),Z6658,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3072,(R (R Z7247 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z249,Z4702,Z249,Z249⟩,⟨Z1235,(R Z5498 u91 91),Z1235,Z1235⟩,⟨Z2458,(R (R Z6792 u64 64) u128 128),Z2458,Z2458⟩,⟨Z3460,Z7430,Z3460,Z3460⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4842 u78 78) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5840,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2684,(R (R Z6931 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3756,Z7661,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z765 15),(R Z5141 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1862 68),Z6218,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2836 117),Z7069,(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4021 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4418,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u94 Z1110 94),(R Z5360 u102 102),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z2266 u42 42) u43 43),Z6717,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7298,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4761 u78 78),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1311 u30 30),(R Z5531 u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2493,Z6851,Z2493,Z2493⟩,⟨Z3536,(R (R Z7467 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u68 Z590 68),(R Z4885 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1581 96),Z5861,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2717,Z6957,Z2717,Z2717⟩,⟨Z3803,Z7776,Z3803,Z3803⟩⟩,⟨⟨Z882,Z5187,Z882,Z882⟩,⟨Z1948,Z6318,Z1948,Z1948⟩,⟨Z2908,(R (R Z7117 u64 64) u128 128),Z2908,Z2908⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4543 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,Z5411,Z1151,Z1151⟩,⟨(R u106 Z2284 106),Z6742,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3237,Z7344,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z371 68),(R Z4781 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1364,Z5579,Z1364,Z1364⟩,⟨Z2581,Z6884,Z2581,Z2581⟩,⟨Z3585,(R (R Z7487 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z667,(R Z4901 u78 78),Z667,Z667⟩,⟨(R Z1706 u105 105),Z5974,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u117 Z2745 117),Z7004,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3866,(R (R Z7807 u64 64) u128 128),Z3866,Z3866⟩⟩,⟨⟨(R Z964 u91 91),(R Z5219 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2044,(R (R Z6398 u64 64) u128 128),Z2044,Z2044⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7166 u64 64) u128 128),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4666,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,(R (R Z5448 u91 91) u102 102),Z1186,Z1186⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6770,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3353,(R (R Z7387 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z440,(R (R Z4806 u78 78) u91 91),Z440,Z440⟩,⟨(R Z1470 u30 30),(R Z5702 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2635,Z6911,Z2635,Z2635⟩,⟨Z3671,(R (R Z7563 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5090 u91 91) u102 102),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1825 4),Z6082,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2781 117),Z7038,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3907,(R (R Z7845 u64 64) u128 128),Z3907,Z3907⟩⟩,⟨⟨(R u68 Z999 68),(R Z5257 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2173 106),Z6510,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7190,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,Z4290⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29311 ok29311)
