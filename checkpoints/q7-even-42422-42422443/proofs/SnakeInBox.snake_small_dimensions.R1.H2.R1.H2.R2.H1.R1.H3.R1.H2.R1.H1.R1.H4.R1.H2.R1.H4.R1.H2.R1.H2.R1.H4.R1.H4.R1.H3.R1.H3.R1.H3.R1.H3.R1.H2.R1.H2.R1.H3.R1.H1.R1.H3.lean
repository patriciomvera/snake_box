import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s35245 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3440973) (lf 6125012663782550487052) (lf 286731)) (node (lf 819747502366670982) (lf 1117004865827602437) (lf 8560289137286418513952) (lf 819747502366670982)) (node (lf 1908937) (lf 6863008549512073887796) (lf 1908937) (lf 1908937)) (node (lf 909421) (lf 1080981565830021206) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3219847) (lf 7231817309306648477710) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 125353386082394) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16175079625) (lf 7527109351664846848054) (lf 16175079625) (lf 16175079625)) (node (lf 16175194345) (lf 124809334849548) (lf 16175194345) (lf 16175194345))) (node (node (lf 3556974613) (lf 100064484048942) (lf 6789149498030877360148) (lf 3556974613)) (node (lf 7010591510958326464662) (lf 8264952087519248678956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 963872580610719802) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130743) (lf 1022405086678351898) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128795) (lf 100064484343862) (lf 8560289131788860375062) (lf 4228128795)) (node (lf 1564833) (lf 8855464070661142249516) (lf 1564833) (lf 1564833)) (node (lf 15101304993) (lf 9298185946023162839116) (lf 15101304993) (lf 15101304993)) (node (lf 3326231) (lf 138003474677808) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3473751) (lf 6493992581253686394892) (lf 1335443)) (node (lf 11342766245) (lf 1080977167783411717) (lf 990888686185218086) (lf 11342766245)) (node (lf 1495254455082893380) (lf 8855274923874838855732) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1958115) (lf 9298239994716249522262) (lf 1958115) (lf 1958115))) (node (node (lf 5167521805) (lf 3277185) (lf 7231862345302922264590) (lf 5167521805)) (node (lf 1466419) (lf 1080987063388209157) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8855355989767643299894) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 1022413881966198798) (lf 679987) (lf 679987))) (node (node (lf 819738705199775878) (lf 125353251864622) (lf 990896381558767636) (lf 819738705199775878)) (node (lf 12416639145) (lf 7527109346167288709164) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218701) (lf 1035930175722438714) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905641107641) (lf 1022408385615937568) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375858199) (lf 918836583665713157) (lf 8191102050933888303130) (lf 6375858199)) (node (lf 55530236715075) (lf 100061195714606) (lf 55530236715075) (lf 55530236715075)) (node (lf 134705812644037) (lf 8855401038958056620110) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260711) (lf 138003474792510) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3424613) (lf 8560145011103226118156) (lf 581639)) (node (lf 3959775243) (lf 123154362794068) (lf 8191210153817619808312) (lf 3959775243)) (node (lf 1695823) (lf 8412643138097551884340) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 8486529217773582450784) (lf 7315693645) (lf 7315693645))) (node (node (lf 113259295359110) (lf 837764097751072812) (lf 5682272796012252938260) (lf 113259295359110)) (node (lf 31339638464533) (lf 1135032459483644004) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1080963973643976758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 1022405086275698708) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 918833285130780677) (lf 7010456384819777716246) (lf 10268893333)) (node (lf 1414162721943142426) (lf 8855355984270085161004) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794719) (lf 9150666026733141884986) (lf 794719) (lf 794719)) (node (lf 778303) (lf 1022418281489170468) (lf 778303) (lf 778303))) (node (node (lf 87650737709102135901454371) (lf 1008908580172857402) (lf 990910675612794906) (lf 87650737709102135901454371)) (node (lf 1630279) (lf 1135009369000722478) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 9150666037728258162766) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 1022439175700070488) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1106053) (lf 3457387) (lf 6051207674188580175886) (lf 1106053)) (node (lf 11611234469) (lf 1008923970718318597) (lf 1044956072983199812) (lf 11611234469)) (node (lf 131405532684431) (lf 1026919677798596660) (lf 131405532684431) (lf 131405532684431)) (node (lf 925807) (lf 9298276032309361573990) (lf 925807) (lf 925807))) (node (node (lf 1319057) (lf 1026915281966759980) (lf 6051252713483388846100) (lf 1319057)) (node (lf 34638441930775) (lf 810742494416715820) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 918836584202731578) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 1022405086409916438) (lf 16980549861) (lf 16980549861))) (node (node (lf 102264984453258) (lf 1080962874132037637) (lf 7010501420816051503126) (lf 102264984453258)) (node (lf 138550948823212) (lf 963864884297777196) (lf 138550948823212) (lf 138550948823212)) (node (lf 123160269340878) (lf 8265105227498765598796) (lf 123160269340878) (lf 123160269340878)) (node (lf 3416479) (lf 1022425978204897318) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436579) (lf 927853682350473292) (lf 990893083829141536) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 1135024762163740718) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404873) (lf 1026943867054456916) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 5903624713299868942348) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 7969687071156861091852) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1135019264605519879) (lf 7305658340891777351716) (lf 1035927981061849222)) (node (lf 6107537483) (lf 8264961099116549947444) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 8486511197877514797142) (lf 909411) (lf 909411))) (node (node (lf 10403029131) (lf 3441021) (lf 6051252710184853962766) (lf 10403029131)) (node (lf 26941189365777) (lf 131950321729626) (lf 26941189365777) (lf 26941189365777)) (node (lf 1080977173958426768) (lf 837769592289312822) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16175177905) (lf 1044959917515800588) (lf 16175177905) (lf 16175177905))) (node (node (lf 810731505810817156) (lf 102263641554990) (lf 8191102047635353419796) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 9150395803058917769260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930329) (lf 1035930175722389562) (lf 136904298930329) (lf 136904298930329)) (node (lf 1117028512710705334) (lf 1022421579353014298) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375612439) (lf 1026920779659116598) (lf 7231844337501482516506) (lf 6375612439)) (node (lf 1515681) (lf 9298194935630231552044) (lf 1515681) (lf 1515681)) (node (lf 843875) (lf 9298276018015710412876) (lf 843875) (lf 843875)) (node (lf 3490077) (lf 1022421581366280248) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3293529) (lf 7231871351402665394188) (lf 1089541)) (node (lf 11879653541) (lf 1135020364117164037) (lf 7231979452087373643814) (lf 11879653541)) (node (lf 1495254455082844172) (lf 918833285667848244) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1859787) (lf 1080987063388209242) (lf 1859787) (lf 1859787))) (node (node (lf 112711552868493) (lf 117656804573189) (lf 7010555459613533536270) (lf 112711552868493)) (node (lf 3557187603) (lf 1135030259721961477) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 9298086854736732602422) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 1130507969604599822) (lf 2007267) (lf 2007267))) (node (node (lf 963870385950048390) (lf 126452897726510) (lf 990899680093700116) (lf 963870385950048390)) (node (lf 136901614297241) (lf 8264979109117012951084) (lf 136901614297241) (lf 136901614297241)) (node (lf 138553499295948) (lf 8412724206189379584058) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521802424) (lf 1022421579755667488) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10551960982613441822734) (lf 927843786745823290) (lf 7010591495007622332442) (lf 10551960982613441822734)) (node (lf 55530505183301) (lf 1116992771199516718) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 1026933971449757774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 1022425980218163268) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3359079) (lf 999920072951316492) (lf 1630343)) (node (lf 12550758563) (lf 126452763508820) (lf 990899682912272446) (lf 12550758563)) (node (lf 12322920488879339946054) (lf 98962086985780) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7315497005) (lf 8855473106447699329120) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473615) (lf 927836090164428844) (lf 6789077440436839301140) (lf 3288473615)) (node (lf 11363716796102272647188) (lf 1117019160351539302) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610110882003) (lf 9298167919530025418806) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 1022421578950361108) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780629) (lf 98964972666932) (lf 6051252714582900473878) (lf 10805780629)) (node (lf 12550824091) (lf 927836087278747692) (lf 12550824091) (lf 12550824091)) (node (lf 6376087631) (lf 927853679464792140) (lf 6376087631) (lf 6376087631)) (node (lf 1024097) (lf 1022425978070679588) (lf 1024097) (lf 1024097))) (node (node (lf 11476983971) (lf 1035930177802911802) (lf 6125057710773940551712) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1117004865827602478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1008923970718318676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506485) (lf 138003609256030) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646727) (lf 3482023) (lf 7010438366023221690382) (lf 1646727)) (node (lf 11879686285) (lf 1035945570965700694) (lf 8560289168072744091736) (lf 11879686285)) (node (lf 16174932173) (lf 1135006070466101300) (lf 16174932173) (lf 16174932173)) (node (lf 7449927759) (lf 1022398488668962828) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 1035922481221517356) (lf 7969714097152671875092) (lf 10134659219)) (node (lf 34638307581975) (lf 94563637510188) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 8412634134196832010298) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 1022413882503069718) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 1135006070465789957) (lf 8191147084731138834454) (lf 102264984453258)) (node (lf 4228341815) (lf 1008900880974168108) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 1008918473160212556) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 138003474595878) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 112156226453509) (lf 7305766425083811184672) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 136347495645230) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803301) (lf 1135030259721961556) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 7010429357724455305228) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 6493974566855176880140) (lf 1597573)) (node (lf 3825541159) (lf 963883579015348302) (lf 8560081973902582349860) (lf 3825541159)) (node (lf 13893214411) (lf 7527109350565335220276) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 8486529212276024311894) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3359103) (lf 7231844330904412749838) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 138546787336197) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 8855274924974350483510) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 1130485979371716622) (lf 958563) (lf 958563))) (node (node (lf 98966248267908) (lf 8926167086) (lf 8191147083631627206676) (lf 98966248267908)) (node (lf 31339772813337) (lf 819749695819005996) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117012018962432152) (lf 963872580879171642) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121032761) (lf 1130522264061280282) (lf 8121032761) (lf 8121032761))) (node (node (lf 1812127759) (lf 1080963973643681797) (lf 8560009910810986151962) (lf 1812127759)) (node (lf 1597507) (lf 837768490630152238) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1035941170838667342) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 124809335210040) (lf 3522847) (lf 3522847)))) (node (node (node (lf 565253) (lf 3473755) (lf 990888684440387596) (lf 565253)) (node (lf 15637815465) (lf 117656804573268) (lf 8191183127821809025072) (lf 15637815465)) (node (lf 15906480325) (lf 8412634130898297126964) (lf 15906480325) (lf 15906480325)) (node (lf 1663147) (lf 1080989262411497562) (lf 1663147) (lf 1663147))) (node (node (lf 918828891447050372) (lf 94567060062252) (lf 8191183109130111352846) (lf 918828891447050372)) (node (lf 12550856883) (lf 1035953267547095140) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 1026920777310175286) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023651) (lf 1022435872199081998) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 138546786975749) (lf 8191246162823429537812) (lf 3825410071)) (node (lf 136901614280857) (lf 9150422824656682041388) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034775) (lf 9298167921729048674362) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072827) (lf 1022435873407041568) (lf 2072827) (lf 2072827))) (node (node (lf 794657) (lf 102263641767994) (lf 7305766421785276301338) (lf 794657)) (node (lf 97926681115941660810297348) (lf 102260219002926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1135020364117262414) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 1022439174357893188) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598021) (lf 3506535) (lf 5903624714399380570126) (lf 598021)) (node (lf 24741897609229) (lf 136347495596037) (lf 8191327250706466537534) (lf 24741897609229)) (node (lf 13893198023) (lf 1080962874132299828) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 9298240000213807661152) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956877) (lf 963864884028997637) (lf 5903651739295679725588) (lf 9731956877)) (node (lf 12148170901) (lf 1135033558995271782) (lf 12148170901) (lf 12148170901)) (node (lf 135804653084887) (lf 9298185933928534933558) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566549) (lf 120956211978260) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563942553) (lf 98965106933812) (lf 7010483406417541988374) (lf 14563942553)) (node (lf 1532077) (lf 963864884029325356) (lf 1532077) (lf 1532077)) (node (lf 6376054863) (lf 112156226519116) (lf 6376054863) (lf 6376054863)) (node (lf 8389599345) (lf 1022439172210409508) (lf 8389599345) (lf 8389599345))) (node (node (lf 55528894275619) (lf 1080966174210916410) (lf 6789149504627947126816) (lf 55528894275619)) (node (lf 127007486189767) (lf 1080977167783411758) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 1117010363385823316) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 5903597691702104670220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646725) (lf 3424627) (lf 8191029986742780477454) (lf 1646725)) (node (lf 8707655931444491223180) (lf 1117010364258517078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16175079631) (lf 9150593965840568942644) (lf 16175079631) (lf 16175079631)) (node (lf 7449731119) (lf 1022407284762116108) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 6125057704176870785044) (lf 10403111059)) (node (lf 101717107957911) (lf 1116987273641312300) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 9298077849736501100602) (lf 53332287348821) (lf 53332287348821)) (node (lf 974951) (lf 1022425977131155478) (lf 974951) (lf 974951))) (node (node (lf 1812111373) (lf 837769595309211702) (lf 990896381692985366) (lf 1812111373)) (node (lf 4228309039) (lf 1116987273641672748) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212121) (lf 1135019264605634636) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260681) (lf 1130504673351368752) (lf 3260681) (lf 3260681))) (node (node (lf 56628003282983) (lf 1008918475643289676) (lf 8560145022098342395936) (lf 56628003282983)) (node (lf 13490512069) (lf 1080987063388209198) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 1135032458745249876) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 8191020978444014092300) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 7969714092754625363980) (lf 1597575)) (node (lf 7046766629) (lf 1026933971449659397) (lf 8191210142822503530532) (lf 7046766629)) (node (lf 13893197963) (lf 837768492777685044) (lf 13893197963) (lf 13893197963)) (node (lf 1941731) (lf 8855473100950141190230) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 3473791) (lf 8560009904213916385294) (lf 1155085)) (node (lf 16174686381) (lf 1026943869403299936) (lf 16174686381) (lf 16174686381)) (node (lf 5704933395) (lf 918834385179476022) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 1130491476929937422) (lf 974931) (lf 974931))) (node (node (lf 100615582834835) (lf 8926216238) (lf 990893083023835156) (lf 100615582834835)) (node (lf 11511308765289750265880) (lf 8412535047308448284716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1558297154224275482) (lf 8855401027962940342330) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 136905775456473) (lf 1130525562596212762) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375563279) (lf 1116992772206690358) (lf 8191093043734633545754) (lf 6375563279)) (node (lf 14161600707) (lf 1080962874132037678) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 963883575995449422) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 1022424880303865918) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3490145) (lf 7231979437793722482700) (lf 1613957)) (node (lf 3959791659) (lf 9060434004) (lf 8191210149419573297200) (lf 3959791659)) (node (lf 15906480269) (lf 9298077846437966217268) (lf 15906480269) (lf 15906480269)) (node (lf 8389533805) (lf 1135033558256894042) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174434898054) (lf 819749699107340332) (lf 990900779202691086) (lf 79174434898054)) (node (lf 12550824083) (lf 1117018059967332357) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 8486466144289054965814) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 1130525561790906382) (lf 2056403) (lf 2056403))) (node (node (lf 5972893717) (lf 819754097153851444) (lf 5903651740395191353366) (lf 5972893717)) (node (lf 1531963) (lf 918828888023990316) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 9298185936127558189114) (lf 6510338135) (lf 6510338135)) (node (lf 16980549853) (lf 1130525562998865952) (lf 16980549853) (lf 16980549853))) (node (node (lf 15100813457) (lf 102263507599418) (lf 990899680496353306) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 1026922976333217838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 9298167932724164952142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522863) (lf 1022439174492110918) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335897) (lf 3342697) (lf 990873291411587086) (lf 335897)) (node (lf 90673421184014633310388236) (lf 138547391594580) (lf 8560289153779092930622) (lf 90673421184014633310388236)) (node (lf 16040845519) (lf 8265105214304626065460) (lf 16040845519) (lf 16040845519)) (node (lf 16980484301) (lf 9298240002412830916708) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 1008900880973791237) (lf 7010456383720266088468) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 1135039056553410672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 9150666024534118629430) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852433461) (lf 1022439171136667668) (lf 7852433461) (lf 7852433461))) (node (node (lf 483355) (lf 1026919677798285317) (lf 8191075027137100775446) (lf 483355)) (node (lf 1482925) (lf 1035922479140995116) (lf 1482925) (lf 1482925)) (node (lf 123160269340878) (lf 1080976068271833164) (lf 123160269340878) (lf 123160269340878)) (node (lf 1729450434685173856) (lf 1022418281623388198) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 88253503491431971867082756) (lf 1135009369000722437) (lf 990888685782564896) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 125351037141038) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205353373736) (lf 126450683035732) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227961) (lf 7010402336126691033100) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384601) (lf 3252619) (lf 6125012664882062114830) (lf 1384601)) (node (lf 61026184060943) (lf 123151745499141) (lf 61026184060943) (lf 61026184060943)) (node (lf 16174915785) (lf 8855473082258443518004) (lf 16174915785) (lf 16174915785)) (node (lf 131957436235982) (lf 1022421578413490188) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161240211) (lf 98959536537605) (lf 7305649324896429572116) (lf 14161240211)) (node (lf 105015642841239) (lf 7527082324569524437036) (lf 105015642841239) (lf 105015642841239)) (node (lf 103972048137830297584074776) (lf 8412643141396086767674) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798647) (lf 138003474464790) (lf 7986798647) (lf 7986798647))) (node (node (lf 156132396138508) (lf 927841587722567734) (lf 8191246163922941165590) (lf 156132396138508)) (node (lf 12819325111) (lf 8855446056262632734764) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179297) (lf 9298167931624653324364) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244301) (lf 1022425978875985968) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 1035940071326973957) (lf 990910676015448096) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 1135033558256893998) (lf 1646789) (lf 1646789)) (node (lf 8855486620552901755048) (lf 1117024657037197396) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 6789077436038792790028) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548875) (lf 3457357) (lf 6493947545257412608012) (lf 548875)) (node (lf 1035920284480454790) (lf 1117004866700378188) (lf 6789149506826970382372) (lf 1035920284480454790)) (node (lf 15638143177) (lf 7527091336166825705524) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1117010363385856086) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3375485) (lf 7969687072256372719630) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 126450683035653) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16175079569) (lf 7600896327959819272246) (lf 16175079569) (lf 16175079569)) (node (lf 16175194289) (lf 138003474382860) (lf 16175194289) (lf 16175194289))) (node (node (lf 46732801155093) (lf 100064618266670) (lf 7010510426915794632724) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 8412526040109193527340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 102260621869114) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781975) (lf 1130491477735243802) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612443) (lf 100064618561590) (lf 6493974574551758274586) (lf 6375612443)) (node (lf 12819308705) (lf 9150611975841031946284) (lf 12819308705) (lf 12819308705)) (node (lf 15101272225) (lf 9298194953222417596492) (lf 15101272225) (lf 15101272225)) (node (lf 3375389) (lf 1022439173015715888) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3490135) (lf 7010501415318493364236) (lf 1597587)) (node (lf 11879653543) (lf 1080977169192976462) (lf 8560081975002093977638) (lf 11879653543)) (node (lf 1495237412451287052) (lf 9150422829054728552500) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056431) (lf 9298276023513268551766) (lf 2056431) (lf 2056431))) (node (node (lf 5167751181) (lf 3342721) (lf 7305649321597894688782) (lf 5167751181)) (node (lf 3691421747) (lf 1080987064797626464) (lf 3691421747) (lf 3691421747)) (node (lf 117661905731730) (lf 9298077847537477845046) (lf 117661905731730) (lf 117661905731730)) (node (lf 13651122103079349665842) (lf 1130500273023090702) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 963853893275631750) (lf 125353386082350) (lf 8191210134026410508308) (lf 963853893275631750)) (node (lf 12416639129) (lf 837764094328520748) (lf 12416639129) (lf 12416639129)) (node (lf 138553499295948) (lf 1080966172667232314) (lf 138553499295948) (lf 138553499295948)) (node (lf 136904835801273) (lf 1022413883174158368) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375858191) (lf 918836587491065914) (lf 7010555466210603302938) (lf 6375858191)) (node (lf 55530505150531) (lf 1008906378532012078) (lf 55530505150531) (lf 55530505150531)) (node (lf 134705812644005) (lf 9150548944137946316878) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309863) (lf 1022439173955239998) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3457381) (lf 990899679556829196) (lf 1171591)) (node (lf 11611234467) (lf 125351037140997) (lf 8560145035292481929272) (lf 11611234467)) (node (lf 52232104534087) (lf 8855364995867386429492) (lf 52232104534087) (lf 52232104534087)) (node (lf 7315693613) (lf 8855464099248444571744) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 918828887084204037) (lf 5903633724897170210836) (lf 1187857)) (node (lf 11363716797751741530148) (lf 1080990361923141637) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151126) (lf 1135007169977729078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056518695862450) (lf 1022407285298987028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 918833288956182580) (lf 7969687076654419230742) (lf 10805780631)) (node (lf 11584834533905444192282) (lf 9150503889449974857772) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909938767) (lf 9298239979323086733370) (lf 52232909938767) (lf 52232909938767)) (node (lf 1720439936224313406) (lf 1022421580024102948) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 11208532131) (lf 1026922976333217797) (lf 8191327230915257237530) (lf 11208532131)) (node (lf 56630687899719) (lf 112155823800366) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 9298239990318203011150) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 1130525566756962392) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187975) (lf 3506539) (lf 6124994650483552600078) (lf 1187975)) (node (lf 11611234445) (lf 1008923973335646294) (lf 990910678565584966) (lf 11611234445)) (node (lf 8781650092016033906830) (lf 1035926877187555380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 9298276037806919712880) (lf 7584211023) (lf 7584211023))) (node (node (lf 1450129) (lf 1026915279751708679) (lf 6493974571253223391252) (lf 1450129)) (node (lf 65425170178103) (lf 819749693805674540) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061571270) (lf 7896125300132025040954) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 1022407285433204758) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403070090) (lf 1080962875541815348) (lf 8191093041535610290198) (lf 10403070090)) (node (lf 1564735) (lf 8265105209906579554348) (lf 1564735) (lf 1564735)) (node (lf 14967029966) (lf 8486466156383682871372) (lf 14967029966) (lf 14967029966)) (node (lf 3449251) (lf 1130512369261789222) (lf 3449251) (lf 3449251))) (node (node (lf 125905692598437) (lf 927853682484691020) (lf 8191183119025716002848) (lf 125905692598437)) (node (lf 1646665) (lf 123151745499182) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 1035951066443415636) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 6051198665889813790732) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 990876589812301836) (lf 1138821)) (node (lf 1384489) (lf 1135019265344110668) (lf 6789194542823244169252) (lf 1384489)) (node (lf 6107553867) (lf 8412535051706494795828) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 8855446079352376918102) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3473789) (lf 6493974567954688507918) (lf 11476770955)) (node (lf 62125695688749) (lf 136347495645189) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069697327248) (lf 8264979114614571089974) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175145137) (lf 1022398488803180558) (lf 16175145137) (lf 16175145137))) (node (node (lf 83572884127876) (lf 112159112134702) (lf 7010555462912068419604) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 9297969755648862617644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 1080966172667183162) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 1130507970409906202) (lf 2039929) (lf 2039929))) (node (node (lf 4228128783) (lf 1035927976698888197) (lf 7969714100451206758426) (lf 4228128783)) (node (lf 1450145) (lf 9150666019036560490540) (lf 1450145) (lf 1450145)) (node (lf 811075) (lf 113255738146894) (lf 811075) (lf 811075)) (node (lf 3522845) (lf 1022424879901212728) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106501) (lf 3359067) (lf 990883186882166796) (lf 106501)) (node (lf 12416524453) (lf 1135020364721520718) (lf 990896382766727206) (lf 12416524453)) (node (lf 14832738507) (lf 7896125296833490157620) (lf 14832738507) (lf 14832738507)) (node (lf 1859755) (lf 1117015860944044122) (lf 1859755) (lf 1859755))) (node (node (lf 774698310208405636) (lf 131950321729543) (lf 990888684574605326) (lf 774698310208405636)) (node (lf 3959873587) (lf 1135030260326170720) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623812) (lf 963870381587464246) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007251) (lf 1022424877082640398) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 131950321729582) (lf 8191237155624174780436) (lf 1253401)) (node (lf 12416622761) (lf 8412553061706957799468) (lf 12416622761) (lf 12416622761)) (node (lf 16913244364) (lf 8486511182484352008250) (lf 16913244364) (lf 16913244364)) (node (lf 9187586568371679461560) (lf 1130507970812559392) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 927843786880041018) (lf 990893083426488346) (lf 1318945)) (node (lf 55531042054213) (lf 1135007169977434158) (lf 55531042054213) (lf 55531042054213)) (node (lf 8707908163813707907236) (lf 1035941170838716494) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506477) (lf 1022435875822960708) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598023) (lf 3408231) (lf 1044956069225103372) (lf 598023)) (node (lf 12550758539) (lf 126452897726548) (lf 8191237178713918963774) (lf 12550758539)) (node (lf 12322920488879339945998) (lf 1008905279020630068) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177957) (lf 9150621011627589025888) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 94563637493765) (lf 7010438369321756573716) (lf 2214731789)) (node (lf 11363716797751741415444) (lf 1117019160485757030) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 119311441748167) (lf 8486529194683838267446) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131093) (lf 1022424877485293588) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393365) (lf 98962086723589) (lf 6125039690877872898070) (lf 12416393365)) (node (lf 12550758555) (lf 8265069181109560524844) (lf 12550758555) (lf 12550758555)) (node (lf 6376087631) (lf 8265069198701746569292) (lf 6376087631) (lf 6376087631)) (node (lf 991345) (lf 1022435873675477028) (lf 991345) (lf 991345))) (node (node (lf 12013854883) (lf 1035930177937129530) (lf 7010501426313609642016) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1135019264605519918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1026938369496236116) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 127558584336488) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187973) (lf 3539313) (lf 7305586271203111387150) (lf 1187973)) (node (lf 15906250925) (lf 1035945571099918422) (lf 1044957174105440350) (lf 15906250925)) (node (lf 13893214353) (lf 8412724202890844700724) (lf 13893214353) (lf 13893214353)) (node (lf 7449927727) (lf 1022399588180606988) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 1080958477495304236) (lf 990879888884105236) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 94564040163372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 8486421110491804434490) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 991351) (lf 1130500273559961622) (lf 991351) (lf 991351))) (node (node (lf 102264984453258) (lf 1135006071070359604) (lf 7010591492808599076886) (lf 102264984453258)) (node (lf 4228341807) (lf 1026915279752085548) (lf 4228341807) (lf 4228341807)) (node (lf 6510338081) (lf 1026932871938129996) (lf 6510338081) (lf 6510338081)) (node (lf 3383707) (lf 1130525563401519142) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 112159112249420) (lf 7969849211738563002400) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 138546787336238) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 1035953265466703956) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 7231790286609372577804) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 6789122472035066576908) (lf 1138823)) (node (lf 7046766631) (lf 113258623877198) (lf 8560118002699601379364) (lf 7046766631)) (node (lf 13758980291) (lf 7600896326860307644468) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 8855464093750886432854) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3383707) (lf 7969714093854136991758) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 138547391594586) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 9150422830154240180278) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 1022401787338113038) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 117653515911173) (lf 8560081965106489327636) (lf 1237015)) (node (lf 66524279136309) (lf 7896026213243641315372) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187843141784) (lf 8265105217603160948794) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8120901689) (lf 124809334964250) (lf 8120901689) (lf 8120901689))) (node (node (lf 4228079639) (lf 1080963975053443126) (lf 6789140494130157486106) (lf 4228079639)) (node (lf 4765294659) (lf 98962086723630) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1080977167783460942) (lf 1859747) (lf 1859747)) (node (lf 3522851) (lf 138003474743352) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1155205) (lf 3490139) (lf 7010591487311040937996) (lf 1155205)) (node (lf 15637881001) (lf 6040485893) (lf 8560118009296671146032) (lf 15637881001)) (node (lf 13758931085) (lf 8486421107193269551156) (lf 13758931085) (lf 13758931085)) (node (lf 9224444023323630321834) (lf 1117018059967332442) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918828891648401540) (lf 810742494416699397) (lf 7969849201842958352398) (lf 918828891648401540)) (node (lf 12282388643) (lf 1035953267681312868) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486509076) (lf 1035927976699134006) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023635) (lf 124809334865934) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 138547391594542) (lf 990910675210141716) (lf 5972893719)) (node (lf 16711622825) (lf 9297996777246626889772) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034767) (lf 8486529196882861523002) (lf 53332690034767) (lf 53332690034767)) (node (lf 2056379) (lf 124809335013408) (lf 2056379) (lf 2056379))) (node (node (lf 6509830169) (lf 963872583764852794) (lf 7969849208440028119066) (lf 6509830169)) (node (lf 125907840311491) (lf 963872580610506798) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 8412724217184495861838) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440943) (lf 1022435875957178438) (lf 3440943) (lf 3440943)))) (node (node (node (lf 204817) (lf 3178857) (lf 6051198666989325418510) (lf 204817)) (node (lf 26941055082509) (lf 136348368306260) (lf 8560262132181328658494) (lf 26941055082509)) (node (lf 14966972619) (lf 1116991671688134708) (lf 14966972619) (lf 14966972619)) (node (lf 16980484325) (lf 9298276029010826690656) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 94564040146949) (lf 6051225691885624573972) (lf 10805715087)) (node (lf 12416622741) (lf 1135039055815114757) (lf 12416622741) (lf 12416622741)) (node (lf 122610110881943) (lf 8855473083357955145782) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 124809334915092) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139161) (lf 1008905279020367877) (lf 7305631311597431685142) (lf 14564139161)) (node (lf 2072763) (lf 94564040474668) (lf 2072763) (lf 2072763)) (node (lf 778327) (lf 1008918473160163404) (lf 778327) (lf 778327)) (node (lf 8389599329) (lf 1130525563267301412) (lf 8389599329) (lf 8389599329))) (node (node (lf 55528357437477) (lf 1116994970222804997) (lf 7010510433512864399392) (lf 55528357437477)) (node (lf 118211393151171) (lf 1135020364117164078) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 1135024762163740756) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 6051171644292049518604) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1253521) (lf 3473779) (lf 8559964868217642598414) (lf 1253521)) (node (lf 34637904994343) (lf 1135024762163740677) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101190289) (lf 9298167918430513791028) (lf 15101190289) (lf 15101190289)) (node (lf 16175194343) (lf 1022408384273760268) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1135001672419213317) (lf 6493992585651732906004) (lf 12013723795)) (node (lf 101717107859607) (lf 1135001672419229740) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 927843783457488954) (lf 66526426882133) (lf 66526426882133)) (node (lf 974935) (lf 1130512368188047382) (lf 974935) (lf 974935))) (node (node (lf 2214764557) (lf 918834388467810358) (lf 8191210135125922136086) (lf 2214764557)) (node (lf 4228309039) (lf 1135001672419590188) (lf 4228309039) (lf 4228309039)) (node (lf 15101321437) (lf 8412724216084984234060) (lf 15101321437) (lf 15101321437)) (node (lf 3293449) (lf 1130507971886301232) (lf 3293449) (lf 3293449))) (node (node (lf 56628003266595) (lf 1008918475777507404) (lf 990899680899006496) (lf 56628003266595)) (node (lf 1646791) (lf 1117015860944044078) (lf 1646791) (lf 1646791)) (node (lf 136905372803241) (lf 1080990361923141716) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 5682272791614206427148) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 990879888347234316) (lf 1204363)) (node (lf 3825606697) (lf 1026933973664432206) (lf 999920074561929252) (lf 3825606697)) (node (lf 927853687049044106) (lf 8264979113515059462196) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056429) (lf 9150621006130030886998) (lf 2056429) (lf 2056429))) (node (node (lf 3020005387) (lf 3506559) (lf 6125057700878335901710) (lf 3020005387)) (node (lf 16174686377) (lf 1035951066443415557) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 8265060179407863906358) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 1022407284896333838) (lf 974899) (lf 974899))) (node (node (lf 118207768879251) (lf 9060433966) (lf 8191183112428646236180) (lf 118207768879251)) (node (lf 11511308765289616048152) (lf 8486322023603420708908) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558297154224209946) (lf 9298122885732774887482) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 136905775456441) (lf 1130531060154433562) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858203) (lf 1135007169977434117) (lf 6494001596149522546714) (lf 6375858203)) (node (lf 8338874188302428700867) (lf 1116991671687872558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 8265105228598277226574) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 1130512370872401982) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3514795) (lf 7969849200743446724620) (lf 122887)) (node (lf 3154468899) (lf 123151745449989) (lf 990899681972748336) (lf 3154468899)) (node (lf 121509793800333) (lf 927840484922605620) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 1117024657037197402) (lf 7584194637) (lf 7584194637))) (node (node (lf 927820697673220230) (lf 819749699241558060) (lf 8191327224318187470862) (lf 927820697673220230)) (node (lf 6863008549520194945170) (lf 1117018060839911524) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 8855401025763917086774) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 1044959917650018318) (lf 2056371) (lf 2056371))) (node (node (lf 3825475609) (lf 837768490630152197) (lf 6125012669280108625942) (lf 3825475609)) (node (lf 1414164371814629418) (lf 8265060173910305767468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338135) (lf 8855473085556978401338) (lf 6510338135) (lf 6510338135)) (node (lf 16980484317) (lf 1044959918857977888) (lf 16980484317) (lf 16980484317))) (node (node (lf 123156108083344) (lf 102263641817146) (lf 8191237158922709663770) (lf 123156108083344)) (node (lf 1026930679425286276) (lf 1035930175722176558) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 8486529207877977800782) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211569) (lf 1044959921408114758) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598041) (lf 3359083) (lf 8191020979543525720078) (lf 598041)) (node (lf 11068532859376786292748) (lf 138547525812308) (lf 8191246189211708604484) (lf 11068532859376786292748)) (node (lf 14966972559) (lf 8855401024664405458996) (lf 14966972559) (lf 14966972559)) (node (lf 16980484269) (lf 9298276031209849946212) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 1008900883457245228) (lf 7969687075554907602964) (lf 11879456909)) (node (lf 1499191) (lf 1135043453861691397) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 9298239977124063477814) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 1044959918052671508) (lf 16980582645) (lf 16980582645))) (node (node (lf 745499) (lf 1026919680013271092) (lf 8560009908611962896406) (lf 745499)) (node (lf 2072757) (lf 1080958476085788716) (lf 2072757) (lf 2072757)) (node (lf 123160269340878) (lf 1117004865827668044) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162371) (lf 1022421580158320678) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 1135009369605242938) (lf 8191147090228696973344) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 131948912214062) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404901) (lf 131948912263252) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277113) (lf 990869992742436876) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646745) (lf 3424633) (lf 6493947546356924235790) (lf 1646745)) (node (lf 34637770711055) (lf 123154362794074) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079629) (lf 9298194940028278063156) (lf 16175079629) (lf 16175079629)) (node (lf 1974385) (lf 1022424876948422668) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 98964972404782) (lf 990882087907393556) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 810742496564248620) (lf 100617327796375) (lf 100617327796375)) (node (lf 103972048137830297449857048) (lf 8486430117691059191866) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7986667575) (lf 1022439171270885398) (lf 7986667575) (lf 7986667575))) (node (node (lf 156132798791692) (lf 100064484294710) (lf 990910675344359446) (lf 156132798791692)) (node (lf 12819316918) (lf 9150593961442522431532) (lf 12819316918) (lf 12819316918)) (node (lf 15101321377) (lf 8486529206778466173004) (lf 15101321377) (lf 15101321377)) (node (lf 3162383) (lf 1130512369932877872) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120682653817520134) (lf 1035940073407561804) (lf 8191327234213792120864) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 1117024657037197358) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 1135039055815114836) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 7010438364923710062604) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286739) (lf 3490125) (lf 6789095450437302304780) (lf 286739)) (node (lf 8486322021408760414342) (lf 1135019264605519877) (lf 7010510435711887654948) (lf 8486322021408760414342)) (node (lf 1663051) (lf 819754093865517108) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1135024762163773526) (lf 893003) (lf 893003))) (node (node (lf 5033271307) (lf 3391869) (lf 990876589946519566) (lf 5033271307)) (node (lf 91277957943849737030778894) (lf 126452897726554) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069697327304) (lf 837769591886659638) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16175177961) (lf 1022439170599796748) (lf 16175177961) (lf 16175177961))) (node (node (lf 5704687637) (lf 102258474074117) (lf 7231871355800711905300) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 8486313016404165951532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043033) (lf 1008908577555513402) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781943) (lf 1022413882771505178) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214780943) (lf 1008906381149601846) (lf 6789122479731647971354) (lf 2214780943)) (node (lf 12819243169) (lf 9298185928430976794668) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976714764448) (lf 9150666036628746534988) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440925) (lf 1130525564072607792) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3178841) (lf 990882087370522636) (lf 1597603)) (node (lf 12416524455) (lf 1117005965339246597) (lf 7010591501604692099110) (lf 12416524455)) (node (lf 1495254455082893324) (lf 9297996781644673400884) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1958091) (lf 1026943867054456922) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 100064484048903) (lf 8191093037137563779086) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1080987063388209159) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 927841584434233398) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023669) (lf 1022418280012775438) (lf 2023669) (lf 2023669))) (node (node (lf 7896026202252887867526) (lf 126450682675205) (lf 8560145015501272629268) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 7896044227642150830124) (lf 16711622839) (lf 16711622839)) (node (lf 15034196172) (lf 1116994970223067194) (lf 15034196172) (lf 15034196172)) (node (lf 1121531563521933528) (lf 1130500274231050272) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613844508694) (lf 918836587625283642) (lf 990888685379911706) (lf 10551960982613844508694)) (node (lf 55531042021443) (lf 1026920777309929518) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474179749) (lf 9298122896727891165262) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 1130525565012131902) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3506533) (lf 990900779068473356) (lf 1237127)) (node (lf 12550774955) (lf 125353251864660) (lf 8191327247407931654200) (lf 12550774955)) (node (lf 43435743043599) (lf 9298086853637220974644) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 9150612004428334268512) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 918828890909671468) (lf 6051207677487115059220) (lf 1140973581)) (node (lf 11363716797751741530132) (lf 1080990363332509798) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038939215052822) (lf 8412724203990356328502) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 1022413882368851988) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 927840488210939956) (lf 990876590483390486) (lf 12416393367)) (node (lf 12819325099) (lf 9298077842039919706156) (lf 12819325099) (lf 12819325099)) (node (lf 6376087639) (lf 9298276008120105762874) (lf 6376087639) (lf 6376087639)) (node (lf 1024121) (lf 1130507971080994852) (lf 1024121) (lf 1024121))) (node (node (lf 11476967587) (lf 1026922978548154426) (lf 999920073890840602) (lf 11476967587)) (node (lf 56630687948871) (lf 112156226453550) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 9298276019115222040654) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 1044959922616074328) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253511) (lf 3539307) (lf 6493929531958414721038) (lf 1253511)) (node (lf 11879686309) (lf 1026938371710943318) (lf 999920076843630662) (lf 11879686309)) (node (lf 13893214409) (lf 1080962874132348980) (lf 13893214409) (lf 13893214409)) (node (lf 7584210991) (lf 1022395190134030348) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 1026915282100977708) (lf 6789122476433113088020) (lf 1204243)) (node (lf 31339772698647) (lf 837764092583591980) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 918836584605384762) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 1022408384944848918) (lf 16443547829) (lf 16443547829))) (node (node (lf 12483518610) (lf 1116991671687872517) (lf 8191102048734865047574) (lf 12483518610)) (node (lf 34638576148527) (lf 8486466138791496826924) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 8855401037858544992332) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 1022435873809694758) (lf 3482023) (lf 3482023))) (node (node (lf 6641602578041397330052) (lf 112155823800325) (lf 8560118000500578123808) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 125351037190190) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 1080987063388209236) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440955) (lf 6493920523659648335884) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 8191048000041778364428) (lf 1204357)) (node (lf 2751782949) (lf 113258623828046) (lf 990888686051000356) (lf 2751782949)) (node (lf 6107521091) (lf 8855256909476329340980) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 9150593984532266614870) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 3506557) (lf 6789122473134578204686) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 136348368306266) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080987069697294480) (lf 8412553067204515938358) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1085498367919587504) (lf 1130484879860072462) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 810731505810817156) (lf 113254932529157) (lf 7231916391796985692180) (lf 810731505810817156)) (node (lf 1515577) (lf 6863008545114027376684) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1116994970223018042) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66528440164409) (lf 1022424877887946778) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6375612431) (lf 1035927978779656246) (lf 990879889286758426) (lf 6375612431)) (node (lf 12416589985) (lf 9298239971626505338924) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 1008919572671791182) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 1130512370469748792) (lf 3408159) (lf 3408159)))) (node (node (node (lf 172037) (lf 3391835) (lf 7010555458514021908492) (lf 172037)) (node (lf 15637749925) (lf 1135020364855738446) (lf 8191210143922015158310) (lf 15637749925)) (node (lf 13758980237) (lf 918833286070501428) (lf 13758980237) (lf 13758980237)) (node (lf 2056395) (lf 1135030259721961562) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 94561087356933) (lf 8191147080333092323342) (lf 918813498284261508)) (node (lf 12282405043) (lf 1135030260460388448) (lf 12282405043) (lf 12282405043)) (node (lf 12544182333624451366932) (lf 100061598613558) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007219) (lf 1022425976594284558) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 136348368306222) (lf 8560172037099036901396) (lf 1677910037)) (node (lf 16711622837) (lf 8486340038001930223660) (lf 16711622837) (lf 16711622837)) (node (lf 138553499295948) (lf 8855446063959214129210) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531562716496056) (lf 1022424878290599968) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 270361) (lf 102260219002885) (lf 8191183115727181119514) (lf 270361)) (node (lf 55531042086981) (lf 918836583665713198) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 1080977167783510094) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 124809335308356) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204805) (lf 3424615) (lf 5534689832924518449166) (lf 204805)) (node (lf 837764100167843978) (lf 131948912214021) (lf 8191246185913173721150) (lf 837764100167843978)) (node (lf 12322920488879339913230) (lf 1026919677798547508) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980517101) (lf 9298194964217533874272) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 94566926155820) (lf 990874391325884436) (lf 3288473613)) (node (lf 12416622771) (lf 1135033558256893957) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748119) (lf 8855464076158700388406) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 1022425976996937748) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877013) (lf 98964972716084) (lf 6493974572352735019030) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 8412643133699505373228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 9298086866831360507980) (lf 778331) (lf 778331)) (node (lf 991329) (lf 1130522264732368932) (lf 991329) (lf 991329))) (node (node (lf 1351717) (lf 1080966172666970117) (lf 990882088712699936) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 113255738097710) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 1035945568885194836) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359031) (lf 1044959923018727518) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1253509) (lf 3359091) (lf 7969669057857863204878) (lf 1253509)) (node (lf 11611185293) (lf 1080981565829988357) (lf 11611185293) (lf 11611185293)) (node (lf 15101190345) (lf 8486511179185817124916) (lf 15101190345) (lf 15101190345)) (node (lf 909391) (lf 1022401787203895308) (lf 909391) (lf 909391))) (node (node (lf 12013707411) (lf 1116987273641295877) (lf 8191075026037589147668) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1026915279751725100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 8855355991966666555450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 1022418280549646358) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813717) (lf 1135006071204577332) (lf 8191183113528157863958) (lf 2214813717)) (node (lf 4228341807) (lf 1035922479141044268) (lf 4228341807) (lf 4228341807)) (node (lf 6510288929) (lf 1080976068271882316) (lf 6510288929) (lf 6510288929)) (node (lf 3178761) (lf 1044959919260631078) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855876) (lf 112159246467148) (lf 990896382364074016) (lf 8412526040113757855876)) (node (lf 7047028805) (lf 1026943867054456878) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 1080989262411497556) (lf 136904835899593) (lf 136904835899593)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 7010483400919983849484) (lf 1204359)) (node (lf 3288670245) (lf 113258758094926) (lf 7969849213937586257956) (lf 3288670245)) (node (lf 13758980235) (lf 837768492375031860) (lf 13758980235) (lf 13758980235)) (node (lf 13355938164704931299370) (lf 9150611998930776129622) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11476885643) (lf 3408255) (lf 990879888481452046) (lf 11476885643)) (node (lf 11879686313) (lf 138547525812314) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 9297996782744185028662) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 1130488178395004942) (lf 958515) (lf 958515))) (node (node (lf 5838921751) (lf 117656670355502) (lf 7010591491709087449108) (lf 5838921751)) (node (lf 66524279119897) (lf 819749696221659180) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454455960) (lf 8412679170193105797178) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 66527500640313) (lf 138003474497562) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375563287) (lf 1080963975187660854) (lf 7010501423015074758682) (lf 6375563287)) (node (lf 13356277955) (lf 1008905279020367918) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1117005965339295822) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1130525564609478712) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3539291) (lf 990893082486964236) (lf 1220741)) (node (lf 1400875) (lf 8926216276) (lf 7969849220534656024624) (lf 1400875)) (node (lf 15906611405) (lf 8855355988668131672116) (lf 15906611405) (lf 15906611405)) (node (lf 1941613) (lf 1135032458745249882) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 810742499852582956) (lf 990896381156114446) (lf 5301985295)) (node (lf 12282388627) (lf 1080989262411497477) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1080963973643927606) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 138003474399246) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 138547525812270) (lf 999920073488187412) (lf 2214797333)) (node (lf 16711622809) (lf 918828887621337132) (lf 16711622809) (lf 16711622809)) (node (lf 6510338139) (lf 8855464078357723643962) (lf 6510338139) (lf 6510338139)) (node (lf 2072701) (lf 138003474546720) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 963872583899070522) (lf 990896381961420826) (lf 6509830161)) (node (lf 125907840344261) (lf 102260621656110) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 8855446074954330406990) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457327) (lf 124809335324742) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335889) (lf 3260777) (lf 6124985643284297842702) (lf 335889)) (node (lf 59926403915789) (lf 136347495596039) (lf 999920076306759742) (lf 59926403915789)) (node (lf 14966972615) (lf 1135006070466052148) (lf 14966972615) (lf 14966972615)) (node (lf 15906676941) (lf 9150621013826612281444) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 94566926204972) (lf 6493947549655459119124) (lf 11879456911)) (node (lf 101716973625493) (lf 1135039056419192944) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 9150620988537844842550) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 138003474448404) (lf 7852564565) (lf 7852564565))) (node (node (lf 7969822190145161576596) (lf 1008905281503756340) (lf 7969714098252183502870) (lf 7969822190145161576596)) (node (lf 16980074677) (lf 1008900880974118956) (lf 16980074677) (lf 16980074677)) (node (lf 778319) (lf 1026932871938080844) (lf 778319) (lf 778319)) (node (lf 8389533793) (lf 1044959919126413348) (lf 8389533793) (lf 8389533793))) (node (node (lf 55528894308389) (lf 1116994971095728186) (lf 990883188224344096) (lf 55528894308389)) (node (lf 127007486173379) (lf 6040485934) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751456828358694338600) (lf 123151745499220) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178809) (lf 6124958620587021942796) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384593) (lf 3506547) (lf 5903651735997144842254) (lf 1384593)) (node (lf 26941189316623) (lf 1135024762768031830) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174932113) (lf 8855464075059188760628) (lf 16174932113) (lf 16174932113)) (node (lf 16175194319) (lf 1022413881831981068) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 1135001673023848492) (lf 7010501419716539875348) (lf 14161207443)) (node (lf 135802102669463) (lf 6715425585324827770924) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769429) (lf 927843783860142138) (lf 66526963769429) (lf 66526963769429)) (node (lf 974903) (lf 1022435872735952918) (lf 974903) (lf 974903))) (node (node (lf 156132798840852) (lf 918834388602028086) (lf 8191237156723686408214) (lf 156132798840852)) (node (lf 516151) (lf 8412724198492798189612) (lf 516151) (lf 516151)) (node (lf 123710025212065) (lf 8486511192379956658252) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326217) (lf 1022424879364341808) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 1026932871938015237) (lf 990900780410650656) (lf 56628540203047)) (node (lf 14564270279) (lf 1135030259721961518) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063176) (lf 1117019159478976596) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162439) (lf 6051207673089068548108) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 8191075021639542636556) (lf 1335435)) (node (lf 7046832169) (lf 1035941170838618117) (lf 6789194543922755797030) (lf 7046832169)) (node (lf 1679437) (lf 8412553066105004310580) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 9298194958719975735382) (lf 1941707) (lf 1941707))) (node (node (lf 5167489035) (lf 3539327) (lf 6789140487533087719438) (lf 5167489035)) (node (lf 16174686353) (lf 1035951068523839584) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 8412634131997808754742) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 1022408384407977998) (lf 811091) (lf 811091))) (node (node (lf 118209782161559) (lf 123154228576302) (lf 7231979442191768993812) (lf 118209782161559)) (node (lf 12416639157) (lf 8855256905078282829868) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 1008908577555562554) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136905775325369) (lf 1022407286104293408) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228046863) (lf 1135007170581987382) (lf 7010510430214329516058) (lf 4228046863)) (node (lf 1613893) (lf 1135006070465789998) (lf 1613893) (lf 1613893)) (node (lf 107598382910851810972958756) (lf 8412679181188222074958) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162407) (lf 1022435875420307518) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3375461) (lf 990896381021896716) (lf 188423)) (node (lf 3959808043) (lf 123154228576340) (lf 7969849224932702535736) (lf 3959808043)) (node (lf 130306960629901) (lf 927840485325258804) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 1135039055815114842) (lf 7584194605) (lf 7584194605))) (node (node (lf 927820697673220230) (lf 837764092583575557) (lf 999920073085534222) (lf 927820697673220230)) (node (lf 1482805) (lf 1135032458745249797) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 9150548930943806783542) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859795) (lf 1022399588717477908) (lf 1859795) (lf 1859795))) (node (node (lf 5972959257) (lf 837768495663366196) (lf 6493947550754970746902) (lf 5972959257)) (node (lf 1414164371814629402) (lf 8412634126500250615852) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338127) (lf 9150620990736868098106) (lf 6510338127) (lf 6510338127)) (node (lf 1139548161054703836) (lf 1022408385884373028) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 1008908577555300357) (lf 990900780007997466) (lf 1335331)) (node (lf 1026932878448541828) (lf 1080966172666970158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777063) (lf 9298185947122674466894) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244337) (lf 124809335472216) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598057) (lf 3391851) (lf 5682272792713718054926) (lf 598057)) (node (lf 11068532857727317475340) (lf 117653784674309) (lf 8191327254005001420868) (lf 11068532857727317475340)) (node (lf 16040714383) (lf 9150548929844295155764) (lf 16040714383) (lf 16040714383)) (node (lf 15906480301) (lf 9150666050922397696102) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187981) (lf 1008900883591462956) (lf 990876590349172756) (lf 1187981)) (node (lf 34638441930803) (lf 1135043454465704056) (lf 34638441930803) (lf 34638441930803)) (node (lf 122609976533143) (lf 9298276005921082507318) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 1022401787874983958) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107389979) (lf 1035926877187244037) (lf 6125057705276382412822) (lf 6107389979)) (node (lf 2072749) (lf 1116987273641623596) (lf 2072749) (lf 2072749)) (node (lf 15034212566) (lf 1135019264605585484) (lf 15034212566) (lf 15034212566)) (node (lf 3227907) (lf 1130507971215212582) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 1135009369739460666) (lf 7010591498306157215776) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 138546787287086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 136347495645268) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309881) (lf 8190993956846249820172) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646761) (lf 3449251) (lf 6789095451536813932558) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 125351037190149) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101173905) (lf 9298239976024551850036) (lf 15101173905) (lf 15101173905)) (node (lf 7584161841) (lf 1022425976460066828) (lf 7584161841) (lf 7584161841))) (node (node (lf 1220629) (lf 98965106622510) (lf 8191093040436098662420) (lf 1220629)) (node (lf 105015642742935) (lf 7896017206044386557996) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 8855364999165921312826) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 1130525562327777302) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214813719) (lf 963870381587218437) (lf 8191327228716233981974) (lf 2214813719)) (node (lf 1564857) (lf 9298167914032467279916) (lf 1564857) (lf 1564857)) (node (lf 15101305049) (lf 8855464088253328293964) (lf 15101305049) (lf 15101305049)) (node (lf 3162391) (lf 1022435874480783408) (lf 3162391) (lf 3162391))) (node (node (lf 127005875314855) (lf 1035940073541779532) (lf 999920074293493792) (lf 127005875314855)) (node (lf 15638012101) (lf 1135039055815114798) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 1135043453861691476) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244363) (lf 990874390789013516) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548899) (lf 3539277) (lf 7010456379322219577356) (lf 548899)) (node (lf 1035927981128999046) (lf 1135019265209892940) (lf 7231871364596804927524) (lf 1035927981128999046)) (node (lf 5302231115) (lf 819754094268170292) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 8412724221582542372950) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 3416479) (lf 8191048001141289992206) (lf 9597722763)) (node (lf 1450033) (lf 131948912263173) (lf 1450033) (lf 1450033)) (node (lf 1008919579920498832) (lf 7896044233139708969014) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 132507057856689) (lf 1130525561656688652) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516071190675) (lf 102263507337262) (lf 990883187419037716) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 8855247897879028072492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 1026922976333430842) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577650871) (lf 1130504671874973722) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128791) (lf 1026920779524898870) (lf 7010483408616565243930) (lf 4228128791)) (node (lf 1515697) (lf 8855473077860397006892) (lf 1515697) (lf 1515697)) (node (lf 827491) (lf 9298239989218691383372) (lf 827491) (lf 827491)) (node (lf 3473693) (lf 855785090914435128) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7010510422517748121612) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1117005966212005966) (lf 8560118003799113007142) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 7600977391653600460852) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 1035951066443415642) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 113258757996549) (lf 990883187016384526) (lf 112711552835723)) (node (lf 3557187619) (lf 1080987064931844192) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 8855364996966898057270) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056437) (lf 1130504671069667342) (lf 2056437) (lf 2056437))) (node (node (lf 963870386017198214) (lf 126452763508782) (lf 7305793440084505690132) (lf 963870386017198214)) (node (lf 136901614297257) (lf 837764094731173932) (lf 136901614297257) (lf 136901614297257)) (node (lf 16913268957) (lf 1135009369000984634) (lf 16913268957) (lf 16913268957)) (node (lf 1121531563521933496) (lf 1022418281220735008) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613844508686) (lf 927843783054671877) (lf 8191147086930162090010) (lf 10551960982613844508686)) (node (lf 46734412161093) (lf 1080963973643681838) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229124) (lf 1008919572671840334) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440941) (lf 1044959920871243838) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3539301) (lf 990910674673270796) (lf 1368199)) (node (lf 11611234443) (lf 126450682986501) (lf 8560289150480558047288) (lf 11611234443)) (node (lf 52232104501263) (lf 963869282075836468) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 9298185957018279116896) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731791) (lf 927836086473162757) (lf 6124994653782087483412) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 1117019159478976517) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038389123694614) (lf 8855446061760190873654) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389599349) (lf 855765299705135124) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563877015) (lf 98961684070405) (lf 8191048005539336503318) (lf 14563877015)) (node (lf 12819325083) (lf 927836086876094508) (lf 12819325083) (lf 12819325083)) (node (lf 6376087639) (lf 927853679062138956) (lf 6376087639) (lf 6376087639)) (node (lf 1024113) (lf 1022424878559035428) (lf 1024113) (lf 1024113))) (node (node (lf 12013838499) (lf 1026922978682372154) (lf 1044956070164627482) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1008918473160097838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 117653784674388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 124809469722718) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384583) (lf 3285391) (lf 6789077437138304417806) (lf 1384583)) (node (lf 97318390243469) (lf 1026938371845161046) (lf 999920078051590232) (lf 97318390243469)) (node (lf 15101190349) (lf 1116991671688183860) (lf 15101190349) (lf 15101190349)) (node (lf 909415) (lf 666609717308719116) (lf 909415) (lf 909415))) (node (node (lf 1543675923) (lf 1035922479140667397) (lf 7010483405318030360596) (lf 1543675923)) (node (lf 65424767508503) (lf 918828887084220460) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 8265060181606887161914) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982748852) (lf 1130494776001740822) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12483518602) (lf 1116991672560844852) (lf 7010555464011580047382) (lf 12483518602)) (node (lf 4228341815) (lf 8855401020266358947884) (lf 4228341815) (lf 4228341815)) (node (lf 6510338137) (lf 9150548943038434689100) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 124809335062566) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 112159112200268) (lf 7231979448788838760480) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 131948912263214) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 1117015860944044116) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 6789068428839538032652) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 6051252709085342334988) (lf 1335429)) (node (lf 3288670247) (lf 963883575726948357) (lf 8191147092427720228900) (lf 3288670247)) (node (lf 99739700883462732043010058) (lf 9297978767246163886132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811083) (lf 9298167937122211463254) (lf 811083) (lf 811083))) (node (node (lf 10403045515) (lf 3539325) (lf 7010483402019495477262) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 136348502523994) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069563076752) (lf 8486340043499488362550) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 974965) (lf 1022399588314824718) (lf 974965) (lf 974965))) (node (node (lf 98966046916740) (lf 113258757996590) (lf 990888684977258516) (lf 98966046916740)) (node (lf 31339772813353) (lf 7527091331768779194412) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454570648) (lf 1135009369000935482) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121032793) (lf 1022435873004388378) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375858209) (lf 1035927978913873974) (lf 8191075029336124031002) (lf 6375858209)) (node (lf 104465954111648) (lf 9298276000423524368428) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892579) (lf 1026933971449708622) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 1022435875017654328) (lf 3490079) (lf 3490079)))) (node (node (node (lf 303109) (lf 3440987) (lf 7231916387398939181068) (lf 303109)) (node (lf 12416589993) (lf 117653516222469) (lf 990900780813303846) (lf 12416589993)) (node (lf 14832738501) (lf 8265060178308352278580) (lf 14832738501) (lf 14832738501)) (node (lf 2056363) (lf 1035953265466703962) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 94566925844524) (lf 7010591488410552565774) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 1035953265466703877) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623764) (lf 1008906378532257846) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056439) (lf 1130512367651176462) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 136348502523950) (lf 990900779605344276) (lf 2214797335)) (node (lf 136901614280873) (lf 8855274919476792344620) (lf 136901614280873) (lf 136901614280873)) (node (lf 1826911) (lf 9150593969139103825978) (lf 1826911) (lf 1826911)) (node (lf 1121530463204868280) (lf 1022425977802244128) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 270353) (lf 102263507550266) (lf 7231979445490303877146) (lf 270353)) (node (lf 97926090784102505085681668) (lf 927843783054671918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1117005965339344974) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 138003474841668) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335877) (lf 3457383) (lf 5682263785514463297550) (lf 335877)) (node (lf 1417261) (lf 131950321729620) (lf 990910678028714046) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 1035926877187506228) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 9150666047623862812768) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 94563637493767) (lf 8191029990041315360788) (lf 3288604689)) (node (lf 12148170917) (lf 1135033558861054054) (lf 12148170917) (lf 12148170917)) (node (lf 122610110881991) (lf 9150611981338590085174) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 1022435872601735188) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 98962086723591) (lf 6789122477532624715798) (lf 12416458905)) (node (lf 1532085) (lf 9298086849239174463532) (lf 1532085) (lf 1532085)) (node (lf 6376054863) (lf 963882476215369804) (lf 6376054863) (lf 6376054863)) (node (lf 925793) (lf 124809335046180) (lf 925793) (lf 925793))) (node (node (lf 29140078338083) (lf 1080966174076698682) (lf 8191093047033168429088) (lf 29140078338083)) (node (lf 118211393167559) (lf 1008919572671741998) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 1080981565829988436) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408183) (lf 5682236762817187397644) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384581) (lf 3391859) (lf 990874390923231246) (lf 1384581)) (node (lf 15906218125) (lf 1080981567239487574) (lf 15906218125) (lf 15906218125)) (node (lf 16174932169) (lf 8855446060660679245876) (lf 16174932169) (lf 16174932169)) (node (lf 909359) (lf 1022405085738827788) (lf 909359) (lf 909359))) (node (node (lf 14161191059) (lf 1116987274514333740) (lf 8560009907512451268628) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 1035922479140683820) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 9150503897146556252218) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 1022424877619511318) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214813709) (lf 837769595174993974) (lf 7969849206241004863510) (lf 2214813709)) (node (lf 516155) (lf 1080958476085837868) (lf 516155) (lf 516155)) (node (lf 1585320401457315872) (lf 1117004865827717196) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227913) (lf 1022418282294476848) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 1008918473160097797) (lf 8191210140623480274976) (lf 1368103)) (node (lf 7047159881) (lf 1035951066443415598) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899561) (lf 1117018059967332436) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 990873291277369356) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 7231844329804901122060) (lf 1335431)) (node (lf 3825541157) (lf 1008919575289135182) (lf 990896382632509476) (lf 3825541157)) (node (lf 13893198019) (lf 7896044232040197341236) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 9298185951520720978006) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3441023) (lf 8191075022739054264334) (lf 13624369291)) (node (lf 11879686289) (lf 1026943869269082208) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 7600977392753112088630) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 1022405085873045518) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 117656804573230) (lf 7969822183543728963604) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 8264961094718503436332) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1558297154224275530) (lf 8486466146488078221370) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 113643491687329514818043960) (lf 1022439171539320858) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228079631) (lf 1116992772072472630) (lf 990882088310046746) (lf 4228079631)) (node (lf 14161584323) (lf 1035926877187244078) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1135020364117213262) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 1044959920468590648) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3318163) (lf 8191183108030599725068) (lf 1351813)) (node (lf 3154485291) (lf 6040485895) (lf 990896383437815856) (lf 3154485291)) (node (lf 14832738445) (lf 9150503893848021368884) (lf 14832738445) (lf 14832738445)) (node (lf 7584194661) (lf 1080990361923141722) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723237347941498886) (lf 810742499986800684) (lf 8191210130727875624974) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 1080989263820882020) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1135007169977679926) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 1022439170734014478) (lf 2056419) (lf 2056419))) (node (node (lf 3825410069) (lf 819754091852234757) (lf 1044956069761974292) (lf 3825410069)) (node (lf 9150418326558640242840) (lf 7896125292435443646508) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6510338139) (lf 9150611983537613340730) (lf 6510338139) (lf 6510338139)) (node (lf 208915598835820) (lf 1022439171941974048) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 15100813465) (lf 102260621656069) (lf 8191210137324945391642) (lf 15100813465)) (node (lf 918844288368394372) (lf 1008908577555300398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 9150593980134220103758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506479) (lf 138003474858054) (lf 3506479) (lf 3506479)))) (node (node (node (lf 598033) (lf 3309929) (lf 7010429358823966933006) (lf 598033)) (node (lf 11068532859376786292772) (lf 138546787287045) (lf 1044956072580546622) (lf 11068532859376786292772)) (node (lf 13893165199) (lf 963869282344288308) (lf 13893165199) (lf 13893165199)) (node (lf 15906676909) (lf 9298194966416557129828) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187983) (lf 94567060422700) (lf 6789095454835348815892) (lf 1187983)) (node (lf 12148056213) (lf 1135039055815114759) (lf 12148056213) (lf 12148056213)) (node (lf 135804250415255) (lf 9298194941127789690934) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564533) (lf 999880487781253140) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 1008905281637974068) (lf 990879889018322966) (lf 1269787)) (node (lf 16980074669) (lf 1026915279752036396) (lf 16980074669) (lf 16980074669)) (node (lf 123710025162959) (lf 1035940071327039564) (lf 123710025162959) (lf 123710025162959)) (node (lf 8121098337) (lf 1130500274633703462) (lf 8121098337) (lf 8121098337))) (node (node (lf 55528894341157) (lf 1116994971229945914) (lf 7010555469509138186272) (lf 55528894341157)) (node (lf 127008023044291) (lf 123151745450030) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751488355205487591464) (lf 125351037190228) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211577) (lf 6493893502061884063756) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646737) (lf 3539315) (lf 6051225688587089690638) (lf 1646737)) (node (lf 34637904994319) (lf 1135024762902249558) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101173961) (lf 9298185932829023305780) (lf 15101173961) (lf 15101173961)) (node (lf 16040911055) (lf 1022418279878557708) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 1135001673158066220) (lf 7231862348601457147924) (lf 12013756563)) (node (lf 105015642841255) (lf 6862999537914772619308) (lf 105015642841255) (lf 105015642841255)) (node (lf 103971162662587912732344344) (lf 8265069188806141919290) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798679) (lf 124809334931478) (lf 7986798679) (lf 7986798679))) (node (node (lf 156132798840844) (lf 927841584031383557) (lf 990900779739562006) (lf 156132798840844)) (node (lf 516143) (lf 8486511174787770613804) (lf 516143) (lf 516143)) (node (lf 15101321433) (lf 8855446073854818779212) (lf 15101321433) (lf 15101321433)) (node (lf 3178765) (lf 1130511270421233712) (lf 3178765) (lf 3178765))) (node (node (lf 88858040197222780681601030) (lf 1026932874152804428) (lf 8191246169420499304480) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 1135032458745249838) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063144) (lf 1135033558256894036) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211591) (lf 6124994649384040972300) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 6125057699778824273932) (lf 1597579)) (node (lf 7046897705) (lf 1035941172919189582) (lf 7010555472807673069606) (lf 7046897705)) (node (lf 42336231399437) (lf 8486340042399976734772) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 9150666042126304673878) (lf 1941675) (lf 1941675))) (node (node (lf 3020038157) (lf 3244417) (lf 7010501416418004992014) (lf 3020038157)) (node (lf 1080961228892078224) (lf 1035951068658057312) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134467) (lf 8486421108292781178934) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1130494775464869902) (lf 811059) (lf 811059))) (node (node (lf 118209782145171) (lf 123154362794030) (lf 7969849205141493235732) (lf 118209782145171)) (node (lf 136901614297269) (lf 9297978762848117375020) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765570287405265141786) (lf 1026922976333479994) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905641238745) (lf 1130493677161185312) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6375530511) (lf 1135007170716205110) (lf 990883187821690906) (lf 6375530511)) (node (lf 42336097181763) (lf 837769590141796398) (lf 42336097181763) (lf 42336097181763)) (node (lf 107598678076771388835266596) (lf 8486466157483194499150) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 1130522266477199422) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3391845) (lf 8191210129628363997196) (lf 319495)) (node (lf 3959775267) (lf 123151745449991) (lf 990896383974686776) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 8265069185507607035956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 1135043453861691482) (lf 8389501029) (lf 8389501029))) (node (node (lf 113259362508934) (lf 837764097616855084) (lf 8560289127390813863950) (lf 113259362508934)) (node (lf 31339638579221) (lf 1135032459349426276) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 9298122883533751631926) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 1022401787740766228) (lf 1859763) (lf 1859763))) (node (node (lf 5973155865) (lf 837768495797583924) (lf 6789095455934860443670) (lf 5973155865)) (node (lf 1414164371814563866) (lf 8486421102795223040044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338127) (lf 9298194943326812946490) (lf 6510338127) (lf 6510338127)) (node (lf 974959) (lf 1022413883442593828) (lf 974959) (lf 974959))) (node (node (lf 2617548835) (lf 1008908580038639674) (lf 8191246166121964421146) (lf 2617548835)) (node (lf 1026932878649892996) (lf 1116994970222805038) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608413863) (lf 9298194954321929224270) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260721) (lf 138003475005528) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760605869320014184452) (lf 3441003) (lf 5903633721598635327502) (lf 79791760605869320014184452)) (node (lf 11879686315) (lf 117656804606038) (lf 999920076709412932) (lf 11879686315)) (node (lf 122609439662223) (lf 1008905279020679220) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211047) (lf 9298240003512342544486) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 1026915279751708677) (lf 8191048004439824875540) (lf 11879587985)) (node (lf 34638441930791) (lf 1135043454599921784) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 7600977394952135344186) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114357) (lf 1130488178931875862) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107389979) (lf 1035926879268028468) (lf 6493992586751244533782) (lf 6107389979)) (node (lf 16980025517) (lf 1135001672419541036) (lf 16980025517) (lf 16980025517)) (node (lf 15034212558) (lf 963882476483821644) (lf 15034212558) (lf 15034212558)) (node (lf 3293443) (lf 1022424878693253158) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044227608580) (lf 927853678659469317) (lf 7969822190140798730272) (lf 88255274414894044227608580)) (node (lf 8486466154191170060422) (lf 1080981565829988398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 138546787336276) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326265) (lf 5682263784414951669772) (lf 3326265) (lf 3326265)))) (node (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7010456380421731205134) (lf 7379454317793767374980)) (node (lf 91277957880799342247591950) (lf 125353251864666) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16174915729) (lf 9298276004821570879540) (lf 16174915729) (lf 16174915729)) (node (lf 13577312605488510992432) (lf 1022435872064864268) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3556941843) (lf 100059182383109) (lf 8560027921910960783380) (lf 3556941843)) (node (lf 135802505322647) (lf 810742496966901804) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930391) (lf 9298086856935755857978) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 1044959918186889238) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214813711) (lf 963870384875814966) (lf 999920073622405142) (lf 2214813711)) (node (lf 1564849) (lf 8486529189186280128556) (lf 1564849) (lf 1564849)) (node (lf 123709890961569) (lf 9150611993433217990732) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277079) (lf 124809335144496) (lf 3277079) (lf 3277079))) (node (node (lf 127005875298467) (lf 1080976069681348684) (lf 1044956070567280672) (lf 127005875298467)) (node (lf 1777865) (lf 1135043453861691438) (lf 1777865) (lf 1777865)) (node (lf 9150666052578913616040) (lf 1008923970718351446) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375437) (lf 8191029985643268849676) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p35245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce479a8559271311a429152c592464b2c9c293770d4e1abc39385f10be61ca496280e1090611fc2918f34a58b4e443a48a6509fe160c2bb8f3908e24e32491d2cb270a4ddc0d586a70d5e1c9c2ef85f10be61ca43a48923071e0d8c9c492c509fe15dc238857d09064e449c68fc8a7232a0453f807ea71b15142a48d9ca58b0d8c3998d29152e2a64712807f08ea11fc6d98d730a92102c322815f25894e2639985090a0a34a47128e071f43057c4194cc5901e12ba491c6bb0d5e1ccc1bf89230a1214140a38d291c822fb470383051bc21bc41b68493198a1b4415592ae92470a744918a65952e2a6403f4923a71a1ccc9c4892306da13fc7d0854514ce29949ba538d950229fc9ba4923924624849ba5389938e27149ba4fa19f4a15c47d052cba70a4ddc9c482330be2177c19a873306fa0e1c1928749272a4b2c9c68a7f138a2ac454b898712420da411e81f527214e5639980630906035c9ca8f731d52081c5f682751eb94e56694836919894e4e74f8f5704ee3d729c8c6f10cce11ec23889f71436191420487b8a71b01fc9c6804312464e3e7b98f5d04ea3aa29c6c733256e271c1b68922a7170da4658477180be1dc441353898c464e1e1c3868c8f3321e43cc53858d5e188c35385e927071a341c38726a703035c03f537f82a601fa9bbd37d1c6a1ccc69c815d26ee0dbc78553779c6a1ccc69c815d26fa4ddc2a68f1926fe15cc723537f9c6a1ccc69c815d03620e04781537d8e660592419c6f30a8a126c28c883310761fa444d833f02cf18343a1416582ca059a9bdc4ff09cd4dde71a87331a72057478a937702cb006c0b253798a9236929bbc73302cd4dd614e829b00fd4dce19f936b0a3d4dc6185830301e20514091536f842a07629b6c2ab02be4a3428c936b8fd61fbc41a5369847208fc0ec481f90fa207a245c48b267d4d9e0a9822f26cb038c03f52b982ba4ae29b1c7ef0fd54d86434884ea627185498987e6a6230da4988535f87b2170a9aed29d11054d6e0af85370a354c5e2c49316a6b3035405d5357878a16d29aac0a3075a109a9a9c73305620de41a6535187fa01fa99fc82d10ba4cfa9a7c77100bd1f6643c87d88fbb20dc3ee534d8936130a3b5c76b0f49221643086148ec31d844425349a692207a415c893105520e633792b48ecf01dc03d81ba8a1f1d9c41c450b81e204a2275c50b00f6143a272c4eb0d6613929a5c6750c654d2643e8896882f106420b8026a68f16242dc53458b1e19dc1ec87030b914d0e11382210b514d062c785930405216e415885b267f145c34e8614a67b1dac42d8614a6771cdc30a88831126216a99cc83324de4ad299bc76710654cd6443882ca66710542098026a663122c416532f8046058a996c5cd0b6d4cae98e8896a65316442c98026a64f222c401c86910054c9631e840701461092991c65d25b94c862c686e10ca616a298fc37717354bf697e88908f73162430a885d0ec21ec44258895050a16e422387428ecb16243f187e70ec21d943d8884b10c20a142dc84450c291da63b487b88f671ecc98ec87d10994c6e11e827ca63308dc145827ca4f749ec30a5317878a16e2410c84f10d2208298ac61510624c4e4348860a6230aac19d530f828e0482986c49309814c2e28b9309884a4c1e41588930ffd4c1606b80bea6072254980c7610fc60cea97fc82b25fb224c44152fb90d21ed2584c35116114be611e836d050a1d0c97bc7b510d2226297ac04704014bce583874716154bc618c805f0fb61dc64338770a5df0ad436180f506094bb61ca83dc81df00dc11081c303d102ae0198269015503b607780ed0d854bae090870702454ba61568304a5cf00d436f8110a5cb132426886c2a5c700d40a5807e8b83163c2e08632a5c3070c0f34243808e090c10152dfa3d20fa48f852dd8e66091431952db808e089403f410981d6042296cc0eb0296042296bc3f308aa123296ac04907ee01fa969c26d25a300cc05552cf8f761e5e4408796a593011c96452cd8442011c0e18204a597011c11292c9840a003c03f47f590fe1fd2963c7e3110e1e32962d2bf0a360cf4415869525871dac960c8830e6d4afe3f087e90ed61d9c44188330a32146c34992bd8c0a1cda95dc36b016a069a95cc3410d4214723b1c1d70ec54ade199833500fd4ad637a83750e854ace200807ea5631b443798493255f4ab439b88830ed61f84436833b0c221a8a956c6030c0e1a8c19d92ab90e221f43f252a981d2043a953c36f25264a9694487428ec70eb436a80a30b0e167c420876325471e9c40092a1a50e184c213529f80e6143294ec8930fc1122e3b08894890b121403b848aa50f192494352818b0e1b5c3219280a537041425752998b1a169a94bc7070d854a562038614a5270dbc0ac929184720cfa947c3fb0e494a360af8342a51704540d2527fa4fe0dbc945527fa4fe4a2e69d874906a6397a93fd27f0e92397a944c895250b221c3f1527fa4fe1f843b5878306b631e40ac81b125094a1e051825ca50b05d40828df2a4ff056493f5283854a0cea940c1d70b3d49fe19f833d04720a945c3835f18f149f60af823d0a321a841a1527b910e217293cc2ab068149de24a8516a4eb0e541f886dd077549ce0af833ea4e3224c448526f8ece226a936c0a302ed17de11e823915e117d62fa807d0bed) (ReplayFast.packedGroup 6 0x3a9e32085cb0b0e1ccc3678e9f1d4d366e36785871d5e075c6cd4ee790d2210a42dc9fb1346281c46289eb0cce08e431f86cf0e9227c423889e10a92102c961885a9d731d2446d4eaf8e922552753c9af119a279c5248a350472199c204933a9d470c9416c4e9f8d9e18fc6bac587075a35d42cc4e918cce16d23b7c8790ede017a6cdc59b1aeb210443e88890e6d326e420887d1111263e0a2807e8efb21fc3be497f8a1201fa494c88710de1a8a13cc92304f24e0c2ef93770d5e1a9c3458d9b0e52326c748832506fa011c021873312fe272c494898f06ca4e3a4bfc6b9008a1abc02484e9008e1ccc4bf8e9f12123a6448183691ae93a7e02380430d720114357804909d225fc399939303ea25c4751836d1aeb11c47cf8d751f3525fe0238733136a25fc9c289169d231abc35392b70e5135d6021804509760f147758e911dce09d44874c9b8d5e1a9c9bb8923270609e46cd87290d9e177c2ca873301c2120c23a847f077e148c7df8faf1e6a15b474f84a5075a35d467386f1065a0c946178c9b054a0da49574e9f9baa36342a4855f1f91366e6cd80e10906035c23a847f0a46157c7e48eb5031a3cd26cdc7230d16177c2f98d9b0a1215dc23884ff25b64b5402280431d3e3a9c7758efd1d223bcc13a8447121d3a9e0218ea71d5e3c9475c4ea79d3e011435786bb008e0c1c77c8f251f2a3a9c7c24f25897e3aa277cc0450d5e1aec02383071ef63a9c7c64ea99422152452f4e9f808e010c0228e9f1dce3d8c7b584bf088e2842751c7491309366e31f8d9b090e148c2ca83bf0e163a8c03f812b0a0a05440a387491f5e3be47c08f931e6a033c754803d043600c4103820305b6009497883df07ca3eda754c6bb0d5e0c1c7548c9b075a32ba754cf691df20b947c94ea38d761abc31686230e660114021804700920c1c2318e990a5e3aa43a489c1148226141b6823d092a4db26cdc6bb0d5e1ccc2348d9b008a011c1838ea31d531d2453d4ea785ca09d44814ea39d321d2454f8a17138226141b6866f0de2102c11e81f50f713a663a4891e9b3701fc2828d9b0ab2149c7e44d9b89162d3e29a85450a92366a245c48b1b4e153c6ff448b8a7214f46cc4279a706177c2f985cb12464ddc9cb848b04f12136148831907871f643de42798d5e1a9c39486bb169e3d1496d83c304f2035c03f850502a221349bc84690a463a342b58f349d1b38b42a28e0e909b4c14234845b0a463f221e1d2db09de2fac5fa8bf90a6a199c3788743112222544498887101e20b45ee86d5092a12ac28b83ad08162f2c17ec46917a509e635786a70e523aa435d8b4f1e8a0bf496d859504f23d5c1e1807f08ea213413a855f1f0921362af8eb8878700fc35d86af0e1604ac2828151028e0534183884d1d323a9c7518e911d723a34067821105ca156422a802d19ae32fc75783c325e1213613a8f711e4a3e1477580c70ab211541728469077e21327abc6af0d4e1ca417e86bb0e663d5c9bc847500fe051c7aec30706f53d5e96d850500fe11fc2918eb504ea3e02426c03f1ee23c947bb8f7b042204ec01883e525e10bf696d86b90d5e18b43118733040e0bf41018025003a00840b58f570abe0f7442684ed26f13d5e96d847500fe14142ae83df08c521362af8eb91dfa064478c42798d5e1a9c39486bb169e3d147ab8e9f04f24b6c2c38f5d1c5a38e437885b7109a21f444b87430a7a4e346d84f5da5b63d7472685351ed64e5403f847f26014e562828559271b11a4980c5231ed14b6e2848f73890601fa7aec5870de216dc426887d112e3d362a687429e8b161c0228047152a2b44183938d0cce1bc449a899f155a07d429a939d0b6d3aa635786a70e522d3c7b9838f02a2038403f8043008e3aa47ae827512692d3e1b18b4f1e8a01fc0a8838e9e8b0d8c78fc0e1071d122e24583250e663c7c1b4837317813c7e3998e87a72a32525a7c3630d761abc3998045008e27741858369133d122e9c18723272e177c2f985cb124616549bb832d066a0c942458b4f256e4b6c568899f126a07d41be8f5c969f18bc06e80e10906035c138837d01de3dcc7cf8f5d1e563aa42b6827517e9122e2ca81ed169e01fc070848a969f23dc7a2896c891716540f685870d721abc03f80dd090611d423f8e8707c22d3c24581131e3e3d149cd8c7a9e3f4e6c5c44b4f9e3e3d145b98549169d3c7e634854918893a1e35c86af1d0e044c245852f09c64de2245c30d0e664e843218f1f1e8a31ec378848a9e8b075c1be8f449e3f1ccc6128d3103ae3d342b68f1e89174e8c11c848b05da1f3e98087ce8917330c65186670e86102424553a3854a0aac60753a196662e2458f86f50556199c3a18fc385da225c7a9c87d0fa13a1e35c86af274213a42ac8f531f0a3f0c79c8e8704a615b45be53a18d721abc29784e726f14e7e36b887190fa21c4351477b90fe1dea9bcd39f26f238129cfc5450a9e36c29cdc6f10cce13a49cd84e6a73b4cac3a1539b8a5e0f043a1932b0b694e161b69384a7334d843f353978d164e0a06fc15101be01fa9cac36d17554e0e35786230d4e4e0a9c6c0190b2a11ec2bb84710afa282c1dc8a2d14b60eb42a4925ea70b07d47ae53778d5e1a9c2f892cb87fe1c92962c0e100fd248e35786a7270a4ddc965872912464b14284850502a21d247128e070a8a)) (q (ReplayFast.packedGroup 6 0x240445c898d0c7e1b3c337823703ae1bc484d81f1130219d44bc83dd016a428483090a320a60e041be812d07ca1114978909ca2bb067c3a1498186c6481c44988910e8615344c0501f8b1e407a84dd15d21360e040c291c8a4bb0a641228270a4131c0419282b106f2112418293410406177c339872d0b861354286847107b5481e2c3883d0f4a166c12b85cb225b0a1c34651278f8e449643487a8a20b102c93b50ff82e23c0287cd18321c605c480847658cd61be40fa8764a08308f4941501f8bbe1bf47a2500f84be18ca7e9cfbf03de0a1c13e4fbf8bbe3ede339868c9f5f126c2a28518901721a44054f9fa24a41040b991f09f3700d40198039223a479c0b990389f2b3e5415289be9f2b26fc48e8f85847a0cea775c23d1cf30a94437c33b10bb4b0c3f047e3806a00dc77544a79d9239e40b98f28817b217405e85df159e172c01c885b157e161c01a8061001e00dc0378933040619ac3f18f85133a1be40fa920721e216dc425888710de129c36f832d05b20abc1c089db06ca4812253c5df159e267437c803910b62afc2c3896b0dae0a8c35184a714b13e4e15d86c29d471b7c7514f85864a1c040378061017a177c007820307020c0c356872900da01ac7c047e3817a177c567866b0b9600e442d8abf0b0e00d401b8f85133a1be40fa85b71096221c3f18f9312d61b7c19682d9055e0a844ed8f8d847a3e327c9c033006e075c15188f5053209c411a824513b63e361b2833a9f0b01b40358701064a0e0418186ad0e523e062c181ba9eef0b0c7abc84310d21f1a42ec0bd0bbe2b3c01a803300c2003c01b806f1266080c7bb8f8d017a177c5678035006600dc7c2803910b62afc36b80bd0bbe2b3c2e58587064a3e0442e838f11ea0d8c1bc8643046e276c2cd82a51eae211a7c0c6d70b0e0a1c14c88f50c8608dc7c0859a9f1b25ac36f8ea31f0b26740fa90f1203e05cc8e44f8184ae210443e87a69eef02f42ef8acf126619ac2e5803910b62afc2c38035006e3e044b586df065a3a8c16c899d06b20d3c15086f903ea23d44ed85b7046e0d947bb4f81817a177c567803910b62afc0eb88f5053221727bdc5b71eef4e6419d485d8cd61bc442e854d15253dc611e82a526260cea7b5d2fb0fcd3bce84682c120a13a9e95586a29d4700d401b82ad1d451ebe44987ae817b00dc05e8ea70d52163c5678061001e01bc49982031e7a07d47794ea7817a1884346803910b62afc35486b10e4e3a9c14c88f49d4f075c196896a924708347b64449864a0de41814445888a00cc01b8fd301964222222c033006e111205ec449017a2b3c75386df12d6296401c885b157e00d40308011006e01c40828f6b21ee248c1d683dd08d2281a7b5c96b03ae23d414c8f629ed300d401c9105224e16cc8964f63806600dc792c68d0c4e09c2224c0bd00c2003c0378202888b031c062900e817b3a9c52c86a50072216c55f806d00e219cc2e180bd08aa11a423883d9140e2aac53a850d075a14e4278925c817b02f44ce8ea70d4a19cc34685c30d5a002c030800f002201c413c8a2b07b61114555853d064a112414c872d0c66135412683790609111627f83250e5902f675386a500c2003c03782db1e4a2aac05e8acf04023d1205ec6df12d600e442d8abf00d601bc03682db00e216c4964800b00c2004401b89331ec61a3414c847111ea28ac1ee80bd08893d8e499806b00de01b416d80710b624b24019800b00c2004401b86270cea28ac1ee80bd088a23d414c8270888b08dc32181d708893c9616d8ea70dbe25ac352803910b62afc2c3806b00160184007803700de24cc1008f45159e07d437c866b01720dc42a08743113221a43da884f1e4a16e442e868d078223d433a82370c86075c2228a2a9eaf4d8c19d4f458ce61712792c667050e0a6449988f506e607d411b827c9d4f00e442d8abf1d4e28ac23484711e4a281c3208a59075a2a4c2049277260e1082792caab0a6a2a4a753cea70a7a153c5558a751df31bfc27f87249d4f19b44998ea71b36267437a829910b93a9e01c885b157e0184007806f11ea3a9c56786fd0ce61714393832504013bce6cd899c9d4f01bc030800f0b62080c038801108820f743788643126608dc005806b017a19b401b8d9b133a0dcc0fa84450eca075c988896b069e276a222c6f10cda0dcc0fa909b241211143dc4d9b864a1c043934923806a00dc87f90f90b6643c242dc58d10b52176019803706b225ac1388235048a276c1b68743054a4c0a224ca2b006600dc01c84050c6218a442d8abf0b0e366c2ef868b04e223d4321866d126608dc30a885d110e202444a89230891366e01c862910b62afc2c38625080a19b4346829911ea24cc32182370c2a218443188691076226440684490782248c37e85c2924724cc3368061001e01bc56782030de20f143a18a7506c60db41b986ff13b6267419282b10605216e36e85e90b4d09e613c8033006e4e0c2ef85cb124618bc399868b04e2216c23d84691d4e3ae431f8035006e1aec3538d9b1dd70cb416c4ea78b0e2a4c4ed8acf11ea2aac51582390de2199c321853508164cfc44388091096225422585b70e8609ec499485b8bbe161c399885b0c823a9c54989db159e23d420482390cce1854430886910623bac2388a2b14b2152493b4eeb88122aac29a927714b1) (q (ReplayFast.packedGroup 6 0xe661ef859107321b0a8afc62b04960924361849f893e1284013515d8cce16da406c66d08961d0c937880ca2931aa43588724a18b19bc2aa80b5256a4bdc14250a38dba17a439250a18c86075c12b509f8a821534716509b8dfe19d42c785df26bd3d8e7b1906180921392814c66b1feb1bc43a149818b0e162472b4329865226027cad26b2436165c92f4eeb8652047418345a78dba4a3c2d349fb823a27ea397ceeb0e5d3dee37f84e70d561ca27b4d1f30b2e47327b1c6ff09ca139c1cc83dc9dd714f429a8db08e5f36e42a48e2c8e5b1cb4352872e9cf340f4890817323d925fe283897e953b05b40b9900a943f051c0a2872893f7141427249bf8e022184185830326e204744c0c32700fd25be89a81732091240638085f3064e1c9a474d1cf21da0b048f14861808a011c185484f875a07c23f0d08720b605c47ee4443a31a455c0c890948403004c00a816283e344a48dc8171208502f605e803910b60184007806f03e2110c36f832d0fc63a8c15086b504020d64393901f0b961f843f5886106da0da448047eb917222bc1b288be8fc31fac323886104720cec3f087e7112621a4441884f12de23a4490496f91d2261c558885d8b122172474c6cf0e6d217633586f910b9218632389c5120e25bc4e485870d9e07d433586f90b6e4b0c42447eb91d222e445788bf0f53162433586f903ea08f47bd4443817a07c401c885b088623ec4ad893d0b0e18fc367823d0cde1ea475747d19106224c3f092928f5311c423d89451286101c99d4443817a07c43d4895f03e200e442d87d112422714470836d08851f4636981f1006600dc31f87d105461fac4578907053209c41b488608fd70dcc030806f001e0b6c100901f0c7e1b4c0f88033006e1faa3e8c033006e01bc3e888af12020a641388701064a3efc121838f06061ab439485830e9224723e8c37703e2110c3e847a98f5202f24afc24f06c1218611a886e8fd71f4414c8f6304e2172c11a87eb08f611c4775866f0dea27244d189a903ea101c3dc47eb8cde1bd42c387eb20821f9c3a48869153a213c42ec1f50b6d1fae3a489be8f5307c401c885b0fd6191c3d4895b127a1b3c421c85d25251ed609b92f08f530d8c01c885b0f5224844e290410fc2224c44189788f530d8c3d48907054a08e43da833a8f53075c2c383630da6191c337823712be1cdc445888310d2224c42187a910c21f842cf825d0c2a410420f847b1345257e1b187490f6a3e523b5c76b0fc11fae1b181f10072216c3f588fb12b624f431f86cf122b08f40ac889190ba0cfa3f5c36303e21f441b184428fa300e442d88af117e238482087b58fc2224c4c044438da607c401c885b006600dc14c8f6304e23efc11a84431242241c31f8e78888700e442d866f0886271455890410de21d243f58a970fde11c444e8a1b0f6715543a144438cde161c31f8443139241043a487e7153a21a423d847110c227ec94a8a1e8887172c22145b98d56133439444438de218fc2c3866f0da616e423887371116220c4348893109e21843f088910b6a18548208743088626a22dcc6d30e6e220c44987e10e923e520f8c1f10dbe0abc3f141f180c201bc0078071002201b49048201203e00dc019925d0072216c0f887d100c201bc0078201006600dc01c85b90dea1ed447d895b12be19bc11b83730b0e07d49149205204e165c12985b70f6609f23dac06100de003c1008035006600dc3da892115620dcc0fa9205204e440c12982c1243e0e1c91247b58c8e0184037800f040201b400681d702420dd415186d3006e48148b082e505861ed43e545b9806e22bc45a88e111d219bc1b986f50da618fc0fa92050b721cda3e8c03700664974030806f001e0804035800b130e24e448088b90c7e075c11b87d104ae02e41bb920504ea427a3e8c6cf0c7e1eb43dac7ef111e1cda0f8c06100de003c038801100da4824100901f0072216c38581f10072216c038806f0022003c030806d241200dc019925d0402407c1b189151242256c4708ab1046e0a8c0fa89790cde1bd44458889110621a443e88930f6a1f444488a69850a457417749798c8e249e3698736922b01c40378011001e01840369209006e00cc92e8201203e1bd40068121001601ac05c83630c7e1b3c4bc891511f6257c33781f52136249c434898d91161cda493c2370b0e00cc01c87b5109e09f42db82530b2e40a248ac6f5001601ac03080b906c600dc15181d721362454493866f131a1bfc534811520c20dfc13a915e931b1b3c31f85871ed24274449886d11221a8c3a184910a5e154c4c64f698d9e161c3558a491302224c43688910d461d0c249852f131b1504534937b1539245615186f506c600d401980370cce07d44c686ff122a04547fa90c5070205cc8a4498d8d9e18fc2c38f69213a224c43688910d461d0c248852f0aa6263284ec587107a1f0c2cd82c30b960c343934f698d9e161c35589111302224c43688910d461d0c249852f131b150448a937b12392606367863f258125e637a800b00d6018405c8363203e00dc45788b511d219bc0fa909b114a16e6151858711162224434887d109e1f442dc85b705d60f042e5859705823da2452c6cf088b18fc39b41f1806e00cc92e800d00da0184090800b00d602e4037800f040200d40148011007201c44c388a51272) (ReplayFast.packedGroup 6 0x1bfc28183cf25b54f3e32986e10e794f3631a863f199a169e2f685a6876b19541da9298a7971cdc441882b24b94f264948894a78f4cdc42f53858ca64e12987c3ad261d4f1604780b8a73b100c3944445888a334c976935ea677101c99d4445a5da11129c7c0f11ec7051409044459d22334c7b18cbb088a33049c78467196a22549ce8ca0a787124c94d444599a63d8c65d93b7088a329c1f083c5065a0cd46068cb5022204148984f639d224edc2228995132613fc7b18473256d3d8e37f8f63028a048496d93c180460f729dfc2330bf14ef624d84ef098232d440e93bba66a49da9dbccd31d224edc9cb53b9912a4cd492e47c18f821db29dbc52f19a6155c6538cc10cd21bc49daccb5220a4cdc44d93b38e860ddc5d353b182b6146a9d7d3990a354eb61b792a525514eae152833c9d233a4466353a983ae224a9d3c08f01814e96076810ca5871db43e08290a4d3190496152478e261c3c9235245a4d24912987d30f11454e8e3688736a74322549ced33511454d7e66c86ed1982199c3a28cdb26be1d0c44a928526f70d4c9bd539799764e5c6605399a5fe1cda9cbd25d266e226c9c753958c8e1cda9c9c21f042221ca9c7d1c9174d4e3608b877d0ebd4e163709298a7071bfc03c85050e5a4b64394537ba55232429bbc6590e794dc60479282a6df023c05d48698dee226444b9361103e21a426085cb09de1cb2936c1b124d94db62cc84ab102e21129b4c5250e793a46669866719a61bc42a087491d214d7e1b783531921224611e8890a6b3035c05f5357847a49ca989ccd9174e1d4c9898cdaa4d31c44934534389364d062048516a67f1d24663533b847a4cea978c21b25e14cb636d8726a63308c42fc531386b60d4c6068c9106d641040d881590fd21e240ba810519690a5e2058516852b0a5c14a807ea61f12ac982c813105d4c0e4468736a603057c9b952f98e6e102c441882b24ed4bde1ee80230241111622292ed8a9a3302902c0f1024111162229204a5d7190c2cd52e18eda1f0414952db89ca138c2508120888b2e9c66986f10cd6111466c87451d233a4466d4445974e0ddc6699029112a1d84378866b1d22111466d52d98dba17e2964c6d525870eb42cc4445996a1bfc3a486d1198e13fc39486dd088a333295cc23d0685481665d920525714b0606a80bea5732e9c1bb8cd3205232ec44a933524ba330293ec23710c549760ad8faea40b151c6605161872a0f7a8aec82f0a3143161ae835306b62c746488c0d046e056c1b582a5067e1b34753509d82764bc2775c75b0ebd3a461a9835d19224a9c58e48a3881249da449c6d721391ee633887b8910f0dac93e488584724812440c04322c121fe24092da90fb102495c487b86ce4db243cc3712189169e2c685a690ef1bdc9ab48758cde4be2439c58922b921b637f8eea8b731acc2dc48698b123a42433c65124b91126158844890cb00bc9b44855805e4dba424c665263116662c385988b6b16242da41db805e076a0eec02f03b9076601781d8875f00c41d743b180620ec2052c02b0149045e01e8116816f00ec05b41f9807e07e20fdc03f03f507de01f81f683bf00bc0ef43c980820f221e5c04107950f1e02083c6879b01041e645b78b1216da408c887102120fe443883e8f27224c3c9483b9126212240dc89310351f3644987cc8fe7219c3f947a190ce1e823f7c86710a91efe43387be8ebb21e43ae479f90f21e7a0e0c7ef03811f2e3f787ca8f5b1fbc3d647918fde1e423c5c7ef0f15208e41d8822902f20ec40b4805907620123c7c83b0f1d1e2641d878890c721a4442485990fa21ea3e2c87d0f89204e43e8812908321f442047ed8fda216242bc7ed11451fee3f687fa906f20dc42b47c1906e1f023d1c8370f451e6e41b879a8fe322043f8475b90fe1d6a3cec87f0f391a8e43b86a290bf21d435147fd90e61a8a3c9c86d0d45185643286148eeb218c30a477390be1852207c7fd081d07063c981c080bf1dd402f476d8ee6017a3afc76d00bd00263af80088ebb1d7400452ab913a1d0a32fc65f0b124cb2954c54d06de057c19e86a1067e184c34d860d0e862254416c887105a147a2cdc5870b3516762c3859c8b3f161c2cf47638c921d8a94ac045261d1f8e36f87e2a507010c9ac4f458b1e3d1213cc73104f149d602292eaa4df088497a40ab81b602aa935c58d2685497e02492ec8a170114285522984424b82912c03525b1042601a8108a43f02249694203808e080a102c04704090826023820887bf01241ef43dd80920f721edc04907b50f8602483e0840f011c10341e7806e079a1a6c733069902c601980b0815b00cc056439b8b220e6a087c035021d042e01a810a8183010c06045c98b1e172290dc0352551048e0228122824b01140924129808a04a2093c045024d02fe02180be8173010c05c40bb808602ea057c033015d02ce01980b2821b00d40864121808a0482088c035022116a62c685a88b5b16342d645c78b1e171a2e2c58f0b89170e2c785c283cb00dc0f241ed806e07b20f4c03703d107ae01b81ea877300e41dc43b780720eda1dec03907790eee01c83ba877f00e41df45ab8b1a16aa2d7c58d0b5d1cf6398873c90b7192c42d5209808e4d02903c03924e948160af92bf24e547261bb855320511d6e3ad8008a2c302e404880930c65)))) (q (q (ReplayFast.packedGroup 6 0x50fe0af8340a87b50ac0af8d0b220a33f2a1dc1d70585500e3229402a87318fc3238b80a86f056ca1ac4950a3150ce1d6859ea8631d8439b542f881619c4227542b8a32146c24a840b1b254e8e1a486c2a593111443d85271c7a056c6fd93a30a5521ee43d92c9283a50aaa16c4170c651da63b48614a8571114691836702ca0564a13c37b236d507696484450a4e14ac1a78c65283a220c938941508ce36b2a0ec97928330d445b7481190222252a09c74918dd4b2622285270a564b240ad87451bf24e8e24a94130a314b262958527088a056ca0e92c9266e146c28c86050c16125495a8c51112a1d8449352c9888a21ec293852b02b65074446889b282a4ad43008667124e506462192c927455076a09851927ea505e27f941ea8274cdc44d8467282d4fbe15593e982be4fba4cac6dd13294b269f492c8a763183c28b525d810e009a43dc445276221ec71e8e2124ba4cdc44d92b5277319bc5fe487ba762149c2b8844510f63804a0e942718ca0a8c369942b28261bd4a1493b90dfa38daa15c889112e249c30092b4a853199ca0088972569509ea12832d1c6e1cb433385cb256a22649b0885d17cd21ee9d885270ae221ec22253d78dba4f5aa11c6d30da23142a0ccc79279237ca43dc3752832056c3a2887b284650946a088331c3d509637e940ca8474fe495f92a91a32308424d8faf0da6501243dc6f510f6126c70c8d190cce4eb243dc519266e226c95a860d0cce21ec69d54218cde2feaa0cc34f2747056c9fa8519266e223444d92b50c02249c9d18c50a763149c2b884450aae4ec471e8dad282a225c44a87c50ec250629dcd40110e238dc2c393b91c615066a0c8ddaa83f1bfca065419a83250763a28e3aa8331b4437f940d18ca0a8c0828737058a18fc1868e310dba1ca29d8c5270aae11149d894191b85506e95f92a8a833056c205851b266e226ca0a53b18a4e155c2b8844528321a4c24a941b266e364c20593b0a837223444d92b50c021cdaa0cc44527ba20bc99b889b283250543a28dc0a8331bfca0686f5256a50543048c4305461b4c4385417a56a50543378bd0a82b19b495a53b98dba4ee2a09c4931bb5504632287368987045427984c2a7f30aac9fc540f8c8a4e62a05c6d32816217aa06c6df065a1ca2a05c6030e6d502608a83c5098d501e0a08120a673057c43d85190c1a4ce29e4c4950dea0a8c36c94050a2e182c30793c92569501637a882f266e21c444d86092569500e3238b40a803162437c88709c9f1d143a48e4ea4fb19c493e4281816a19c414053ff8d8e1b446fc53fd8f26220a9fdc07d00f214529fcc2a318414fde30893c6a7eb126c24a8dcea69b045437d934ca7e7102c05a867108954fc6155833ca7df4afc19e53ed828e049a351c7cb0d45156e208855aa7d7089410353e380ea01e40dd43c387860a4a9dec073091d4ece0ac833ca2fb0d1c0b250bba2fa061485d5397828604829bdc6570b5d4c4e1528340a5db124c25550c5855e1b0a666c08b25a1141e0a7807e888b4bb42838445262633049bd8cdb0db61b8466c8cb5199a1bac2c38495218a2e9a9bdc74519b24dec65393e927654dee65a86dd199a18fc36292f88a0f4bb49bd850719b633049da8ca1272e32d2283c74519b2141c66049958dfa4f8a283c44526f64c4c4ca8ca7259232ec65a86f30cee1bf49de8ccd08ce328445184c1106213bc7738506a5931bf427f83d90e520cd496d4995996a441441893371dce223428384ff19761bcc9de8ccd0c7e4e8a283c6fd0a0e26544c987250e524b2495b847d194105de3c48176a7d319dc35586a507b2170c38f84e2a5931774964864119994ee62ee8724a6f7331c65a874919b615049bd535f8d864cfe1cb83b6a6274d7c99f852f2626331c2ab8cc1276732ec9f486f327724eca9f4c66f174d4c4e3a48cdb0db64c4a9f3c6d910e14d269a484c2a593172c2ee92c919994f962e58724a7c3056c936533f888a4d7c99f8cdb27c232d2260c3ad0c821b5424984ab102a203c773881b0b3213042e583c10b854f86297937aa72f4e5c451537b99824dec24a93e0a7c717742e353e18fd2056c9efd3370a314cfe99f874519b214bc660855719761bcc65a93bd199a18fc368849b0e6e220c41593dd82b614629dec6fd093617742e393d70e4a0f0440e93bd0ec218149d153d5836204140ba45c78b86171c30b926b27a94f6e36d86fd0bba194c99685a906ba0d6c19993d9838e07929ebc6fd0bba1c9439384ef066613041e085c30b8e185c9ead2f5038616a29e9c39507b54f461d684ab0842200c40a535fa6be158a9dac52126ed141e28385e50e494d7e6608ca70a5e4ed49af8cd8a76b19b437593b4a6bf329c660840b0a5e4d7c36286db0dba32d466d8ccd24ee18fc9cc53cd842a4b0a9dbd36b25514d7e222855f09fe1c0c39285dd199a3304653852f26be336c65a9105272f20d49b1937aa6bf329c205852f0c7e1b3c65a939924ed4c0e11392f49d23072c97a4cd381e249d2222ccc10a9a334c9af844519823a449db8cd327a24e5a748ccd3194e3a4466c86ed0a9619a49da4e918816152c66986691d2232ec37b83c509364974418882f266e202c40f889b089e131c0ce87429d233a4422285070a964edc03d86ff25b632d41fb87250d8a1b6c8828cdb266e4f3498153d180f6) (ReplayFast.packedGroup 6 0xe03a825300ae01742ca85a105f6107405287790f32076c0de8005000e06fc8e9847d292a47ac00083e31e523cac001850d22a21334a5442fb85f60e4606b908e85f70f8c2ca83b7072e0e4401280230b4201d4a4a91eb00023ca479594a322a252940df91d3295252b428884d70d860bec97a54ad89fe1c6409282fb0d8552a6286851509ae177436182fb04095296129949523d6000402d8051009601741f181db0f2a1e5c3ad87d70216439c8f680ff0afa1454385872306364772a51c59504a60174a5181db0f2a0004028804b07c60edc011839102161d6c07390e6a94701d4a4a91eb037a001400381bf23a6000c2bb94a2800752548f5800100b601741f1850d0a2a12d438587230bba000c8ee82050faa0b6c18c54a3833e47baa4fc42f076d52561f591e707ce47a41ca83e307c352ac1db43cd811202b2057c09502c5000600091eb07d6479c1f391e9072a0f8c1db800123d60faca564001a96200040a39151015e52540a9807307c6527c21b91ec83bf0b940df81fa800305340a39151015e525422094a321ce039c0a991dd00e601e41f183e123d20f948f394a5076e0efca4480250b2a472c160839103be000425f91ef0aee13ac2f4848e80031fd400080030b620f320efd01500ba0f8c3ca81df23da094c2be91d70d16123a001c05b00a2012c3be875b022e06fc16d94a88003016c02e8001000607743ca87f50efa0f3408b85b105b60b94a54c20523a552961f091e907ca52b2a4ad2df07c31154a5440afa9460f8c05791e707da0f948f891e907c252940399495091a52c62be91eca92b11eca4a54a582a601cc9678488815f528c0a690e702a6477403983e327a64b7ca5584890cf61a2ca4491d723960b0405754a382a601cc1f18501294a528c24354af872a0edaa52d4a5295b479ca55c42f23d952a622b91ef294f067c84754a58a0214140a9807300f20f8c1f683e523e247a4a5292cf091952961ec84690bf9528e1f1949f29430f8c8f892df07da0f4c1db91e6a93f123c967c68b071d02be1f183bf076e165400f92cf049e094c0579014a59f015c02e81df259e0a4a05bc081016d52768f7857d085e479c1f291e908ae423ca4e81472935527684791ef07c6527428645138afa123403980d701c6423c8f78513293b1354a4dc19f22a1144e28994998e460e3aa4bc3eb23d615f41f291e907c6133c22a9497253e1232a4bc3e523d20f8c22a83eb23d6133c1f0857d07da47c4a4ac5df09d5524e08690e6a923021c06880baa91f1afc3588306a91b022c06e80aca8df105ca37548b8e020c0a9a8c03926a152262d283be8947128c36154879f663d942d98fc4a90b1db441b85d8a907127c273516187e24582133c26703cd4aee1b5823d25764b1c19f548183ea21e2a3fc73305624a5aa3ec14d022151ee0a8850d00ee06eaa3cc0a302f5073e15381cf05914f0e27893c2a8ef036405954758286049aa39c0d3017d51c633b81ff0b9151be33b8632a8d302240b1541d811e058a363c0d101650a0e1a982831c7a507429385710d8e222c44192fb24e251a470086f317ce51b61bb946b8cde1d0aa34c5570e0e36b45f3866d06a22dbc1bb80b5046e0a143a281ef089238eaa1cc191211d364e3e282c490f7041416246c79c7a21ec6c983511c761b1ca1c44c38926130aa33c6d1272950ce3209432a8cb10242135463820a12c2a30c82b0f05517e6378e4303ae2de2a21c701288551760788122a8b70a8c1765459846e0a02a2bc1cd05954f9627793e4a8871b7ca2153d5839a4bae1ce85ae85070a0c1a993d50a424bac0ad88350f164d8c1ae835b25522cbc6108d0b19da028ca28c10502f14f561a993d502b6146428d8699092a182c9d68d0aa7ab0d4c41a93630f16056c1ad92a91a5a342c9ea8c20a87b028c213542b8cee1c0c1ec85c2a593075c36b859a85070a0c96453b98c260d0a975d2eb28794bce3a48de4a593149c96492eb8aae4fd49ee52c982b650aa141c28325d6149c2b88557259220d49b19337111a4bcc44d94511a8638841b786f327721d0aa28c83526c6515a979c701064a1ca436286dd25e64aa46a154238d361d0a9ffc7491a594bae9648351266e2234417881310623b9c29385710aae0d3c9ff8b8d1c4231f424d92eb1cc637ec1a78c7d0d9a13cc94d52eb8e020c94394872d0d8a1b742e58e5903ae4baa9ffcd9306a24ffa6c9c3510e020c94a068d9285074b242af85630ae215d414194231a8651445fe5423906a4d8ca119457a5521d146a054238e0e4cdc446883526c60c94a0f872928461b74979c7370c7e4aa469a4283a5921c1c99b888d05064bcc1bb8bfca5e70d4497993ffa7fe50e639b86470e8a2e2a979c707064a507c6c9c72928461b74a1c873685074cdc44d888d0506364c34a869b0e6e18043a1428386f24cdc44d883125f6370c33687430dd6398c224832503de0e3c5fe8287016a0a0a6c9d45725e6364aa2bd33711362234979866d0e8a1d0c6fc868f064a1cdc394863f0dba37b2979d337111a20bc3e288130da2125439b86350c8e0d3c1a892f3287204143a282c909622e2c0e6839d28ab1b742d7545382be0cf2a28c83526c64d5aa27c3250db61ca2a26c6ed10e14d5e1b59356a8970acc101544986d6511e11e928ca88b181c1a05443863e1ca2a20c6070e6d)) (q (ReplayFast.packedGroup 6 0x37d2a7fc0eb021d3ee62c685931f713926a7e8e410ba63922a7ec5cf0ba2390aa7dd29d0f8553e600d80aca9ef165c79654f5819e4b82a79c041007a3bc2a78c6b10d7a163c2c884e909ce11541ee54efa9de1c3c3888f8ea9df3e5c3898fc4a9db0d04309851ca9d716342c9822d03d153a698284aea6db19041d6936ca9cf116ca4854e58b1a16441dd476d906e1db2a71c58f0b22133c1ef54e185ca3b82a6fcf551db60b047cb54dd82960442a6dc3f901ba10cc24754d9912a4a1419e54d78b1a163c03480670bf1535674081731da5534e7a085971f151f063e0828ca9a3037424352cb8d621aa420092ca9f7308ac0f442a78dae165c161423b9f723f0425d8efa83e7088c10141c1847607cc0e882a70381533e2c6858f299b01ec03c85f8a9971aa439e54c9906a4d8c19e54c78816146aa62c0e309191dc63b884f6a98703bca5d8657253153060a384d5024952fe1ca83ba8fe713dc1d884e18fe6209a26dc4db09c21b0aa5ec225040952ee0e181e4a9730ac43828304a607172498185c2a96f16bc1169298a96b053408454b3a12e45640ce91eea963034c9e254af8d121a0c31954ad8936147aa55d2b700fe17cc39654a9875a4b7aa07c70106094d0ea079342a94f120c2bb8481256e1cb243bc58910ed52960a18122a9470f64a15949b09da172494a82272943008497a549f822a4562a4ec145024d526e1ec870309c552662ef8d9aa92f080c1815495855a1c1c1825493a67a1e92a44c8630ff9513e380944ea6a33b9c41852df8b321084947c80510894a2e1df83fd251d49fe11681eca4d7177439551f1861a13bc39451e9855a1b0a8bcc23906753e6e93581c325e93a461ba928a90ab17342cc47d98e020c7c9744799a4fe392238cc5e71d22172217cc799028e048c94a84cd05f21c623ddc5f3017a01fa3ccc0f301ea1c623cac0e11f011c6638f87190d851e06010801b0236520a3bcc1250eef03d407986c28b47021c06880b88b43007406980b88a27052408544518802123c21cc6850d0218ca216c6e50b5d0f863fd8780874303f416084a905b231321cfc041007a45e2184c0e3091d0c0606e848c85f708c439642f58b9a386a147c7230bf90766156948a837b10b421c863280070c2435a83008003000c8eb80e30006475ca4a91eb00020f8c0de91e707da0f948f891e904621a2c96a803303b20bd424692d708a2527421f865d053d07660de91e707da47c400191d70d1652548f583e32962123a0ded1ed292a47ac00083e30afa10bc1df850d0a2a123c24385e92941020e21980dd003e02b2001c3e30006405404181bd23d20f948f3843301ba0a1c00083b700320bec9a841bd80064054a4a91eb051e133c26a91ef22a207640de4391a6c21ff20dec003202a020c000803303790a3e001901501060a1ca4a91eb00020f8ca4c851083b30344a5341bda5aa08cc143838e81070f8c8f892df07da479c21994ae80070f8c00191f125be0fb48f3839507c1000e00191cb07c6020c8f394ab2911020e00191cb045a00dc143949523d600041f291e925aa035c847949907ca47a4a4a91eb00020f8c041851081cb03dc36140a581ae115c05d4083a92a47ac26784d5293647ba040c57d0a19012e2d181e88007000404090e70a26094c02e81bd00060204873828f044e474c0df85a1057a07643cd83a10722479c02b80510096020c052839f0752002407294a48b4300040884513821603ac8c343a18722479c0de825300060204873828f044e474c0df800100a2012c02e87790eee1e6442a81db057a0e8408680e501d61d6c0419186872306f412980030102439c147822723a606fc000805700ba0f8c0858111004603ac15e83b7230e076420e80830f320e42147c03500020f8c03f8015021502060de800300020f8c8f6808123ce3e6c147807f0032527a147d49523d600041f1857d085e14542f9848e810347b40de8003050e52548f5800107c60f94a4b91e90afa020484784570a260a3c96a82fb84660e3a147c01107ba177c28a4081800606f48f682fb23a606fc129805700a2012c02e808104ea0a3c42a81db01fe0e841d4875d07231de405242fba92a47ac00083e3008e089c03f80111f360f94a4b91e923de16fc1ef83dd09aa115ca53915085eb5254a5891ea837b4b7c8f883ed23ce0e540e6949523d600041f183bb076e19542d486dd0a22145426a84cf08ce45448f7819f26b2423a001c1cd292a47ac00083e3000647c496f83ed23ce0e541dd83b70caa11f42d486dd0a29000e17a90e70006479c06b908f01020f948f4807504a652548f5800100ae0f8c0de83a9014a1de43bb879905f60014073885522a20b0426a91dd0e4614420dec00323ce035c847808104a6015c028804b00ba06f40ed83910f2a1e64072875b0ef20e7c05241bd8006479c1f291e900ea06f2147c3e523d252548f5805700ba0f8c3ca87970ef61eec05b828f088219ec8f694970a250e46129805700ba076c3cc8779014a0e7ca5242f581ae0bd484742fb87ca47a4028804b07421d6c0dec1bd037e474c2df820285eb000408580e901d645440c891868007000c040839080b703ac085400785ea0bc436140038006094ca4a91eb0002016c02b805d07c60eec1df8023083a02943bc87d908fa1454385872323ba0c6c15e82c12925) (q (ReplayFast.packedGroup 6 0x5782af1c6ff09cd5786204851cabbf022c05640db81b602ca0f0c1e1004d5736a5b95cd076d4cbe00f932eabbb008c08755db8dba17744ca85a90b5a0fc41ca8655076d57668ec910f02da4692aebd119235605c481a55d580920f5c01355d381ba55a2ae8c4950a39573e15b95bb06995736a5b807d07fa07942d455cb8c7a096aa5bc5af296e079230ac4090c2a218c9b1883110f9572699b851aab8f022405855c58e8a1d1c6fc55c39ab6028c5ae476988161da4140550b847a19aca8555c19a1605746ed55bf846e4282adec6410b0e075c11b933d0f4a4a1a7e9cfd3203d069e3378555016a069c3a155bb803a00840b153af88124ebaa49c28b046e524c12d483f8c6e173441f95b69ee712047b955b98a9a376aadbc5cd10b956d615293b2a2f30a948bc55998dae1f9c3f28ee70f8a166c38882c2aa1b174ca8647bb8be21eeaa37c58f28dd4e6e2c4939a875f0fac1d747198d6a1c628afc73322bd0e660248398a6171024985522f8caa48baab7c13f2b314bb636892eca75b154cab74e918aa63a423c0c06d0f01130e37d84c2a673153499c530f8a9a4eb2923c6d5261d49169239244a70701ec9c155b1855656c23e7c0450f9d0f261f683c88383161c0e0428f84660a3a141c52f050556ce3a38e4e809708b402555478282551aa9ac5772a69555e1199556aa77160ca9d41d9863e076243bc66910ed51c63829470816f031405b42678452099a9c9c6f12725500e31c9402a82b1554a0a48738de221ca224c701089154c60439530a97f052402d53d387e252fa30dc3f127a509e630d8278a4df070c937525f87e2497a914c037245156c611c8369067556be0c28189216156b63f493370a3956ae24d8dc8a7e7152c9f955a9a53a0ceaad3c15d0a3556962a4851aa45f176c2179298876b181430383b516aa191c324863d1bd2354c6f2835b06a637546258d05054a05741a087e9266e146c2a485b788d236321dac35d1bd218e46f286451aa656946f087451bce17a436e8d9b08d232bc6c683511a0a0da437a844106ba37a431c8de50c8a354cad28de10b6e180430387451bce4c4480f85e90dba216c3f393631bc60ed492f92fb113a10bc5eb874303ea0a14223922eab4b190c31f8b5506ba37a2ad1d36b06813e6e99887428b6f3e6c6f485b71bc2190cab345b79f3637a41ae8f9b1bd21b840f786010c6a181c5aa863d1bca0d6c1a98c4b2976375468282a50b5205742e585db0682378c3f386f126c216daab3c35d16a93e6e31f8de10c7237947cd8caf2ace56862f486dd1b353e6e31f8de10c72379431a82db06ea56846f385e90dba3e6cacb55a1995e07bc30387451bd20d6c62582a32b420d4c19d8d04ab431bd43f28f5305d60c4c3a28c4b06b637a29bfc7050b91113e05a867106ee15543a1889925f6202c1428613089d08be117937eab3f08a40f2559d88021a2c11885feab37037405955998e2a0c62acbc6dd0b51565606b845b26dd564e06d9568ab2303549e2558f81c206eaac6c0dd086e0f32ac5c15103751e560a88794ab13116c9ac52b384624aca04ac097012a18caac3c0e304621a2c14f558581c2123aac1c6750822193c31952c58c8a102421047cf82864b12270c2ab0f9e0bba1d7c4e1075d431639990c4ab03101c210557f8db64ed29fec92705464ff2abec6ab0d661ca2abdc4e50dfe16e427155798b22163c35e86b109c655de1f983dcaaeb0d2c31955738e963942ab8d46d17e955be7488791113a4ad2ab6c5df0e59559615883792ac9069eab681a690ab18dc42a556d8f1e226a974c31d25d155ae06c956981124b42ab3c7451bcd55961928304aac74d3c41384f8aac301f403c850c98bb192c2d440f98e2a0b0462e40e581f20392aafc1bf03ed55760de80acaab71104a4854fda9fa1e623fdc7fb00bd543e06e950e8183116c06055598d0a17fa3f9c01b01711df63be811687c3045c1f083ca80bb006c968405980ba01643f944e189c213daaabc1530e460cdaaaac3fd0775554e06c92d0aaa30e541f883b6aa9f08cc03f554d8c3a118aaa5c5e90c961a32aa4c7770245034604380d10159551e0748122aa8b025c0b0552181d65482aa1c00d002a01faaa0c00b002601faa9fc0ed021554f603980770a2954ee1ff80e1090d4b9e08692e701d954e637f86fd07bd023616992248117022c0468632aa6f134ca99553587fe051c269850ca9770884a5d43c9872616cc1e45533828e5172a98c0d125a154be01980d900fd54b61f28393078e54ae1d787f10fed0e5e1cb83bc9eab08447aa55298aea06eaa93c7a303f503d626c80f5024554960789294aa47007c05d5521829a042aa8fc45f07b54a7e03b929eaa3b080c00e80b883bb08340df81dc845708cc11585a8a567038c959551b80620fac9a7551989763bfa41fc59b107e212a994c08f26513e8e7d185691f39545e76081391e6154362e88dea9eab0b7c18b4923aa1a248c7aa4ecf827a04d47675515a69e1c543ed831aaa27053428a42f58b1a163c70f82f51c2954460a080e90215543e21b80acaa1b08641098f3c836706cca7a4fb98026018c05642d585aa3ee2a71c3f529c53b36796816d1e193af676684bb1d79542e43187e7068154262548ed89d933b242548f98aa0f05240885505867a540e0ba95018f121fa26facdef0b9a) (ReplayFast.packedGroup 6 0x5b6436586ef0fce1f943f48803224a1f1499b875d2db64dccb098c26adb72bfc61e8c2d0472028c3249287080e4f5421356cd86d25b343f293f12b624c440ae823d15d55b3636586ef0f8a1d74b664c4186d23104b6cc15927e131069e786cb0dde0aac3f287c50eba31042c38871092a536461e4c4198c24dcc62056cd86d20aacb6c8871092a2bfc63096cd18595b662c3861118c210b461856d58cda153c3a1475d8d960aac3ae46258cde5b5230ec61d0c4a1a320bbc1770fd15b5e03a8073066d5b563368bd2872316241c8885cac3f161c1d6961ea8b30a2ca2c412582820492b69c237051657eaa2dc31328b5078632586e503c1572e11e80a305160cec3b595caada356c411c96cf814619243f38803224a4a1c0e685af073a10a2b66d5b11c4e1f9ab65c23d10dd096611b828b04b15b2694e95b4ad435a8469456c1802a5b02b63c0f302515b16328868cad1f19ccb4756c38e8a2ab2b41d46702b65a0c44144f38d9613cab60c065021955ce039829ea80b1534a0285189c9f393cab94d939b26249ab5fc14f0375364e6c988888b8f4a64aa885c68d47162435156bd820a5a92b5dc1f50fca3d4c17556b9a45e1492b5bc8970e855ad60108160a6e70da4155854926e55abe08287932d5d5ace1ba8c8a8987154c26153b19112220c438882b27615ac69528342a8834a143b094410675520611b9480ad1f192cb474e4f8e161d447274f87870e3e1ab46c23d2d195abe3e182c4abef101cafb5373892a19b43a1964911291d76189887a8b3715341b382ab092a057c2cd851f0c26183c753928c8b370d9c155815f2b5909563ae83530b3615349b986eb0b3650dc99b889b2d5d0946128825510c55abea368bb6ad5b153428c56a78c861dd29b9c59b02ba5a9c24a875d0dd61c341ae8b0104724dcab55c14903754dce1b7854d261e182c9b9566b838659aab54c2a505915a9e1ad875cad4b075c96496a39eae0b222cdc74b0b355a86594876319cd5366336815906de1554a6c8742a9f70a9411c81d7068253ec1644e2781460eb43218e26a5d70dbc8bc4e27900610a22cdc75d0b360d4c68e459b8eba38a4326835b18be041497586cb0b360d745b4459b854a08e432181d705921f1c77391250b365a1c85085cb1c4e0a1c7db569d81465a72b4fc0a3020a5a760ac92932a0354040bc52eb8eba0d6c1a98d1d1c52389462f864d0dc204145f182a50d960db482087e510261f1416282c90e26073497584b2812b02540b04cc58f263312b4dc54d274251b2b4cc6432d255a5e4178516ad2b12bc9828516ad270a948bc81d72b315a4694e883caae30ab418e83028ebb1d14375909f0eba4cdc44d9570ad1f176c346568d8ce2101c99e5639881658e2b45c4af2c4e0b12386c495020a1b2c152815d0e1a1474309860f1d4e0d023aece2d213e50da207c75d081d5a2640984aead0f173c96453478cce4d1ab42c5d31c811c3615286cb105e20d499b88130f8a4d8c25782c506821c34308885ead0720aca1a5681a53a50faa85c5892a1559fe06980baacfb088c14f561985665862b3dc64d0e794d769ae929083c30ff40f056798d420ceab3bc3d90e0619dc98156758a9a4e82b39c7631c4959c62ed942aacdf154c6ff566da66e228ab24d2852c913d163828f44acd708841015669820a02d48285667a6620a5ab32c15b266250d26d3c5550a9a369ab31c549187d59861fb84e4acbf1aac27652bb82b24aeab24d6491251597685a9171030a47b21dfc3f9077d57fe04a95feabab575498143fb87f60efa1fec039006e16ba0f0c1e107f9596e0698880acb314cc8825247892a491ab2bc4072c3513ce24984f2acab070c13856538b1219a42058862aca3047c25080faa89b1624a26564f8f96223ab26c6b90d7a560a26dc049093e136c07d563785561b44b1b564b82ba1472b24c6110d3e0ceab1bc4932c6d591e0918304ac8b1b74a5b564382e2406a7cec3ad2b013b267648f9cac830facab1563f8dfa170ab1ec6ad0d6a1caab1dc19121794cee3228671267558e63388862ac6f1bec9575635808e01242e4563380fa080ab18c54b220958be2048424909307d4424562d85620d32b15c02d006212c2af9c15f2be558062c49600ac5301cca7c40ed81da043a7c9c023004a3e4ab13c8170f9158961d684090c76200c2105623895247e2b10d28f28c9587e255961d902e217ab0dc5890cd2218a1d9c025076652dab0cc2b5004d585e3098340ac2b02240b4561382ba5792a76c82b253a53b2b08c01b0215583e3c58174ac1b01ec03c85fea8c35794a308178ac171e243d55609873a12c2b03d5ad0fca581628e860f10e146ae8d594ff2231580e24a815d2b5a5792b00c6f710e100263cd800889e713cc25755ad905e20d443893630c220d0a98ac3fb076d49ce2049314a403480484c819f22b510b624a815f081256b493943fd885a0ff42d4416b803e05aa1fec3fd076d05ae011816aabff03940b555fd8e063d12afdc0a30c92096a98ad3152bc957e688591a302e240b2afbc64910c545568aa819f212556be84a9157033e47f28b6d16d23c6453c0cf908ca2db56bc8b6818d20cd57d686190ed033e4142af9c4950a96102c28f55f1831a4192af7ce632bdb39642e78e5eabd7174c73055e9a21e46940b89030abcf16243c955e5892a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c3718e5b1be2310437186e50dbe396c0d4874b08e239620d4c6e30dca36f45fb86e50dbe1b8c72d86eb069e34e41b7866d0aaa1d0c44d878f02b20bb466886ad0d4a02d443a81a903de044c18e830699d71d2c72c4c8f8a8a3e6c7d74c1f9bda37e42e78df2977754346fa4b2d8ba2173472d49cb9a72491c67849c98ba634fc59685d31a7e307c68489c91a2e272c69985d31a7e1b443a28d3d2dd256842388c8f19f60dd4b1b9431112927264e58d331392174c69f96e50e8a34f437f90a29397174c69f8d210ba634fc3a48d2b139615542388cfa9397174c69f863f1a121b4439b89cb191e1bd45dd49cb8ba634fc19287491a5618fc6848d3b0e5a11ecac085cb19d6272c4004d3b8ba634fc3a48d2b1a121b4427f8d170de61cdc5ddcbbb110649c4a3649c98ba634fc4e48d218e8a34f24e4c5d31a7e272460fc7491a55272e42092689393174c69f8b2d1a42307ca0b8d171392154cb7849c99a42307c19689c91396529c2bd85770d160e3ca21837a9a43174c69f8d211a765ba4493888b10065606684847108f633ec67596ef2b015ba62e98d3f0c8a5c02690c5d30e8e34fa596c7471a75174eb7d835b183e174c69e86db2dd21cf22e9cb2d1a765bec9e78d330e16174c2fa8d2102ca056c8e34b2dadf60d6c60f96ff1a564f3c6998d0906ba2cb43b1970188f633aab7fc35b183e5becb74873d0db61d3469e56e9adf64f3c6998d090cb2196cb7456fb9a125bec6958d212dea20d43c5815b036205d4082835b183d5bf64518831100610241d6864108415bee2908ceb2df634823b6c76d0bad5bee0ad8d0906b60d7460f8b2d020a5be60519460adef2264892825cadeb14dca1b536787ea0f7a2d3c64b0bd2552c85185a726ce1c9ab79c01b0245553e200954eade334840b2815b23895bbe1ce83ad10b634cab76c64901464c2ab75c3250e021ca2b74cb2d0ec633aaa74d659020a1254a7456e783ae0b22494c2a30db224a2b72c4ff1a7a5b9c67585212dc95b9e27f8d3d1a123484375969b17755b963a28d3eadc7088cb70c1c925e95b7e13294baadbb49349e9924aadb7049c09086ff0eed5b6632696d58db61cf2b68c721099a1b0ab5dc2692b255ae60a4810885730ae41a654c7a4d20eb4b1052a38146192495142978936150c14b453382ba14cca6356938812218ab43d32129761712b33c6432d0d0ece32a83b2ab9f0924ae7556f843e55ba3c0c0650f0158de37996d4a8671b54a1953478de24d1a934c6d524d14b2632192c8851f100c14743a1861a0e829fec6d327f94b7e20492de9eef190c96481d71eed581e327868c9f3b19047ce496f92de47f2b02c2ab2d763e32accc3ff090d180e24a93b10e6e180c3028871105e49daa26c7c3253a4ecaa1ec3672c6d50b6417883510e24d8c308834087fb194c1fe45ab8bb616aa9f8c76b250d4ece155836727654ee63f283409f1b0aac7c653a18e065662936cddb0a6a37927c3ce510a6a38f21cac39507712d1e9429335168d364633695f69b1f19d4a1642ef807e00f41774b47a772147a42cc66f047a218a3aed3d5250d1c5e11c863d10c5076e0ac926c801300240ed4709a7421d0a377d6cd0a92599a176c74d05d91b262a98e048b6f4d8c44e87e9266e126c2a287430c16147a176c2ed0eba1d146f4874b1bf61d7417686ef055611c4a6c8d9685db1d2c3a6875d06ba0d6c17686c50d921b342db873b18964ed46268afb2da230a22dbd3cf0e7a193463a42ed86ba1d2c3a6875d05da37943ae874d06ba0d6c1768c4b06d21bbc6ea8b55076a56c4b4993631bc222749e796cd0b6e1492176c35b0e961d741768c5106261d2c3ae82ab16b6376cad887e70fca4fc440187c51bda0b0c3708653039a4ed42d78d59073a17ae204864928790bb63ae83690dde0aac1768b5302ba0cf49b1889d2d9a11c45a342ed8dde1d747c3944d06261934248835b0e620da438582ab06720b6cad887e526c64fc43e28f5310b2227416182ed039a044cb0296cd1b1e163437085a90b5e4ed42e585db0bd6554438b83b709de008c01282bb0d861c24272852f0aae1d0c3338d909b1f11c46c756058c9a375c37093b52da23542a26c35b06d22becad89363113a11c4b024f87ac0e1d743a6835b1f0e312c37782ab06d24ab43a6875d16aa56c4b4987e51bc2513437093cf2d72378a7c3cf872c0d57860ae95e0ac0f1bbc15583690e961d7419c8b5b2b82376cb0395b09f0f11c415583690dde592444a835b0eba58147c396cd168e5b64ad84f8786261bbc1558369255a1d745a995b12d261f946eb8871289a3e1cb478dd8ac0b30ecb668c489f0f0dfc7c34d8f8eba0aac5a38d8f27e256c2accc3d909d94fc60eb86432b311d763ae8c418e9a09523aec6cb0e8a0da437782ab18821d74b02835926e612549f896d982ba581ab02c75d18821d1437796050e961c3463e56058e8a4dce3a58e3c8ebb31043ae83590dde1b2c3a293f108e24dca9f8c36927e256c40ae8b72a6e70aac3f287e9266e581415594d91b611d76620874506d211c4b6c87e50fd21f1499b875d18d257cc6224c4186ba0d6c6209372ad9b19b42a48742a6e71b2c37782ab26e61f943f487c5266e1d743a58c652c0b12540ae9604a6e70da49f895b102ba1d2c5b74c4188e20d741ad864d06d2310439c85212d9a) (ReplayFast.packedGroup 6 0x24fcb80c6d929d15bfe3a789d0adf711042bb855ea6ef1b6c9bb451180ca01a4288563f8bbe58fab78c1530a195bbe022804909d94b6696c872cadcf0414b7356e98aa615546d056e590ba2722b53d4170e8a2e2ab02c55519f9501e1d6960485671c1c15986c2a7cf1d345c552b986de51b494492b8881b103428f41a786ee069a963c0e9280d2ea61ba8377175105de05181772521213610d884c9cc74b1c0d24e3b861a58826fcc2a528a535060a2945c8f6b225494288970f8a22648928ee70c8608e415286d703ae4b249888257058634cc164859f07da08743da4b8b971635049f38e3b1bf212542a693b70a312e2e6fc8e3b0a9a0d445c5968306a6398ab3ac4090a3536de3358db6a88b51144935621892a1b64b575605820a44a2ae2d3352b492d1e0bf90b68b6f1d245bd43438a8a126c2db8b47068622540b353e782b638ea715c2a5020a387ea8083409bcf387c44c4d2f87e60f7a37bc2a50da621ba334c6f70cd12dee5bd8e2a97e71be4b024b7b9bce2fcc99b8b7b1a5e057c2a69434a62712549f352af82ba4c4a214c69d0d221a5c34f92ae884710a43028422ab67163c2c685faab031914b174f6b9dce4b22725c58704725a9a5f9cbf311361fa45bd8d2f0cde0db47158f6b1c964ae27b5c69b1e99394e37985530e85392e5bd815d1a5d383620587749b6f0d947c681f51ed609f2638c22d03cd2dee5bd888324e231c25bdc3531ca60d44ae28b7a98e32fccac08c711c9658848144c7197e619bcb3a8e0d06a6394cad9835116f608dc323834f18e25604715892711163b9cb728db7285659c42e592c91c895b96b6686972c7159d6ac086f30e8615147155665856e09241a656218a9a38aaafec7c505954c5e41592710a36146430586990e8519a63349316ab8b519c6f355a588165692ac0c37717e5543636c94a3820a0b22a4dc645124d51c60448026a87f1a8434c836d254a4ae23d9c36f0f6550ce0d48037006a0b62a18ccdb05da350aa17c15f287e1a8428c5423a8921a8428f53038ce64c0a43ac0b52c62152c43a45c38b0e170aa10c15906d608f419f4915846e056448a535d82b20d029a1c34f02c949f634680e3090d352629c8d1a8dc7172c6ba45c988e235220d4c1a90a9a06a42e486e30e8a1d2c84f8e3d0aaa11c46d84f9b8c82028ca634dc19a0a0bb46574d3d8a9a154c6e34d3384ba033412b44f599fe0bb4654442189ea09520d4c5c90dc6108469e874b03520d3c6a141a98b9234f42108d331b8209541a781a89cbb0ddc37741a98b9206a4371847b19e2349c719c8a3248e20c43878e1f9dce49a22e1c64324f9113e33995fd0b8607bc2274df58cda19bc5d744218b921d141b78e1f0b921bac0ac8e330e86183419f87e71006172437587430c1618043a58d331b8209540d486e3084237d423d8bca88430eb42104e339c3e225494292930dc60d645794e1f8b921bac337823d06da1d0c44a92850dc937d62e486eb0dc651b45fe4dc18b921d141a785c90dd61b8c687835916be4a9c3378bdc9b0b1d2c6fd4d3d8e8a172269dc6610cde2f6a699c74d0b91345e92a818b217917fe2af9254889f0f0422745c98bfe1d242e4498d836205ea48ac36b067d210e29b96fc8dbf519c713888a8b93210c2e486df122a26342348db6931b1b7c421891517e61b7c68b884306b2245436285ff035218fc2aa8b7b0cda0d3c697823906da1d0c34d886e922b11ec2e44843835217fc31f86df0d8a24541a783591a1a210c5ae4915835217fc31f86c5122a2632695cba906d22efa48ac1a9122a389c1ac86df15e20ddc69981a91a5617fa699c34f166124560d485ff0dbe1b141a78cef0c7e0dbc48a8bc89a2f22543b081a90bfe18fc36287368bff1b7c3718bff0bfe0db468b4cd98dea1d0a2ffc6e30dbe345c37186df0bfe2ffc6fe8e3f02b21534a1a8835266e4d8c44d928d0d3651b25fdc66d080e218c3f3889928460cea443c3ad2c4250ca2ffc6df0dc6345c37186df0bfd1b960ac833e8b931b7c37286e30b9238fa42cc2ab1d4e4c42372c7470dbe2fec69981a90c7e1b1468445c98dbe1724ad985c90dbe1b8c731874f1ca5172636f86e52b8a1b9436f85c910b21d1c66c48598dca1d1c36f8bfb0cde1534b3292b48dcb1b8c36f88590b92337437a86e508ce3622372cbff2d3637f22e4c6df0dc634f43728dfd069e35142e48dc11cc1172636f86e50dc621641a78d451a7a17245ff8e230de615141b68743112a4a1499a88868dcb1d1c69d45c98cee1b9436f86ab0d4a155ca4d83d909fa51c42e44d3b9a7a34ec36f8d329a7b1b7c33094209a77216436f8d3b0e8e34f42338d849b831bc42a6815f06de3e6ca1a4d3d8dbe1b1469f8e1f2cea34f269fc545268534f642c81a90dbe1aac2ab854d06de491c3a184ef0de2526c72e4d3b8dbe571242cc6df0dc62164ae28dfc90b306a436288590c7e348436f87471b81216636f86e31cc6371468b840b035218dc2c386df0dc657cc418885917fd34ce1a78d409a5718fc36289149a434e64b184d17869e3512684c36b122917fe11e8bfe83531b7c2ff86e5035238ca67dd46702b24d723e8c7d128cd06a637286df0bfe37bc0d4854d06b25a0c5c145ff8e8a06a22e4c5c90b864c0c0fe85fe988319dca5148759062202ca17478f808200fc9a341a98dca)) (q (ReplayFast.packedGroup 6 0x163c724409f813e39ec3be8ecb02b63c34a908fab0efa3b2c389808d1f1507deb0892d0813f3eb4292809f051e07da766c4690a490a3e234855e83ef4e043be8ecb03ee0b4cb7d41f79cf61df4765858d0b1e535c7668fab08060a3c2fc93191f164e74105822d1eea3d7c7a381bf1f523aac13a8f9902620b940fb83190f431e843ed4fa98efa3b2cb9c815b1e193b363be8ecb0d6216342c786a909de1ca49df83f71d9a503490d4ecd89de027c35886bd09d2157273dcfad0a4e3eb47668e7b1e5a1df4765835b2a0d39ee1ae8fa91cf6532e21b959a9f531df4765816f2e5d3b363be8ecb0d621aa46ea82d304aa2dec394835b28f934be30c94ca813f3eb404f8fb10efa3b2cba8856b1e592986021973883a7163c2c88d2e813f5d347d58fb10efa3b2c35886bd0b1a164ca88852724123bbcba384e706ba39ec01e8fa902663b345308e0716c6209c04f934f0416074c0f38f46ae9b1df4765974d1e5a5d46a83974f86b6149aba6c77d1d965484786817d1f31482621b85249f3354447774ecd89ee108427c477d8efa5d34ba8838f0efa45f4766477d8efa16047d6477daea639ec06c974f2ea23dd4ba68f8b026e1ac435f83811f324f8c0dd9209028605447af83031dde3eac13982df1eaa039c5d08ba30faa13c43be575382e63cb41c0974d2ea205c478681731e5a5d4cbaa8f5f1eea3e2c35886bf1f320c0c13982df17461d245d5975786a60592baad3e324115d4e7d681730b023cb2ba8d7511cf605cc1c58f2caea30e2cb5d8eccae9f5d347c5858d0b260af41608f4704da07aaa38c5930b2200cca3854eb8b1a164ca75574dae9e5d34796574f81c20e0c7cc96bf0af61d047d8574dae9a05cc73d958d1f595d36786974d02e239eaba6c3891e5a3c34ba6817f1d555d367968f0d29ce060c7d8574b84661c8c3ab574787c61ac435f86b70b1e1aa47d583e729e25d1a7d4c4b50b1e164425c84bf1f564d9c7d45749810e030c05c572f9e1a5484b97574787323ea20fbc21105ca07dab87c0c7019e3a82b85c6210c325c3cb85868c9c8b39145c5874d1c8539163a5874f1c8933aeaa68ceb1cb55d161138756a73b1ac4354939d0e4d5d0e2e785cd17155ceeb9d817d02fe3a3a776c2e91dd95d0635886a90e4e1ca40a68296ae7f186407087baadff1ac42c6858f0d525bfc393573d8b1e164c1118204a9c35384793573b9dc2064474b5739806a164c2c8808f01d6009ab9bd5b526c6223c4935735a53a224ab99c2ab047221bab88c2972e215cc611382049dcb3b9477f85b31de15386a708f20ae5f15b47d5572d9e5e3c842d98f3aa97b163c2c994bc9e933ea42cb8f489e973d2c2548ec285a70b4ca6e4edb89523b6ab95d4f71e755c36b868f7cae531eb412e5691a5925a448bc5727aa824b4287fc40321fd3b067608ebf82e605bc75f512784661d5a87fc2312b653c762c68593224d3b767378f2304a63c72749cedd1d2606147804ec1a1fe3b02b92c4032b655c8e111920880ef01dc03a95b2ae430de41c7571f8ad6369ab8ecf7f1e9e094c7404f3f842e086c79f570f8b1e164cb87571b844e080ab87c29b040553aeb8794eaae33086c0678292ae2f163c2c884d507bd1db62d9876cae2b3cf42cb8f5eae271ac435f829b24120dfc18157118c42186434653878c4218649c3548f8b1e164c0f9948ea9ef53dc78e570f86b231c2b86cec509523dd2b85c22724115c262c6858f00ee01d42fc57058b1a164c13291278452079a161c2a50dae08e40eb90a1224e0b0ab81cf4f0b2e3eb2b7fc72908064c62994c0f126514e76358858d0b1e1aa42fa8227273a17e2b7dc6b10d521c9ab0cc67707b24dfaaf6c3ff09191d5e20095b28ea71d4c5c58755165a39823a9c7530eae57b2ae2c61f0c4e1a32aa6c7450e8e2e2a6c2cd851bf9393e727938196f64a5e3a78b8a9c9f1d3472752658e9a09543a28de8a4b70ffc9c051f7ab8a22524e8c25516f5271e890924f095249224dac72125c926c63a682551479150e2e18830891f586494b42978be217cc03f4019891e270400c89d7052e26ac238874b13a10a5e4dd8297091e2704b7d8543138e4ed44d8854b1369271e35286ab2ddd26d64d284950032275c36582972df6005400984ef114620bc40984af1f7205a4082893f06be056c46080a32019150e2888019852e123c4e096fb00920064021806909de13fcabf91f7136226d44d283b71356150c4dd88a3248e20c44e39361270a172c2ee88771391150e2a189baa3ef1b6c2be873d0c2e553214bc48f1382277414b84ff0e8a275a14bc9dd0e8a275c24789c124b6119c4d589bb136a0a5c41788130936150c4ee804709de26c436884af23ee0f144e4901f2dfd47de24789c12df6012400a801324ca15fc8fb816902da46fa92dc9dd24b65bfe3a389d0a4b7269424789c12df60124023801900d211c44d5874513ae13fc80f89b1076e26d44e4885b0a9e0f144e383ad24b5123e247874913b9123e2b2806300d25c0cb7f848f0e9a275c32686db2e0a1cf2b7fc4692dfd5c162b28524ae0713bc4d5874913ba0d6cb8156fbadf65c244e856fbae0a271cb7d89ab08d2269429784ef1362491c4dd5705adf626ac00c80692e0a5c244e8885b08d20edab84c5770e9e2702b83c5dd13915c164eb85770e9a2702b81c9b11376) (q (ReplayFast.packedGroup 6 0x539c354872b03f6074cb8294ef0b1a163c6678cd5197a3d247c441dda91e5cf435894e70d521cac0fd81d329c2173c0ee8f1d29de2dec1e382e505c20e147ad43c786ba16342c78eff05321d4a0eec6b10d521cac2c6858f08de3bd477f8ee5078e0772237c6b10d521cac27b846e8b9f523cb9e83851dd913de04f839d0b1a0b947b08f6d2e2a12ec38a8e1483f71ac435e81fb09d111be7c782e51ec9108604f86a90d621cac2c6858f09ee3d2c210948708de3f1227bc6bf0d520b642c6858f196232cc6028f4929bd108604f84a908423af465e446f8b2e332a1d8c3a10186562c1d843c7813e0e742cb971529a60b9477143b187fe03e406680c5036a030c04f839d0b1a163c74b8f2300865c3ca7397231e425cb41d8822f006e5cac55843b19e763b84358858f0d523c9ca47872705ca1c4466a43a1836a0e842c1857d1e650e8635886bd074213a427385572aed0e8607c80cd036a074c1d883c707420f2677085811ded0f1e79885811f790ec604f839d0c52186421f847b08ce14842c085731e46539c8a48cea8743159406680c5036a014c02b809f0b1a163c1d08f231e5e539cb91839309765cb41e58d631c221fd41d6882509ed0e862bd85811f8e3acc04f8d3d03be12a45308ed283bf065478940f9836a39bc07c8e7d03be0e662c181d303f70fcca7841df81f239f40e980f91cfa077c74294e3036a39bc3b394f083bf03e473e81b51cde030c35886bd0a5e077cac584e683bf1ac435f86b70b1e1aa43b3839881f339ac07c81df03f6067c73241fb836a52c473741df832a39b207cce85036a39bc07c8e65018615ec22d958b07821ac435e84e90ac103e674281df1cd606d473780c91cea07ec07c83a11d0103e6a738e891cd21ac435f86a900f6053c0a894f12e0a39dc16c872b1cfe03e473843a1836a39bc061952883f73a140da8e6f0af612d425d947b1cfd077e73581b51cde077c25f84bb1d0a39fc2bc84b50ab9077e0da8e6f018607ec73280c91cea077ca738e891cca00d41e0809f0d62188431486bd0b1a163c297844709da118c6ce8a111b3e165c2e685cf2d4a36846d1830d2e8107ee0da8e6f1cd62984736819503bf3eb474241b58196031c0da8e6503be39ac0fd817d1cd907eeaca81891d09077e06581b51f06539c74480c71cca5c8c739970f1cfa16cc0fd80432652077a0fdc09f0b1a163c01b8ab10b2e39c20efc0cb036a031c7328e6d2b12060c74241b58b263e0c2c781f3018e5d240da8eb12e2e3ab404f8f8329ce3aec2c9858d04ce3a6c2cb86b10b1e1aa474e85b303be1c9472a41dfa9ce1c3c75d41dd8e2a39520dac0c72e925c5c756809f1f06539c75d85930b1a099c74d85970066030c2c783ff036a3a3cb9c8e9d0b662acc117948f1d4a0b9466541b587fe06d404f80c72e925c5c75683931f06539c75d85930b1a099c74d85970066015c061858f008a051c117807f1d4a088c74e85b31b760774a9a87f91d6e153c1e541dd837e015c02a87a30f3620dc0fd81dd062617520dac0c72e925c5c7c185930b1a099c74d80330c4218a423181df2a6a00ccba485931f06163413380c71d365c5c0ef804508823ab404f94e71d76165c02b80c30d7e1aa475881b507623a741118f2d00fe3a940a083a11d150ec604f83930b2e0f243fb87970fe207741d882bd0952486c74541b59f0611b42378387018e5d247c194e71d761ac4354872b036a39220efc441018e3ab404f8f8329ce3aec2cb86b10d7a163474781df07fe11b475884e9097606d470341df818e3a3c04f83931f06539c75d859700ae030c2c6858f03be3ac4a7884bb078e384453387f70b661fc474e83b12e7a088c254948f00fe052c74541df818e3a3c04f85971f060154061858d0b1e5ce474e83c90b661fe455987a3045e077c7525739808e5cf4117948eae2f031cba4957708aa5ce40638f832e92027ca738ebb0b2616341338e9b0b2e0fccabb84551d6e5c5c75885691d623aec04f97430952544474557438b1a163c6f084711bda45245dd57399d6e0624747570f88ae55da7a4c09f073a3d242d9971486871bd41558342aaef163c2c89576a9cf10047d454d787260f1a7c1c0cf2e1e535ca7381892922116c7c154e79dd23aaca738f0503063e0ab97c6b10c421864354867d0e221a343938b8aae1316342c9820b042a07a47a756fb88fe5c22b52ce7105aa39dab08cf1302da3b4aa8cc6d72d49535e06780cb1ce952f6020803f1ec151c67868fb4a73b04ec7c753819bc6173c6f04fbb84aa312a7c4cfc52a323eea776cf591dda3e2292ec747199139267248b7a9f63050c0dd4ceb8b1a163c675954d26f23f047e6870f2e8639827d6c57b1cf53eae358858d0b1e1aa423d85830bea4efc3944fa98b1a163c34593189e5b0bcca5e4f0d9f7a12ec77b4ef1892612c2777d4ef27010bd635e86b109d23ed417a8fbc847708ec77784b709723bc2777cfb3097e3bd2765c14328b93aae02280f128e1027e04f83f929c91df6070958a85eb3f2c77b870f09760bd204fcfad0efa3b2ca888fa91e1a027c7558f2d0aea3ec40ca8eee9f533aac796877d297e3b2a7ccc6b10d7a3e2e022804909d13dd6021925c9ebf03640dd4eab8efa3b2ca888eaa9e8f10dc2964eab9dde1df4765817d030a3c345308eaa9cf70524ac74e498b1a) (ReplayFast.packedGroup 6 0x4a7451189c5056211242eb820309fe55b22d5c05f0072216c39a80bd0ca20e942d685ab0fd60eb419287010e6a02f432886350da2326c45787371aea222444185cb10264a746cd872d0d5a13bc27f92ed0bae288c4d945d780da00341bc96468b5b261c45c8c9b127116ae7578c9b1d710e963a4805f0e6a02f4327863513e20e9423889e0874b27ac154c6d11a41017e39a805f07c21d146658967055211ec50142a9925a19bc32282a9159216241d28abb0c9616ac477823728ce222c4318409151916ae4968033006e0a64433827113aa08d437b43a5855200cc01b806f00e2165464d85fb11de194414c8f2485531914368867302062aec64d88ef0ca20a64371868c8207192c2d5405f8e8a265a014c86f11064a7444487c511164494773892b0cde0abc4c988ab0da200a4007806f07c2258c51189cf06a223ac32382370b5a161c0eb92c925024284431825d1a6608741d583a5010a55343858449040616c42eb88530fda017c08182c9039e0aa43ad45ad855e264c1f089630b5a27fcaa645ad90de220c94e892b055e264c51189cf06a223ac64d8ab72a9a003c01b803900de112410186dd0bba16b2511c36d208121be36894112a9a0abc4c98ea312c627fc31f886f28ce23aa437c92b06a2273c11e86f786da1bda3f5c6df116916ae01b80390b550abe157873500da01ac01c806f00e21d143f58a89129a2a3442d80bd2722193c32889eb193623523f5c745055e1bd439a87eb054623ec4b18967017a193cb4d89428fd712543a282af0dea1b4439a80390fd623ec4b189670cde216c05e895b0c6a193c3288587128622d4204823729111fae24a87490e8a1bd436887eb12f221bc51188eb0baa2adc2c3863f27f9288e3688735017a18d439b486f8dea24b45c58b7b06e61bbc2388a268fd701bc00782db25ea1bd444493b1280229842a4854510de1fac5138a712cee2b22437c00f144629bcb3b8ac48fd700e442d901f15610abe36882af0fd6191c6dd834f0e8a27523f5c7eb05da0d641a788be8fd70d6447742af8dea0b6c36887e305420abc1ac8e7d115e22fc46a87eb047a1254956886e9cfb01bc00782db25ea1b4432387371b7622244dc89cf092a407ca0089c89cef0a8c5304e75820a250a64dc3ad193539ce08289629ce31b742d649ff956e27fc735c6dd1ba1399636c86432d79395619687269c9712543774e4991ea0fc44704e1584725a4433e90a09c2319f4afd4dd1806e00e432a85ae8bab00dc01c85d49b770da4b994c9b92f2326c9404d9f8c924d52555d3371c952a8e55587470e922a8a555caab0e9e2b526cec039157e216c56a4d678dea216266ac0a3020a3fba667c03d27190a9e15392809997332c3a2874d1555332e5bd874915b9299e32585ae94c3161c9cf4a15a1d240640b8918a906f4d6c309942e8ff319149d747f7833206448ac47f1a12e065482f47a3a30e50e48a8453b8a76527a3cdd4c90a311d4e875964323191cae8f9962321d517e60ae94fa8bab1b749bd45cf8cfa443227bc3ad014640ba244cf6923fd11be09d911688c327141f889da8863161c99e87a52141108636a936c87fb1d047f443f38e8a294a1f8c6e107f90f86156831d28650e8627f944e873f154c75443958a9a155450a4093807e00ec1cf916520e2024c1f88fff07420e54327865524520f848b19181076245a412988e30b2e10c48ba43b181aa59f21cac03f22ca0e8404983b10c9648a48b183f11ffe0e7c1f986890d0a0e548b4918122ea094c2cb88e2876300ec838839f01ae0ec21d0c39f07e6024c328865d007641c41cf80d707410fc601d9071073e115ca4843e1844e0fdc2df85f887930fc41ca4093807641c406b803b20e200fc8b2839f1dfa3bec049846111010f1e03e83d10405024e05d801f003a024404985c12c660f721d8c3f30743115c244439981ae0fcc22b952307b90a3613a828c872351f40d4953e81f31be41c840578c8252a2029c7531c91001602b81b500a63b8400280f9086e51dc1ae852c81f3014c77b4057836a0f24029c00500a6015c07c83990af616042c1823b074210047d48fab01a20e121d0c09f0d521af4358872909d21634a778dd11c2a0eb417a847b1acd03e600280f92b3610dca988385000a03e4acd843701864b4400d805700a616342c9826729ce523cb9e958b03f6144c0e9842108de3e4207cc0530186562c0fd81d30742027c029800504d23dfc7de8fb501923c3475980d1083a0ec425480f91da50ec604f955b2a590e861ae8f4700090e167bf80c91d650b5604f839d1d921d04a848fc083bb006c96880f986b2541a02bc38900a706d4002805700a6030c00d80f91e46032405c8e9681f3006c0554053836a3c0400280532e75015e0da80052b1a3cca02ac4552aed014e01985930b223dd2002c0f9019a0e841d881fb03a600147bc8ee9019a3df425d81b51e46030cb5580cd018a3a84061809f073a3b14b86817101423c14a96844126dd00161d881fb03a603e406281b50186027c1ce858d0b1e539c0ee800505b65cf41c68ee11d2e3cc479d972d1e5e12ec70894f7278a0b547604005ae460774a7383b103f6074c0da805300ae015404f8385071a3cc4790972d1e5e0e4c25d83cb07c21fe40029526870b07740da838d1dc107761d883a1036a0774a47973d0d62)))) (q (q (ReplayFast.packedGroup 6 0x21661b28bf28dc71b64371485387ca535a037c3f500dd202606a80b8841b0834aaf440d893a103215ac2b52ca11fb60d490c48dcf06a43734093807a024a025c1a900951fae0a5814d0e591f8e36a961e8f7318f4a4947738de21ee23afc70318811bde36b8f768dc70a9443d46df8db221ea33fc6d729f517ee16b96de8baf0bcc7b145d58c26184424a93132d2d174e36c93c28b9f1d1c55645ad82fe41ba2d5c74b16f5141e35286ab09d10b660c5818720e10516451935124d103d60d482d8800f051407a80070242049c26f877689ef178c7db44f380164ada259c00b2a9d0c5e09b82c1062d12b610a82732abd118601580c50ebd0c9e193948a889719240ae823924e510c600586b30e4a55f4119850687e3000ca25830487c3448c82b819f21950e460a6839087bf09dc13a922a874b42ac853827321690abe423929d0f5a0d040b8825c814f197412380a704e108c636d85cb0b9a1c9437e85d283c312cc34984ac8207002c03f822f04621c9a05ec64b0bd2565a038c00b008a263a037c4d52982008c1ef406b8da24e64ae840399fe606147e740378da65b2a01ac28b2b7d00ce8bc81d72e6900460b9816d2005003e11e8db6801b1b5ca1d400b8022002c0078a0714b200342048a92801b0044005800d15aa00d40078a07126619bc01980370072190403588f510ce07841ac89db1ee225aa035c0110016003c5038039075a19040068ad5006a24cc337823710c61dcc3f38841250225ac1f0834f133a56c44ed4039802200340058d9d152600440058add0dd6003c503969b126500d62c38589157e040c567400f8022002c0068ad51266193c23480bd14562b743758a591526125472e400b801a0044038800b001e00d41ad835d116a392446288cd0dae041423488d511921254b18882f106a204c9b184af09de11ec4d888ef289e0d4c45c8f8d117d00d60058034801f002c0078070806b0d74475400f80220d7472486410b0e19bc1a988bf047a185446a400b80e208dc1f880110072002c55b89f7148a11a453f8a1b092a102c2a482af06da4c02005c071007208dc33785870c86002c52789e706b611a44a48a35141a102c2a4963924f61dcc21888991012210414392c90b96581c3398a49089609dc814400b80e200e436a800b06b6258c7398a890bf20d4c4e7400b8daa0d6c00584691cea250c1a989a30bf227aa005c35b0daa002c4a2810514260d4c2fc89a880170e944d8800b0f8e20c4b18835b0daa25340eb810505920d4c15289b88017002c03580bb06b6190c2c38237006a003c01b806f1dce4494b1c894d151a075c08292c90db6414c85085cb04ea366c97a90f0874b190c2c38237074a58e423d89ea874b1f1c1ad86d508f639d44a1835303ae0b2415289a2807319240388237049e19bc1f88731006a00cc005800f01460e9419c836d049a00e455b8a450c9a0d6c4ad9179020a1f9c7348e671b22218c50d8405269500e620f835b0071107e0eb93f122f100e60518035006600e44a483ad1c4e3fac81c87e707024a440b69016874b00441ad82af074a0d4c49e43a58ec60d4c4d742af86a61182038c35b11f60d744578353120e24441f889210dae04142fc8918801b00443a5874f001a24cc496891d07e20d741ad957f124222bc47d89110ec6242a006c67b055e01c4035806f053e0784008835113b600d4006800b06fe0d644b58a59152605a4082815d21b101c6008874b15ba19ec5518661074a281c7358abf0b0e18dc03888f503c20d641a8896b13b6410411e87e710c6119c549840b145501c6008867b15461d2c56e83a5140e093c145801111ea08dc038896b03520f841a794171ba226744ed8a75157e1bd42c38a590daa124c42c407180222a4c20f807107020ddc0ad91a280e300d40198a59020a3f9403890e2883f0034005816287e7442c816817323ad0e9600883a512d61d2c56e803500720fcc47a85d503c22afc1a889db20821f9c7738a59020a0eb42e7926887e700444b5863b0e962b743308033006e00e414596d301461eb4810886b03ae19fc55f85cb1ce10e96008874b15ba0f841a787e3133a276c150837306b2572c47a42af874a0d6c15743a58cf601ac037835d053d0abe3a7874b055e0d743a7874b002200d401c88ef1c9222d446d957f0c6e1b5c46688c5020a0eb4886867d25be2352157c3f1006a00dc14582af152e25540eb90f3020a28f2157c3f1006a00dc1578abb12ce075c879810514a50abe1f88033007255fc15783a503ae252427b8942874b00d4019895b148a27dc08280a31fc90abe01a8033006e408487980a31cea279a0f0c01106da0d444ed407182de4352030c2c12065017e215927c80231d1c0084029820a13ca008c029149e017c322841d00521cd43a280610022294c5228ea3017a0d3c367897b0ca226bc6dd88cc80c31d1402f864500521cd401c89111292294c337885b017a29143288587119a08dc0eb8071250225e4445912500c2218a038c841111225e2030c41f04b90046030800d001600440f0406d8ce658fa02fc02907e600a439a8a4f017a193c4f34029855e00a402f806d0e6a02f4328864f0072216c751898712e61b7c45c406d8e9200a4157805f0e6a02f4328803910b601b4035800f00de01c41d285ad0e020c942d588e11242256c53289791106) (ReplayFast.packedGroup 6 0xac01788d3136e28cc543863d04721b6412e84fb0f4d0d563a885890cc614c44db8a3306aa297415286d90dd2174c249961c8a63197c4d68a2f02ba1a4c1528531093658048ae4751937a28ec1638a788cc71bfc1aa8663137a0b1c51d4355805e00c401688d3136e28cc15286d905921f1c3e48ee7102e4a040f0835514f9198e015802d0cbe232c4d6823902ba0a9470f465f806200bc01684950db213ec258882f103259643e582c9054a11a44d341e3924a078a2ecc6ff09fe428a2cec02f006218fc4a444fb805e00b4331435589de428a163c02b005a0574349835502f1078e31b859c809b253412c887d0cbe013455e81e314e60b1c52b84ef006200b449881e110224722262c553022a4d2442a42c784b221f4026894d0cbe2af40f18a730cce1bc436e84c51b361cb44cd830d065a0b1c4b444c583c629cc36e85cb098a1ca4380899b0cce215444c936110ba24c2262c6670de20c34196832512d2266c163c2a306ea04547e1885483c7199c36e84ff0dfe505c3948969061a0c944cd81e3112e505495a8a290a5e131a0f1c2a3005e00b43e282c700a31b6452b404d929a197c026805103c614bc26284c708e21d1c2a98a6c898f1b7427f86ff0e4a1ca42f78325066a131c23988ee898f1bfc27f92da898b13142a98a0f0dfe428c26344c589fe154c50741e384b2197c4a6804d00a2199c37884c503c6277c23d84c78e8e28820f1c8a7005600bc3228747144256840f18977118e24341b982372dee1d0a262c4c50da211c43a38a870ea2203c409882b11124af493b44c588e21d1c52640519432290c53e89550e8e27d42348ab4809b197c0268a430da2155441f8a7c809b1d1c12c894d1152153c1e286dd0de201342e585e910ee2144411805113220c94380872909de4c34526405190ee4c7444b83752c6d013e186872c809b253436e8d9b0e8e0964454865f0aca153c378804d28da505447f404d8a9e0f1433386f100a2013c44c889710164d8440f85b50bb21fbc413804d022a23fc05a844c809b013402884c7098a124c27d48d186e6236a454c95b11521d1c53695a103c625f446894811225256e36e84ff0dfe505c39490a3061a0c943a3802f005a26444b086d305460b1c3e192712829253643e8adb2a9a2a2c4a68471144925362a48a510da220fe3a893052209197e32f883f0c822534492c845100a00ac018842290cf199c42ac553256920fe43e802b005e295c4338a908cbf096443e895b124a2814498883f0a5e1bc423d8ad30c6e167441e9271107640a4adb865f06da266c0f7844913b120fe4988a910b2a00bc42a8a7309fe505c4b486d712ca266c41f847b15a52596018802d064a3decabd921b27a61534895485592622a44018849b0a8a472444c8ee726c20ddc4b2899b064a21a41e28a5714521b54234885515a525960fa95b70cd22b4c2348a2892bb00bc01696a892b721f456d89258c7e2534476c8411112229243ec02b005e00c443e892515720d6c1ae896506a623b494089d30c86211c11c9728924b1b841ad93b506ba25945008a5112b62a2a43ec02f006200b41ae892510fa234c1ad8353129628cc95189b70db21f14b54487d924a0d7443e835b005600b44a3835328c2057449d487d92b600ac01888cb0c9251941a987ff135a20ac94e823910f9256e204802b00621b643a88815101e200c41584270c920d4cb0988bc924b55fc017802d13d20d6c1a9894113ca268415289248b3b00bc01885cd0b3925161a989c884b309645414925892a1b64b1596270591167e01780310dae167a473d28f25010d563c28495102658aa12cc259159a239c523869313921b641aa895c8d271a54349802b005a05740bc94ed0f05239e015802d02b605e43c28813148e1d4624a962a8cc7204c3e2962b0d420b2213fd3272b01096612c8749153509664ad8a1d128a2b0c31c8751158e249412c896711cd096605a8663046e0a2c12c87a50f5e516413f837106d607bc4c584491391259e492896306a227224b1c02b005a0564a809420928b258c4a241e3817a17a40f1887f12660cd439649638c8a11ec4fc494592c6222c4418ee724e2253455789450e8a2b1a4a2c95b143a56844a249638e6e1b44523495b8e8e2b0c3a484711535255636884952c562054401802b00621914a32494d805e00c44a4c6cf0b3d0966015802f04b12516a0a898a8017002cb8849438016496a14bc00b052d123e005848e8b4f002c2d3493d8016363a49cc00b2ba9136e00584da9267002c7b947cf80161f3a117c00b045d24b600592b29257002ca5549218016529a48ec00b28dd24660059482893f002c24f49118016457a14ac00b05290ca600583289217002c4bf40df8016037a43fc00b10fd241e00589be91f7002c9ba44178016105a47ac00b266523be00592d4804f002c013407f801601fa475c66f1171238635a872891b707d433448d59a560dcc1b68c928837025c20d46698cd24cacb1b48cd80160ffc9b247b98dfe5b42332c6650f710a36064828c8bf31b5c2fc441f8472107a01bc2a5006d2326143972e918b55346c248bf84aa370245cc6f3191d22d636892f88b371b442cd48af8da23422455c6432a31221e35c839090f70e1cb8942b38b260aca437c66f287d1ece33687b290d71904a6348678c82221a2a3c5472699)) (q (ReplayFast.packedGroup 6 0x19bc11e87430d2e1bd43798cd7197e3f4c84d86351c1a32a22cfc5a9090a226c29a859f0e861bd45d5459f8cda18242d2859f203e07bc2ef86fd0b5212143a787d30e7e127c5d5849b05560bac42f830d0d8a1c9a2cfc5a9090a14d444d84130fd2335c37a87430c1a167a2d4c5a5090a0bf429a889b082616a4b1b85c117f203be03685df203e2f84a4c95a1064a06a49038bf72ada03bc2678f948b5316a42d284850a6a226c20987b71b7e19cc2ef901f03de2f4c312931b050e552cb038dbd1a9a5bf46cb45a991361fa429a85a90b4a121429a8469179656845fb96fd17b9178e24285351136104c5fc45c18a6a226c3f485a98cde1d0c34d94468b4b14d444d874d090a1d242d48d450b4a1d0c34d87e928922ffa2d4c565090a14d43a687490b52337417e83790b8211042ff45c1890a14d444d874d0e92170471185a919ba0ac439984131cc21c0c2c78adf1b8a59c46fe86e71cb6210c36189112c9a36222d4c53511361d3424287490dea16a22e0c53511361d3424287490de616a63a185a58cde2ffa2cfc2ab2519121632682fd0e7a06a436293cf2db214d444d874d0f920d741a981671a1a2cc46118d37020a075c3b182c919de1a6c2348df50e850f4e0ae929085fb0bf4242805f0a6a1d3c1e984fb06a6342a2cecb2f1a6a148c0eb85cb250e366c3068cd91921148e6108b2f259234d227dc53502cf057444d87e902cd0f4e44d84130fd20d4c20b89c907a6059e19e86a102cd105e3268416890b017c3a682fd06b6314c3f483531bf2343217ec74d05fa017c23cc7491bf90bf602f874f090a13ec17e86fd0aca1d2429886730bbe58d42918dd3196e11e4b03832511f61414ab645318e9237ea17ec05f0a6a226c3a785650de658dc3a1866f0e920bf227dc05f0a6a226c3a786f50e865b3433787490aca0bf224fcbfd17a6426c5f042fd85fa37ea242c74900be14d444d84131bed0bf617e852280bf056c02f445186a60d6c61043d382ba272202fc5650a4e14d424a9317101e0f4c1a9805f0e761ce444d841313921d343e485650e9e14942288bbf171619bc1ad835d245e1d0c6118b311a6e1a3c34d96e688a3104c4e48417177a19bc1ad874318421a3c37a8105192212bc277944e882f1bf42ef8fbf070e4cb202fc5650a46226c20989c90e9a1edc3a48d450aca1d243a78d43178209e423c86730c9e01b42ef901f0cde3f4c234805f046a1702209c6671fe90f4e29a849511361fa40b3c79b067e1a6c0b3439b901e1f0c36c81050dc647c425741fd83fa178c7a242c78e0a19dcb1a961907b250ac0ff8227023e1ae424f841908c6100406b809100fe220422889fb0caa556208fd42b2c32089c0ff83d90e0a19dcb1a84e32742047c0a384171286118a136c0a3100644943ae842284b312bca1a856902e9078e32491251006028c950405188260e6a026c259009a0b1c017802d00a20d441a781e3155225a4479826d090a266c15183d3157a167c36b96a2890b00c4015802f005a0c9438082b108920de4a5d8305243643ec7f190f7087614b21e9c8f307a61d3c56943d3805600bc01695a10de2266c3338931046e0dcc12e87a50f5649c43c487430ad605ea136c6010c8618f43248abd15a62814ad084690de2266c52b8a2912621b6427d853d06e65ada0f1c1e30c8e1d2446c41e383c6254c3698927111213ec51d41e383c61e2c44789270e6e1b444a341e3805600b44c6405184b20b1c0f183d306b20144136893b0da61214493888909f626b2242c259005618fc31c89c3090a2732136c259058e0f4c1ac805102b209b2242c46910b617a4217880084db00ac01681790f0e1e143c1878b1dce1f1494e888f0b3a09b44ac8531090a49e434a89370e6e568431c89608a6308f447c4051805600bc01689d912d20a940ac81790f0a1f1402882c8890b00ac0168e1e87a70b1c1e989d912c624c21e9c3d30a62191c015802f04ba449444594670e9228ea0f1c259058e00ac017802d03c60d6424289ef140a230c4d08647047209743d5878913191216015802f006212144ec865f11e512161e98645005600bc242825d0a6308e411b8904890b00ac018853087a722f44b188ac83c70964163852d03c509b6369895c83c7096416386630fde0d84136869303c61d444768ad284db0964018809f005600b436e8657090a169494c85a91b364b34136902b1d063fbc82585b30fd641149739161079e0f4ca9c45a58cae1b742d2826d29b616ba2d2c02b005e00c481285a52085200632b86dd253216a46cd925f259a09b4822902b0b66412a3f7c36104b200ac14c87ef0d26216c05e85e92b42552c966826d0cea40ac825925f0b6641123f7c02b00621d441aac35510891a4e34989c28ea31674320859f12d11a4e55e89590da6526cb27895c8cc727bc3a48a04858f0d741ad8353058e198c015802f00622794465865f1359198e1ae802f0062198c4d0893b117a1b6427d92a28cc70d740178031005a198c36c82a509f60b243e4881703c2200401580310d26108c4614693805a00ac3c2817b005e00c4951856d13dd198e015802f00622504459865f84724a1c298c7ab06ab201421142c786ba0d544a58947058e24ea1aac751005600bc01683550a62197c52688cb135a18f411c815d04ba582c0bc465f8db213ec41796f48a63) (q (ReplayFast.packedGroup 6 0x1bdc4558709272604dc11b81c106324cf412e87d5010a1d6a3b9c4ef064a1c043c984af05420afc18183071e820be202fc0f909e209f4349944f09de0d4c20b89c90cce1bc436a85cb07e25b641ae84950842017c964883d24e23d3202fc49516420414abf84af1652205c02f40f9854613c42f485cb04fa0d4c20b89c906ba03e459392c9107a20ec42e870881f30a8c37c86d50b1212543c980f9107a4b2457244f18db6366c13e8353082e27241f8835b06ba13c43b986f12db21eac60c84950dde304c23484710a491eae33386f10b121b6415187ab176a2c9c08281f5046e0b243e387c325f649c43e68a688f571b6424a87a58f261f0ca5147738db6366c13e84f106a6105c4e486f107e20d6c0e693210ee6307468f849505fa1bbc694847119f11dce36d8d9b04fa13c41a9841713921bc4326858907e20d6c1ae8773265a1bfc3d282a303ae2c9c59293130a8a225c20947a59722306460b88d10a8a5bf4609846918211dce18683870d1a19d43b98c191c96304a3b9c2a303ae1b9eb108b268cd3165c1f69484890f121c1c3959f0e5a009498a44878d1a0fe433a83b7090e009403a81e484fb0d4c20b89c907e25b6436d827d2b4217a49c28c85176207d437384711df233cc3348d008dcf10bc292427d8dce193436d8d9b06a6105c4e483f106b60d743338c15190a2c8c6838bb10c8608dc0fa827d19c211a46818cf308161dca13ec23703ae56f494384070f4a33cc3d78675225a09f23c3cc81054630423aecc19054632223a8cc1505463212373c3531762172c3a88353082e27241f8835b046e305468381d725921b9c41e475186a60d74591473f85462c32373c84724e21eb481492870aaa33842348cf287e3105c36d83630dce513c38083251b36240420183f1008a287c14b88fb1e3d1c267328bb88dcf0dbc3734705820a17e2373c37509e30d741a98b0d0d262e7c11b8c85082e272433385892db232242788525190211c43249693190620c4b1844f186b60d4c60086d90db655fc2348c8b190653a427784f10e4a1bfc643469386a632141ad8c0106ba2c342e585e9191a1d8c9648c81107a55fc4158c8b2dea3222331c5cb1155197e0ae93132771195e1b6836915c518e638083f08c034a1499a883680132dac004860116560de458c8aed0cde153495a8895266a18e45c2854d16ae228cb188747167a2d342348b808c7318041a98b2a8013002459586018c022daa0ecd51103b10c3e37985450ba9002600488e5061e2e0c1a98b850e921d1c5ba8b8108920c94120838f04460a74485956d2b9e080a187c3530e8a2e120ecc1d9245217fa004cb1900122e0c176874516560d4c5c24009963200245c086610e9e1d1c5ba8b8506ea0c3c2a68b6a861f55fc59e8b5716321bd43848b6a80132c644728009170a1d245ba824106ea0c3a120c58304810c3e472830f071e0a6c14e890b047d0c3e58c8b570dea0c341968b03054653740828ec72c422daa120c1b9036e1204495423f8906120427992cf0e59002637a88df11c6105c1ad86db16fe2c0c1a985890cce0a8c59583690c722dd45ab81050a821b643a182a30dea225c44a87c510e24a1416282c9092e1264988830f047e09040044639a76a2cf45ab8b6b0db2580a312c1a9063e1c9a306c54d0c130574a0d460196ae0dbc0ad854d286a4cdc0b345ff855a0c7c07a45e38b9a4b222e0d2f5044a089c39345a9901e20acb7a45a580f64ef22cfc22d046603d22cec36906e62e421e3c1430b4201fc1e380be886710cc1db45438116557227dc02b019a4d3a242c58d0dba1b0a1eac0ef0a6a4f7a1e4c0ef0a6a59b21e0c535078250d462743c182ba25120a2c14527ca491a1dcc36d28d50bf637a80ef266e14d424a85170c16183c3a18929112903be29a889b0e9e1d2407783b90e8619bc5fe889b0a6a0bf43a6874f0e9203bc5c586db2daa196432d93cf0f5621141ad835309f630842ce8cec877314d444d874d0e9e1d240778b8b0aca104c3cc82fd0fd2211434d86f50de60ee41e493cf2daa196ca298451057a0d4c64886db07810f2633b858f19b638845fe8531064a50ac1e885cb1cb249a46c394490822350c9918b8d25920d3c63e43b98a6a226c39f86f50d361a5c3a6874f0e9203bc5c5856508261e6417e87e907720f245fe8dc30a620c94205965910620f4472c85c3171a0d44a238d4287a31bf42ee86dd0e4d0f263a782fd0e9203bc3a68b8b0d2e1bd439f83b90d361fa442286db279e5b5432d945308a20af41e0cd9b06a6172c29143b999b6329c5d396d508160d7431a8b1d046e1dd2077c5a5090a0bf444d853507820f241dc862517a61d0cb1b86f501de2eaa1dcc89b05fa12142d283c1079214d42cf8bc1077201b422a92548773407c2ef806d0a6a15941bc926f1756505405e8bd317ee426c1ea83d108d215741dc8f948793178c1e0c59f0b4a121417e85351136104c33787430dea1bcc1e08cd713925684224835106f2395c5c49229242e0d3c0eb8c7a878314d403685df203e0f042a18d1b1b4a32fc1a8837908d256849149257242e0f2470b85972491150e2b2909b195233fc1bc85fe8783407c2a1806d07820c94ab688751ba6343c26a83792971150e2058c9524de32dc05e83512cb233442a18b1e8b3f169424285351136104c3db85a90b3e) (ReplayFast.packedGroup 6 0x105c1ae849704720a9c6198c29180630b424386d505561be424a8ea6854f0a94b4891790b961f9c3f2872d1dce1f1418682a6892f161c57c8b0f167e2cd459c82a50dae1be424a8ea71bf1122e32184072c36170c5cb448780be0fc4372440f88421f9cb3c43e982b205d21e9d2852b6901860309022878347748e582c121cd0d5602685252db10cfe0ae83d4850b5b642be804d0a49073e0808eea80df028c57d404d88d2105c1ad81cf00de0c9439a870b0cf601341f8800f0b2a0d7493f955707120df41c3957f050a017c2e5833f0abe0d52012c023004a0aea1aad25123de486491c922d027a033c2b68215007e1d6444f88a10ede546c1f396dc80df55fc177806e867f0cfc1aa8b690a7a2d221aac5350a922d2a19fc6432d220cfc29a9662867f08e45c98c63187a09443b28c0685df15046d3428987ca4b820f1cb6d15d6216458a406f80de55fc2af406fadb210bc1ad83f12db21b6c0f186ff0e5251f4037924122360e048f1843702e640da037c3f106b61b6c0f186ff0e5251f41448505001e16541ae81cf24fe17c42f9867b0e1601bc17783810716486491c821705820c6c3ed87bf067e094c81f952f0026554a177c1cf0db6078c37f872907e25b641ad947d051201bc282800f0b2a0d7493f85f10be619ec38582ef11d2473c8f7821706fe0c6c8ed87db0f7e0cfc129843720390cfe45b8293018601fa177c00f0b2a0d741ad81cf24fe0d4c177816d02ca4662177c05f07e21c2c20b835b0cf6085c160831b0fae1f7c3cb885702da219419f87e926c64cdc44e87350eb2104c1e08c6280df5b641ad947d001e16541ae927f0b96017c1f8870b082e013433d90fd224644ac10b837f0702444487680cf05de0c6418d82db2d220a1414991090f7a00fc172876f219e0f94037913085df1f6c3df971904a610dc7f84289851204dc09d9123070243b2144d24122360e0409a91e2850b17cc10341e3850a0d7420b835b07e2017cabf944f03c50a160e785f12afe4a7c286814702a202fc1a9816500be056414241e386a6078a142d18f04af451c0c2908683c7078c0af8165284d073eabf800f07e20d4c1ad835d0db6366c0e7825705124cb439686ff0ab22d3cab0859503da0dec14242898b2a0ccc1be81ed0abe0a1429b8da6850b492c92c85972431095e36d8d9b2afe017c1f8835b082e0d740f186ff265a0c34199847f04ae1c9419a827d87fe01fa12bc91b1306216454241e38916095c20981e31b55095e44b889510264a141288b6916a62bfc2e98b6084a308e48bc9311180d078e33687432c6e104c37a8cb8839f10bcb6c409ba3de45cc0be91b6801f5b6404d85e9270a10bc02f82510556003c1f8841706b61c2cb6c804d0136568432685e9039e0f4c3f493370fca1f149c2839d017a07343f381e302ba0d7412b827d2b4a351a13ec5e9017a11c42434257abe654342928471184d0946007805f07e2105c1ad870b2db2013404d95a10bd2073c1e987e9266e4e141ce80bd039a1f9c0f1912502ba08e412895f3092a14743028257050e552c2178675192d0946007805f07e2105c1ad870b009a026cad085e9039e0f4c3f49337270a0e7405e81cd0fce078c64c957f08d232bc2998ca4839f02f40e681cf180e0a948bc87e50f8a543465641cf847217a49c2839d017a0734b6c867b0e160aac19d87e70fca4d840f187c5039e10bc61641cf855654345ea8dd9146e073a007c09b2b42017c1f8835b06ba094413e8aff162a003c820427d80be094411e809b0bd256841f8835b082e0d7436d815d067e1fa49b1800f266e227457a8b1b1f5e104c15285890de22c4c29a865f1df22d52128c09b2b42017c1f8835b06ba2b845718aeb1bf2003e02f82ab06b60d743f2800f0c2208f457086f515d24c4c575400f80be0aac1ad841706ba1bd40078ae115de1624574865f15d5003e1f887e51ea6017c15586f505de4d8c44e87c50fce026c3858417009a0d6c33d835d0772003c5828251061a1b8c5ac42518bd2105c1ae932d0dfe2d942a28b6c801f19bc37a936125f607d442c800f10ba13841429347043e04c406483e925c1073e0fa8859001e21749a3939306220a241f494848137105c1f8805f06ba002404d8dd71bd60f4c9b1889d0b12199c209853502f63554abf8de082f708e432486148137017c1ae800904720fc41ad84170db609f41aa8e2f082e0d6c1f8805f06ba002411c86db04fa0d54385804d18c2199c3788589054a45e436c81050fce1f943f4936326c21f144388789113a1e3c16481cf092e12642098e250ad614f4a3c817b0136103c1284355892a05741ea8e4118d6162437882a50cbd09f611c93b504fa38bc2168d7a84fb1624378866704fa31842258c3084fb11c411c82a522f2197c3f38d6b2bee36a207cc0a3010b056ca30405f89e217a41a9805f04fa105c4e483f10db62ee437880851a524ed4674969b1a3d02162a08413112a4cd4b7a8d1e80bf13c42e5827d06a6105c4e483f106b60d7436d805f15ee03e40428c1a838349a41d680a306a903e69da8c111f363062042c5410826225499a96f51831017e07c84f10bd20d741ad927f04fa0d4c20b89c90e1601343988693289e017c59386670de21b542e585890e164b2432181d7107a2114423883b102e1eb43c7887303de1dcc35084970932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d72216c23906b60d4c00786db107e20646328773085920fe61687cb1805206611c81c10fde301c63095b10ca65b3a3f7c0a30c7a102498496128f97125499c46f989160d6c37c87cb185e149462f93cf2c2631acb1288308f97122c0e386ff0db614949e788512ce635a237cc6ff06b6003c36d8c6f10a238a2245c6ff06b60d4c00786db2afe0a142458e2918de2144696448b850a1b6c1ad86ff0b5255fc0e383530916306c68e81050df205940ad90d906fe43541458bb68f570a8c64546f986a655fc142848b1a3a0d6c60d810502b61a6e1a9849506b6306c36c800f0eb25ab4a27882f09de5a22245c1c70c7a0a1432c86db2afe1bfc1ad869b18be122c1b58be289170a9408286d922f200cc3f28e2510261f14371848b05911a6e24a815d0cc20dbc987854d0d361e6a307c047044e01fa142c28506b6071c1a9800f0e9e319461084a5adea20d49b1891517310a160e3810509560a1425245a9a8fa145e169872889634f54a8644a586a6003c3f742c58db6214424a81050db2129416285cb0f861bdc41585170c1e588437a86f12e0e3232255c10503625bd40ad960f1069129608286d90db64cb4392830d09de5a2a142c2a50472078e0d881592a064d720e3c6ff107e071c0f1835d001e1b6c14241e3838e0d4c1ae8b29001e1d3c59741c783c60d740e38009107e1bfc1a986db276a3be427f928b0b961ca4186837d05a612945868b21054649a47ab86de894b04142c386d9054a1b8c3e387c31dce49a458782a70dea447c88e8487894a1e4a0f1c83f0db60d7400783530742513c27781e30dfe0a1642887aa83c71b64594810503c612bc24a8b2683c7203c41596f5164d071e41f835d06a6078c08286d9164e12540e3839d0962203c40c87cb090e0e841428b28890f1b6458682a32a1a0734aed89c90b121be43c941c7892a0d741a981e30ca620fc36c86ff06b61b6c39892992c8a16bc2ee81cd0386071c4e484850b120acc58682a30df21e92159c6ff289e0c942668306850b12541ce85a90961078e32986ff107e0d6c1ae86db0e62078ca27832509de0a141599645073a1bfc082885103c2203c94e942115d50a1627786d909221b042668307060a52ec1b185af073a12acb64880e83c71b6c142957f0dfe1cc4329883f06ba078c2ee93db132a1c94265848483c70a9437f810503c613bc424885110ae1f0c407848690af4a747c68aea90a30a9424a815d29da0e6a424c2a50db21bfc58a8b1b092a16241cd86f10f25078e08282a50db21bfc394830d0dbe1f0c3e4882b0f12205c0f18b15162e12540ae825883c70a9436f87c3253a3e3457782a50b121be4b1081e2850b20fc15286ff06ba1b6c2e38849167e162414283a109fe2c3c3948b390df238ea142c28500bd21269e78849107e1bfc1ae86db0a4a0e8458a84952c2620ac1cd48498dfe4f3c36d852509fe1ca441f830d054a513436f483f86b60d4c1ae86db15ee20fc58093b507422be457a82ab06d22bfcb09815d2991210e0d892ba907f0d6c1ae800f0e9e2c1a41dc74f183520de37e932c904f124cb0e8ef082cf0574ae48166902307b493f83330e5919fe082867e900b31446238661117120060e381ea8fdf1d3c69147eb854a1d72019c2a500651f7e3a78d0a8faf2dbc71896911a451f4e7ce83ad11cd1f365aa87b78e9e2d6a3d7c49b092a2d423d5cb690e9e2dba3cbc0d7278911ce239846d00fd1e3e2a6966e8ee730841b48c0c8edf2c441b48b22854f0a9c587476586d23272161c33906d20b0a3adcbb906e632322cec59d18011d661e9874f177a0dcc648470982b62c9a372c36917411a563a78d04858732146588b1105863012349c6ff2cc21c922e1cae506e62c321e9d6b306da0da45d1436587a60d941b384450e9e2e8a24cc375173d0f4e1b58371088a1d3c6454365975a2edc5dc8bb510862ec2157c23903ae224c96482af11550a16142835d06d62b9a153c36515cd017e02f889507a6017c44b8813054e1a8434a82a306a63204a2784ef25363382142c35d05090a9e1ae828500be225c3e2881311323b9c36d82a7289e366c1a984ef0b964b24674865309323382153c693128a0d4c02f8899054e4bec64088490b850a9e00782a68d271a4c2e3c6fd0db6194c1e885dd064a171a349c69306a633a2349c6fd00be49c436d853685d71bd417545c386a62eb22acc5cd2d2112660828487aa1a4f540f043558a4a4f3a02fc05f001e0d548bc87e70fca449440987c5090e35dc3308e151ae6126437f8e531ac1126632982a50db612646a945378c864ea21f8c6fd07e1121e007874f22f21f943e288131ab20a9436d81050dc654342e9830d039a075c6b28d7d0dfe194c243435586aa0d4c67344f182ba569224cc1050dc65434245c30d039a121e39485af09de0e740f043f18bba5a1a1aac00f0e9e0a9e1a98cec80bf0d7402f8b3a850b0d4c590405f86ba003c3a78b40809f14f45fd400f801e0d52026c54108260f4c44a400f850a513c007805f07e20d6c20b835d009a19041538487054a013c5ac8b5308120574a858ae8809f5b2441e87c324d21b8c2e5804e890f2bec57f8b0515ea1b5424a961302ba0aac37c95ac854f08e415384870fce20c419d82ab180a584c60344878916389c2388c3a809b0a14a27804d001e161c02f83f106b6) (ReplayFast.packedGroup 6 0xd4c1ad805f061a0c94199859503da1b542c382d3070e0b2c6488d1927f21bd424996ae85971b542c3810505ee075c87982cb0cfa3dac3e342f7964a0e8437986e684630bdc5928b2f161a2bdc24986f3054608c217bc0a30ec6300460b8c210dea124c11882f710561d742a2934085ef0eb43ff842284631b542c387e30f2613bc41e823124d1009634a86db0e7a0ccc1ad835d279e07b432c82d3064a0d4c01285a905ee0a9c3b2814508590bde6088ce91642051608281d721f5009634a93cf0db61cf432c8025072e1acc248835b06ba18d4169832500be0d4c1ed814506ca0bdc3b741458eb61acc1d691290e8204140a28c1887b71a549e786db0e7a196401283970d66124431a82d3064a0d6c1b4836d07b62e9435983ad22521d040828145180d0f6e1b4805f06b60d4c1ae86db06ca1dbc6558c050b0e1bcc36b82a50f264ea2161c369058630121b2c3532716341a17bc5870ea2305468093a90dae1bcc3c941cba3da44840b691b4804b0d7436d873d0cb20d4c1ad83250e621864012871d0d860d9405882d30e460df41c481cb1cf20d7436d873d0cb20d4c1ad83250e621864012871d0d860d9405882f686cb007433241cb8c2e17140e585c085ef1b6c39e80250cb24f3c192830d06b60d4c007835d0dee0d741a983250db61cf417b87230cb24f3c1fd82d3070e0c341ad800f06ca0f6c66a873e87b74f3c192830d06b60d4c007835d0ee50d962ce8cd50eb10bde32b85c2804b0df436d873d0cb218649e782d307120c9419a833300be0d6c1a9800f06ba1cc4243871b0d8600941ed836509e239e4ae382f689e30e241be860086cb003c1a9835b00be0ccc19a83250db61cf4243871b0e6218649e786c3004a0f6c32c836487b71c6c30b8401277e58d423983db0e31121e36d873d0cb24f3c192830d06b60d4c007835d0e4a1bf42788695090e1bde37b8c11139233b43c38ce90df22c8237bc325061a0da41538c9f1942300c64e85cd054a1bda2d4c3530b51121e34a86db0e4a1bf49e782d3070e0c94186835b06a6003c1ae84870ee71dcc60a836918091dce3b782c30eb327243a88d071a161be62e686f685870b0c1b482a5196a32c433e86f6890f1b6c39286e9279e1be439f86d9020a0a94371912922663b4424387c28e7f1cfc1d6836918151cfe91d92610cfa1dca37cc6db0e7a19649e786f90ee62bdc60e80a30462566c82546f9820a44a4acd86e5875a335400446958db61cf432c82d307120df41ae959b1cf118068f6856d249d16a63728ce089e34f3c36d873d0cb20efa265c113088605f40c29084891746b486f82c1233110b61b48c02883f1bd437886f319710bde15782f6882b0574ad195e087430a9439f4355854a1eaa19dc17102de439a17bc55d056646dc163c36f0eb10ad60c99158856705640ad8d1c855f15043c74285a09247140b8913483b70da420f40f9854a0aba02fc0f906a60a140078d0b0d2a017c07c835306ba0a1459180a3074232141ba81db02b6340a142c28500be0acc1b7823485670564142823900be028c07c835b0db60dbc94987e703b6312c20f8de10ca609b20edc1db00be107437f835306ba1b6c39883a109fe1ca419a838902ca401c8c38f090d8e5b6c83f818522810a1607c800f06ba2d6c3db8b5507422c4437a8661261e2d4a11ac159036205da0edc6ff0db60df439484ff01f20d4c007835d0f9a076c3ef8d0483b71bfc36d837d0e5213fc07c835b001e076c628874f1895076e1b1805f22f21fa43c481db00be0d8c15286ff0db60df439484ff01f2003c6f295cb17ad017e142823501f21bfc1a9835d0db6017c1d08ef909fe172c3948ce1166a326418682a504724d741b386f726c635546a8889d0b8e15342098d5680bf0a1411a80f900be0d4c670836b178508d607c800f2afe0d541528235098e0acc29a8601112a1d3c2228369256a182c0b342b39bca32bc33086f5261d08d61a983552afe03e40078d3b085a08d43a78dd51bc61bc498742358db60d74abf944f0a0a140c6cd83250e62163c2f38857046a0b1c9a282f725c908d639886db01f255fc32c8355289e366c007835306ba0d6c0b286ff0b520ad4216836f0676163c19285030a0a179c42b82f90abe13b436082b3008e07fc2de88f504690cee2c7804907ae16ec1ec84cb091e105411ac633046a0cec3f493370df213c424548578f3601fcac38f1e8f37011402380028df31d3c6c646e586da1b92332c01b057510b66ed8bdb24da570421644c79bb6122e3a78dd4885b0db4437879a86ab03e41a9800f1a160b16abf8694850b0a1407c835b001e1d3c628428581f20d6c142957f18950a1607c835b185103e614280f8838f04140f140f989160d6c1a9835d085a03e460d83552d4103e624581c706b60d4c00786db1df2172c07c8c191842304420480a310d630742e389c90b1219945c840f9838e122c1d0810506b60d4c162878701f21d72162c6ff038e122c36d8ef90b9613fc394830d06a6003c37b86df0f8e200c1628ce51a46347c9928cf507fb155c26342c58dfe1b6c27f8729061a071c24583a11df2172c1be86df0f8620ac37b810505a60d4c1ae82c52c6214bcacd83fd014633a42638cde885b122c0e386ff0db61be41d08ef909fe172c394842d061a1b8c3e1929d25d521263e1883fa53a)) (q (ReplayFast.packedGroup 6 0xf6c11882a5006a0414007802500be1b6c12881d7115654342e585cd0f86366c996929d0dfa56c465c4251801e017c3a78e06846303e4007805f06b60d4c1ae86db0cc208c412882c5276a30440f68af884a331649da8c2a846300d4007805f06b60d4c1ae82a1001e0d6c1a9835d04a22bdc1188c1884a31bcc3308251261e2bfa162c35b06a60d7458081ed18350a8657e8c170fde315a07cc74f001d00d6007805f06b60d4c1ae8035182a311c1288afa806b0a8401a80f8858756d49448e5283b7485c91f82c1224103e602f835d01f21ebc5a940f986ba017c5a886f306a62c8c1528a610fca0dbcada40358542003c012835301f2076c42387ad006a2ec20edd2c90bc6172c41b89c881f30a8436b8587001e009402f823901f21c040ed957f0e9e32bc6ea95ab1acd076e012800f054203e437e87010472075c0ed85e30ab2211c2d487ad250d076e65981db1aad03e631b86db265a172c07c42a1801e017c1a9835d054234041628b228543003c02f835d05422d445a986610de64c3a150c00f004a017c1288dcb07a237342c48dc70cc205ec6a7957f0e9e3722128c66103db1bcc2a992a6801f017c1ad800f06ba0b0c0f68dcf18a22d6c152839683db0b0c0f6805f06b6003c1ae86db04a230345838c5b289e366c24984ef0b960a842108c352afe31bc2528c6485431b6c1ad805f001e316c1ae8b0704721c04012873118ea16341e88c790b12199c6328fa1089600cc1b18c3505424bbc1d984a284a30b0c0f6802500be003c1ae86db054a1b641658251163a2d9c00487010de6124c1e8839b2bce2e1a128c00f05860a940f6805f04720c3c1288cba861f0b0c11c86db001e0a9402f870110a23804249883f07350b2e16182a503da017c007835d0db604141878d9b0b960b2a187cb1d0bf23302165c1050b0e1b644558b6709261bcc3fe885f1dce205c93485d3168255fc5bc42c383da009402f835b06a6003c1ae86db1a1632442288d19165e366c2e582c307a234d42918763108a33b440b957f0ba634b2161c6db1b36513c20184ef001e0d4c02f8d190de6342c24984510db204141ae8b2f1392162416182a1059634d4a6687630a1a4ed467642cb8db6366c2e5944f09de1c0401287310b1a12bc40a936110e607bc18382f929150b0e36c8cc483db009402f835b06a6003c1ae86db27f207b468584511a322cbc37a81050db2124c16189c90b121e4c3e1880f2a1a07340eb8d350ca658242d742c38dfa0f4499686631a6907b61ad800f00be108c1a9835b001e4fe4012805f06ba07b41618b67061e1bd43f287c52a1a075c70983d11c3216249898e0085871bec1ae800f00be00941a9835b27f207b424986d906d2592444a82c310ce0da47d08e3685870da437e83d1265a172c7d087d683db1b6c5ad95b126c64a7444e81ed1be61bf41e885371bd907b64338dce804b017c1ad800f06ba0c3419281ed004a0b0c1f882cb0847316c1b48fa118c90fc60f6835d001e0d6c02f8325004a0b0c1558dcf16b60e5e11c80331bb50b2e36c82ab0dc61f0c94e830f09261bec165430fab622d9a161cb1d1976303411c82a504a300cc660402583da0b4c1be8325061a017c1ae802504a20b0c1528397061e0da437a81051d8e5882187c2a516260c3c0194397962a0e5c5b043db8e9e2d8a1cbc2a50db2124c37d82cb0f861b8a165d29d0f26184498842c384a207b4192805f06b60d7457a8afd06d23e8457f426d89261beca04425183da08e40128325061a0d6c128826d0dc60a94424426d980e1fbc601874f2afe3022128c1ed004a0c94186805f06b61b6c33083690e9e56c43f387e526c644943e2889d0dc6094442a8c5884a34ed41288c2b1f4230b2128c2391c222062012c1ed064a017c1ad835306ba00941b4876f1956301411c82a5195a00ce0ae834126d63eba012c0330cc207b402f835b0db60b0c0128c471b9a45e43a785890fce372438b93b51a9e10246e3402583da0b0c11c8033004a1cec192835b001e1b6c7d08dd904a2312426385590fce4ed46eb826d1aa10b0e02f81ed06ba0b0c5a8403383da0c9402f835306ba00cc5a8876f05873e845a9403386b60d7402f8325004a1cec16581ed061a003c31e82c306ba0d6c02f8325004a1cec16586fd03da003c36d83971bae00cc624439782ba20cc40280331b950d9686c918702e6401a165c6db06c907b602f8353001e0d740f682cb16450d962ee83f1132a4a6433b861a8597342c68082c59a0608c41628ce08463126c11841ed80be0d6c1a9800f06ba0b2c0f68af7182e30842498c190463028c31e8545261507b6165841d03da0c94186805f06b60d4c00786d9046234d46488d1927f2171c37a84930dbe1a8c4e44231859610740f68325061a017c1a98231190e345437a82a30b8e27242c496211a2108c616581ed004a0b4c1be8325061a0d4c1ae823107420bde051810506b60d4c04287ea8597003c1a9835b00be0c9416581ed061a0bdc6488d1927f233b436f957f0f9234b440b85d285ef017c1a982f719c60d56abf874f1a250bde01282d306fa0c94186835b06a608c43c3957f0e9e0d52118c6f30926041436c86df0f86206c3c9874f0b123b1c4e4874127ae3b5c2b98d2883db0c9402f835b06a6003c1ae823103da0b2e6088c212afe20ea0f6c35d001e) (q (ReplayFast.packedGroup 6 0x12843db44c98a0a563c37f84430992059439087c7868e0e3a264c44302ca121c1a384c90f591ee63dc8183031e3c2a3dccfa503023c623dbd41d0d291ebe2d184ca8e773b5439d8f348f5b1e4cad7818f031245c23d5c74f24b91e8e1bb836f09311dbe0c4818d20dd121e3a98164860319ec3b783010abe3f24b8f8f348603157c33d84610ede0c0439182f1090d0c0637f83910cf61dbc2818301071e45f426547939a2e47f2178c7210a0a1ee417896da8f1f05bc74045c583060634842408b811617123c2c35903ed18b63a7874717e9188e020803b2171118e311862d08c517be36e85ef0e4d1dee89791bd02e241123b9d33f2aa213b23b7c3ff0ecb0384246475b8d4a597a3acc8bf16f5118606b95ec882b105423047538e664e8a32ec275204d171632e92d08a9f171489745458a9e15242a28da28a9f36bc2a78e028e7f52ec9ec83028e7705b478a471da38a44d40b691fc8e370d44666834c8e3341647ed817121091a5638c8695030606248a24719a31a455c0ca91fc8df305640ad8d268ccb53e428940e581ca058a262c6f92ad512968f282c121dd125e33291fe890f125c33e8487240100e60b98038892f131425240c7892e031a262c4c52be245a238bc18302fe42fa30dc61b02de05b47f346f986a2059237bc6a9299e1c9a15bc2b7004d1ba6b5d838e8cbb197413186328023004487c46038da2180a373d73b1d25125e06784968daf42648c8819122b51a8e8e3816f20951a6e1bf83968cbf0e1cb7f4637852a0d82012c0250c6e05fc0be90648c6f422c0c8914c8b5b035408144cb8c6a1d4a221c637099616b422145d58bce01fa1d2c5d5074a197c91b4695a38a05f48bf42cf859e4f6232bd157033a4252243c4870cae41ca332d13702e6412a312c66523b10046312801102de3f922e9c5d320b119968188173221d18a630c8629087d198e12580268cbf09ec910412581d2049232bc189217d18de26591448b4f09ac807446188c2169c9058219246518d654e90dd02de3fba312c01121a9186e802817321ad18467608e6f1d7e39a40b68e6c8c033ff40b990cc8bc7455c8f68193231917561ef83a48b8b05cc822412f825e17122e9c1731fb517461e088e903463bcc84445cf965a57ac72b45cd803a5ad22e3c02d006200ac7f545c58a46430c09890e488c3169c230402f805a00bc0158fe28b875cac76e800887370b8417491d0872f0e6c1cb45c18b223e4a2cac03d0b2916be0c6905c872f1e8c1cb9075033a44e22d5c2df229516a60be8187031246da097c135025d029604780a48b4f087410a821b082a484a230c41508c1167640081eb0b261b0a20ac20b29861052230c217043e484205bc4610ef602da2cac03f0076418a2acc047044601fa278c4f12346067489e44f1832e06448b3449b89e2126a1f7c21f07dd11be128846e8a6f1d3c2e744b189622dea291c137026a04b48a744f189e205fc0be904c89e3430c0c8905087370e5c1cd818b030e4172063c0c72116031480844c78e021892262c185031242b2097c13b025e4322258c5d12d091296845914d033e476a063c0cb018e3f5a251c41f0e85126e82790d1030a430224bc0c9019a3f42243c18d030a460222fc18d030a433a228c1851ffd0fbe1f79514889709cc13b9054885b1d3c2d544238e9e4f9a210c2170436483220ac4150842087410792268843105490e821324651056108821f0436488a1f8c6f309890f6e08a945a87ab27446f243b3892a0f521d0c70309d10e6e8a09187030a41fa1cbc397032e06040c9905e872f1e8c0bf817d20d1017e1aa805f02fa060c838435586aa017c3f84355a0ea44e40cf918e868744fc86481711ff10c3e36e85a6847f08fc240848310fe13cc14d838e85ef1b64a3142cb82be0d0a162c14f01c212ca153d43525fe519a150c0431285094609c813d027e4392118c0d32a3e117ca9141e382a2143207cc3ad0011021622283131715017e0bf87f6806b01e4ab94033854a041411e81e2804b41ec8c181852279003e0078661010a017c0198231006a04141a9835d01f22c9c67280a3004a1e1444b947902f2060472940f980be00d4249854527ba20bc012c085006a017c24980330462041436c802506b60d4c1ae86db102612bc277944f0e521bf44e4960107420bdc3c34085aafe017c0198231006a041400783530cc21d3c68e82b30d3622e202fc033001e017c1a9835506ba0d4c019805f164a08c401a810519c6028c0428d108067003c128866103da00d41188251020a5a7436d805f001e00d411880f9276a09446af8239054a21443f780330dd21bf46b185890cbd094636d80f9276a08c415280350db2017c1ae8251166e2d8424a88512c26105437493f684a308c41528035020a1b64012835d0db6124c37982510012194c1e882a116da16243c988270f8612c2150c6f3054a15142ea803284a300d411886d9020a0a9437982510926161c3c986db01f24ed41ad835d07361c0437e82a7092d09462c383ad104d03e611882a5006a1b64007802506ba1b6c33080f909261bcc3a78251058a1e4c438889705420e6a162c5870b1200241e88b7685431c0442a8b1684a3003c33081ed01f308c41528035004a017c12883d1054208e407c8e090b121bc432f8dfe8543003c02f835d07b50946007805f06ba) (ReplayFast.packedGroup 6 0x37a462a8d0f1b2e37dc152853d0de20cf45ee422ba5120ee2072c22b014e1bfc07281a9065a1c9c1ac82790722141428185f30c9e09e423f868105420a5c30797272a82005c1268633085657fcaf4871909963a641c083de81cb08ac053864f1f7e11a437f82790722003c282850301ca11fc1aa838906660c942799543002e0aec4da852702ca0e5438e43558dfe1c9c36e958b071e0d8c3a4835508c62f3c5f782711729118e368846318d618fc4574463854a00dca20863f112a36cc720855508250d564e48cf71a52155445292fd0825039611580a70dfe09e41c885050e3e06cc02280430026018cac580e50e92255c082849a8457029c3278fbf08d21bfc13c8391045611fc00783592b164d641aa803318e634c472682711b710d565e08b9d17a609c45fc403386aa00cc622853d10850d5667f8c25036259a219ec36d07724a247c24271854a1bc4a6c422b814e1bfc007836103520cb4393846903c311fc0f041e986aa3a1a0f0c5050e3502f613c86dd0c9602f411585ee83ab18fc00441cd8ca25714346958f0cea5664a688075099609c40b583b710b617340f441b388fe0a5a067c6ff2aca1334a3f40a784ae13bc05381b3019e4bcc1a89403069e1b4439b888910261d246378105095e125471440cf8366029c12b80cf06b20cf2067c25709de51f4979800f06c2093c0ea800f0a5a4ffc3a48aa1154a31bc6bb82a5020a526c32284a1221e43ac444813b0436033c40992e1074e07820d9c0a70dfe06cc3998391059106ce12b800f1b0e14b46a181b3065a0d645c680a3039a0e04a3b85ad207907360078e51071e0d8c11a41b384ae003c6fd852d28fa31f408281cd21d60e040d941cd83623942053c6ff04ae13bc0538733069e0d441c882c90e9231bc6f28b790da625e4082888910261f140f084af073a1a84a8681cd0caa517a1f4c3252e410eae15186de85930d441a7800f0dfe095c7288c7d1bf62e3408282c907020e249f187af0a820eac1ba8cdb2aca1cfc269846322210eae890828322450b260078dfb020a39440d8854121d60a0c87640a784ae029c1ac82c9067b4ffc97987490fa22de2164c00f04ae350c7288dfb015316b40ac83b31c79029e12b80a701524bcc0eac1ab27fe504c082815902e902a6053825725e6095c053941304ae029c9ff82a501520e3c18683250e92331c08286df06d212843e186072b5102a61be836304ae029c9ff86ff0e9202a439386dd1c861eb445240a989de095c00780a727fe0d8c3a48105054a0d8438f95b50fca4d8c40987c5111e0784a8688a5073a07349bd8e42814f003c12b8e5118fa37ec05480a6836737ec08285270b5a4482054c1ab020a003c6a180a90fd21e241f440a9801e350c2d695b4814f003c6fd8c7d020a350c1528ad906c2093ca3e86ff0a0613bc05381b3071e0c3419284f30dbe16bc05487c321ce3fa494e816f067906ce08286d9054a003c5698ad706fa1e0c39387e50dba204c3e28e5903c20b241d581d50b2e12940d99112814f003c6fd81050db20a9437f871f0e460e3c3c187e50f8a0b240e680a701ca06c40ac90d08f070d8cada46558caa51520bac2a502ea1e0c3c5929d111e51123e4c3632e6d1eb6b6488828edf326c1d692c518bd1d6e61c8c6918ee14d492342cf9a4e14d44e58d26817b02f436e885b059e4d7a390c5e9052e1d2454c8a17148229ec46e864305511c6e2f48297145a2b0447b8a5b152a0064b18866d08162aaa2d7cd4306d2336a2d6cd4306da2ff2184caa70e922b6212bc257061219ec1c396ff085908a611482ce89e3051c1cb44d1808616b202dc05b072d11863a787471b710e66ad7876f22fe061485e430986125d5c230839904ae0c24b5d83ff06fe0e2c1c380e30ab2000c29384f109a24df41c887ab0c5a0dc473c44f184ae0dfc1c595910f590e6612b83ff061203c4071842d028e156402284d706fe0e1c08186ad06060482184c67b04ae0ffc18485af07324ddc1ae84f087331c6c12b837f07160e64230c50508590e6633d83ff298a038c2ac934508c20e6238dc5af04ae19ec1ff8309028e1c6c9bb85148e37095c0a3804509ae0ffc07182950b5e0dfc1c595110e420d8407183ff085a040c26586ad0e351c860a384d7008a06a408185148b5f19ec12b83ff0a4e0d7400784f1806a1452230c67b08c20e5a1ccc3ff01c610b429b86ff0a0a040c02f83990eb512660cc908e86ab0d9c1b9849885e313c4390425785e210b202fc05f06aa095c0c485ae807305b401c42f1801e149c17847b9801e149a072d37d01c91ede3dc8f391e06066c79547af81b2562a230c45b08c10bc6178842c8ebf03c4a34411f823e1d7a37bc6b10ded11be09a846e80bf055c02f42cb86d20b2a18bc217062d0a36107828c8ed30c34464466581b2199238bc1491ebd10ce1fc84328ce31acc44344db8042136a17ad14905e9113e381844e89ab19c43b444a18da6364a180c70312710bc6282850305e2563c007867b0b1a163c7bf867d0e9e3f2c26a93bf02b60e3c8be8f1285e31414250830105e113563a38e2c88c743f41298ff086035444ac787970f5d0bc625084d509a60c04282846305e25444ac7838f05f245f4aec867d23fe1c5c8e34721a15241940c9907a89931d3c3a38de889430c0437f85052b1e132422d845709da)))) (q (q (ReplayFast.packedGroup 6 0x108406194d1007e3ccc1ee8f4f1d0204ec7da82530511073629680330152140c28286ff02071aa40e680e30205073631086190d1a5bec3dd40e581ca0d3ca3e803301521bfc35481310e4e53ac28285271f223d3c76987490582427c4b68fc7017a157a072c0a90dfe00cc098970b0d7e141428185270e92039484f8fc72b1e134c7ae838e82631c8c9c340a9815200cc35e86b70b1a1aa437f8257069e0d442ce947d02623794637945f020a3b0a098c03301520d3ca3e865f0e920b22054c503006653942c6825709de02a46f28e511c8634b471486d10c7e125439b8889102612bc6f28e290b1a390c04f83ad1aee149c314810502ba31bc78983592ba502a6098824f0066095c1ac865f0a4e51f47bf8ed32e1207340548fc6839b027c01884d3099e001477b94f31f6a04b414441318066197c019852706c23dfc1968f910436027c01884b50a823f1c26984cf0abe001477b94f31f6a110409883e50ff6214a054c7491f0d00ce00780330a0a140c054838b06fe23ec0b4c045008608041cb40a982d202a412b8de51c5239442a683512d062de20b4c00f039a00cc28285030a4e23ec009801502d202ac085838b0995073600780a904ae394412b80a91bca1b447148d2d02ba2a9c01985050a060a545f88b7906da191c44840a9801e149c05480330a0a140c0e684d3071623ec02182010885073601980a90a4e1414281838b11f607060228043073106ce24a9694828b42f40bf91c48153003c01980a90a0a1bfc281837f028a035426893c501721ab4125834c828b095c019838b06fe02a429387330dfe0e440a284d32aca111422196bb06ea39e20a2c03307160dfc29385410f2502a605480330a0a140c072c38b06fe23ec0228043002600540b083968153003c12b853104ae1d240548d42819f18fc15440bd88ea0a5a053c32f00fd013e1529312806f0aac1528c06806700cc1a78351006e033c02787491aa62d546258dd52936028c13f404f819e00dc28186ff014e00cc1a880bd07f6003c296834f04f20e4427786d12b361d24027888b1112200c40980e5160231ac3b78c2e81cb041489484af0dca12546b440cf806e140c37f80a700660d4405e83fb001e14b413c83910a0a095c06780e51aba37a45af8ddf0c92028cb1788070f164f82072c34f001e06cc00783512b36171c1a784ef0eb60394082910f223244dc8948fef043a0fb406686e51b022d140e08145297611220e0ca09194635c418882fd06e64b0a072d59b07120ccc1be82a1020a39e4875818b20b1033e28186ff014e00cc1a88037017a003c296834f04f2141438f927f019e03946ae8b5f18aa37c405181d7204a5b6ca3b95c72a62110a072c0330a061bfc0538351006e02f41a7927f0b960fec007852d04f20e440728c391616070463b40e5820a43ec88791292b363fbc1298009075a2d1201bc0a70c9e00cc1a8803701ca3efc23485052b1e0fa43a48b551bc63634657948117ad03963278fbf08d2003c2828b5f1bee365c5ee800f2b1e52041f48cb6806f029c3278fbf08d200cc1a8834f0dfe09e41c885050a0600dc072847f0f721d240e6833306fa0c9427993eb05420e9448f41cd8e4e1b742af804f1116369c89a8105160231b461f8b9518be191c11b965281cb00dc01980a70a0a11a41a8847f0e41013ea3388a5001100de053864f1f7e11a40198351001e141401b8b7d1c9a36e45fa800f2b1e52041f48cc8806f029c3278fbf08d200cc1a786ff04f20e4400785050f721cbc01b86f1009e563c1f4404f8abe44d40828c45181e2e7463483731c9500de1a7800f09de31ec6df97011c7100ce37f80a70a06039401981a9065a0d6439380bd0bbe00dc02787491aa62d5468283b51bc2378c11c85870cce18546ea404f8dfe06a419687270bbe003c6ae8b5f1a1e37dc6f889810472190c33386151bbd00de07285030dfe029c0198359017a06a419687270bbe172c28280370e9209c40f08475009e2cec6a58647055235a2027c6d10c8a3a7c39b80091b66390444582392cad00de37f81a9065a1c9c2e5800f09de00dc6bc8b7d1a62391c11c8e2706de103a01bc6ff03520cb439385cb001e13bc167836f009e00dc6b8404f892a0cfa01bcb73038238d2019c00f01ca14b437f80a704f20e44282850306c200dc019804f0576354c6258d0514820ed46f081cd29360a5c2c3888308ea2f5cb468d8c85771d24027c5030dfe00dc3288fbf001e14b42828de91aba343c52d8df11302073414b864108ea2f746cb836d047a013a019c0e50dfe029c00783610a5a09e41c88033039b141428181cc806f09e436e885b2b424cfc2e093148067029c07285050a06172c2f480330e9207841388475006e2f1c74f8bec806f1b441b68429006e35cc99d8db2806f18fc74f8037185d09c62f485f30b960a5c5328e9f13e507866738e9f1a5100ce2f483fb001e14b437f8279072200cc0d9cd7918e6501c7234033801e14b42f483fb0dfe09e41c8803317962e74a038bf6806717cc28282a109de17a4167827906da00cc23a8297152a0f2450540338dfe0e44a9d803281cb1bfc05380e504e206a419687270a0a078452081b283c31d2405386ff01ca09c40d4832d0e4e0d64234800f03c109c63278fbf08d20aec3a48c4b1a0a378c1388d8c8577193c7df8469001e) (ReplayFast.packedGroup 6 0x1d6c2fa827f0cfa116c35186d688230d9442496ab10a21044292427f8f322e2c13f874d0e0e12c49cd44118aba486c41b855f06c251f41d0873102ca1964208810f02225b040118021003601ec03c85fd03ca4c841dd843f0e72116c0fd848f0eb200940d893e70cfa1b5a428c55d243620dc2af884906c251f4326846908aa13a4352936890930d941ae81650abe212442885290996393c23a8fb108b6214e1c0810290a30d7442248498abe0d7442484751c9d21262af835d24360594b5588450a52211e22d8442908b21142af484382b6056469143658abe0d94421947708d21cea421c35d06ca03647d8855f02ca0e0472784690a52034408143658abe0d94391873b88460f521b2c55f02ca0d741378263108e393c2348365108614a400e801b0e76192c49e484786ba157c72788430036043a422c4691c9d210e23a8469015920fe0918127004203cca4b483d8a4e040a1d0c3d90741118e231909488631bfc27285e509ce01243498430900b448c0b991ee8f7b149c73c82a9070e189413b840f900a103c5bd479f84ea423a29bd115206605c48d44245848a3332184c537061111beabd88ef0e590a362378a1484ff2e2c3a6827e83f3083c13a828d03f21e7c3de483b97165534a1848378d561ae435986bd01d920ce40a81db0a7a2c02413d1f90e1e47fa40dc6ff2afa13a240cc4ff1ef5205e0058f7a902b485c91b82532079082610492f4900f5b0c5bd48058e9a1d245ff4801a07648d412992148fff003c3ac44f788f614aa104c4f704111ff60e496548b7f16fcb8d405d8222043c039805c8ff70e4c1f2952b0795150e06e85428fef1bfc3e842e9a192440417491148603092c18047f1842a086c10792028fdf1cccaba47eb82e6432a3f1c4e5009224622f2c6a50d56139a237c46f1fda05bc86d446f82e605b4804425188de09448ef8137027643a2282c5050a0601fa2eac5e50ba916ae2d5914e8fbf08b40f247d79f762dea3e8c111021e51f43c047cd82924b9a12ec1d70c8609723e1c17122651eee5b080a31abd1ebe3a68d5a8f5b44cc8fc8173208d1e963a4874d18fd1e0e918920f058244423b7c74f0e9238823aec74918f91d6e8ec91a502de40c239fd11923c205cc81a472f89960d1c73c472388d2566a34bc6f30d2d1bee37d8e768e43361c3a58d888e3f2234a0546918db21a4238dd5870e591a5e37a86968a3b04140d9417b881214740bd46e78dc2515c53346e58816102466f46df8e96380a348c58703ae1e9228ec6910a391b5615680f48b9f173caf746d397fa1d2c5ff40a78352029a34fd3731c7d029e05387288d2f1bac65e451d8d3a1a5c34f942d0a391ade3a28ddc8cd34bf4a4d44f589ea3712331cdc30e9637120ecc7d906b2076232fc4b9096e45da32ec6fb27f9015e36a80568caf003c1ea46558e1e1c4491e461b8dfa1b7493546158c3618522a7c54f23e9192eb088f3284570db411590408c8f1d1c69646459e6e3b640b98e8486cb11a47dc433b86ca0cec80a816d1fd1086609a82188c2b43948098171230902de01d80b68c030d4c72745ef8d6a1c9a258cb7b096253f22f1c40303c50ad613895f881370ad404d45d3897212dc8a945c188f2461c0d091388b5f0a64b62456d8ada439a2ced1e121d60b048e6448d80f601cc2464103820642d48b881912369040e0819085032641ba2b6d051032e4342298c5310ada45bc0c890b28adb064c0cb906c89a31344267819320e114f63a68749171d114622891eb08a2462c0cb90928a63420c8d9819d228513460cb84ce88c7062c0cb918c856b118c15a44cfa16e46dc0c89172894b1c0439486ad060d128606680c91fb111fe23f8181168d11fe8db818b210d118e23185a9228e063c8a04479832a066c8a84463830205f48b9445188a246cc0bf90b288a306040c590828897117c82d4441a03a11447ee4429a16e45cc0c291ee884349945bd4037806e1d721eacb7b0e960f5205ec0bd0cae5972207c74517e90fee380956487df31cc3a38c6e87d30374acd8ccd03790ad615a918e864f42948b18185239d0a7e0719587053e58f41118326879b03741e643df86ea11121e4c1a923d10ee609f83ee874b1b4436786d318990e66192872c83ab191c0ea437386460c8403f43558ada3ef2198c74516f5029e19880a6867b0cf42b3856b23f1086610c8668867b499c2b691fc865f448c92082c124310c4684b819d22b10bf6328934a859f46dc8918171207d0b264b795690e390aee30091568553174c84a42a1a056441c0b991d4852b44848da817120790a26381930284ff34b41768cc6839b0734876901d02e2463a138c27104fe09cc13b8fd484ff19747ec427183c205c410ec21d04e609dc83c421da0fe09d48ce41e18896440c13a9056839b073486f816f1fe107360b9816d201903ee07d96650cc60d320c3c74d08f104c68bf963b2389040e0cb819d2289039689f907d030a4612054c0a90bc502f605e8187030a42d205ed171031641ba054c0a9030e05f48da40a9a28a06048b84033802a004c021804502c61b9a005c00f0066027c35e858d0dfe02a4072800b155a2904b778a990a5e18fc1d689f308d2285c45a8a7a8017073405485030066141437f82570206027c018858f0b221aa409888fb2e161c9c7c8800b1efe3d9cb9f80bd29d6)) (q (ReplayFast.packedGroup 6 0x15e4043868d090256cc03c83cd06b604421e6c57909ee021e2c0857d0ae6021c1e680710b1e16342fa86b10aca027c018839d0d52173c169835b2a22077ca7794ff0fa210540e9823329e608ecab184108b9f15f42b980710b1e16342fa852b08ce55e46754087a996543c043958d06b2486c02f45798b9e11ec241862b0b0215e429545cf8afa1604325857905ab01c4aa6858f0b1a17d404f88c50b9e0b52325c43701ba18ae42880b28c2355342e745e3aa9a1c82253c37f094d16467e687411f4d129e3228741094d15a6038858d0b1e2eec2b44579aeae18422b4c0710b1a163c60f456189521dc228bc57f2b15139e7bf8f6704ea3aca109c4e7043e084c7ac44e79f2e08447b64219813e00c47a78ed304323f2a005c4ff0015123eb9194bc86ab0d5479943cd836a3c8c0668e6e85ab3b6c7e24233891e027a0efc857273a3cc20a5cecf2a2d01c60ef80710296002c35886a90712178c39341df80e2077c0a683ff05a9077e038814b07fe002c0ef96f10eb60374325921f2ba6093c4198f7f013e163c2c893671f6a0f94286814729e60014095809f00621bdc33d970b04664b8216ac14b00161432038c6b10d5201c4394423390be18aa038c071065a5372038c8450296027c35886bd05aa0f34038875b1f7a3aac2738ed31f8e3ccc77b84a90ad212e46e44071801e163435886a90e4a163c39492cb277e08cc16a814b0a5a11a4b7d8070879b052c3dc864a85ab077c3ad864b1d5607ec1e692cb0b1a1ac435487250b1e1ca49df8469029615820efc00f0a4e052e28b82d502965484a8885790afe3f1c0ef8ef68af30b540a595210af215f43c7414b85aa1ac42c6858f0d521c9439492cb0466052c9df84832a8650340864857827e04f479347859e6e3c5c0b78e848c573cfc7b742d58af218ac3ad858305a918ae2be82d58a2e1ac42c6858f0d521c9439492cb04664efc238848300e355e4abb807104761aa4358872906fa13cc16a8a308af315e4284862b28fa03743c2485186ba14aa315c62b10a2215c32548599ea21d047a1485782ca0d44ae948518b0615e2315c57d0af3215c35886a90e520e2442c80dd086e219429545178af218ac28b857110a21e3a28bc6b10d521ca4433814b0a2e503408448678c5615e42b9875a8c5715dc42b85178c56145c35f86a90d621ca41be834c8a2f15cc28b4865aafe0d74059485f842a083c79e451782ca145c2bc857710b31ac42c6858f0d521c943948401046603749df847b1f724b8c32548578d6216342c786a90e4a1ca420083cd08f64efa28bc57902ca1e3c2b886110d521ac428b478f8f1e3cca428c75b0d621aa4a908849811a1ca22bcc579108b1aa435883890e5120de5bd825527011ef600a87bc8b6716cc5354807900e1d243a68ade8657052c1959543021520ce3ad96bb0c951fb63108619224e1a323e1c06900ce56ca3c7c78f1e251ef6032810a8c03188430c868d224e0e3a0bed5890c0205f41c080b1069e0d6c0b2883301c23ec4081476989be13643f6417d82fa02c41ad884482fb1ef4058817d06b6544429487688c031f0c058417d82fa1804058835b1c9e0a3cacd47c386b6393a300c0b12e9e18023ded34301611806058834f08a7059426542098e921d3466e41c98c3e072410442918fb61efc148434ba08e1f0c8e0417d86b202c60588353046902c6058834b086e05f21a5c52d016308d41a8834b02fa168c4229477016602c4039801b04964d4c0908442869708d41a98e4f02fa08d41a8828f2b8d0d0e1a182e105be3fdc89d816f22950d0e1a182e5204e474c0b7919c82fb05f41a54343a2a23fec0b7914084e319d4229863282fb05f473d823506861ef40be876727c60e2c1c486010f9e0d4c41b93e328e6599420792f504e120de0be8837108f03847d8483782fa0e2c11a835306861ef43b393e3071218049f18343046a599420792f508b609c613882f08c0359943e7860082fb08d41a9817c8f7b08d41a9838102fb20cc3de40e581ca05f48468191229d05f60bf817d20cd20ce9c4855e8fff1d246e247bd8686132c90d8769908e157a04bc09702c50d0e1a1823506a61da442285288ed31ef43b393e307160e24ad98fcb1efe1da47c847bda9fe1d6ea6a8f328d47038496b4601800652e4101434386860d2e3008234868708d41a583530e661a8c1a185288d471a8c1c4838b27c65ae411a834706a60d44add81e5081e0ddc4194759886a10ac3f746a3846a0d4c3518e4e8daf54dc05e46a3846a1ccc1a583470abe0d4ca7f959508a652bc3de838e8bfb477417291d283c308740b681e08a6f1c3c38992428963089cb70448f87ca0fac7d94315862a4b0a1b2c0eb2c290d0eac1855e846b1cec11a838b10a2123a11ac3650686059411a838909960df4258855f1c9e1ce472787310c22001c22d839689630d0c11a848f01c25afa1a1d4dd046909fe33a855e846b1cec11a84750abd08d639d8365109209fc2af84b12b160d847d893e30aba1934234845b08aa0e0411a86ab26d108d61b0846902ca0e842748707040e0bc42988271046a14dc1a18193033a41f211ac7ff0e2623545e48af1046a2efa258c27f0e76123e2af816506ca3b3426544119e623c3c0b78e7e84ff5aac1c7836310920d8490d836502ca157c2ae883728fa0e844288411279e) (q (ReplayFast.packedGroup 6 0x926002873309e61bfc3968f7b2af60cac2dd85d50c661e04124830086574e0c97b42338a9a1d1c30483df04650bd6158837906e61c1c1c78303060a04742ac405380a6208443b42d58e6631a419283fb08920de415883512afa5444a5d838f16e6121471a81d721c243d40c0818b21a64dc4829423fab4a50d46cb423b847e2e2a0a5c15b2d59033e0ad8747257e4aa467e8d0b019e34d201bc14b006e1d1c22286f504750b2e3a38dda8297056c3a38445257e1bd49d993f9029507a60f486611c42350c165844483d3056c0f488b91ba6346c3e58cbe82f74fd422286f527f24ce40a5c6031a150346068814a822305740bd4023821e0444011807b076d0b160ac91f70f650a3614687130c290b0e1b78377177d09f68eb90a902fe468a136d51105a6043c1cb838f00364a0a134c5531b31099e156830684cb14dc32a92528297052c1cb423f99820bb4691423b9a4653646d642339a3227240ad8667117108be22595f484531534364421f8176017a109c21322aa06340c4906c842742ec8fd420b8ffa080a0fdc1d3039901de04d80770b8216a48a0416fa28e3ffc0b7915883e7063c2e041df83be07cc0cd818f034641d20f9c1df08fe463c0cb909683bf077c0f98499230d07ce0c1818d20fd077e23f91ee83bb55341bb86d283a703440a5805e839359ac07a41b5900a40fa0a9c6ad11c1052e0939629025104ee19594dc81c7206440b40df82ae134204fc241047d01560698054810f5b8c0e44077830611e201fc503007d01c6132822880ab011c1e340538aa209b201fc5e50d2500ce1b782c2800b01c4002806900ca00fc28a8032807f04ec019c0e3000b021c01f8fcb000a015401986210c3234bc029868d07fe0a6c06f405380e216342c78052807f01540a58005810e0154019809f073a001431480e1007e01dc0ee851280ef021c7de809f1da612a40ef8fcb073a18a403886210b1a164cb0382670e1e5c0c6f7403f882a00ca002c0871f7a00cc038809f006200fc7e580772a0e544415e80051dee00f40fd81d307723e441c687ed05e901de04381531d023ef404f8ed30952077c7e5807100ee1c3cae1415383be00cca3b80778c4216ba01fc08700aa00cc03b803f2d563b4a01fc08702a63a04038858f0b1a17d433d809f1f7a0fac09c94e70eae5d147bf820b045a033401f415380e2163c2c685f50cf6027c0438fbd07d600cc018947701a2199412782991d660e147698f7f007604e4970821b0fda3e42074c7451ab9015604380551f9604ec019808702a6144ca5f80e91e263bdc2bd81951f8d054e0438fbd006601c40ef857b08e23f1cabc83cc80ab015409dc58300650156038858f0b1a17d401980870af611c41628fc72af204ec2a24033806601520a5c07127f607ca01fc0871ece00fc7bf809f00624b84961824f2e3a1b1c2734055810e3ccc0da814b00aa01c4275953d27f612d413e809f010e07cc7e583ed0062163c2c9812b029a054c0a38ed31f223bdc073821f199e0b6c17282051ecd07ce03897248297021c02a80710b1e16340a58355106d052e0a580871f95052e043805500e2449c1aa8b7b0277021c7de87131f21015603886b10d7a015407185772dde1442071cf9900e21f0c0248047008a021c2c78fcb1ece3ed4a3885b280ab021c697862100aa021c04f80310c32163c2c98f33029606d433d84712aee3ed402083e5045e3f2c34680e303e63e447b3821302761c443b6422f813e021cabb8fb507ca010433d8f33036a01c401890ff2e961d5cba28f7f1f22082c116813b29ea4b0cb8e949109cd077e038858f0b1a17d4043809f1f7a3f2c76984a90ad1052e038858f0b1a17d404386111f950156043858500aa052ca8881fb03be0866238856283bf021c038858d0b1e17d417a414b810e161402a856505aa19ec238814b29ce123cb828f331f7a3f2c0da870f0431052e16a814b00aa08cc0438071013e00c431086190d1a1d5cba2820b297a158c25a8f331f7a3b4c0da8560810f08bc1c58071045e0e1c11d83f503be021c13494ef16f61d3c5c5837f06a621ec46a83d484d301c4a778b7b08220dfc43d8ba907a908eea73822f847608bc1fa808700e2188430c868d07123bba11dc269045e021c03b96aa845f08bc1fa84a704d2077c04380710d62188430c868d06b6486c3e881d30476108c5bd874b1c150fd613481df010e01c435886bd09d6544c1fa951109d9129e117857900e21d5c03c835b04d2077c04386b10fa20424253457986ba532a253c2af0f0909a6134838b04d2077c0438071013e18842c686190b2615e41ae84a70d1a0d6c1c081eb10b216442cb8e448af3021c2bc84a784d2021c20ac07127c61d5a1eacfa31e5109a61ea81df094e0f5413494ca80ef01c403b43d58c32188420a868d010e027c1ce858d0b2648242bc835d06b607ac2e181df010e01c4322856b07a915e630c86210d1a104220ac0710b1e16342fa860106c6021c0ef87570d7e167c117835d06a6532c32284150e9a09543eb8d051bc25a645aa441580e215045bd422f810e149a071c0e307fe08ba208c0711c9d077e043807102f9021e2bc808729ce15cc2be85810aca5c141c381df29de5444a738071013e00c42c7800503f6523c0e9973d091e08ec4918e1b2c82521a1e6c70f0a89021e03886190c42) (ReplayFast.packedGroup 6 0x1c0c1348de5053e37a4ab3800f16f60af412782492d32378214fc29f04da378c1348de50ce61c0c5208a3b147e1cd42109265061e177c84d8de10b5e36345aa87b50f650a7e1368de304d2379437a86eb195e2dec192800b2ad909b66ea86f1054a057c2a692b917ad09a633d86570991096e9838f9c849319cc2ed9686847f0dbcb4c4233aa9a1b4a10fc4fd0a0223ea0fdc571004507ce249854707e2207430593ba83bb077462d41e98a9a154c70041dd86b22d9a0e9c6ad0605026e38081a908961f6203bc09b03e601da029c54d00a507362be8022830759ac18341798ca20e320bbd251249612a4891416f8bb2086209ecbc517ca2bac64d8b9280d7202c9f94033a84a2722018c15f0da20a9439b806b1106184cb404007800e1ca2014c35d16e1008e0028033027a0d7401881650a420d6c007816f004600a461681d31ade1bac1158bc480530dbc0ac8177020a0a94ada87e50fd2204c3e287890dc605e4186809901462dc437582ed00520a34a6c8b150f762d2438385570fa105de1b781590cf6253c57f894b039a319c94980a30c9208e40bb86eb0fce06bc0d692a710064494305866f084e096c94383a72799008e1ad864d0a4233945938c19014604143b18d1f0dc2566c2b9802282df340c0b78c491bba056415286eb25722f52018c35d03ba056c2a69435266e226c41a93630a42003c0c180310dd651b49548bac8307056c2a69435106a4d8c0c1810525525be40078b310dd65a6c57241839062200c0ad93b708120d6c57b80a31b3e17ac0c18c1c83bb14841ae854d02b607746708b3525261fa499b814b0a361a64305930e83bb056c2a684090a364cdc44d883526c6003c9548d0d0dd651b45d841d38aaa17220e6c55508e230f20c1c64d0dc2033cacd9009095251820bdc1b3073a1c4c373416f8aaa059e2388d8a827b0d4c002413b8b1219ac3ba40cfa65e56ecae64093854a0414a82402380460084add810f0125008ea5b95cd00464cbc049cff11fc2060c7ef4033800a14842b9835302ca003c01980310dd61d2c6ac8ced1ada15340ad82ed0e1a139c222831d186900c66ad8cef1ade12542a6815b06de5ab4018883506be4d8cada8c36806700cc0498d231bb60d6c1ae8c652d3e2dba049c40902b60d7404984952bca20d49b192a9165e1534b7640939a1656e41b781668067003c31d86610e9600cc6928ddd06b60d74633969f16e100ce204800f02b60d7401995e5106220d44019363084a028c9548b30806734340888b5c806300c45a1883526c64a4a018cd5b286e35ba002c03300620014295847b0d3d00ce0198573283e1bfc3e88031000a14ac233847d085611dc23d8435086e36c4195855502ca0732019c031000a3814114809328861c042958ddf18d2119c0828db105aa19b40198d26812738142b98cc3022a0dd40678093086e0734a88816e819f0454285917d22e5032e10d83c30631014e2aa8268806f1a04342932f02ca106c24c403189ee15cc00280310a5610ac21a84372a9a11f423b83010fee119c01b83292af61cb440c811d0baa0f7499781cd0e8e15546d6403788fa11dc23383010e8e0cac6d68555006d00c6002852b08ce11f423b954d0e8e13cc6ed8e011b5a19b402984452886319401980311a45014e39685cb0cda124ca1e885500a6348c44b8e37069e186c63286fb1c61024e0e981fb2a8e05ba018c379043e0e3a002c573019e14ac217846708fa11dc23d8437000a05940ad817b02760b6c38383730a9a07348c791c32376403427391ad2a221f4409e803107d6032c049949525e20dfc8d3413b82b605942a681cd2a2204ec7bd816f09ce46b427a8d4519ba0b9c162417b82b605940f482db06e64de40e6918f238646ec80684e7235a544409e803107d6032c04992f1213a469c10b8211233217ec8d040058a5611ec23b847d08ce033c2b984350856001417a824902b6153411f93370cc6226c0bd941519b5001621b8005069e0de41b9937903ba09b40e641dda6f20d3c1bc838f043e10dca7f81dd0369087e1bc8351053d0016002834f02b64de411f882f266e3d4c44d8232800b4de421b84f3069e1cb400281cd2a22043c00d821e800b53fc2858155000a175433c44e7a3861c4c8d64005800a1d6226dc0050ed110e6002843889a300142a144a7800a596a138c00504e1126600287ee891f00143e64487800a4e921f4c00507d10bf600282fc879300141e44095800a0252045c005011511fe002848688f300143a9444b800a5522211c0052bbd105600285a6882300143bc4007800a001a1fac0050ce10e46002839087cb0014b6d43df800a24f2076c00501d90f6e00284da87ab001497343cd800a52ba1e3c0050eed0be600282f8837b00140de43b9800a22021c6c00525b90e160028632854f001436142338d2e05ec66d8c7d1c422e2c1ba83da82f719843a592b519b9033e2b9852b08ce11f423b847b086e0a9c0b2817b027655340b2817b2a222064067417b8a9a0732067c2330e8e5ba40bd87010e521b740674233a886509411942a78a5610d4215842f0ae611ec23b847d08ce55341a782a706570bd412442a78e8e056cb7493f50a324cdc446889b114a0cac1aa82a7282a11141a883790012573cb22435598a225e41a88b5a86575ba46d086f328da2f42180c6ff014d))))) (q (q (q (ReplayFast.packedGroup 6 0x19e0248045019213941cf80450086004c00a816300920324272806700d2470c8a391bf210e12ec50880b5122d01a60ad81591375019e009801502c60114021805f00ce1ef40c8406780c6019403380690195032603280631f02010c022839c802f005c0648581027506461c08043008a133c06f87e102df06748a3413b802e03960098015008601140b1885281970d44b9340c980ca018c0dd80178402005a023c015002605840218045088208bc0b98347296500e61d380bc803306248474017808e006401c898508f600640238039130a010c022805f0a5e005c4ba87451332260c0b7815b0ff21b3c4c4403980860114023839706c6017c2978017009200e40be806d153e104c44a92850ec24ecc4e080c913e6526c1a78956819300e40228043051e017a01cc043008a00e422140478e92005a00cc01926a600640218045068a0e5a00cc019008e010c022839700be14bc0648745002d03261b182b71596104c44a9285284224ba023c045008600640ac82db002e1cd433d8065002a1c2c133810d06c2126c1928299049e148c0728025019606bc06490748033005c00c8745071a275a01cc043008a15cc02f401780720d4c01c835103222b7c3758039126a19bc47b8047002e0114033837702760de415b82b106161e6c56886a50e0e0c7453b896d03ca394c44c8ee726c2599c5608c5d0b9616d44038471063d04ee49a837703222b7c3378049002e267c09d828914ee394c44b881f0986296a09dc99f11ee018c00992d1126a011c021804502762b420c8c8f700c6004c9688043007224d40248047008a01b42248ad1133e04ee0fa9481145a11a450580a31faa3fdc0c88201200100e601c800f126a01240368ad10cd61bc44ee930f152900e609d89dd007223dc11a835912d908d656f86eb054a53644038471145900e609d893512be018c009824f25a2277411e8015008601140b0815906d650843f3912525f608d45058469145a02d41408fcf20fe094c1c0907720ea0b5c01c904e846b018c009824f25a2011c02180a32bf63f3c13a90008277019403180150026005c02187310c9a0d6c086816106ba4b44126828d056e0bb417a890913ae272411b86eb0b1204ec4d58555016a51b43f08899046a364423d89a4827708dc2348675134a0e143248405027626ec99b815b084d0bd617a892f11fa0a94375874d29b2247c238890e85eb0bd423f866f0dd64c3c4a842f585ea2b2c33786f1261e2a3a19bc74d08410bd603280630086011417a81bb09d50bd6375822b08e20e52176c8b1118223c433786eb261e235a146c35d05da0d6c0328015002605840868063008e010c022824f25a20a3417a890306d60dec1cb838b05690bd61ad80630026093c968828d00ce019419b801502c20434023804306f60d0c1c58367056a0bd21a1c047008a0d0c30a428d80ce019419b8015002605840868043008a24244b8801913ae24fc1b88313051a0e0421b42ed91ee22ec00782ec89d705f402f44d78e920922176c8c105da23c2264d33529590c7e18f8a2c84cf1c0413344998c8212620fac93515a207d44cf4267808e0114133431f878a2b42133c31f04cd0ade02480470ce64dfa07bc0f7056e0582239c6c10d720c741c880f4844f50ac9a282270e0619dcb1a850108e50a7ea159345044e0a7c08e8472894b19bc729447f98a6319c24a847f0fd24cdc0a5447f98ce11fc61193571735126624a840927a111fe633815b0a9a11fc4418b9b0932225499a943518a512661a98c7f28da1a3c9ca8b0888ff15340ad931f262d07ee2ba81fa88fb486c2834477a36e0e048c74437a35245ac0c890ae8857126404a43df8e6219341ef44278a9a59d21afc35f09ae4fb2212c5ff281a09e41c84421801e095220dc0f1272d0fc6a9e800b253d09b6abe826d0e72149a1f5c6ff0e52481cabd43c38016078a1dac00b0a290cfe200860e81df057419f80ef0d321a8499b95a70c26182cb5843a7868e110a01bc4ff0dfe00dc77c86ab1f161cb4240848309e50e966c18d4d17961bc40d34037801e00da0d2c54d034905a61d28736806f11ec29583b509fe11c42f881690bbe17cc120941706a200dcacd8483126613cc1d3951109950ed627f847102d217c42f985df0482505c2418933013e13cc1d3811d06f50e9e40d81552bba0f720b4c47b09fe0a7c02286ff009213a436084910aae177c0b489e313fa27b437886ef06c60dd4430897482d313fc2ec85cb053e14bc02286ff009213a424885df02d20d8c1d3934110624cdc773889b0826292c9348ab2874f2a045428a391bce104a0b4c16909fe0a7c0228049103615d4021804507060804081439d8402017a1c6c325008a011c252435f878e4a52195c281081620b43d8430f82be152c20594228603008c2c2425596f6095412442f585da24ba173ca1f089500162ba857100090a7e022906084db11fc37f855c84d355443b9850309c909265eb8377049234141da8dd502b615341348c4b06a637a44939317110509a6124834f1a09092612482691bc9092613687350842092462581a9053e378c2ef86fd1ca90a7e333829f1b920dbc7298895250a50845eb429f853e092462581a905ab1bfc162c00b0e510a7e124832d189509b66f4824906b6312a124c2491b92154c379822b17ad09261b7826d1bc6) (ReplayFast.packedGroup 6 0x23c7ec40d19ff6030e1088364814b02940618189031a3fec2d19068818710a42d1903e814b47bc8a89015033e168c847406983c24b1c003870b005609f401e826d2a4201a48f7800123d6067c09984b9211e030c068808d23b901a601581af035a06242149251011a490405280690436564491c40a587ce02949264069807a01a484e40c3aac6030c9e2426d800e4b1c0f0826d059d034610b80d123950b3eaca80bc84db5484046826c84fb45448b8808d2a4209b40759173031a41a4047816104230d3ca7f41e1a97e001a045d241033e42ba003c255001e001c29391b4800f022c003833b06ce4b1c093d589072d034610d821123ae17ec8e940ab8d6a0b44243408b800e0954007808b2a22050c0dd80d306520dc4293925481170c2406996ab06d256241674069822a558a010d0cb02e23fea003c1590042168c9f1876700d2050c1858373000e1572010c3010b460dcc0ef83970396001cb63949d024e04a4068807900e6008400d80ab25a6156c21e808b04fa03d431392f5069a05ec60d81e107810dce9638717072d0dc60cc905706d705c47ec43018e660c021b4c195219605c42d18ffa86cf4b1c03b96ab01a60c2e2678181830206640ca9068830341fc0cf9140800f0c2c1cb84d308a20ca412a8007001e0d9c0c0818b209e4214124852d095210ec8404367801e0e5c26984510ada092425484630a5a10ec8c481972121001e185825506520e5c269845109be072c1b3856d1e56001c124852d095210ec8f3436786ce05b40bf905686cf0c2c0e5825506520e5c269845109be43647858367000f1b6c0034367849214b4254843b235d0ca6185832909950d0e1ba837717450ca63dc817c86174f8c3b387cf06150c7e10d84fa86170954184c00f10790c061598f0a85ef09540078bf4858b1bfc0d4832d0589096e12d963085eb160401142d790564a74b0b82d685db125417b42d7892a592a165d5e126d64aba15bc00319a60c0a14fc74f04910a5e2a693c8851f51f4a838022851b15342a08e2884cf056cb3a417b84ce2edc147817b08e22eba133c74d04cd05ee133817b0e9a2eda0bdc28f051a2f040bd828d178259ec0d48b91279e2ee45d8835d15ca1d8c23d8bac82f7099c5d886cb0a422eb45da84070a9258c424a8e33105e2ee440987c506b62e44082817b05ed0a3e133874b17790a363a28267977e0a341478bbd08e22ec41478bbd006e2ecc2498553175e0a5c5cf832504ce27241e288692c6e0d8c04f429785b60dec04f428f801e1d1c5e0428d977e003c5e08749176d0a2615481a312dd06f613181bc84eb0594029871c848f091c20c83848483155c27140e9a86a146c204806c816b1c1c1e4406d80da1d1c3a58d5d001e356a036c0e919c201b46ab8667016a003c6ad86ed261e059a074c353016b357412080b501d2338410f8c991786356401b8d4f00da355c468829681d302d46ac80371a9e01b46ab836f0aa6104c44a928528422f0a05ac4d71ab901b66ac828901d230a413a8249178601b46ad86eb096a1b342d8828f1aaa0a342e580b5052f11c46a340b586ee19bc2aa80b528da2264773880b101a113430287fb0b310a360368d5b0dd650ac146428f80da356c37584710bb60a362278d4684eb01b43d740e980da356c0748d4f00da09d41ae8b3508e2351c33681ed06a6338213ac2751ab50a266ac828906b63572144c06d04831d146ad406d848201b410f8ce08483105c6ae901f0bbe19cc0f785af166a135c64c8bc3046e11c443c8d4680db105c6ae806d2aa2216c6aa86cf0b0e407c0f785df0ce616bc59a82390e92092401b8d4f04ce32641b482411785099e2ef81fd008a0e62120c66f0de63e346b384e126c612f4955416784ce059c120426782ce377c16581671bbe1adc23d803702ce0a24681852b02ca34f40ac82192389059e13382891a061bac3a6874b0492376c1ad8c49054a53640b3428997aa19bc1a9834f1bbe31241bb87451bba0a246ed8749049200dc23d8dc71aa219a4729428986a61d1c6ef42758e9a0922133c00f1bb909361ec8557044e0a7c272424189ae377a11ac6270c3e035c1dc421f87f61124192837906a2087c1c7822301ee1c6a10fc0e102860cfc1cc83ff0b060f0a07bc1470195004e00980f683f7004c0fd421380260c02100c01307bd0016009800483eb004c10f40238026008a0e6c0130399029e00980a68383004c2ea41918026141209dc01306e503ee00980fa8217004c31b409f8026027a072c0130481032e00988cc8193004c25940ad80260a5a03fc013126501a6009952e80cf004c4964065802624aa031c0131241017e009891c8093004c19440478026242a022c01310fd009e00980268087004c03f4017802613ca00ac015073617f200ac5ab22a1004e0098049002e0d4c18440138092004c293800f009205f4023401380ca018c02481bb0086011400a801302c2110a024c0470086012402282010ae6110a024c0470aea0392023c067009201940318043008a06ec02f87bd0382563402340678026018c0338467015a01240328015008601140b1805f0b02042c14240498092011406484e500d2153452f4069809201a406480450196160432f9263097e45ea065c0c90092010c02282130ba612dc25c818d20d501a60248045019213942a9854114c5)) (q (ReplayFast.packedGroup 6 0xee1a9835b02ca00ec0d5841d00aa110c90d959b0c69018e11c92eb0ed60972026c74b18a22d6c6f6823f1a1500ee02680632eae4f3c051800901420264015841d06b6003c1c580750cf60e241c09507077e0b94af495d7052a213c0f8803b043609dc0378b5d07520c5203ac38b001e01541ad93cf00ea2d6c070809d210a469433e91c724fe58342fa9197067e16c48cf81bf03f102fe2bd80b0813b0d4c0864075a79e002420e835b075a541c1df81f080c70d4c026809906b6018c02a84cb00cb486c221406386b6003c9e7804d0146002420e816b0b9a07ac8e683bd23e612241d483ad074656748ec821501460274050802b00de53fc46781d121d603fc0e7404d883a566c80d8353070209f481e404580ea087c0078361008a087c032817b00ea0134ad0800f17da018c5fa8b950c7e1f22022c07501ca011203ac1a9293201d2026c21f001e0134032809f06c10136ad080470cf60c94380800f009a038c2ef86732ada131cb0384ef017e1d245fb8af317ba2f2c3e9849f0a721bcc260404d8aca018c1b180470ca23efc3a4804c80c7011c3288fbf00ea0c94031838e81c7087c03a82d0817f003c3a48b9c80eb0b140c1404d801e01341ac8b9c809b003c10f817b009a2fe2031c651008e0c940318074810302fc33a83b880cb0c9404f80470ca23efc031806501ca0e0403ac63902861c0441f81bb05aa036410581d280cb027c022c047064a0e3c031821f001e019403a803708f611c42958563008a161203ac1650ca23efc13c852700ea054c04080e30abe11d413880ad048621b2071c70101c61f44abd833d023a23bc23a8da70e3902060b2855d055e471419e82b280eb002c17c855d0d290196023821f02ca018c13c800f2b8a0e6430e82fd07fe01141f893590086149c0a3844280c7087c3808279008e01f403a80790be601941ea95c50c3a002c17e81610a1a02040318274813f0cb40d4834f034e366c396804706f60e3c04f877c834f0d3c2ef82c50306011c196837b071e03940d3866f069e0d642e585e90bbe0b140c18047065a0dec1c780e5001e0db417582ab05d232fc0f68b1e85570db466482ab1c990bae0ea8749115e0922174c5df083e19bc2e582eb10ba0ba470e8f8d0a724a92175c66f10964c7494288971f1a35242514183865a06a413c8701055a0bd41738182834f069c1bd87a3060219bc18481a706f61e8c023800f1a6232540d8854105e6226444b93611ea60ba4396830d065a0cd4612958f054647bc8eb82eb2b121e7a184c1a706f61e8c007800b27da0c246988c951a3606c408a947b22a10c260d387a306f60c063a48165000d0bd63808424834f568400783770cde069c69482f513921bc469883010e86153468e4301912a1d8445242f5ab42011c2ef8673098e5b14b0382492d42306a0d3c749034e0c94380804704f2003c67882f51392177c339956d098e5b142968d0f0722309459983e919a90bd600795a11a7215040d88377064a104c44c889b1dce143c2b784ef0e5a172c9348d0e834f06c4023800f08d2193c7df89c90de21d2467f86f9034d0bce2a092b485570aac3d442e98b96177cb7240e98fd24cdc07440a98d5a17ba023c0a9053a0a6c1c380470f710b5e0ae82d684d31bfc1344095a6fa0252172c0550e3102ae35680aa81df14d407742e183f6149a11ac62f046909b62bd86a2832315f417a4125832211ba07bc01b07b502a6172829b01ee0e2c1bf80bd024a02a414e838b278a132a092c37f05ca0e2c1c382990dd254c4278829b04d902a61bf82e507160b841749521024a02a2172c38705c9011e02382e485d30e1c14d829d03220b96345872c85c30dfcad081d9043e0a64168c00f06c10b3e3a687fe85271eac222420984120cc4664427d86de09ce1bb817a84db019c065872c84c31d3c3a38e4c83830704396425385d2094c88182e52195094e17082df218d074e35281d28463056c0ac8d24829f053c37c422580aa040a106c5ed0e59054602a8f151d6a05440bf8f3482a31cc439986f91d6a05442bd81991f91054639987490565053e3a3884280ab168c9ac8055029e544422d8694829f015408bc0d30fe6144a086c1590e11039e0698149069e1fcc0864055899601540698381052a064c0738143037615ec0cd828481cf43340b88ffc80ab039c86e900b01fa132c069838b07120e04af495d7052a053c02a8401238d015626580d32016437407e80e7071657a41c495d707020a540a783e300fa045c8a28137019a00ac33e8711109a4bc41398041233e01543bd414f826e086c0668043029e465c18b82530faa1f6c3ce87bf095a0a4c8cf867d0419053e110822d233e471c139867d0e22213208bc4cb07020a54ac481a10509039e86e900b01fa132c0958143029e4514aeb803d01ce089408b877f02a20e2c18f95e882a3132c0a8834b07ce1dec22b9358844b132c0a8834b0286451403d84b5097212ec8e282310ef5083630791c681fb03f404c84cb07020dd414a41e385e60894a5085d683c30b7c7aa87a1041907160e2826118e1061633d85a482c303ac2c18151076903ae1ff80ea8107020c21941338b02563a075c58303c5034600d880881030ffc04040c3a246437c0c990ce80d3001c0f0806901a2030c80a40d1800e4b1c03480d1030a0844075836502c2) (q (ReplayFast.packedGroup 6 0x1a442a481b30f0e056c389813b235500ee01480750d8a0d6c01f811108ce11ec67e96051a16308469a840b2c6214740eb8105105e1c4cafe400f832200ea006cb2f08f600ec5904009801e01ac004835b022200a402b804d00ae00a4375835b007e0034233870d1885003602b80290dd601d4362835b007e04443868c35001a31d202bc03f08f60574074400d881212643878056801306440e88029001a1bac0888009007e003c1ad825b03f201ac3868b0683f30d6c01f847b0e1a2be20e8c00f06b600fc08881d108fe1bac0fc8c4d0f664cc4af941f9801e0d6c0e8847f0dd608e4336803f0816161c321886311321eca0e8c03f06de19b42a4917926c622743a186eb005101d61ad819103f253fc03a81d083f307e42c181910e7a196c9da83532b36114a0fcc111276a0efc0c8873d0cb6185c01f873103f20d4c2bd816507d2153414241f986a61cf432d86170e62003439583e902ca18d2074c54d01d24aa20fbd3ed0e02112a01fc19106b60444007802906a60d7401d81f708f6059c0358e311a46210c01f41f79ad630b459c823f19c9071e9db814a822306449e7406f8aa6153403740a38aaa15346d8406b8e9600a43a3842d014601ac2338dc480d71d2c01487471c7e04441a88d4500d62ffa088c74b00521d1c71f815b0aaa071c31e8bff06ee0a2c11b84d50d3a0caa051c74b00521d1c0518d450cf6178c33081f7038e044471f41f78e9600a43a380a31a8a056433d85e303ee0dbc1ac847f27561fa499b82671c7d07de01481f681471d2c0148747014607de2a68e3e81471d2c014867b0bc60d440e380a3069e11fc3a38e3f02b6099c41a878b28a22312035c06b0fce20c4187418983121faa0fad16b23ba062492041f183420aea070c41b2a4a084a021c40101c2010a0b7c0df061605bc84341eb832a066483741e780aa42520e8d47d051e541c2c241c78e8e2e3a05ac4cd016903e6192938e819f149c032c3370051018e3a58028807f319433f8b6e805300a41a9800f06b611fc118803f0a422dec0318065054a08e406781c702cd033e23f82a506821fa43c493370fca204c29980cf1b2a11a494b40cf8db2041424a825880cb34342558d2480c7003c014835d007e14845bd835b08fe2dc42558b5c807f0d4c1ad8165001e08c423f800d020a437402a806480530d4c01f8029001e33bc1ad800f1a1a00ec692823102ca07ec23f828f03a100fe014800f06a6149401d8cee805300fc031800f0051018e031803f001e028c1ad816708fe08e419c82311c55018e01f800f1add00fe007803f06b6194c37093cf0a4a11fc0fd828f00c603e4036815d019e0746082854d21bd03e6007835b08fe08e437086532d9e4aba031c35b001e11fc1ae8b5d168612542fb82ca807f0d6c01f8063001e11fc15282d7101e0bb41ae80f91685018e11c803f092a003c1ad847f0e0a0b2c6bf403f801e37bc1ae95c316ba0d6c031847e802f00fc00b41cf843a466c13d907a839b073413b8782839b42c482d82c12149070e0e182212cd65a3c0f3409382b2024a0dfc4ff0425069e1fa8848830708b4021418184321572013c24b004d05862c0843e821f05941a982e0821b19ec24640cf82ca0d5c0674107830206840d1819b20b904060d181a120dd03fe842819f2289036e92a819f2169032e10e91a2812b15fc0e64091abea117c8268189045d016e71087491c150076023838b01220dfc065817d03ea036c00e814d2a8e016a00ec38b0196024404a80db06fe007436b84ca81b7007406d40cb803a032c06dd59100a9032e048829b01b6053406540db812a0dfc00e8299053a0e2c1548e7903460b2204ac29d0532036c00e8091012a564c1c580ff0e461c7423d82ee81ff0244023857702f902560a681f681230a6c1c58047012205f400e807f05321a2423d959b0d06040407f8107028256241bf834f012a0e5a080c38b09960e1c9be815501e2025c21540ff8716024490d958929fe1a6a048c01d008e0e2c2c2833d04a9007600e80ff02ca0d4c293401d8716011c07e801d06fe077a00ec0ff053a02e4960801d00360244100852681ff0e2c0e640fd83f605f2071c047071d0306a5f92250f8d022e045916a81430ccc19a807e813b003c27b406f813a01bc0f4409d8142027411440a1801e1b7a04ec06f0e8e07a2037c05308e20aba006c35b007601b41a9835d26ee4f3c037800d014211fa037c0a116b900361ad803b00da19641a9835d01fe0e041c4806f02ce056c0b2873d279e003468381d7013a1d440e9922921a60afc8c9409d86a64f3c0068d0703ae00ec03693771a1a19641ae80ff07020e24037816702b6059439e809d0f4e030404c95d7062632140e99229232d003601d806d06a64f3c9bb816702ca4bac15287e5001a0274071400da5d61f943e287e7224a3b9c152823914aa29446f7864303ae018c2fc92c9250242840068d3301fa04041f692f081ff4f3c1ad803b00da4ddc1a9835d00de0594265809901fe11fc5ae8def00c6343207fc35b06a64f3c01d806d26ee0d7405040e39a0e1534375822b17b1030612e823702f502863a6825508f6013204ec8410f8a4b24388800c80df0d6c01d806d0cb20d4c0b2873d0d4a4ddc3989507072201bc2c28075821e006c0608065aa0e019201dc35d007501be12a80b10679) (ReplayFast.packedGroup 6 0x1c40238299036501c6039835900e101ce057874f013101c60d3836f002e14bc14395b50fce4d8c97d889d082601c43a780ef022101c61b781af05ee0694330823d05024c6c25281f903de4d140b9406586de005c297838706fe0e2c03287490e8e2dec0718b7906b2069c15293e91c5101961b787490e8e2dec1c5837f070e038c67d820480bf1d142db405b8e1605f200bc01d002e0e1c1bf838b00b6017c39d80652a6601cca2e40658e02077c3db80d505ce074c11192c12a3a0ec405c867704d6091a02fc01700b6017c1c593ed019e0cf202dc05f002e0e1c1bf838b0e7601dc02d940f0fb2054c03894b5034e56448b680910ba20b042b5832680b708a40f081b122b214ec032875500b5017e00e805f002e0dfc1c5809b0246517406881de8137017c1bf838b00ee1cecb5d80ab013602940da818922a2564400c409b80be0e2c1bf80770e764df400b838701360d0c10f940f0152042a04dc34f01360f4a055d37d070e0dfc0558109281e0d3c1e9806880bf017c0a3814d003a09241c5837f00ee00d4ac88359012204140d3407b8c8e05fa02fc01d0e760e1c0a9957d0e5a0e2c1bf801700be01cc285815500d208441e94073870e054c396838b06fe038c039807b043e241cb75940f0d4e1b7407894cd0b7a00d4aa2841480bf0e2c1bf838701c601cc0ef80770f6e046c3808303023212141d892c1299a09ac12f81ff00bd046e1c5837f00ee077c00b87f30251005e1c3837f071608c400b8243049601dc0a0811d0236094407186ff05aa16e41f5872d02a655ec9c186dd0492047c1eb8177001e0f4a128cb7b0716077c06a87b70e7602041a1868704c9092e121838b04620dfc00b81df01aa0e1c12a82fb0249090e118800b04a908c6067838b067a002c1154017803a0dfc1c5873b0016033c00b422b803a1cea10ec06d1e3108366288c65035a166c610420589ae025a0f5c4130f31032e0658749160107861148115040907663a4818a826f46dc86f91ad234246642459087026e07820d3c1d90439060e3968811041a060a054c153080602a206dc0db22e1005e00b86ff03d6578c2f281a683d7486ca2192c6802f092411581eb05de0fac192938f002e11ac134422b8dfe1e4c047806283d708c44e3411f855e369c08f84e3079e4c620ecc74f045502eeb7980ba8263068c0cc91b481ff04c40f580fe828b05148c69095033247f20a2c5c5028907260d487011b3607242ee81d883930c7415692e92ae254440e4423f9a460a946324237808e552a04ac0952dd5067e035954d022100660cf8018846706d4a88842883c309ec0f041f983f236d2118c18f0e550026004943081470024051422f8012098202dc00900b508ae004875c829f00240a7422980120a4a10ec00907dd086600482ce842f00241d242158012103a104c0090411082e00487a4840b00243b74201801214f20c3c009030d07e6004846083ef00242d641e7801218b20f1c0090f55042e004810a83a3002472341cf80122faa0d9c009171d06be0048e50835b002463e41a5801239320c5c009175505fe0048d3082e70024707416d801238820b1c00919b505760048e5882a300246e1413980122ff2090c0091a8504460048e3c81db002472f40e980120d82065c009161503160048af2815f00245be409980122e3204bc0091bf5020e004852880f3002441d4075800a13fc37f81bf036e06e41c492db0862049439683f70242179c9e0406d80121be43a2823080cf00242954059a6fa0542020c055088500b6004837717d500162bd8009005a0014ac480bd22fa110a016d511005900de3a28be8805b0024002803702ae0154016905902da15ec0f3402d801200dc0ab802d09a600142bd84cb02ce020c0bf872a806f00242698041005a00142bd80370996470486e8167010612a48dc4037801215ec01684d309be1364002937d02ca56ec997875f01e2136c39780af012e0164033862504ee2f9c01b843917d2062c4134067879a31941a883870316567c2ce405986921cbc035848501f2059c396955503161caa020c009000a15ec02090850ebe0aa2020d59500a900b62bd8009000a155c020949109ba188c3af809909a614bc25a856502b646348e091bd21ba06b40d783e7005a020c8dc84a907261dc41d78059081259d432093088097102c0d2878d0f224cd444e851f0d325b32020c00909ba134c26f84d9000a14bc2b2857b0a9e132c0b295bb08f21cbc020873f04a21b142658157096a1eb438983e709f220a441287dd0fea019c902807900960b7c16e82e3054208142d883cb0b1612749e3840c809755bc18c8497042e012c87d902502e64732033c2db023a55bc18c8497042e086c033804b2419010600480050af6132c99781650e5e136c2ab84d3274e0aa41a4937d09ba153c02084df09b212d40f187ad05420f9c13d80cb0b8e062c036901b0e5604e40628074819700241fc83bb076e121423d823280eb15943b8820f070e1892036cf3521d611f40764065801215047464063ab76058c07887e280af071407a404d859a054a01fc14703ed00eea4684d080530a4418d4027828e1042007d665004e0d32006c1cf01950026032835306ba018c00480750d8a06441ad803f022200a4375800d0076003c6088ce900da33b424a84710902120c66f86e5020a)))) (q (q (ReplayFast.packedGroup 6 0x1d602580748103012c055807581a603a404a8080809700cc1c480d30a2e01ac0228133032204340c2843508ba129a022c6a7009500ce02a8033005e01b484291c5070204c2019c3810f2a00bc1c48153008a00cc185940f0f4500ce1c481530e5a00bc0a1807103720cfc200803300ea51d2022c02f008a06e40384045805e01140db8070808b0e240a9872d037602b4236833f00661e8c08f91b4805f15ec05893e307160e2407483810f2a093c023872d0122011404a80d501521e8c1038139012e01e4068845b0222108c0dd96ab1f62071422a95f9056a128409585310b2a00bc3f8817b0f8205641f391b081231d9c08583890f2a02c4abe876727c6157404887cf074104e62af80050ac504a60df806a8077132c0de826f00750496088855e80e719ec03940918cf6024202dc67b00b5007633d82c68013007400440a181420022091c1c30011038e071800882430604004409d813a0022040c081001101160228008823f19ec0a7409f813e002208ec67b034d046e0bc8008823319ec1364087810e0022089c27f001104461388008821719ec3b24109846e002207fc67b2b0900d633d803481cb0394004404980920022077c1fd001103b6ae2800881d7317400440ad815a002203fc07f00110356ab6800881a311d400440ab84f20022054c5e90011026e2f08008812f19d400440958ca20022049c64f0011021623d800880f311a4004407788e20022031c01d00d6002201bc037039d00660d08018809f1acc2394049803a5712019c70100920c0a018c13d039d002601980090c1a013c0188d0a809f00243a28b8b043e11141ba80330a9a00c4004815b0e8a1d2498b8b8b0492220c9f78d0b009e0024018941706a9013e01883750066373c4758bda8067059c018c04f00c60214222837500621bcc03c81e90012024c03b820d287a210c69188b903e6199c019407780ee0214222803100f207a400486d1012a07cc27780970426158c233834f1a7e30d204bc1ab02b602a204ac34f18c9024e0188085088a1bcc249807903d200243688297054650a471b871f10464f5c0498e30810b00c40048095010a018c10f8d23047e0dbc958408580120254018849300f207a4368954d043e4f2c0e386050c7e308428e8d3509de021204ac0092a9a0d3c0d4807900ee1c04a21809502ca160c284805908960102018c07903d2002470087451716025c222821f1a320dbc018888503b9025e03c8e0103d212545ef814b266220e2049c5870c7e1972019c4ef006501e60048093092a15343a28b8b00f21c1c03b800502b6052c41a9363012e0af408287d121be087c0b240978012024c3a28b8b00f201dc10f941725523082049c09300c601dc03c821f18ca348c0828096812701dca0b819e8063057c01882a50c0e18141a0936b2ba1021636e96ea80f301dc222807906ea0014042823b1a4606fca0b81ab01263192042c0790136506403b8009010a5a9c63240858012519c44487c500ee1114151950d0756075c04283fd1c61026e03c844500121b446d69415112a1d849ca941880f312540048077088a1b4404d8079282e4fe442194048137018c0048077088a505c1a8854d052e5a0c5834097801213fc00282130356210c0ba407780ee38a424a8e29038e0d44696407780122de4714828d2d05018eaa68008809f1d24004404b8d5e1ca2004c009035e04440ad804f06ea012a027c04f001201da027c009035e04441b780ee80970ecc04b400980120d3c0258b8b0222048437581390cde4c3a004c04b171606b43668111001213bc04b8495020a12bc98280aa801303440d6804b1716002438380d502220014109815b0fa20e241c5924509ce0594add806306f20d443ef808f065e073409c404b8012035408880d109fe510c0d6804b01da1624378809b0826225c10f8097009e048204dc09b0011012e004804b0137087c0fb404b80120344126815101a213fc06a8111000a084c0ad81ab0712012c08988188013034400280d1001213fca0f81ad0dfe03540888213037206dc21883890fa20494902872d02b608b4245400982c6035408880d117160024075855706ea03fc109815b07120424042809a821346b41a3924081ff034406a8111044e025c07684950826225499a80aa81d705440b19415112a4cd40888097092a02aa06ac54d022101de03b873a81a304e4337816d0aa61bcc1bb8743112a4cd404b84930157052c08840a98aa63a449d6878d0c16132204dc34f035902663a3874f02e5024600583890ece4f8c96c82d480f701ec1b7837706ea085403b8045068501ee1bb821506de0dd41bb8077008a076203bc229043e016a038c0710376050c067805501fd01c61c080d301b2033c038951101fd01c606782e5050a068c14a401f81a61fcca52400f81a602e400f801b001e0ac49cb4069802e0e3a032c6ad071e054c16a80ea807f1f640d482c5007e510a023c6a705aa157200bc047002e0dfc1c5817d003a016c10f822906ea019400380692d76043c3974065803a005c0be804700b6087c114837506fe0e2c3a781b1050647b202dc07b0e9e1d240904047802e016c03280170a5e0e1c1bf838b050e011c11580e300e2069c162855c80e308e41b792eb0fce4d8c892889d2142104c038874f045e0f440e8407183d60f440ae404780ca) (q (ReplayFast.packedGroup 6 0x10cb9894cb0f9e04ac0a482b5086e0bc40ec84a104a6006c03082c102e24652016c02906a200b2017c34f001a02c41a88029005a0e249f187672b1e1e5408c80ff0f9e0524abe8153085e014407d402d801a532c19d9511024d000e1a78003001a00b4001800d000a021c090400380620fec1a7837906a200a401a80b1005e0e2cab596b90712000ca5d879500be200401f80b9065d00fe23f820b1f7500be01883fb00d600c41fd834f006a02c41bc802f003100d601883fb006a0c8c190810a806b00c41fd8379007e0d3c018837905620c1438383fb005201ac05f858100ee014c92a403186f20ac410f803102863b2c1c482b70f2a211c00295cf037200a4035808f04ca160403792548063087c018875f2a220de40148e7900ce01ac0424031843e0d3c1bc8351005200c43cb95d3016208cc12a853f043100c6a88802906a2574c397808308d6119409d8068805b087c058402980f600b4035821f005100b603883630012003404d834f0182012c0db836300e20034016945d00b100b61b183890b0606dc0d58071001a0d2404d932f02ae573c01a8075083603c493a8303040601f4042807707ba138c2488031005a085c05183772dda0312018c363013600240db8071001a01d40789275069e0e241a4841b0606048c01a95cf2e36160c997820300fa01dc1ee84e30d5603ac248808502ae07540b4888310560ddcb56803102cd01d61b18071001a0166a588191010100d601a807106c60e2400680590f2e01d400c405987120034046809b06c6012e04295c70f2e019c025403580e20d8c006803500120e3c0db94b1032201fc07780378836020201ac071001a026c1b18035036e160c0dc81c100d500d61c7803500b200da038c071000a0482038c06b06c615ec10f807100531d1c01440a1800a0032048c1f112dd021e10f806a80e30284071406da2fa01b2009d2d3068e05ac005801306fa03d2036c0052b2a15dc2bd81fb00da008c28580bc80db02f40358d4100120e3a01fc063071d00deac8801880530ddc1ba818a8043059407c401f82ca003200cc0190159006e10d8028801f0d3430f8627094d003607c800d00360e04064400d801e0d3c03880f9003e0394036800c801f01c408080f9001a00dc0cd81990016003c0c890b4803f03e41c0802101f2003401b819b032a007c038803f032245c201fc00b035206dc2c1806b00460f92010c0f900e206e4006803703360664080835100420324a88803f20ae33341b54021820203e40068037033606542d1800f01ce008201bc101006e544403880870b460342043c071001a021c0cb819124a9021e0388191217900feb1680b4806f003408080c90b4600dc07c8171022e030a01bcfff032640fa00dc01b00e10036038800d0202032400dc19100a90036038810101f206e40db85832a2202ec00d800b07120d4401b9475016a187c3188245001a1cb40c183eb0962058409b806702624212006c0f9020202ec00d800b006e01c40dc80b5048a54441c580d100d6021c03b800d012100de080801b00160d44b32807101f20e2405d9511071606e40db821f26a60ac403580ed00ee0cfc3ef8303026e1c1c029401b8176007ca888071020203e41c581b7016e0c7415686d5013600fc03581230606003493a8707006e006c2a680d2816f03e400f9511069e06a405d807102020e2c2c19475272e006c07983c701ee1c0c1c4809b01ea554c966800d0f4646cc8db91a3233a46a48d8907f200e04fc107844707ce02da05dc0f90202003c005801f2a2201c40dc81b70712041c01f86d5021a035c05d410d8e0e55c4110810b80d601fa083c0f9001e002c0d4801f00e206dc9cb83e50036035cb3f4101870203e2037c06b00ee15342aa8dae803f01c400f81911e29007e00f80f900e21abc39986a70b060e0c394806c803f1ccc00f8fa51e320564139401f8e66002c038801f00de505c036401f8e66002c35d86b90d5e03e40388f0b0342068c76f8e950b063c440808f070f460c0c2d094730392007c12082c30b7e1c5478d41018e660c743d140f9820203e2054c147035202a41af82ff089504060c8807180e2033c07cc0550289037e04184ca80d301a41bf87c681b704d4096915081af01ac03b40d38136554c76580d183220a12011c21f2886002a00cc023003241a40c691508193041c0b740ad815a10a205cc56704a902d620d82b9272d026e1ac809a815b0b6418840a9835202d41af409b86a2002a04bc3590015025606b80c880bf080402f80ae812315542a68bcc811f183c04d971a8103036c08090bd033a45fa03ac0f900d50166094945c80970a2473c402f811e4e9c06880b88017059400540238032063c0d1905e8017008c067800a80470644005c02f0016008c2d181448017002c0fd8059004603a4131826f09a200ce22c8138801700cc90d817d00961abc35c855d0272002c22a84e88097008c074826304de134422c855e8067008c074826304de05f401980230c96016c08e8159053e041486e403381560492011c02f0046132c06781910995008e017921b008200bca3e8023019d00be017804b00660e0403a8106805f012c019802f035602048438477033a01d48a34081809600cc017838101be01d60a18132809700bc040804b043a01d2025c04b00660644041807905dd) (ReplayFast.packedGroup 5 0x134013812f003608d4063401f8c62189c009801e803b0064007801c803f046c04b401d8c4e004c017838100120cb4024810900ca015a00cc017003215ec00640198c4e18bc007801703220072007c00f005a033c007401782fa0032007c003258e000c0208225001e0dea00ac3470001004e00a80130af600d2009c0150322004c109806d002e002c399801900660076265803b07d1006600a80030026084c0368191258e010200bc0150006004c0358017258e006200bc21300da0644265832d008a026c00b4019802a004c109801500da0644020401780660fa2009c0150322000c2bb801f001a038400980172969004e00980910e5d004e00685a3011203740098018802f00542bb8030802b01ac067801d00aa026c067801d0072005400b84cb058a00ba00bc01d001a00e412b86ff00064b1c169957d008e00a400b802f0049005601c82570dfe00543b38021005d0056067801d002a005c162805d0046576201cc01d006d0096012801500470a2c0f3401d803a0d1c00582c5013619843a3874f02e605fc0f680ae803b005c0ab80030002002c19681e300b60074162838f2766008c0d582af1cc500de2ae800c8047078c08a8098804303640534003806e008c0018020806f008c01ac02f00630d3c00f402f8136003c0744023805e1e54018802302f900c62bd802f806200bc002806b024100c60178577004500be04d801702fa087c192870100160e3c02381a9055a503405482a7060e013cb3583d1245100ae0be801e805306a402682a6802b1d1c039400f87020006ae78007005e00041c4800f071600a43ca834f01821cb404d84c50fbe033c0ed88150195000604d8035000e000c0188007006e001c01a834f0182168c0038039005e00d41a7870b00520fcc397810f014a06d401580cd031200048a890e7007a036c01f81f504364bc427d80150fb652ec1e0831a807f0cd433e80951f3d00e6007802f069e001c001802901c64e3c91280370b464e9c3978079010500de00c810f007100d60078016805f018c1a78007005e1f1c01a800700065b5c9e24035805e003c003800302fa0064018d38f0f8d00be00380030836003c014834f07125ae4a5880b101160f84104803f020a0c4c0c38b7a801f001c03680070006003c01780e1003100be3cb8006801f001ca5880070322000c01b4007800e003c016c1fb0019003e11280070142000c963802928ea072a003c34f000600a4399800d000e06c4007855d23da003405886ff091e0154081829501b23ec2007c34f001a02c438580290006001cb3283510e6600bc004802d07124f8c3b381e50f2a019439680d5001e))) (q (ReplayFast.packedGroup 2 0x4c05580dd01660fa40428112800b024c092400380120e04017834f0056000c006800503f651d411240098012004cacd8085002d002600784cb01fa0032003c00900160d140034009803e189c31783e903520af400e80190e16189c317800f0026000c00482c5013e0cb40248109002218540e280f50d6a) (q (ReplayFast.packedGroup 1 0x54000c09b0012000c00780130002039404e84ca8003004c00180ab001a001c00280030022000400582c5006d0046004800f0702037a004c003001a) (ReplayFast.packedGroup 0 0xc0b280008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35245 : (runProg 6 (evenMask 217) (s35245,get4 s35245 0) p35245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h63 h64 h78 h79 h87 h94 h96 h104 h106 h109 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35245 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3674,Z6766,(R u1 Z13 1)⟩,⟨(R Z964 u87 87),Z4501,Z7486,(R Z964 u87 87)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5313,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2721 53),(R Z5792 u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3868,Z6924,(R u1 Z176 1)⟩,⟨Z1153,(R Z4628 u109 109),Z1153,Z1153⟩,⟨(R u104 Z2073 104),Z5419,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2891 104),(R Z6014 u46 46),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4194 u87 87),Z7096,(R u14 Z452 14)⟩,⟨Z1388,Z5081,Z1388,Z1388⟩,⟨Z2275,(R Z5542 u106 106),Z2275,Z2275⟩,⟨(R u121 Z3029 121),Z6234,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4338 u109 109),Z7290,(R u15 Z708 15)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5179,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u104 Z2495 104),Z5696,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3430,(R Z6480 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,Z6794,(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4537,(R Z7574 u46 46),(R u68 Z999 68)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5336,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2742 117),Z5812,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z243 14),Z3890,Z6951,(R u14 Z243 14)⟩,⟨Z1235,Z4657,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5450,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z6054,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4230 u87 87),(R Z7141 u46 46),(R Z540 u79 79)⟩,⟨(R u96 Z1425 96),Z5103,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2388,(R Z5561 u109 109),Z2388,Z2388⟩,⟨Z3094,Z6298,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z724 15),Z4373,Z7329,(R u15 Z724 15)⟩,⟨Z1715,(R (R Z5212 u87 87) u106 106),Z1715,Z1715⟩,⟨Z2600,Z5721,Z2600,Z2600⟩,⟨Z3503,(R Z6588 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,Z6854,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4564 u106 106),Z7702,(R u53 Z1043 53)⟩,⟨Z1977,Z5367,Z1977,Z1977⟩,⟨(R u53 Z2759 53),Z5838,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4136,Z7037,(R (R Z333 u79 79) u87 87)⟩,⟨Z1302,Z4688,Z1302,Z1302⟩,⟨Z2210,(R Z5484 u109 109),Z2210,Z2210⟩,⟨(R u121 Z2944 121),Z6110,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4265,Z7179,(R u68 Z574 68)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5134,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5581,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z6358,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨Z833,Z4396,(R Z7388 u46 46),Z833⟩,⟨Z1765,(R Z5233 u87 87),Z1765,Z1765⟩,⟨Z2658,Z5747,Z2658,Z2658⟩,⟨Z3550,Z6678,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3806,Z6903,(R u68 Z159 68)⟩,⟨(R u94 Z1107 94),Z4593,(R Z7813 u46 46),(R u94 Z1107 94)⟩,⟨Z2022,(R Z5391 u109 109),Z2022,Z2022⟩,⟨(R u63 (R u53 Z2808 53) 63),Z5866,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4166,Z7068,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1347,(R Z5057 u87 87),Z1347,Z1347⟩,⟨Z2235,(R Z5522 u106 106),Z2235,Z2235⟩,⟨(R u121 Z2977 121),Z6174,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4297,Z7206,(R (R Z646 u78 78) u79 79)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R Z5157 u109 109),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5673,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3331,Z6422,Z3331,Z3331⟩⟩,⟨⟨Z899,Z4470,(R Z7440 u46 46),Z899⟩,⟨Z1816,(R Z5283 u87 87),Z1816,Z1816⟩,⟨Z2698,(R Z5768 u106 106),Z2698,Z2698⟩,⟨Z3589,Z6733,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,Z6774,(R u1 Z18 1)⟩,⟨(R Z969 u87 87),Z4507,Z7494,(R Z969 u87 87)⟩,⟨(R u53 Z1879 53),Z5320,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z5797,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,Z6932,(R u65 Z206 65)⟩,⟨Z1185,(R Z4634 u109 109),Z1185,Z1185⟩,⟨(R u104 Z2079 104),(R Z5423 u109 109),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u104 Z2901 104),Z6022,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4200 u87 87),Z7104,(R Z487 u78 78)⟩,⟨Z1392,Z5085,Z1392,Z1392⟩,⟨Z2287,(R Z5546 u106 106),Z2287,Z2287⟩,⟨(R Z3050 u127 127),Z6258,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u15 Z712 15),Z4348,Z7299,(R u15 Z712 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5185,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5705,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3456,Z6498,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3730,Z6810,Z35⟩,⟨(R u68 Z1008 68),Z4545,Z7597,(R u68 Z1008 68)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5353 u106 106),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2747 117),(R Z5819 u109 109),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z270,Z3938,Z6973,Z270⟩,⟨(R u57 Z1245 57),Z4665,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,Z5462,Z2151,Z2151⟩,⟨(R u121 Z2932 121),Z6068,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4236 u87 87),(R Z7148 u46 46),(R Z545 u79 79)⟩,⟨Z1430,Z5108,Z1430,Z1430⟩,⟨(R (R Z2398 u78 78) u109 109),Z5566,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3101 u128 128),Z6314,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4378,Z7344,(R u15 Z731 15)⟩,⟨Z1724,(R Z5219 u87 87),Z1724,Z1724⟩,⟨Z2608,(R Z5726 u109 109),Z2608,Z2608⟩,⟨Z3531,Z6602,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R Z6878 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4570 u106 106),(R Z7772 u46 46),(R u117 Z1067 117)⟩,⟨(R Z1998 u40 40),(R (R Z5374 u106 106) u109 109),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2763 53),Z5843,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4146,Z7042,(R u4 Z340 4)⟩,⟨(R Z1313 u30 30),Z4698,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2216,Z5492,Z2216,Z2216⟩,⟨(R u57 Z2948 57),Z6134,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4274 u106 106),Z7188,(R u68 Z583 68)⟩,⟨(R u94 Z1479 94),(R Z5140 u109 109),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u63 Z2415 63),(R Z5655 u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6374,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4402,Z7398,(R u65 Z849 65)⟩,⟨Z1788,(R Z5255 u87 87),Z1788,Z1788⟩,⟨Z2665,(R Z5754 u106 106),Z2665,Z2665⟩,⟨Z3569,(R Z6692 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,Z6908,(R u68 Z163 68)⟩,⟨(R u94 Z1116 94),Z4602,Z7846,(R u94 Z1116 94)⟩,⟨(R u104 Z2059 104),(R Z5395 u109 109),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u53 Z2818 53),Z5958,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4170,Z7077,(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5063 u87 87) u106 106),Z1358,Z1358⟩,⟨Z2239,Z5526,Z2239,Z2239⟩,⟨Z2999,Z6186,Z2999,Z2999⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4305,Z7235,(R (R Z650 u78 78) u109 109)⟩,⟨(R u63 Z1566 63),(R Z5165 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,(R Z5680 u109 109),Z2461,Z2461⟩,⟨Z3339,(R Z6436 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z914,(R Z4481 u109 109),Z7454,Z914⟩,⟨(R u4 Z1828 4),(R (R Z5289 u87 87) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2703,(R Z5772 u106 106),Z2703,Z2703⟩,⟨Z3595,Z6739,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z6781,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4520,Z7510,(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),Z5328,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),Z5802,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,Z6938,(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R Z4641 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,Z5427,Z2083,Z2083⟩,⟨(R u57 Z2916 57),Z6036,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4214 u87 87) u106 106),Z7115,(R (R Z492 u78 78) u106 106)⟩,⟨Z1397,(R Z5092 u106 106),Z1397,Z1397⟩,⟨(R Z2292 u106 106),(R Z5551 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3070 64),Z6276,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4353,Z7305,(R u15 Z716 15)⟩,⟨Z1659,(R Z5194 u87 87),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5712 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,(R Z6518 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R Z6825 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4556 u106 106),Z7640,(R u68 Z1015 68)⟩,⟨(R u104 Z1962 104),Z5357,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2751 117),(R Z5824 u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4124 u87 87),Z6989,(R Z279 u78 78)⟩,⟨(R u121 Z1274 121),Z4674,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),(R Z5467 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2936 121),Z6082,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4245 u87 87),Z7155,(R u4 Z554 4)⟩,⟨Z1436,Z5112,Z1436,Z1436⟩,⟨Z2402,Z5570,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6330,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4384 u106 106),Z7363,(R u15 (R u14 Z762 14) 15)⟩,⟨Z1736,(R (R Z5225 u87 87) u106 106),Z1736,Z1736⟩,⟨Z2613,(R Z5730 u109 109),Z2613,Z2613⟩,⟨Z3538,Z6618,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3791,Z6886,(R u4 Z151 4)⟩,⟨Z1082,(R Z4577 u106 106),Z7788,Z1082⟩,⟨(R u104 Z2004 104),(R Z5378 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2783 117),Z5848,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4153,Z7053,(R u68 Z361 68)⟩,⟨(R u94 Z1320 94),Z4704,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2221,Z5497,Z2221,Z2221⟩,⟨(R u57 Z2952 57),(R Z6153 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4284 u109 109),Z7193,(R u68 Z590 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5148 u106 106),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u15 Z2419 15),(R (R Z5664 u106 106) u109 109),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3275 64),Z6390,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z873,Z4408,Z7412,Z873⟩,⟨Z1797,(R Z5264 u87 87),Z1797,Z1797⟩,⟨Z2671,(R Z5758 u106 106),Z2671,Z2671⟩,⟨Z3575,Z6716,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3837,Z6914,(R u68 Z167 68)⟩,⟨Z1125,Z4610,Z1125,Z1125⟩,⟨(R u104 Z2064 104),Z5400,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u53 Z2822 53),Z5974,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4180,Z7082,(R u65 Z424 65)⟩,⟨Z1370,(R Z5070 u87 87),Z1370,Z1370⟩,⟨Z2243,Z5530,Z2243,Z2243⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6206,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u14 Z657 14),Z4316,(R Z7261 u46 46),(R u14 Z657 14)⟩,⟨(R u15 Z1570 15),(R Z5169 u109 109),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2481,(R Z5685 u109 109),Z2481,Z2481⟩,⟨Z3355,Z6452,Z3355,Z3355⟩⟩,⟨⟨Z924,Z4486,Z7459,Z924⟩,⟨(R u68 Z1848 68),(R Z5294 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2709,(R Z5777 u106 106),Z2709,Z2709⟩,⟨Z3633,Z6745,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,Z6788,(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4529,Z7536,(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),(R Z5332 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2738 117),Z5807,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,Z3884,Z6944,Z228⟩,⟨(R u96 Z1223 96),Z4652,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2093 57),(R Z5444 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2921 57),Z6044,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z522,(R (R Z4222 u87 87) u109 109),(R Z7124 u46 46),Z522⟩,⟨(R Z1419 u32 32),Z5096,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5555,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3086,Z6284,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z720 15),Z4360,Z7317,(R u15 Z720 15)⟩,⟨(R u65 Z1700 65),(R Z5204 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z5717 u109 109),Z2581,Z2581⟩,⟨Z3491,Z6570,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,Z6848,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4560 u106 106) u109 109),Z7657,(R u53 Z1032 53)⟩,⟨(R u104 Z1966 104),Z5361,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2755 53),(R Z5830 u109 109),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4130,(R Z7018 u46 46),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1280 121),Z4681,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z5476,Z2196,Z2196⟩,⟨(R u121 Z2940 121),Z6092,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4254,Z7173,(R u4 Z561 4)⟩,⟨Z1447,(R Z5130 u109 109),Z1447,Z1447⟩,⟨(R u63 Z2407 63),Z5575,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u94 Z3203 94),Z6340,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4390 u109 109),(R Z7373 u46 46),(R u96 Z804 96)⟩,⟨Z1761,(R Z5229 u87 87),Z1761,Z1761⟩,⟨Z2639,Z5736,Z2639,Z2639⟩,⟨Z3543,Z6642,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3800,(R Z6897 u46 46),(R u4 Z155 4)⟩,⟨Z1099,(R Z4582 u106 106),Z7794,Z1099⟩,⟨(R u104 Z2011 104),Z5383,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u117 Z2787 117),Z5858,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4161,Z7059,(R u68 Z371 68)⟩,⟨Z1338,Z4716,Z1338,Z1338⟩,⟨Z2228,Z5503,Z2228,Z2228⟩,⟨(R u57 Z2956 57),Z6158,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4289,Z7199,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R Z5152 u106 106),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5668 u106 106),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6406,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨Z885,Z4413,(R Z7430 u46 46),Z885⟩,⟨Z1808,(R (R Z5271 u87 87) u106 106),Z1808,Z1808⟩,⟨Z2692,(R (R Z5763 u106 106) u109 109),Z2692,Z2692⟩,⟨Z3583,Z6722,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3854,Z6919,(R u68 Z171 68)⟩,⟨Z1139,(R Z4621 u109 109),Z1139,Z1139⟩,⟨(R u104 Z2068 104),Z5408,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z2857 u87 87) u127 127),Z5994,(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4189 u87 87),Z7088,(R u65 Z431 65)⟩,⟨Z1379,Z5076,Z1379,Z1379⟩,⟨Z2267,Z5536,Z2267,Z2267⟩,⟨(R u57 Z3014 57),(R Z6220 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4326,Z7275,(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u96 Z1580 96),Z5174,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2487,Z5691,Z2487,Z2487⟩,⟨Z3375,Z6466,Z3375,Z3375⟩⟩,⟨⟨Z940,Z4493,(R Z7479 u46 46),Z940⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5305 u87 87),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2715,(R Z5783 u106 106),Z2715,Z2715⟩,⟨Z3649,Z6753,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3675,Z6767,(R u1 Z14 1)⟩,⟨(R Z966 u87 87),Z4502,Z7490,(R Z966 u87 87)⟩,⟨(R u68 Z1864 68),Z5315,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),(R Z5793 u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3873,Z6927,(R u1 Z180 1)⟩,⟨Z1154,(R Z4629 u109 109),Z1154,Z1154⟩,⟨(R u104 Z2076 104),Z5420,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2895 104),(R Z6016 u46 46),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z456,(R Z4196 u87 87),Z7098,Z456⟩,⟨Z1389,Z5082,Z1389,Z1389⟩,⟨Z2276,(R (R Z5543 u106 106) u109 109),Z2276,Z2276⟩,⟨(R u121 Z3039 121),Z6236,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4340 u109 109),Z7295,(R u15 Z709 15)⟩,⟨(R u96 Z1638 96),Z5180,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u104 Z2498 104),Z5700,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3451,Z6482,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z6797,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4538,Z7576,(R u68 Z1002 68)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5337,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2743 117),Z5814,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u14 Z248 14),Z3892,Z6952,(R u14 Z248 14)⟩,⟨(R u57 Z1239 57),Z4658,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5452,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6056,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4232 u87 87),Z7142,(R Z541 u79 79)⟩,⟨(R u96 Z1426 96),(R Z5105 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5562 u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3098,Z6302,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z725 15),Z4374,Z7334,(R u15 Z725 15)⟩,⟨Z1718,(R Z5215 u87 87),Z1718,Z1718⟩,⟨Z2601,Z5722,Z2601,Z2601⟩,⟨Z3505,Z6590,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R Z6859 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4565 u106 106),Z7703,(R u117 Z1056 117)⟩,⟨Z1988,Z5369,Z1988,Z1988⟩,⟨(R u53 Z2760 53),Z5839,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,Z4141,Z7038,Z334⟩,⟨(R Z1310 u30 30),Z4693,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2212,(R Z5486 u109 109),Z2212,Z2212⟩,⟨(R u121 Z2945 121),Z6114,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4266,Z7183,(R u68 Z577 68)⟩,⟨(R Z1473 u61 61),Z5135,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2412,Z5582,Z2412,Z2412⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6366,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u65 Z840 65),Z4397,Z7389,(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5248 u87 87) u106 106),Z1773,Z1773⟩,⟨Z2660,Z5748,Z2660,Z2660⟩,⟨Z3563,Z6680,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3808,Z6904,(R u68 Z160 68)⟩,⟨(R u94 Z1110 94),Z4596,(R Z7823 u46 46),(R u94 Z1110 94)⟩,⟨Z2029,(R Z5392 u109 109),Z2029,Z2029⟩,⟨(R u53 Z2809 53),Z5869,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4167,Z7070,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1348,(R Z5058 u87 87),Z1348,Z1348⟩,⟨Z2236,Z5523,Z2236,Z2236⟩,⟨(R u121 Z2979 121),Z6178,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4298,Z7212,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1553,Z5158,Z1553,Z1553⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5675,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3333,Z6424,Z3333,Z3333⟩⟩,⟨⟨Z903,Z4472,Z7441,Z903⟩,⟨Z1818,(R (R Z5285 u87 87) u109 109),Z1818,Z1818⟩,⟨Z2699,(R Z5769 u106 106),Z2699,Z2699⟩,⟨Z3591,Z6734,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z6775 u46 46),(R u65 Z20 65)⟩,⟨Z970,Z4508,Z7501,Z970⟩,⟨(R u53 Z1885 53),Z5321,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),Z5798,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,Z6934,(R u65 Z207 65)⟩,⟨Z1186,(R Z4637 u109 109),Z1186,Z1186⟩,⟨(R u104 Z2080 104),Z5424,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u104 Z2904 104),Z6030,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4206 u87 87),Z7109,(R (R Z488 u78 78) u106 106)⟩,⟨Z1393,Z5086,Z1393,Z1393⟩,⟨(R Z2289 u106 106),(R Z5547 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3052,Z6260,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z713 15),Z4349,Z7302,(R u15 Z713 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5187,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5709 u106 106) u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3458,Z6502,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R Z6814 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z4546,(R Z7601 u46 46),(R u68 Z1010 68)⟩,⟨(R u104 Z1952 104),Z5354,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2748 117),(R Z5820 u109 109),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3959,(R Z6978 u46 46),(R Z275 u78 78)⟩,⟨(R u57 Z1248 57),Z4666,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u46 46),(R Z5464 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2933 121),Z6070,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,(R Z4238 u87 87),Z7149,Z546⟩,⟨(R u96 Z1431 96),Z5109,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5567,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3102,Z6316,Z3102,Z3102⟩⟩,⟨⟨Z758,Z4380,(R Z7349 u46 46),Z758⟩,⟨Z1726,(R Z5220 u87 87),Z1726,Z1726⟩,⟨Z2609,(R Z5727 u109 109),Z2609,Z2609⟩,⟨Z3533,Z6610,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,(R Z6879 u46 46),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R Z4572 u106 106),Z7773,(R u117 Z1069 117)⟩,⟨(R Z2001 u40 40),(R Z5375 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2780 117),Z5844,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4149 u106 106),Z7044,(R u4 Z345 4)⟩,⟨(R Z1314 u30 30),Z4700,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2217,Z5494,Z2217,Z2217⟩,⟨(R u57 Z2949 57),Z6138,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4281 u109 109),Z7189,(R u68 Z586 68)⟩,⟨(R u94 Z1481 94),Z5141,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u15 Z2416 15),Z5656,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6382,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4404,Z7402,(R u65 Z851 65)⟩,⟨Z1789,(R Z5256 u87 87),Z1789,Z1789⟩,⟨Z2666,(R Z5755 u106 106),Z2666,Z2666⟩,⟨Z3570,(R Z6694 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3832,Z6910,(R u68 Z164 68)⟩,⟨(R u94 Z1117 94),Z4604,(R Z7849 u46 46),(R u94 Z1117 94)⟩,⟨(R u104 Z2060 104),Z5397,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2819 53),Z5962,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4174,(R Z7078 u46 46),(R u65 Z418 65)⟩,⟨Z1363,(R (R Z5065 u87 87) u109 109),Z1363,Z1363⟩,⟨Z2240,Z5527,Z2240,Z2240⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6188,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4306,Z7239,(R (R Z651 u79 79) u109 109)⟩,⟨(R u15 Z1567 15),(R Z5166 u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u64 Z2464 64),(R Z5681 u109 109),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3341,Z6440,Z3341,Z3341⟩⟩,⟨⟨Z915,(R Z4482 u109 109),Z7456,Z915⟩,⟨(R u4 Z1833 4),(R (R Z5290 u87 87) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,(R Z5774 u106 106),Z2704,Z2704⟩,⟨Z3596,Z6740,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z6782,(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z4522 u109 109),Z7520,(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z5329,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z5803,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,Z6941,(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R Z4642 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2086 57),Z5428,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),Z6038,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,(R Z4217 u87 87),Z7116,Z493⟩,⟨Z1398,Z5093,Z1398,Z1398⟩,⟨Z2293,Z5552,Z2293,Z2293⟩,⟨(R u64 Z3071 64),(R Z6278 u46 46),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4354,Z7309,(R u15 Z717 15)⟩,⟨(R u1 Z1663 1),(R (R Z5200 u87 87) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5713 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3486,(R Z6520 u46 46),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,Z6830,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4557 u106 106) u109 109),Z7641,(R u68 Z1016 68)⟩,⟨(R u104 Z1963 104),Z5358,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2752 117),(R Z5825 u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4125,Z7004,(R Z280 u78 78)⟩,⟨(R u121 Z1276 121),Z4676,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u46 46),(R Z5468 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2937 121),(R Z6086 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4246 u87 87),(R Z7163 u46 46),(R u4 Z555 4)⟩,⟨(R u96 Z1438 96),Z5113,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2403,Z5572,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6334 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z771 14),Z4386,Z7365,(R u14 Z771 14)⟩,⟨Z1744,(R Z5226 u87 87),Z1744,Z1744⟩,⟨Z2623,Z5732,Z2623,Z2623⟩,⟨Z3539,Z6634,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3793,Z6887,(R u4 Z152 4)⟩,⟨Z1088,(R Z4578 u106 106),Z7789,Z1088⟩,⟨(R u104 Z2005 104),(R Z5379 u106 106),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u117 Z2784 117),Z5850,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4157 u109 109),Z7054,(R u68 Z365 68)⟩,⟨(R u94 Z1326 94),Z4713,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2222,Z5499,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R Z6154 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4285,Z7195,(R u68 Z592 68)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5149 u106 106) u109 109),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5665 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u64 Z3276 64),Z6392,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z877,Z4409,Z7414,Z877⟩,⟨Z1802,(R Z5266 u87 87),Z1802,Z1802⟩,⟨Z2677,(R Z5759 u106 106),Z2677,Z2677⟩,⟨Z3578,Z6717,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3839,Z6915,(R u68 Z168 68)⟩,⟨Z1134,Z4613,Z1134,Z1134⟩,⟨(R u104 Z2065 104),Z5401,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2833 117),Z5978,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4181,Z7083,(R u65 Z427 65)⟩,⟨Z1375,(R Z5071 u87 87),Z1375,Z1375⟩,⟨Z2245,(R Z5532 u106 106),Z2245,Z2245⟩,⟨(R u63 (R u57 Z3011 57) 63),Z6208,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u14 Z663 14),Z4322,Z7262,(R u14 Z663 14)⟩,⟨(R u63 Z1571 63),(R Z5170 u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u104 Z2482 104),Z5687,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3357,Z6460,Z3357,Z3357⟩⟩,⟨⟨Z930,Z4488,(R Z7464 u46 46),Z930⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5295 u87 87),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2710,(R Z5779 u106 106),Z2710,Z2710⟩,⟨Z3637,Z6748,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R Z6789 u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4530,(R Z7561 u46 46),(R u4 Z987 4)⟩,⟨(R Z1919 u109 109),Z5333,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2739 117),Z5808,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u14 Z236 14),Z3885,Z6946,(R u14 Z236 14)⟩,⟨(R u96 Z1226 96),Z4653,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2095 57),Z5447,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z6046,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z523,(R (R Z4224 u87 87) u109 109),Z7125,Z523⟩,⟨(R Z1420 u32 32),Z5097,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5557,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3087,Z6288,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z721 15),Z4361,Z7320,(R u15 Z721 15)⟩,⟨Z1706,(R Z5205 u87 87),Z1706,Z1706⟩,⟨Z2582,Z5718,Z2582,Z2582⟩,⟨Z3495,Z6576,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,Z6851,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4561 u106 106),(R Z7663 u46 46),(R u53 Z1036 53)⟩,⟨Z1968,(R Z5363 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2756 53),(R Z5832 u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4132,Z7028,(R Z329 u79 79)⟩,⟨Z1282,Z4682,Z1282,Z1282⟩,⟨Z2198,Z5477,Z2198,Z2198⟩,⟨(R u121 Z2941 121),Z6094,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4257,Z7175,(R u4 Z563 4)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5131,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u15 Z2408 15),Z5577,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u94 Z3204 94),Z6342,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4392 u109 109),Z7374,(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1762 u106 106),(R Z5230 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,Z5738,Z2645,Z2645⟩,⟨Z3546,Z6646,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,Z6898,(R u4 Z156 4)⟩,⟨(R Z1100 u30 30),(R Z4584 u106 106),Z7800,(R Z1100 u30 30)⟩,⟨(R u104 Z2012 104),Z5386,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u117 Z2788 117),Z5860,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4162,Z7063,(R u68 Z372 68)⟩,⟨Z1341,Z4721,Z1341,Z1341⟩,⟨Z2230,Z5504,Z2230,Z2230⟩,⟨(R u121 Z2973 121),Z6162,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4290,Z7200,(R u15 (R u14 Z603 14) 15)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5153 u106 106),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5669 u106 106),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3317,Z6414,Z3317,Z3317⟩⟩,⟨⟨Z887,Z4414,Z7431,Z887⟩,⟨Z1813,(R (R Z5273 u87 87) u106 106),Z1813,Z1813⟩,⟨Z2693,(R (R Z5764 u106 106) u109 109),Z2693,Z2693⟩,⟨Z3585,(R Z6727 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3860,Z6920,(R u68 Z172 68)⟩,⟨Z1146,(R Z4624 u109 109),Z1146,Z1146⟩,⟨(R u104 Z2070 104),Z5410,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2859,Z5998,Z2859,Z2859⟩⟩,⟨⟨Z436,(R Z4190 u87 87),(R Z7091 u46 46),Z436⟩,⟨Z1381,(R Z5078 u106 106),Z1381,Z1381⟩,⟨Z2268,Z5537,Z2268,Z2268⟩,⟨(R u57 Z3015 57),Z6222,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z4330 u106 106),(R Z7283 u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5175,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u104 Z2489 104),Z5693,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3382,Z6468,Z3382,Z3382⟩⟩,⟨⟨Z941,Z4494,Z7480,Z941⟩,⟨(R u68 Z1859 68),(R Z5307 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,(R Z5784 u106 106),Z2716,Z2716⟩,⟨Z3651,Z6755,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3677,Z6768,(R u1 Z15 1)⟩,⟨Z967,Z4505,Z7492,Z967⟩,⟨Z1871,(R Z5317 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z5794 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3874,(R Z6928 u46 46),(R u1 Z182 1)⟩,⟨Z1155,(R Z4632 u109 109),Z1155,Z1155⟩,⟨(R u104 Z2077 104),(R Z5421 u106 106),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u104 Z2897 104),Z6018,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4197 u87 87),Z7099,(R u14 Z459 14)⟩,⟨Z1390,Z5083,Z1390,Z1390⟩,⟨Z2278,(R Z5544 u106 106),Z2278,Z2278⟩,⟨(R u121 Z3040 121),Z6246,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4344,Z7296,(R u15 Z710 15)⟩,⟨(R u96 Z1640 96),Z5181,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2503 u128 128),Z5702,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3454,Z6484,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z6802 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4541,Z7579,(R u68 Z1004 68)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5338,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 Z2744 117),(R Z5817 u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,Z3915,Z6956,Z251⟩,⟨(R u57 Z1242 57),Z4659,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,(R Z5454 u106 106),Z2138,Z2138⟩,⟨(R u121 Z2930 121),Z6058,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z543,(R Z4233 u87 87),Z7143,Z543⟩,⟨(R u96 Z1427 96),Z5106,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5563 u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3099 u128 128),Z6304,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4376,(R Z7339 u46 46),(R u15 Z728 15)⟩,⟨Z1720,(R Z5216 u87 87),Z1720,Z1720⟩,⟨Z2602,Z5723,Z2602,Z2602⟩,⟨Z3527,Z6592,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3782,(R Z6865 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4566 u106 106),Z7724,(R u117 Z1058 117)⟩,⟨Z1990,Z5371,Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z5840,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4142,Z7039,(R u4 Z335 4)⟩,⟨(R Z1311 u30 30),Z4694,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2214,Z5488,Z2214,Z2214⟩,⟨Z2946,Z6122,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z580 68),Z4270,(R Z7184 u46 46),(R u68 Z580 68)⟩,⟨(R u94 Z1475 94),Z5136,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u63 Z2413 63),Z5584,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6368,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4398,(R Z7392 u46 46),(R u65 Z843 65)⟩,⟨Z1782,(R (R Z5250 u87 87) u109 109),Z1782,Z1782⟩,⟨Z2661,Z5750,Z2661,Z2661⟩,⟨Z3566,Z6682,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,Z6905,(R u68 Z161 68)⟩,⟨(R u94 Z1113 94),Z4598,(R Z7827 u46 46),(R u94 Z1113 94)⟩,⟨(R u104 Z2057 104),(R Z5393 u109 109),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u53 Z2810 53),Z5954,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,Z4168,Z7071,Z387⟩,⟨Z1349,(R Z5059 u87 87),Z1349,Z1349⟩,⟨Z2237,(R Z5524 u109 109),Z2237,Z2237⟩,⟨(R u121 Z2981 121),Z6182,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4301,Z7224,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1564,Z5160,Z1564,Z1564⟩,⟨Z2454,Z5676,Z2454,Z2454⟩,⟨Z3335,Z6430,Z3335,Z3335⟩⟩,⟨⟨Z911,(R Z4473 u106 106),Z7442,Z911⟩,⟨(R u4 Z1822 4),(R (R Z5286 u87 87) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,(R Z5770 u106 106),Z2700,Z2700⟩,⟨Z3593,Z6736,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,Z6776,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4514 u106 106),(R Z7508 u46 46),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z5323,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),Z5799,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,Z6935,(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R Z4638 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u104 Z2081 104),Z5425,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2907 u128 128),Z6032,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4209 u87 87),Z7110,(R Z490 u106 106)⟩,⟨Z1394,Z5088,Z1394,Z1394⟩,⟨(R Z2290 u106 106),(R Z5548 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3062,Z6262,Z3062,Z3062⟩⟩,⟨⟨(R u15 Z714 15),Z4350,(R Z7303 u46 46),(R u15 Z714 15)⟩,⟨(R u96 Z1649 96),Z5188,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5710 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,Z6508,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,Z6820,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z4548,Z7602,(R u68 Z1012 68)⟩,⟨(R u104 Z1954 104),(R Z5355 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2749 117),(R Z5821 u109 109),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4121 u87 87),Z6979,(R Z276 u78 78)⟩,⟨(R u121 Z1265 121),Z4668,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2158 u46 46),(R (R Z5465 u106 106) u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2934 121),Z6074,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4242 u87 87),Z7150,(R u4 Z548 4)⟩,⟨(R u96 Z1433 96),Z5110,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5568,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3103 u128 128),Z6318,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4381 u106 106),Z7350,(R u15 (R u14 Z759 14) 15)⟩,⟨Z1729,(R Z5223 u87 87),Z1729,Z1729⟩,⟨Z2610,(R Z5728 u109 109),Z2610,Z2610⟩,⟨Z3534,(R Z6614 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3787,Z6884,(R u4 Z149 4)⟩,⟨(R Z1070 u87 87),(R Z4573 u106 106),Z7779,(R Z1070 u87 87)⟩,⟨(R Z2002 u40 40),(R Z5376 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u117 Z2781 117),Z5845,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4150 u106 106),(R Z7049 u46 46),(R u4 Z346 4)⟩,⟨(R u94 Z1315 94),Z4701,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2219,Z5495,Z2219,Z2219⟩,⟨(R u57 Z2950 57),Z6142,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4282 u109 109),Z7190,(R u68 Z587 68)⟩,⟨Z1499,Z5142,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5661,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6384,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z864,Z4405,(R Z7407 u46 46),Z864⟩,⟨Z1791,(R (R Z5260 u87 87) u109 109),Z1791,Z1791⟩,⟨Z2667,(R Z5756 u106 106),Z2667,Z2667⟩,⟨Z3572,Z6702,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3833,Z6912,(R u68 Z165 68)⟩,⟨(R u94 Z1119 94),Z4605,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u104 Z2061 104),Z5398,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 (R u53 Z2820 53) 63),Z5966,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4177,Z7079,(R u65 Z421 65)⟩,⟨Z1364,(R Z5067 u87 87),Z1364,Z1364⟩,⟨Z2241,Z5528,Z2241,Z2241⟩,⟨(R u57 Z3001 57),Z6190,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4308,Z7245,(R u14 Z653 14)⟩,⟨(R u63 Z1568 63),(R Z5167 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u64 Z2473 64),(R Z5683 u109 109),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3351,Z6442,Z3351,Z3351⟩⟩,⟨⟨Z916,(R Z4484 u109 109),(R Z7457 u46 46),Z916⟩,⟨(R u4 Z1834 4),(R Z5292 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2706,(R Z5775 u106 106),Z2706,Z2706⟩,⟨Z3613,Z6743,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,Z6784,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4524 u109 109),Z7534,(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R Z5330 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z5804,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,(R Z6942 u46 46),(R u65 Z218 65)⟩,⟨(R u96 Z1219 96),(R Z4644 u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2089 57),Z5429,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),Z6040,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4218 u87 87),Z7119,(R u15 Z512 15)⟩,⟨Z1410,(R Z5094 u109 109),Z1410,Z1410⟩,⟨(R Z2294 u106 106),Z5553,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3072,(R Z6280 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z718 15),Z4356,Z7311,(R u15 Z718 15)⟩,⟨(R u65 Z1689 65),(R Z5201 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z5714 u106 106),Z2560,Z2560⟩,⟨Z3488,Z6524,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R Z6835 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R Z4558 u106 106) u109 109),Z7655,Z1023⟩,⟨(R u104 Z1964 104),Z5359,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2753,(R Z5826 u109 109),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z301 15),Z4126,(R Z7005 u46 46),(R u15 Z301 15)⟩,⟨(R u121 Z1277 121),Z4677,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z5469 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2938 121),(R Z6088 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4248 u87 87),(R Z7167 u46 46),(R u4 Z557 4)⟩,⟨(R u96 Z1439 96),(R Z5128 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 Z2404 63),Z5573,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3158,(R Z6336 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z773 14),Z4388,(R Z7366 u46 46),(R u14 Z773 14)⟩,⟨Z1750,(R (R Z5227 u87 87) u109 109),Z1750,Z1750⟩,⟨Z2634,Z5734,Z2634,Z2634⟩,⟨Z3540,(R Z6638 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3797,Z6888,(R u4 Z153 4)⟩,⟨Z1095,(R Z4579 u106 106),(R Z7791 u46 46),Z1095⟩,⟨(R u104 Z2008 104),(R Z5380 u106 106),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u117 Z2785 117),Z5854,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4158 u109 109),Z7056,(R u68 Z366 68)⟩,⟨Z1328,Z4714,Z1328,Z1328⟩,⟨Z2224,Z5500,Z2224,Z2224⟩,⟨(R u57 Z2954 57),(R Z6156 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z595,Z4286,Z7197,Z595⟩,⟨(R u94 Z1533 94),(R Z5150 u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5666 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u64 Z3278 64),Z6394,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z879,Z4410,(R Z7419 u46 46),Z879⟩,⟨Z1803,(R (R (R Z5269 u87 87) u106 106) u109 109),Z1803,Z1803⟩,⟨Z2690,(R (R Z5761 u106 106) u109 109),Z2690,Z2690⟩,⟨Z3581,Z6718,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3840,Z6917,(R u68 Z169 68)⟩,⟨Z1135,Z4614,Z1135,Z1135⟩,⟨(R u104 Z2066 104),Z5404,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2835 117),Z5982,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4182,Z7086,(R u65 Z428 65)⟩,⟨Z1377,Z5073,Z1377,Z1377⟩,⟨Z2254,(R Z5534 u109 109),Z2254,Z2254⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6214,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4324,Z7269,(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5172,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2484,Z5688,Z2484,Z2484⟩,⟨Z3359,Z6462,Z3359,Z3359⟩⟩,⟨⟨Z935,Z4489,(R Z7470 u46 46),Z935⟩,⟨(R u68 Z1853 68),(R Z5296 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2713,(R Z5780 u106 106),Z2713,Z2713⟩,⟨Z3642,Z6750,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,Z6790,(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4533,Z7567,(R u4 Z989 4)⟩,⟨Z1924,Z5334,Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z5809,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z237 14),Z3886,Z6948,(R u14 Z237 14)⟩,⟨(R u96 Z1228 96),Z4654,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2100 57),Z5448,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2926 57),Z6050,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z529,(R Z4226 u87 87),Z7137,Z529⟩,⟨(R u96 Z1421 96),Z5098,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5559 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3088,Z6294,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z722 15),Z4362,Z7323,(R u15 Z722 15)⟩,⟨Z1712,(R Z5206 u87 87),Z1712,Z1712⟩,⟨Z2583,Z5719,Z2583,Z2583⟩,⟨Z3498,Z6582,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R Z6852 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4562 u106 106),Z7700,(R u53 Z1038 53)⟩,⟨Z1970,(R Z5365 u109 109),Z1970,Z1970⟩,⟨(R u53 Z2757 53),(R Z5833 u109 109),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z330 u87 87),Z4133,(R Z7031 u46 46),(R Z330 u87 87)⟩,⟨Z1288,Z4685,Z1288,Z1288⟩,⟨Z2202,Z5478,Z2202,Z2202⟩,⟨(R u121 Z2942 121),Z6102,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4258,Z7176,(R u4 Z564 4)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5132,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2409 63),Z5578,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R Z3205 u128 128),Z6350,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z811,Z4393,(R Z7379 u46 46),Z811⟩,⟨(R Z1763 u106 106),(R Z5231 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2646,Z5741,Z2646,Z2646⟩,⟨Z3547,(R Z6674 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,Z6901,(R u4 Z157 4)⟩,⟨(R Z1101 u30 30),(R Z4589 u109 109),Z7809,(R Z1101 u30 30)⟩,⟨(R u104 Z2013 104),Z5387,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2789 117),Z5863,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4164,(R Z7064 u46 46),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1342,Z4722,Z1342,Z1342⟩,⟨Z2233,Z5506,Z2233,Z2233⟩,⟨(R u121 Z2974 121),Z6170,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4293,Z7202,(R u14 Z609 14)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5154 u106 106),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5670 u106 106),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3321,Z6416,Z3321,Z3321⟩⟩,⟨⟨Z888,Z4416,Z7435,Z888⟩,⟨Z1814,(R (R Z5275 u87 87) u106 106),Z1814,Z1814⟩,⟨Z2694,(R (R Z5765 u106 106) u109 109),Z2694,Z2694⟩,⟨Z3586,Z6728,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3861,Z6921,(R u68 Z173 68)⟩,⟨Z1151,(R Z4625 u109 109),Z1151,Z1151⟩,⟨(R u104 Z2071 104),Z5413,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u64 Z2877 64),Z6002,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z440,(R Z4192 u87 87),Z7092,Z440⟩,⟨Z1384,Z5079,Z1384,Z1384⟩,⟨Z2273,Z5538,Z2273,Z2273⟩,⟨(R u121 Z3027 121),Z6224,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4333,Z7284,(R u15 Z706 15)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5176,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u104 Z2491 104),Z5694,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3422,Z6474,Z3422,Z3422⟩⟩,⟨⟨Z952,Z4496,(R Z7483 u46 46),Z952⟩,⟨(R u68 Z1860 68),(R Z5308 u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2717,(R Z5786 u106 106),Z2717,Z2717⟩,⟨Z3665,(R Z6760 u46 46),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3679,Z6770,(R u1 Z17 1)⟩,⟨(R Z968 u87 87),Z4506,Z7493,(R Z968 u87 87)⟩,⟨(R u53 Z1874 53),(R Z5319 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z5796,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,Z6929,(R u65 Z202 65)⟩,⟨Z1182,(R Z4633 u109 109),Z1182,Z1182⟩,⟨(R u104 Z2078 104),Z5422,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2898,Z6020,Z2898,Z2898⟩⟩,⟨⟨Z469,(R Z4198 u87 87),(R Z7103 u46 46),Z469⟩,⟨Z1391,Z5084,Z1391,Z1391⟩,⟨Z2285,(R Z5545 u106 106),Z2285,Z2285⟩,⟨(R u121 Z3041 121),Z6252,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4346,Z7298,(R u15 Z711 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5183,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5703,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3455,Z6497,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,Z6809,(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4542,Z7586,(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),Z5352,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),(R Z5818 u109 109),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z3930,(R Z6967 u46 46),Z264⟩,⟨(R u57 Z1244 57),Z4660,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,Z5460,Z2145,Z2145⟩,⟨(R u121 Z2931 121),Z6060,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4234 u87 87),Z7145,(R Z544 u79 79)⟩,⟨Z1429,(R Z5107 u109 109),Z1429,Z1429⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5564 u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3100 u128 128),Z6306,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z729 15),Z4377,Z7340,(R u15 Z729 15)⟩,⟨Z1723,(R Z5218 u87 87),Z1723,Z1723⟩,⟨Z2607,(R Z5725 u109 109),Z2607,Z2607⟩,⟨Z3530,Z6594,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3783,(R Z6874 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4569 u106 106),Z7730,(R u117 Z1059 117)⟩,⟨Z1995,(R Z5373 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z5841,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4145,Z7040,(R u4 Z339 4)⟩,⟨Z1312,Z4697,Z1312,Z1312⟩,⟨Z2215,Z5490,Z2215,Z2215⟩,⟨(R u57 Z2947 57),Z6133,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4273 u106 106),Z7185,(R u68 Z581 68)⟩,⟨(R u94 Z1476 94),(R Z5138 u106 106),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u15 Z2414 15),(R Z5653 u106 106),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6370,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4400,(R Z7393 u46 46),(R u65 Z845 65)⟩,⟨Z1787,(R Z5251 u87 87),Z1787,Z1787⟩,⟨Z2663,(R (R Z5753 u106 106) u109 109),Z2663,Z2663⟩,⟨Z3568,(R Z6690 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,Z6906,(R u68 Z162 68)⟩,⟨Z1114,Z4600,(R Z7843 u46 46),Z1114⟩,⟨(R u104 Z2058 104),(R Z5394 u109 109),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z5957,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4169,Z7073,(R u1 Z389 1)⟩,⟨Z1351,(R Z5061 u87 87),Z1351,Z1351⟩,⟨Z2238,Z5525,Z2238,Z2238⟩,⟨(R Z2998 u106 106),Z6184,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4302,Z7229,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u15 Z1565 15),Z5161,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u64 Z2460 64),Z5677,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3337,(R Z6434 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z913,(R Z4474 u106 106),Z7453,Z913⟩,⟨(R u4 Z1827 4),(R (R Z5288 u87 87) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2701,(R Z5771 u106 106),Z2701,Z2701⟩,⟨Z3594,Z6737,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z6779,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4517,Z7509,(R u4 Z976 4)⟩,⟨Z1893,Z5325,Z1893,Z1893⟩,⟨(R u53 Z2731 53),Z5800,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3879,Z6937,(R u65 Z212 65)⟩,⟨Z1205,(R Z4640 u109 109),Z1205,Z1205⟩,⟨(R u104 Z2082 104),Z5426,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z2914 57),Z6034,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4212 u87 87),(R Z7114 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1396,Z5090,Z1396,Z1396⟩,⟨(R Z2291 u106 106),(R Z5549 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3069 64),Z6274,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4352,Z7304,(R u15 Z715 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5190,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5711 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,Z6514,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,Z6821,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4553 u106 106),(R Z7614 u46 46),(R u68 Z1013 68)⟩,⟨(R u104 Z1961 104),Z5356,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2750 117),(R Z5823 u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,(R Z4122 u87 87),Z6983,Z277⟩,⟨(R u121 Z1268 121),Z4673,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2159 u46 46),(R Z5466 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2935 121),Z6076,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4244 u87 87),(R Z7154 u46 46),(R u4 Z551 4)⟩,⟨Z1435,Z5111,Z1435,Z1435⟩,⟨Z2401,Z5569,Z2401,Z2401⟩,⟨(R Z3104 u128 128),Z6322,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4382 u106 106),Z7362,(R u15 (R u14 Z760 14) 15)⟩,⟨Z1734,(R Z5224 u87 87),Z1734,Z1734⟩,⟨Z2611,(R Z5729 u109 109),Z2611,Z2611⟩,⟨Z3536,(R Z6616 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3789,Z6885,(R u4 Z150 4)⟩,⟨Z1076,(R Z4574 u106 106),(R Z7787 u46 46),Z1076⟩,⟨Z2003,(R Z5377 u106 106),Z2003,Z2003⟩,⟨(R u117 Z2782 117),Z5847,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4151 u106 106),Z7050,(R u4 Z351 4)⟩,⟨(R u94 Z1319 94),Z4702,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2220,Z5496,Z2220,Z2220⟩,⟨(R u57 Z2951 57),Z6150,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4283 u109 109),Z7191,(R u68 Z589 68)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5146,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u63 Z2418 63),(R Z5663 u106 106),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨(R u64 (R u63 Z3272 63) 64),(R Z6386 u46 46),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z869,Z4406,Z7408,Z869⟩,⟨Z1796,(R Z5261 u87 87),Z1796,Z1796⟩,⟨Z2668,(R Z5757 u106 106),Z2668,Z2668⟩,⟨Z3574,Z6715,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3835,(R Z6913 u46 46),(R u68 Z166 68)⟩,⟨(R u94 Z1122 94),Z4606,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u104 Z2062 104),Z5399,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z5970,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4178,Z7080,(R u65 Z422 65)⟩,⟨Z1367,(R Z5068 u87 87),Z1367,Z1367⟩,⟨Z2242,Z5529,Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z6202,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4314,Z7260,(R u14 Z654 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5168 u109 109),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z5684 u109 109),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3353,Z6450,Z3353,Z3353⟩⟩,⟨⟨Z917,Z4485,Z7458,Z917⟩,⟨(R u4 Z1838 4),(R Z5293 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2707,(R Z5776 u106 106),Z2707,Z2707⟩,⟨Z3620,(R Z6744 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,Z6785,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4528,(R Z7535 u46 46),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z5331,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z5805,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3883,Z6943,(R u65 Z219 65)⟩,⟨(R u96 Z1222 96),Z4650,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2091 57),Z5443,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2920 57),Z6042,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,(R Z4220 u87 87),Z7123,Z517⟩,⟨(R Z1415 u32 32),Z5095,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5554,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3076,Z6282,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z719 15),Z4358,(R Z7316 u46 46),(R u15 Z719 15)⟩,⟨(R u65 Z1694 65),(R Z5203 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z5715 u106 106),Z2576,Z2576⟩,⟨Z3489,Z6526,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,Z6836,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4559 u106 106) u109 109),(R Z7656 u46 46),(R u53 Z1027 53)⟩,⟨(R u104 Z1965 104),Z5360,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2754 53),(R Z5828 u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z304,Z4128,Z7006,Z304⟩,⟨(R u121 Z1279 121),Z4678,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z5471 u106 106),Z2194,Z2194⟩,⟨(R u121 Z2939 121),Z6090,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4253,(R Z7168 u46 46),(R u4 Z560 4)⟩,⟨Z1444,Z5129,Z1444,Z1444⟩,⟨(R u15 Z2405 15),Z5574,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),Z6338,(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4389 u109 109),Z7367,(R u96 Z803 96)⟩,⟨(R Z1760 u106 106),(R Z5228 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,Z5735,Z2635,Z2635⟩,⟨Z3542,(R Z6640 u46 46),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,Z6892,(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),(R Z4581 u106 106),(R Z7792 u46 46),(R Z1098 u30 30)⟩,⟨(R u104 Z2010 104),(R Z5382 u109 109),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2786 117),Z5855,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4160 u109 109),Z7057,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u94 Z1331 94),Z4715,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2225,Z5501,Z2225,Z2225⟩,⟨(R u57 Z2955 57),Z6157,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z599,Z4288,(R Z7198 u46 46),Z599⟩,⟨(R u94 Z1535 94),(R Z5151 u106 106),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2432,(R Z5667 u106 106),Z2432,Z2432⟩,⟨(R u64 Z3281 64),Z6404,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z882,Z4412,Z7425,Z882⟩,⟨Z1805,(R (R Z5270 u87 87) u106 106),Z1805,Z1805⟩,⟨Z2691,(R (R Z5762 u106 106) u109 109),Z2691,Z2691⟩,⟨Z3582,Z6719,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3841,Z6918,(R u68 Z170 68)⟩,⟨Z1137,Z4616,Z1137,Z1137⟩,⟨(R u104 Z2067 104),Z5406,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2844 117),Z5986,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4184,Z7087,(R u65 Z430 65)⟩,⟨Z1378,Z5074,Z1378,Z1378⟩,⟨Z2264,Z5535,Z2264,Z2264⟩,⟨(R u57 Z3013 57),(R Z6218 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4325,(R Z7274 u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5173,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u104 Z2485 104),Z5689,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3372,Z6464,Z3372,Z3372⟩⟩,⟨⟨Z938,Z4490,Z7471,Z938⟩,⟨(R u68 Z1854 68),(R Z5301 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2714,(R Z5781 u106 106),Z2714,Z2714⟩,⟨Z3644,Z6751,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,Z6793,(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4534,Z7569,(R u4 Z990 4)⟩,⟨Z1931,Z5335,Z1931,Z1931⟩,⟨(R u117 Z2741 117),Z5811,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z242 14),Z3889,Z6950,(R u14 Z242 14)⟩,⟨(R Z1231 u87 87),Z4656,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2123 121),Z5449,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z6052,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z535,(R Z4228 u87 87),Z7140,Z535⟩,⟨Z1424,Z5100,Z1424,Z1424⟩,⟨(R Z2321 u61 61),(R Z5560 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3092,Z6296,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z723 15),Z4364,(R Z7328 u46 46),(R u15 Z723 15)⟩,⟨Z1713,(R Z5208 u87 87),Z1713,Z1713⟩,⟨Z2585,Z5720,Z2585,Z2585⟩,⟨Z3501,Z6584,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3776,Z6853,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4563 u106 106),(R Z7701 u46 46),(R u53 Z1041 53)⟩,⟨Z1975,Z5366,Z1975,Z1975⟩,⟨(R u53 Z2758 53),(R Z5835 u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4134,Z7034,(R (R Z332 u79 79) u87 87)⟩,⟨Z1291,Z4686,Z1291,Z1291⟩,⟨Z2207,Z5479,Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z6106,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4260,Z7177,(R u4 Z566 4)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5133,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u15 Z2410 15),Z5579,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6354,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4394,Z7380,(R u1 Z814 1)⟩,⟨(R Z1764 u106 106),(R Z5232 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2649,Z5745,Z2649,Z2649⟩,⟨Z3548,(R Z6676 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3805,Z6902,(R u4 Z158 4)⟩,⟨(R u94 Z1104 94),(R Z4592 u109 109),(R Z7812 u46 46),(R u94 Z1104 94)⟩,⟨Z2021,(R Z5390 u109 109),Z2021,Z2021⟩,⟨(R u53 Z2807 53),Z5864,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4165,Z7065,(R u68 Z377 68)⟩,⟨Z1346,Z4724,Z1346,Z1346⟩,⟨Z2234,Z5521,Z2234,Z2234⟩,⟨(R u121 Z2976 121),Z6172,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4294,Z7203,(R u15 Z615 15)⟩,⟨(R u94 Z1544 94),(R Z5155 u106 106),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5672 u109 109),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3325,Z6418,Z3325,Z3325⟩⟩,⟨⟨Z890,Z4469,Z7439,Z890⟩,⟨Z1815,(R Z5281 u87 87),Z1815,Z1815⟩,⟨Z2697,(R (R Z5766 u106 106) u109 109),Z2697,Z2697⟩,⟨Z3587,Z6732,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3866,Z6923,(R u68 Z174 68)⟩,⟨Z1152,(R Z4626 u109 109),Z1152,Z1152⟩,⟨(R u104 Z2072 104),Z5415,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2882 u40 40),Z6010,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4193 u87 87),Z7093,(R u14 Z446 14)⟩,⟨Z1386,(R Z5080 u109 109),Z1386,Z1386⟩,⟨Z2274,Z5540,Z2274,Z2274⟩,⟨(R u121 Z3028 121),Z6226,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4336,(R Z7287 u46 46),(R u15 Z707 15)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5178,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2493,Z5695,Z2493,Z2493⟩,⟨Z3427,(R Z6478 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z958,Z4498,(R Z7484 u46 46),Z958⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5310 u87 87),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2718,(R Z5789 u109 109),Z2718,Z2718⟩,⟨Z3671,Z6761,Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35245 ok35245)
