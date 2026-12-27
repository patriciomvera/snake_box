import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s40242 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 990895282047123476) (lf 90117)) (node (lf 10805829777) (lf 16107044869) (lf 1044956074325377112) (lf 10805829777)) (node (lf 4765294659) (lf 9298140896832749518900) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 1022421580024102948) (lf 811043) (lf 811043))) (node (node (lf 1006739467) (lf 3211569) (lf 8560181045397803286550) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 963882476215304220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399365) (lf 125358016593996) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 1044959921273897028) (lf 909421) (lf 909421))) (node (node (lf 1812111379) (lf 3293529) (lf 7010591498306157215776) (lf 1812111379)) (node (lf 132503030833321) (lf 138549069316126) (lf 132503030833321) (lf 132503030833321)) (node (lf 1071971074416656526) (lf 1035945568885194836) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114718415) (lf 990883186882166796) (lf 17114718415) (lf 17114718415))) (node (node (lf 50029725442067) (lf 98959536390151) (lf 990895283926171696) (lf 50029725442067)) (node (lf 3825655849) (lf 12482723886) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1022424877485293588) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908639412) (lf 990883187016384526) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1335431) (lf 3326221) (lf 747680004065935382) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 125353251864660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 15435874358) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705812644037) (lf 124805710594086) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 87967238717466) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 131948912214044) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198019) (lf 15435874388) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 15235514462) (lf 1941675) (lf 1941675))) (node (node (lf 83418980732527781374738436) (lf 3506533) (lf 7969930276531855818784) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 8412679154799943008286) (lf 12148170915) (lf 12148170915)) (node (lf 14027448525) (lf 124807724097604) (lf 14027448525) (lf 14027448525)) (node (lf 16175177905) (lf 855760901323079692) (lf 16175177905) (lf 16175177905))) (node (node (lf 15944730714125) (lf 963857190736281630) (lf 846777891324133432) (lf 15944730714125)) (node (lf 94905178115550791936065562) (lf 981896874993221678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691760790363645214744) (lf 1022431474689376278) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7047159865) (lf 990906276760911886) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 122887) (lf 3277079) (lf 7674566193072293806102) (lf 122887)) (node (lf 56628540153895) (lf 1144001175226662940) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 1080989262411497526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 1022424879901212728) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81605370651179753903570950) (lf 3342661) (lf 936852081955274778) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 774706002963824670) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 131956697071716) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 7969660049559096819724) (lf 8389501029) (lf 8389501029))) (node (node (lf 118207768879251) (lf 3457393) (lf 7674674287159932289060) (lf 118207768879251)) (node (lf 103916265447603) (lf 113261241024556) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107586627) (lf 1022425976460066828) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 990873291411587086) (lf 679987) (lf 679987))) (node (node (lf 34636831121431) (lf 1105966) (lf 990899682778054716) (lf 34636831121431)) (node (lf 68723570860077) (lf 1135024762163740718) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020867820241098) (lf 124807857881114) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020088513050675347516) (lf 81370168901652) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1187975) (lf 3195173) (lf 7969822184643240591382) (lf 1187975)) (node (lf 3288670245) (lf 125351036895260) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 7896134307331279798330) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258185) (lf 124809335242812) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435957261) (lf 3260753) (lf 127558113624090) (lf 5435957261)) (node (lf 61026184060967) (lf 86867056181278) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 1144026463994544204) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 972854491231764492) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 3219847) (lf 990895283255083046) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 8855419034664868462636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486509076) (lf 1022420479036063758) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1728691) (lf 846754799297970190) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 13691314252) (lf 8560226106682844512324) (lf 88521357582479)) (node (lf 34638576148527) (lf 117659824472116) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357382309134366) (lf 891800693793931296) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 14093884496544902529086) (lf 7010510426915794632724) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 990899680093700116) (lf 548871)) (node (lf 3422855203) (lf 16912449541) (lf 3422855203) (lf 3422855203)) (node (lf 13356277955) (lf 9298194940028278063156) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 124809335046180) (lf 1859747) (lf 1859747))) (node (node (lf 5033385995) (lf 3309875) (lf 972859989193064470) (lf 5033385995)) (node (lf 3154468899) (lf 1080976068271767580) (lf 3154468899) (lf 3154468899)) (node (lf 15638077641) (lf 139651667968076) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 124807858077766) (lf 909411) (lf 909411))) (node (node (lf 5570256915) (lf 3440987) (lf 828750298675085344) (lf 5570256915)) (node (lf 1080961228892078224) (lf 8855355976573503766558) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843434573) (lf 1035953265466703956) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 792710506539778060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50029859659787) (lf 1089564) (lf 8560145030894435418160) (lf 50029859659787)) (node (lf 12416614568) (lf 13690830894) (lf 12416614568) (lf 12416614568)) (node (lf 118211661586583) (lf 124809334915092) (lf 118211661586583) (lf 118211661586583)) (node (lf 974935) (lf 8560081961807954444302) (lf 974935) (lf 974935)))) (node (node (node (lf 1335443) (lf 3260687) (lf 855766396733440022) (lf 1335443)) (node (lf 125905692565667) (lf 1080989262411497479) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 1144026463994478646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229124) (lf 846773493613166640) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552868493) (lf 3506491) (lf 120957419438106) (lf 112711552868493)) (node (lf 33538124849165) (lf 1144031961552699420) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 119861129461846) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 6493893502061884063756) (lf 1958059) (lf 1958059))) (node (node (lf 83572884127876) (lf 3457383) (lf 990910676015448096) (lf 83572884127876)) (node (lf 837768498751226002) (lf 9298140884738121613342) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14027448465) (lf 1022399588180606988) (lf 14027448465) (lf 14027448465)) (node (lf 132506789224625) (lf 990906276626694156) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33537319477269) (lf 1134993975837704199) (lf 7969885253729721565240) (lf 33537319477269)) (node (lf 103916399648939) (lf 113255335444526) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 137998776385558) (lf 1794139) (lf 1794139)) (node (lf 13872483031964266987576) (lf 5903633724897170210836) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 1171591) (lf 3195163) (lf 8560009908611962896406) (lf 1171591)) (node (lf 88859811084653856798556166) (lf 5637521436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 12482936890) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 1022435875017654328) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 711647915559436422) (lf 3260743) (lf 1044938474622779418) (lf 711647915559436422)) (node (lf 130303739076749) (lf 837756396002197534) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 138553901154406) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 5903633720499123699724) (lf 8389500973) (lf 8389500973))) (node (node (lf 7895918115861830975622) (lf 3424627) (lf 990895283120865316) (lf 7895918115861830975622)) (node (lf 103915996995733) (lf 125355869110316) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134419) (lf 124809334849548) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 6124994650483552600078) (lf 2007267) (lf 2007267))) (node (node (lf 52231030448159) (lf 442373) (lf 990910677894496316) (lf 52231030448159)) (node (lf 68723570810909) (lf 1144039658134208558) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353229) (lf 16846127130) (lf 16980353229) (lf 16980353229)) (node (lf 1711436585663037500) (lf 6789122476433113088020) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1187973) (lf 3162407) (lf 7231970436092025864214) (lf 1187973)) (node (lf 7046832169) (lf 1080966172666970140) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 963872580610719802) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 1044959920737026108) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9731956877) (lf 3424597) (lf 6936714450018637217824) (lf 9731956877)) (node (lf 61026049777679) (lf 1144001175226859550) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104501263) (lf 9298185946023162839116) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210991) (lf 6125039685380314759180) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 3441021) (lf 990910676418101286) (lf 10805780631)) (node (lf 31339772796967) (lf 12080021550) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 124809334865934) (lf 48934106587159) (lf 48934106587159)) (node (lf 958565) (lf 1044913185855062030) (lf 958565) (lf 958565))) (node (node (lf 87971601760398) (lf 1089620) (lf 7969930297422576746566) (lf 87971601760398)) (node (lf 69823216705567) (lf 131953475846196) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810641) (lf 972865487086747680) (lf 1810641) (lf 1810641)) (node (lf 17114783983) (lf 990888684977258516) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 990906277163565076) (lf 286739)) (node (lf 11476983971) (lf 17046683653) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 963872580610506806) (lf 14161600707) (lf 14161600707)) (node (lf 64328208785445) (lf 1022418281623388198) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11476787339) (lf 3506485) (lf 747685501624123418) (lf 11476787339)) (node (lf 3959775243) (lf 981897974504865820) (lf 3959775243) (lf 3959775243)) (node (lf 5167996995) (lf 125358150811726) (lf 5167996995) (lf 5167996995)) (node (lf 811083) (lf 120960238510160) (lf 811083) (lf 811083))) (node (node (lf 12013723795) (lf 3211615) (lf 990895282852429856) (lf 12013723795)) (node (lf 1466419) (lf 8855364983772758523934) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 8486529212276024311894) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194345) (lf 828739303558807564) (lf 16175194345) (lf 16175194345))) (node (node (lf 85231410240267290920763402) (lf 5637373959) (lf 990906279042613296) (lf 85231410240267290920763402)) (node (lf 101716906541208) (lf 14630469678) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270019068054) (lf 137998775828502) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800631) (lf 828740403070435342) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 106501) (lf 3195157) (lf 82469680529430) (lf 106501)) (node (lf 125906229502117) (lf 10603446300) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1080977167783411766) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022424879364341808) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891447050372) (lf 3277117) (lf 120958090608666) (lf 918828891447050372)) (node (lf 103915728511147) (lf 1135026961187029020) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928820162629) (lf 138552827412566) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056363) (lf 5903624713299868942348) (lf 2056363) (lf 2056363))) (node (node (lf 1237015) (lf 3441003) (lf 1044956070567280672) (lf 1237015)) (node (lf 33538930286629) (lf 11543101484) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948553) (lf 1022407284762116108) (lf 16174948553) (lf 16174948553)) (node (lf 958563) (lf 120955675066380) (lf 958563) (lf 958563))) (node (node (lf 10478020865789331144716) (lf 11543814188) (lf 972878680890736696) (lf 10478020865789331144716)) (node (lf 1126004373065261226) (lf 1080977167783411758) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 12765696389844703002650) (lf 124805575901210) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007707) (lf 720657306387431444) (lf 1007707) (lf 1007707)))) (node (node (node (lf 139271) (lf 3522845) (lf 747680007824130070) (lf 139271)) (node (lf 1035920284480454790) (lf 12080021532) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 126456320278586) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 101161714303032) (lf 1908841) (lf 1908841))) (node (node (lf 927828394254614662) (lf 3440973) (lf 107758448312346) (lf 927828394254614662)) (node (lf 8707655931444491223180) (lf 86867056115742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 139654889193596) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177901) (lf 990874390789013516) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 3252619) (lf 1044956070835716132) (lf 1253401)) (node (lf 101716973625493) (lf 139649520484396) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 1022398488803180558) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 7305586271203111387150) (lf 2023651) (lf 2023651))) (node (node (lf 34636696870927) (lf 113258757996598) (lf 990899682912272446) (lf 34636696870927)) (node (lf 139100906021045) (lf 12080037940) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938719) (lf 1022407286104293408) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980484285) (lf 7969714097152671875092) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1253521) (lf 3309863) (lf 990895282181341206) (lf 1253521)) (node (lf 12416524455) (lf 14362001436) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 9298140900131284402234) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 138003474792510) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805715085) (lf 3359063) (lf 990883188224344096) (lf 10805715085)) (node (lf 1450033) (lf 112160789856286) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 9298122896727891165262) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 7674566187574735667212) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393365) (lf 3359103) (lf 990893084902883376) (lf 12416393365)) (node (lf 31339772698647) (lf 1135006070465789998) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 124804502077460) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 6936696425724523053070) (lf 8389566549) (lf 8389566549))) (node (node (lf 1318945) (lf 14362402902) (lf 120959567380550) (lf 1318945)) (node (lf 69823216607263) (lf 8855364995867386429492) (lf 69823216607263) (lf 69823216607263)) (node (lf 14564335777) (lf 138003474546720) (lf 14564335777) (lf 14564335777)) (node (lf 17114833137) (lf 7674674278363839266836) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 972858889681436692) (lf 1204357)) (node (lf 55528357437477) (lf 1026932871938015239) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412128323) (lf 688182) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076771388835266596) (lf 1022431475763118118) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 24740957921293) (lf 3211577) (lf 855771894291628058) (lf 24740957921293)) (node (lf 12550758563) (lf 117653516222492) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 139651802185806) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 120960775381080) (lf 1958125) (lf 1958125))) (node (node (lf 46731190509587) (lf 3375461) (lf 855771896439357472) (lf 46731190509587)) (node (lf 3691405347) (lf 1035914782559600670) (lf 3691405347) (lf 3691405347)) (node (lf 101553901283135817486237712) (lf 8855473103149164445786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177961) (lf 990895281510252556) (lf 16175177961) (lf 16175177961))) (node (node (lf 85232590957989897410068490) (lf 10604306462) (lf 1044956071641022512) (lf 85232590957989897410068490)) (node (lf 34638576115739) (lf 16912449582) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 1022420479572934678) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 855762000834707470) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1155205) (lf 3326229) (lf 6789122477532624715798) (lf 1155205)) (node (lf 8412526040113556504708) (lf 963857187447488540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 1035945568885194806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 124806381682736) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 43432789811215) (lf 3178821) (lf 972878680487821338) (lf 43432789811215)) (node (lf 103915460059277) (lf 1135032458745249820) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386380) (lf 131956025983066) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194661) (lf 6789068428839538032652) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517546404981246148614) (lf 3285391) (lf 6789194542823244169252) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 8043591158634331406380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1022418279878557708) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 6124985643284297842702) (lf 974931) (lf 974931))) (node (node (lf 18144022454287) (lf 1080958476085460999) (lf 7674701321951836094524) (lf 18144022454287)) (node (lf 33539064504365) (lf 119852807913518) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733439179) (lf 124807186710554) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056411) (lf 846758097832853524) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335897) (lf 3244321) (lf 792716004097916950) (lf 335897)) (node (lf 2751782949) (lf 442396) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 7600977394952135344186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584161895) (lf 1022431477239513148) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288473615) (lf 3457359) (lf 114355518177306) (lf 3288473615)) (node (lf 26941189349415) (lf 98966650126366) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 9298086866831360507980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 792710503452590092) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 3449251) (lf 8560081975002093977638) (lf 5972893719)) (node (lf 134702322458773) (lf 8412643133699505373228) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308436063486623812) (lf 720654012348891150) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056403) (lf 8559964868217642598414) (lf 2056403) (lf 2056403))) (node (node (lf 52228882882575) (lf 12482723847) (lf 1044956072580546622) (lf 52228882882575)) (node (lf 138551150198964) (lf 8855274923874838855732) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418639) (lf 1022420480244023328) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089087) (lf 7231862348601457147924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646745) (lf 3359023) (lf 990899680227917846) (lf 1646745)) (node (lf 15637749925) (lf 16107044892) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 113263388508236) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 1022431477776384068) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14027071633) (lf 3490135) (lf 7674638256163890004000) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 119857371365406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532684431) (lf 8855464089352839921742) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114734831) (lf 8560009903114404757516) (lf 17114734831) (lf 17114734831))) (node (node (lf 14564139161) (lf 3473791) (lf 7231970450385677025328) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 117653515976750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1022413882368851988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 990879888481452046) (lf 7852433461) (lf 7852433461))) (node (node (lf 1297054836638056464) (lf 15301910628) (lf 120960238469200) (lf 1297054836638056464)) (node (lf 139650796044446) (lf 1135006070466052148) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859683) (lf 1022408385884373028) (lf 1859683) (lf 1859683)) (node (lf 17047716080) (lf 8560117993903508357140) (lf 17047716080) (lf 17047716080)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 846758100114833428) (lf 155653)) (node (lf 88521290481808) (lf 16107217008) (lf 127558113624158) (lf 88521290481808)) (node (lf 5033730115) (lf 8486529193584326639668) (lf 5033730115) (lf 5033730115)) (node (lf 1876195) (lf 1022424878559035428) (lf 1876195) (lf 1876195))) (node (node (lf 1812045835) (lf 3244337) (lf 990906277297782806) (lf 1812045835)) (node (lf 1400875) (lf 981896874993221660) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 126457528238156) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 1022431477910601798) (lf 893027) (lf 893027))) (node (node (lf 3422724115) (lf 3342681) (lf 7674674284960909033504) (lf 3422724115)) (node (lf 132503030833297) (lf 139648580960286) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071971074416623758) (lf 1080981565829988436) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1144046262788341966) (lf 6936768482219049484300) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 32437539397643) (lf 102263507337244) (lf 846773493277622320) (lf 32437539397643)) (node (lf 3825655833) (lf 927843783054671918) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 1022425976996937748) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 6936768483318561112078) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204363) (lf 3162383) (lf 792716001010728982) (lf 1204363)) (node (lf 88255274414894044227608580) (lf 131950455947348) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042086981) (lf 16107044918) (lf 55531042086981) (lf 55531042086981)) (node (lf 134705812644005) (lf 1044959919260631078) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81000834017453136398098436) (lf 3391803) (lf 1044923081459761178) (lf 81000834017453136398098436)) (node (lf 24741897609229) (lf 138546787287068) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 16107044948) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 127558584336488) (lf 1958115) (lf 1958115))) (node (node (lf 83418980840614172431630340) (lf 3359079) (lf 990906277968871456) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 8855401012569777553438) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 127558583541864) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057660081) (lf 7969876222341210996748) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537051025429) (lf 981871589245796382) (lf 990896383974686776) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 1026932871938015278) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 1022435872735952918) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862825560) (lf 972855591146553358) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 188423) (lf 3293463) (lf 7969714098252183502870) (lf 188423)) (node (lf 56628540137507) (lf 11543085084) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 1135039055815114806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 1022425979412856888) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044522893318) (lf 3162439) (lf 972880879511109658) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 7895981169550786134046) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 138553766936676) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 990873291277369356) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171548823) (lf 3482023) (lf 990893084097576996) (lf 118208171548823)) (node (lf 101716973740197) (lf 11543412780) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586579) (lf 1022431474018287628) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 666610816484802574) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52229017165847) (lf 113258757996590) (lf 882808887366418492) (lf 52229017165847)) (node (lf 68723570860061) (lf 1144031961552699438) (lf 68723570860061) (lf 68723570860061)) (node (lf 137453652033738) (lf 124808529051674) (lf 137453652033738) (lf 137453652033738)) (node (lf 1711436586065756220) (lf 1044916484389945364) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1253511) (lf 3227941) (lf 990893083158052886) (lf 1253511)) (node (lf 3825541157) (lf 138546787041308) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 8043708259921224646714) (lf 1646665) (lf 1646665)) (node (lf 7047258153) (lf 138003474776124) (lf 7047258153) (lf 7047258153))) (node (node (lf 3288604689) (lf 3342673) (lf 127550328913946) (lf 3288604689)) (node (lf 34637904994319) (lf 963857187447685150) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 8486466156383682871372) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211047) (lf 120955674509324) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 3375485) (lf 990896382766727206) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 8855464070661142249516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1130507969604599822) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 855761998686928910) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282391) (lf 13825515598) (lf 8560262135479863541828) (lf 105014166282391)) (node (lf 34638576148511) (lf 119858847760436) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832836817) (lf 1022425977802244128) (lf 14832836817) (lf 14832836817)) (node (lf 14093884496544902398014) (lf 990883187419037716) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 8560172037099036901396) (lf 155659)) (node (lf 11208532131) (lf 16912523388) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 9298239976024551850036) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 124805576376356) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3375413) (lf 120956346155030) (lf 9597722763)) (node (lf 3959808043) (lf 1135019264605519900) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 13825114190) (lf 15638143177) (lf 15638143177)) (node (lf 1007727) (lf 1044959921408114758) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 3473755) (lf 7010609512704666730528) (lf 10134659219)) (node (lf 131953275011216) (lf 9298077834343338311710) (lf 131953275011216) (lf 131953275011216)) (node (lf 44535523155985) (lf 1080989262411497556) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 6936804511016068513804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50031738740763) (lf 229383) (lf 990899681972748336) (lf 50031738740763)) (node (lf 12416614552) (lf 13825065006) (lf 12416614552) (lf 12416614552)) (node (lf 135804116066455) (lf 124804502634516) (lf 135804116066455) (lf 135804116066455)) (node (lf 974903) (lf 7010591488410552565774) (lf 974903) (lf 974903)))) (node (node (node (lf 1597587) (lf 3293455) (lf 936831191234068502) (lf 1597587)) (node (lf 125906229436579) (lf 810734797835190300) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 113255335444534) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041039229092) (lf 1022420481317765168) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 774698310208405636) (lf 3522875) (lf 828759092217905178) (lf 774698310208405636)) (node (lf 90673421238059478307651620) (lf 1026940568519524380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8043708269824413548682) (lf 125358687682646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859787) (lf 6936615359831718608908) (lf 1859787) (lf 1859787))) (node (node (lf 810731505810817156) (lf 3539303) (lf 972865486751203360) (lf 810731505810817156)) (node (lf 1482805) (lf 8486529181489698734110) (lf 1482805) (lf 1482805)) (node (lf 132505178595473) (lf 124803965206540) (lf 132505178595473) (lf 132505178595473)) (node (lf 16174948529) (lf 936825694615896076) (lf 16174948529) (lf 16174948529))) (node (node (lf 33537319477261) (lf 1134993976576671774) (lf 891813887597920312) (lf 33537319477261)) (node (lf 105015911276715) (lf 963883575726948398) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 1044959918186889238) (lf 52232909840411) (lf 52232909840411)) (node (lf 1693417238545760312) (lf 6789077440436839301140) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1237127) (lf 3277083) (lf 990882088041611286) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 125351036829724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393167559) (lf 117660227125306) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394278) (lf 120958627897400) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600770206283894702214) (lf 3293511) (lf 120959030247450) (lf 7600770206283894702214)) (node (lf 130304812884109) (lf 10603577374) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 139653412798566) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 6124994649384040972300) (lf 7315497005) (lf 7315497005))) (node (node (lf 963853893275631750) (lf 3473779) (lf 990896382632509476) (lf 963853893275631750)) (node (lf 99517816152213) (lf 126455380754476) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 138003474382860) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 6789077437138304417806) (lf 2007251) (lf 2007251))) (node (node (lf 17044242358287) (lf 1089590) (lf 972880879913992252) (lf 17044242358287)) (node (lf 68723570745373) (lf 1080990361923141678) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553297944780) (lf 15234482202) (lf 138553297944780) (lf 138553297944780)) (node (lf 16980549853) (lf 6936696429023057936404) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1253509) (lf 3211559) (lf 7305757412386998288406) (lf 1253509)) (node (lf 7046897705) (lf 13690830876) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 981886979388637242) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659657) (lf 1022424880303865918) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10805715087) (lf 3473749) (lf 990882088712699936) (lf 10805715087)) (node (lf 91277957943850287122169894) (lf 102265185058846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465414) (lf 8855473095452583051340) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 6493974566855176880140) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 3473789) (lf 120957419896870) (lf 12416393367)) (node (lf 31339772796951) (lf 927840484519739438) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232775721031) (lf 124804099981326) (lf 52232775721031) (lf 52232775721031)) (node (lf 958549) (lf 6125039686479826386958) (lf 958549) (lf 958549))) (node (node (lf 104464343359638) (lf 688135) (lf 990906280519008326) (lf 104464343359638)) (node (lf 34638307647519) (lf 138550545711156) (lf 34638307647519) (lf 34638307647519)) (node (lf 14832771233) (lf 1022435873407041568) (lf 14832771233) (lf 14832771233)) (node (lf 17114783935) (lf 792714904586289172) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 936830092662407188) (lf 548883)) (node (lf 12013854883) (lf 17046741118) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1135009369000722486) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1022420480646676518) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624270987) (lf 3359031) (lf 792721498568917018) (lf 13624270987)) (node (lf 11611234467) (lf 1026933971449659420) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 126457662455886) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 124809335406672) (lf 811051) (lf 811051))) (node (node (lf 14161207443) (lf 3318163) (lf 846764697184600096) (lf 14161207443)) (node (lf 3691421747) (lf 9298086841542593069086) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 8855464093750886432854) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194321) (lf 7010609501709550452748) (lf 16175194321) (lf 16175194321))) (node (node (lf 85232590831888008332066826) (lf 126450682527751) (lf 8560226095687728234544) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 15301640238) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 1022405086409916438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 7010609502809062080526) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 172037) (lf 3227925) (lf 1044917583901573142) (lf 172037)) (node (lf 6641602578041397330052) (lf 918821190502694940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 1135020364117164086) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1022431476434206768) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 3350935) (lf 96763331870746) (lf 918828891648401540)) (node (lf 97318390292621) (lf 1144034160575987740) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 139652339056726) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 6051198665889813790732) (lf 1663147) (lf 1663147))) (node (node (lf 47832447049751) (lf 3457387) (lf 1044923081460269088) (lf 47832447049751)) (node (lf 33538930286613) (lf 1144008871808188460) (lf 33538930286613) (lf 33538930286613)) (node (lf 16174948497) (lf 1022408384273760268) (lf 16174948497) (lf 16174948497)) (node (lf 958547) (lf 1044956069225103372) (lf 958547) (lf 958547))) (node (node (lf 10478020867438799912972) (lf 11543830572) (lf 8560262128882793775160) (lf 10478020867438799912972)) (node (lf 1126003273486450858) (lf 1135020364117164078) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12765696389844702937114) (lf 124805710135322) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007675) (lf 747678904554307604) (lf 1007675) (lf 1007675)))) (node (node (node (lf 204817) (lf 3522847) (lf 6789194535126662774806) (lf 204817)) (node (lf 126455112851590) (lf 98961684070428) (lf 126455112851590) (lf 126455112851590)) (node (lf 127007486173379) (lf 131953878499386) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243941) (lf 1044959920468590648) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 3457357) (lf 120959567183898) (lf 1187857)) (node (lf 8707709976289488486540) (lf 963857187447619614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 7896134317226884448332) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484325) (lf 675616916227932172) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910037) (lf 3375481) (lf 6789194543922755797030) (lf 1677910037)) (node (lf 134702591025317) (lf 8412634126500250615852) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369429) (lf 1022399588314824718) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 7969669057857863204878) (lf 2023635) (lf 2023635))) (node (node (lf 52228882915343) (lf 8926167094) (lf 990906279982137406) (lf 52228882915343)) (node (lf 139100906021037) (lf 1135006070465806388) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451407) (lf 1022408385615937568) (lf 69825364451407) (lf 69825364451407)) (node (lf 16980353213) (lf 990879888884105236) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1384593) (lf 3375405) (lf 846759199626461206) (lf 1384593)) (node (lf 15637749927) (lf 14630469660) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 9371927876426256826426) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 138001460740158) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456909) (lf 3408215) (lf 8560036935707285307424) (lf 11879456909)) (node (lf 62125695688749) (lf 113260301500446) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858267791) (lf 8412697195586731589710) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 7969714092754625363980) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877013) (lf 3383707) (lf 828759094768107568) (lf 14563877013)) (node (lf 34638307680295) (lf 1144013269854748718) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 1022405086275698708) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 7010483402019495477262) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625473221738958618640) (lf 14630469637) (lf 990910679236673616) (lf 10625473221738958618640)) (node (lf 140200551866527) (lf 9298086853637220974644) (lf 140200551866527) (lf 140200551866527)) (node (lf 1777825) (lf 124805307940896) (lf 1777825) (lf 1777825)) (node (lf 2089213) (lf 7969822183543728963604) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 120956211937300) (lf 1335429)) (node (lf 55528894341157) (lf 1080976068271767559) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 14362001462) (lf 55531042021443) (lf 55531042021443)) (node (lf 134706081112293) (lf 1022435873809694758) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 42334217805837) (lf 3227961) (lf 936836688792256538) (lf 42334217805837)) (node (lf 12550758539) (lf 119852807913500) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 14362001492) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 124809335472216) (lf 1941731) (lf 1941731))) (node (node (lf 46731190542357) (lf 3391845) (lf 990899680899006496) (lf 46731190542357)) (node (lf 3691405331) (lf 1080950779504394270) (lf 3691405331) (lf 3691405331)) (node (lf 12396716465226540220432) (lf 9298194966416557129828) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507057856721) (lf 846753702068322316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143888236565) (lf 918821194462494750) (lf 1044931877553291312) (lf 18143888236565)) (node (lf 94905178124558541550665770) (lf 17046683694) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401685) (lf 1130507970141470742) (lf 5973401685) (lf 5973401685)) (node (lf 17114783959) (lf 7969885230639977381902) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1220741) (lf 3162391) (lf 6936696430122569564182) (lf 1220741)) (node (lf 8412526040113757855876) (lf 981871586225405980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878649892996) (lf 1135024762163740726) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 1044959919931719728) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 43433863553039) (lf 3195205) (lf 120958627545114) (lf 43433863553039)) (node (lf 103915728511141) (lf 1080990361923141660) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124496039062568972) (lf 138553095848026) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389533805) (lf 6936642381429482881036) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546408279848181766) (lf 3375473) (lf 6936768495413189017636) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337364) (lf 11543167020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 1022420478901846028) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 6789068429939049660430) (lf 974899) (lf 974899))) (node (node (lf 34636831121435) (lf 376837) (lf 7969849227131725791292) (lf 34636831121435)) (node (lf 33539064504349) (lf 131948912214062) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126020867820241098) (lf 124807320944666) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056379) (lf 936830091722440724) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598041) (lf 3277089) (lf 7010591492808599076886) (lf 598041)) (node (lf 3288670247) (lf 112155286749212) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 8043699252721969889338) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 972880880249536572) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957263) (lf 3178833) (lf 120960775290906) (lf 5435957263)) (node (lf 26941189349391) (lf 8412526032412612132894) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 1026932871938080844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484269) (lf 828739301008424972) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 3473785) (lf 7231952430489609371686) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 9298086849239174463532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486623764) (lf 1022405085873045518) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056371) (lf 720654007852548110) (lf 2056371) (lf 2056371))) (node (node (lf 52231030431767) (lf 927843786880041018) (lf 990900782826569796) (lf 52231030431767)) (node (lf 138551150198956) (lf 112162266251316) (lf 138551150198956) (lf 138551150198956)) (node (lf 52232641437727) (lf 1130507970812559392) (lf 52232641437727) (lf 52232641437727)) (node (lf 69826975096895) (lf 7674584206371291693076) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1646761) (lf 3408175) (lf 882787996645490710) (lf 1646761)) (node (lf 12416589993) (lf 16912449564) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 13690896460) (lf 14027399367) (lf 14027399367)) (node (lf 1049465172316979368) (lf 1022435875822960708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14027202705) (lf 3178841) (lf 990888685782564896) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 125354929586206) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071971074416656582) (lf 8855473096552094679118) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194319) (lf 7231862344203410636812) (lf 16175194319) (lf 16175194319))) (node (node (lf 32437673631771) (lf 3506559) (lf 7305757426680649449520) (lf 32437673631771)) (node (lf 93696104730988573316399126) (lf 119852807667758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511405016791359471638) (lf 828743701940862996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549861) (lf 720654012013346830) (lf 16980549861) (lf 16980549861))) (node (node (lf 1297054836638023696) (lf 15301927012) (lf 1044956073788506192) (lf 1297054836638023696)) (node (lf 139650796044446) (lf 8855401024664405458996) (lf 139650796044446) (lf 139650796044446)) (node (lf 827491) (lf 1022413883442593828) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 7010609506107596963860) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548869) (lf 3326211) (lf 8560136008302017871892) (lf 548869)) (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (node (lf 5570601027) (lf 8855464075059188760628) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 1022425978070679588) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3260721) (lf 936831192174034966) (lf 1812062219)) (node (lf 3154485291) (lf 1026932871938015260) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 131955086458956) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 1022435875957178438) (lf 893003) (lf 893003))) (node (node (lf 1812127763) (lf 3359067) (lf 7969822190140798730272) (lf 1812127763)) (node (lf 97318323159184) (lf 7896125284738862252062) (lf 97318323159184) (lf 97318323159184)) (node (lf 1071970524325265550) (lf 1144031961552699476) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 7674638245168773726220) (lf 1974385) (lf 1974385))) (node (node (lf 50029725442059) (lf 102258473926663) (lf 8560136023695180660784) (lf 50029725442059)) (node (lf 11511025036863824265240) (lf 102260219002926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 1022431474555158548) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040503) (lf 7674638246268285353998) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335435) (lf 3211535) (lf 828744798566563862) (lf 1335435)) (node (lf 125905424130211) (lf 1035945571099918422) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926090784102505085681668) (lf 16912449590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 828759095103651888) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95117487743115) (lf 3440955) (lf 120957285203994) (lf 95117487743115)) (node (lf 26941055082509) (lf 981902372551442460) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 16912449620) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 127558583386206) (lf 2056431) (lf 2056431))) (node (node (lf 99516071190675) (lf 3408231) (lf 936836689732173856) (lf 99516071190675)) (node (lf 12550824099) (lf 9298122870339612098590) (lf 12550824099) (lf 12550824099)) (node (lf 14027448521) (lf 1022395190134030348) (lf 14027448521) (lf 14027448521)) (node (lf 16175145169) (lf 990899679556829196) (lf 16175145169) (lf 16175145169))) (node (node (lf 33537051025421) (lf 1035914784774340638) (lf 855785090578890808) (lf 33537051025421)) (node (lf 105016045559987) (lf 1135019264605519918) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384921) (lf 124809334931478) (lf 14564384921) (lf 14564384921)) (node (lf 1693418338862825528) (lf 120955809284110) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 319495) (lf 3326231) (lf 990879889018322966) (lf 319495)) (node (lf 56628540203047) (lf 1080958476085461020) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 112162668904506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 1022431476971077688) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113810124972175) (lf 3211591) (lf 120958896013338) (lf 113810124972175)) (node (lf 103915460010125) (lf 810734797835321374) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 139653278580836) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 666609716973174796) (lf 7315693613) (lf 7315693613))) (node (node (lf 118208171532435) (lf 3359091) (lf 8560118002699601379364) (lf 118208171532435)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698602707) (lf 972854491970469900) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 675618011176157198) (lf 2023669) (lf 2023669))) (node (node (lf 34636831121423) (lf 12080685108) (lf 8560172059089269456956) (lf 34636831121423)) (node (lf 33538661785629) (lf 1026940568519524398) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853197) (lf 124809065988122) (lf 14832853197) (lf 14832853197)) (node (lf 1711436586065690684) (lf 6125039689778361270292) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1384583) (lf 3260709) (lf 828744801116946454) (lf 1384583)) (node (lf 7046766629) (lf 12482723868) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 8412643141396086767674) (lf 4899528773) (lf 4899528773)) (node (lf 7584161865) (lf 124807186989116) (lf 7584161865) (lf 7584161865))) (node (node (lf 5436088337) (lf 3375445) (lf 6125057710773940551712) (lf 5436088337)) (node (lf 25841409253391) (lf 981871586225602590) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 8486529206778466173004) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 76972122390540) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 3391869) (lf 8560181054193896308774) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 98959670804526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721043) (lf 1022424877082640398) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007157) (lf 120955808727054) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 13825531982) (lf 120959433162820) (lf 105014166282383)) (node (lf 69823216705591) (lf 125356405981236) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810649) (lf 936836690067718176) (lf 1810649) (lf 1810649)) (node (lf 14093884496544365527102) (lf 6789194534027151147028) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 990900779605344276) (lf 286731)) (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 12482723894) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1044959919126413348) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476770955) (lf 3391797) (lf 1044956069896192022) (lf 11476770955)) (node (lf 3154468875) (lf 113255335444508) (lf 3154468875) (lf 3154468875)) (node (lf 1663051) (lf 117661569302606) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 972891875365814352) (lf 909387) (lf 909387))) (node (node (lf 12013707411) (lf 3490139) (lf 7674692299359418548256) (lf 12013707411)) (node (lf 131953274978448) (lf 927828390294700062) (lf 131953274978448) (lf 131953274978448)) (node (lf 62127843434569) (lf 1080990361923141716) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992432) (lf 7674674273965792755724) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738707987) (lf 1105948) (lf 891809489551409200) (lf 50031738707987)) (node (lf 101716906541208) (lf 688174) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270019068102) (lf 1044959918052671508) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800679) (lf 7305739393590442262542) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597603) (lf 3326223) (lf 972859988789903382) (lf 1597603)) (node (lf 99517413531813) (lf 86865042718748) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571876035) (lf 963883575726948406) (lf 125907571876035) (lf 125907571876035)) (node (lf 8707908163813707907236) (lf 846773495223779376) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 918813498284261508) (lf 3195197) (lf 846773490995822618) (lf 918813498284261508)) (node (lf 90673421238059478307651596) (lf 1035947767908483100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 126458199326806) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 990869992742436876) (lf 1859755) (lf 1859755))) (node (node (lf 98966046916740) (lf 3359083) (lf 8560262115688654241824) (lf 98966046916740)) (node (lf 31339638579237) (lf 9298185920734395400222) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 720652912837263372) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 990910674673270796) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 33537050976269) (lf 1144001175697211422) (lf 990906279579484216) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 981897974504865838) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 124805307432986) (lf 50033349713947) (lf 50033349713947)) (node (lf 1024123) (lf 6936651393026784149524) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1368199) (lf 3391773) (lf 738672808569372694) (lf 1368199)) (node (lf 92370185240710) (lf 138546786975772) (lf 92370185240710) (lf 92370185240710)) (node (lf 127007486189767) (lf 119859250413626) (lf 127007486189767) (lf 127007486189767)) (node (lf 8781695141208057757862) (lf 124809335210040) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 927820697673220230) (lf 3342663) (lf 104459913379866) (lf 927820697673220230)) (node (lf 6936768500368374268044) (lf 918821190502826014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 138554572243056) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 6936651388628737638412) (lf 16175177957) (lf 16175177957))) (node (node (lf 963857191877664902) (lf 3506547) (lf 990899681167441956) (lf 963857191877664902)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 124803965763596) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 6936651389728249266190) (lf 2007219) (lf 2007219))) (node (node (lf 34636696870935) (lf 442375) (lf 120958896291900) (lf 34636696870935)) (node (lf 11658900734476825231388) (lf 1135033558256893998) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 52232909938767) (lf 16845094938) (lf 52232909938767) (lf 52232909938767)) (node (lf 16980549821) (lf 7231844334202947633172) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1384581) (lf 3227943) (lf 7674692293861860409366) (lf 1384581)) (node (lf 11342766245) (lf 13825064988) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 9371909862027747311674) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659625) (lf 1022431477373730878) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879456911) (lf 3490133) (lf 6494001599448057430048) (lf 11879456911)) (node (lf 91277957943850287122169870) (lf 7896044219945569435678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 9298194953222417596492) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 6789122472035066576908) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 3506557) (lf 6936804530807277813808) (lf 14563877015)) (node (lf 34638441930791) (lf 98961684070446) (lf 34638441930791) (lf 34638441930791)) (node (lf 65427317923927) (lf 1044959917650018318) (lf 65427317923927) (lf 65427317923927)) (node (lf 958517) (lf 6493974567954688507918) (lf 958517) (lf 958517))) (node (node (lf 104464343359630) (lf 1106004) (lf 936857580453101638) (lf 104464343359630)) (node (lf 69823216672815) (lf 139650057355316) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810593) (lf 120957017284640) (lf 1810593) (lf 1810593)) (node (lf 17114718399) (lf 6936804515414115024916) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 548899) (lf 3260681) (lf 8560226080294565445652) (lf 548899)) (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 13690830902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1022424878693253158) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 909820592747806859) (lf 3424567) (lf 828750296124751898) (lf 909820592747806859)) (node (lf 12550774955) (lf 1035941170838618140) (lf 12550774955) (lf 12550774955)) (node (lf 6107553867) (lf 131955220676686) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 124808529166416) (lf 614443) (lf 614443))) (node (node (lf 945853788350218387) (lf 3342687) (lf 8560136014899087638560) (lf 945853788350218387)) (node (lf 3959857203) (lf 963857187447930910) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226540220488) (lf 8855473100950141190230) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194289) (lf 7674692288364302270476) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590957989897477251090) (lf 131948911755271) (lf 990910677089189936) (lf 85232590957989897477251090)) (node (lf 34638710399003) (lf 15435874350) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108004270018969750) (lf 1022408384944848918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986798647) (lf 990895281644470286) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 303109) (lf 3277077) (lf 6125039690877872898070) (lf 303109)) (node (lf 8412490009117514285188) (lf 927828389891653660) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 117653516222518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 120958091026480) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3547567) (lf 846777889042399258) (lf 1171471)) (node (lf 103915460059301) (lf 1035953265466703900) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386436) (lf 125358956118106) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023323630321834) (lf 6124985642184786214924) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84022336846697872777953286) (lf 3506539) (lf 6789149506826970382372) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 792710506875322380) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958515) (lf 666610811921399822) (lf 958515) (lf 958515))) (node (node (lf 1302559) (lf 918828887084204039) (lf 120958627856440) (lf 1302559)) (node (lf 1126004372998078634) (lf 1144027563506122798) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765696388194831515674) (lf 124806381305882) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072827) (lf 792714901499101204) (lf 2072827) (lf 2072827)))) (node (node (node (lf 335889) (lf 3178785) (lf 6936768487716607623190) (lf 335889)) (node (lf 126455045701766) (lf 1080962874132037660) (lf 126455045701766) (lf 126455045701766)) (node (lf 127008023044291) (lf 138550948364346) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047274597) (lf 1022424880169648188) (lf 7047274597) (lf 7047274597))) (node (node (lf 1140973581) (lf 3490125) (lf 108857959956506) (lf 1140973581)) (node (lf 8707709974640019669132) (lf 1035914782559289374) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 8486430127586663841868) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 720652908340920332) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 3408249) (lf 6936768496512700645414) (lf 2214797335)) (node (lf 134702591025301) (lf 8855355984270085161004) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 124804099424270) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 990874390923231246) (lf 2023603) (lf 2023603))) (node (node (lf 52231030431771) (lf 12482723845) (lf 990910678028714046) (lf 52231030431771)) (node (lf 139100905971885) (lf 102266661453876) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909873183) (lf 1022413883174158368) (lf 52232909873183) (lf 52232909873183)) (node (lf 139104664395965) (lf 720657310548230164) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1646737) (lf 3440941) (lf 990896381692985366) (lf 1646737)) (node (lf 11879653541) (lf 15301640220) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 8486529196882861523002) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461640) (lf 1044959920871243838) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14026940557) (lf 3424599) (lf 6789194540624220913696) (lf 14026940557)) (node (lf 62125695688745) (lf 10603888670) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405666967695) (lf 9298140911126400680014) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 990879888347234316) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458905) (lf 3408255) (lf 8560118009296671146032) (lf 12416458905)) (node (lf 34638307581975) (lf 102258474139694) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1022407285298987028) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 7674566188674247294990) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625473221738958618640) (lf 14630821978) (lf 972891875030270032) (lf 10625473221738958618640)) (node (lf 12819316894) (lf 963869282075836468) (lf 12819316894) (lf 12819316894)) (node (lf 1712289) (lf 137999447474208) (lf 1712289) (lf 1712289)) (node (lf 2089201) (lf 990893083023835156) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1044956069761974292) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 963883579015348302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 14630469686) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 120957419937830) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 80999653353768227677749252) (lf 3277113) (lf 972865486348091418) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 125351037141020) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698520779) (lf 14630469716) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 124809066037336) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 3424613) (lf 882793494203629600) (lf 46732801187861)) (node (lf 92484965266054652776169490) (lf 1134993975838146590) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12396716465226540187664) (lf 9298240002412830916708) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856689) (lf 8560136003903971360780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143888236557) (lf 927828393717252126) (lf 7674692312553558081592) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 112155823800366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 1022424877619511318) (lf 5973385289) (lf 5973385289)) (node (lf 16577781975) (lf 990900779202691086) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1351813) (lf 3211543) (lf 7010483406417541988374) (lf 1351813)) (node (lf 1368103) (lf 1026907583170199580) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1135026961187029046) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 846777891659677752) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 43433863667727) (lf 3227973) (lf 101161378447386) (lf 43433863667727)) (node (lf 97318390243469) (lf 1135039055815114780) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 139652607492186) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637))) (node (node (lf 84023517546408279781031942) (lf 3408241) (lf 990888686051000356) (lf 84023517546408279781031942)) (node (lf 93091568007182266614972436) (lf 102266124582956) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5704933443) (lf 1022421578413490188) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 6936642382528994508814) (lf 811091) (lf 811091))) (node (node (lf 52229017165851) (lf 1089582) (lf 990896384243122236) (lf 52229017165851)) (node (lf 68723570860085) (lf 139646433132590) (lf 68723570860085) (lf 68723570860085)) (node (lf 137453719216338) (lf 138001460477978) (lf 137453719216338) (lf 137453719216338)) (node (lf 2072701) (lf 972858889278275604) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598057) (lf 3326241) (lf 7305739397988488773654) (lf 598057)) (node (lf 3825541159) (lf 5637586972) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 8412634134196832010298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161893) (lf 1022435875286089788) (lf 7584161893) (lf 7584161893))) (node (node (lf 2214731789) (lf 3211601) (lf 118753564753946) (lf 2214731789)) (node (lf 34637904994343) (lf 837756396002263070) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 1035940071327039564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 846753699786342412) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 3506553) (lf 990893084231794726) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 8412679162496524402732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 1022408384407977998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859795) (lf 747675606019424270) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431759) (lf 13690830853) (lf 7969930296323065118788) (lf 52231030431759)) (node (lf 138551150149804) (lf 113261777895476) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364418591) (lf 882793494539173920) (lf 69825364418591) (lf 69825364418591)) (node (lf 69826438225983) (lf 990882087907393556) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 7379454317793767374980) (lf 3457327) (lf 7674737329858134196246) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 17046683676) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 117661435084876) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 124809335308356) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1204243) (lf 3211609) (lf 792721501656055840) (lf 1204243)) (node (lf 11216124826914795094032) (lf 126454441230366) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 936862535504150670) (lf 9298239990318203011150) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718439) (lf 990882087370522636) (lf 17114718439) (lf 17114718439))) (node (node (lf 50029859676187) (lf 3539327) (lf 7674692308155511570480) (lf 50029859676187)) (node (lf 1515577) (lf 126450682740782) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 1022418280415428628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 8560009904213916385294) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297054836503805968) (lf 15436128358) (lf 1044949469739335760) (lf 1297054836503805968)) (node (lf 17047216286) (lf 9298122882434240004148) (lf 17047216286) (lf 17047216286)) (node (lf 843875) (lf 1022418281489170468) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 7674692292762348781588) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 990896381558767636) (lf 90119)) (node (lf 2885984291) (lf 16107233392) (lf 2885984291) (lf 2885984291)) (node (lf 97322144410151951708749891) (lf 8855473082258443518004) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859779) (lf 1022431475628900388) (lf 1859779) (lf 1859779))) (node (node (lf 2885902347) (lf 3309873) (lf 990910675344359446) (lf 2885902347)) (node (lf 3959791659) (lf 1035940071326973980) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 138552156323916) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 124809335324742) (lf 892971) (lf 892971))) (node (node (lf 3422740499) (lf 3391835) (lf 990893083829141536) (lf 3422740499)) (node (lf 131953275011240) (lf 8486421095098641645598) (lf 131953275011240) (lf 131953275011240)) (node (lf 1712209) (lf 1144034160575987796) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 990888684440387596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738724379) (lf 229381) (lf 990896383437815856) (lf 50031738724379)) (node (lf 101716906541208) (lf 1135009369000722478) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415255) (lf 1022435872601735188) (lf 135804250415255) (lf 135804250415255)) (node (lf 974951) (lf 990888684574605326) (lf 974951) (lf 974951)))) (node (node (node (lf 1597579) (lf 3244303) (lf 846759197344481302) (lf 1597579)) (node (lf 99517413499043) (lf 1080981567373705302) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 17046683702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 1022418282294476848) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835723) (lf 3473723) (lf 855775192826560538) (lf 112711552835723)) (node (lf 33538393350157) (lf 1135024762163740700) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 17046683732) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 5903597691702104670220) (lf 1958091) (lf 1958091))) (node (node (lf 810731505810817156) (lf 3424615) (lf 8560226086891635212320) (lf 810731505810817156)) (node (lf 12550824083) (lf 8855419026968287068190) (lf 12550824083) (lf 12550824083)) (node (lf 16174948559) (lf 1022398488668962828) (lf 16174948559) (lf 16174948559)) (node (lf 16175145137) (lf 990900779068473356) (lf 16175145137) (lf 16175145137))) (node (node (lf 18143888187405) (lf 1134993975837704197) (lf 990899682509619256) (lf 18143888187405)) (node (lf 105016045559979) (lf 1144026463994478638) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311374549144) (lf 124804636852246) (lf 119311374549144) (lf 119311374549144)) (node (lf 1693418338862694456) (lf 1044913185855619086) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 581639) (lf 3162395) (lf 720658410059857942) (lf 581639)) (node (lf 88858040197222780681601030) (lf 376860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 113262180548666) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 972878681226281016) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 113810124955787) (lf 3227975) (lf 103360401735706) (lf 113810124955787)) (node (lf 130304812884133) (lf 86865042849822) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 131956831289446) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 8559955859918876213260) (lf 8389501005) (lf 8389501005))) (node (node (lf 711652314142883974) (lf 3391859) (lf 7674692301558441803812) (lf 711652314142883974)) (node (lf 103915996995749) (lf 119858310889516) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 1022435872064864268) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 5903633721598635327502) (lf 2056437) (lf 2056437))) (node (node (lf 52229017165839) (lf 12080701492) (lf 990906279847919676) (lf 52229017165839)) (node (lf 68723570810925) (lf 1144034160575987758) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353243) (lf 15235514394) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347516) (lf 6493974571253223391252) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646727) (lf 3309861) (lf 8560117995003019984918) (lf 1646727)) (node (lf 3825606697) (lf 1026922976333217820) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 9371873833230728282170) (lf 5436416071) (lf 5436416071)) (node (lf 7584161833) (lf 138001326522428) (lf 7584161833) (lf 7584161833))) (node (node (lf 5436219409) (lf 3391829) (lf 6493992592248802672672) (lf 5436219409)) (node (lf 34637770711055) (lf 1026907583170396190) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 8855464088253328293964) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211023) (lf 1044912086343434252) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893333) (lf 3416479) (lf 990906278371524646) (lf 10268893333)) (node (lf 34638441930803) (lf 837768490630152238) (lf 34638441930803) (lf 34638441930803)) (node (lf 48934106587207) (lf 1022431474152505358) (lf 48934106587207) (lf 48934106587207)) (node (lf 1024117) (lf 78071634018318) (lf 1024117) (lf 1024117))) (node (node (lf 105014031999119) (lf 688133) (lf 1044956072983199812) (lf 105014031999119)) (node (lf 69823216705583) (lf 126455917625396) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832836769) (lf 1022431475360464928) (lf 14832836769) (lf 14832836769)) (node (lf 115457101795695841518534718) (lf 6936768486617095995412) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 891794096388620308) (lf 548875)) (node (lf 12013838499) (lf 16912539772) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 102260219002934) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 1022413883576811558) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 13624254603) (lf 3424565) (lf 1044917583902130198) (lf 13624254603)) (node (lf 3959775267) (lf 963883575726948380) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 119860592590926) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 1022435876628267088) (lf 909355) (lf 909355))) (node (node (lf 14161191059) (lf 3539291) (lf 7969840204539308245024) (lf 14161191059)) (node (lf 1080961228892078224) (lf 7896134291938117009438) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843434513) (lf 9298140915524447191126) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 990893082486964236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738707979) (lf 112159112134684) (lf 8560181059691454447664) (lf 50031738707979)) (node (lf 12416516248) (lf 14362001454) (lf 12416516248) (lf 12416516248)) (node (lf 972895731106496662) (lf 124804636295190) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800663) (lf 990893082621181966) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 120956345597974) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 837756396002066460) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 1026933971449659446) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 1130506872374657072) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7527046280383705464964) (lf 3244349) (lf 936845484885409818) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 1080983764853276700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 131955757547606) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 666609712409772044) (lf 2056395) (lf 2056395))) (node (node (lf 98966248267908) (lf 3391851) (lf 120957017243680) (lf 98966248267908)) (node (lf 31339638579221) (lf 9298239963929923944478) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579089) (lf 1022405085738827788) (lf 132505178579089) (lf 132505178579089)) (node (lf 974965) (lf 972854491634925580) (lf 974965) (lf 974965))) (node (node (lf 10478020867438799962124) (lf 1144001175831429150) (lf 990910677626060856) (lf 10478020867438799962124)) (node (lf 1126004373065261234) (lf 1035941170838618158) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12765696389844703002698) (lf 137999446966298) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1040507) (lf 990874391325884436) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1630343) (lf 3490077) (lf 990883187553255446) (lf 1630343)) (node (lf 1035920284480454790) (lf 98959670804508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 125356808634426) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 120958628094008) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927828394321764486) (lf 3375437) (lf 120959432949786) (lf 927828394321764486)) (node (lf 8707709976289488486564) (lf 927828389891784734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 139654083887216) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 7010438364923710062604) (lf 16175177933) (lf 16175177933))) (node (node (lf 963857191810515078) (lf 3539315) (lf 990906278237306916) (lf 963857191810515078)) (node (lf 103916265447573) (lf 138550008840236) (lf 103916265447573) (lf 103916265447573)) (node (lf 981902380672499858) (lf 1044959917515800588) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 7010438366023221690382) (lf 2056439) (lf 2056439))) (node (node (lf 52228882915351) (lf 112159112134710) (lf 1044956072446328892) (lf 52228882915351)) (node (lf 103916399665325) (lf 837768490630168628) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 127558583386138) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980484317) (lf 7674566191972782178324) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1646725) (lf 3260711) (lf 7969840199041750106134) (lf 1646725)) (node (lf 11879653543) (lf 688156) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 8412697184591615311930) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 124809335259198) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14026940559) (lf 3539285) (lf 7010510433512864399392) (lf 14026940559)) (node (lf 91277957943850287122137102) (lf 9297996769550045495326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 963883575726997582) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927727) (lf 6936696424625011425292) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780629) (lf 3539325) (lf 7010591507102250238000) (lf 10805780629)) (node (lf 34638441930775) (lf 1026919677798285358) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 1022399588717477908) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 6789122473134578204686) (lf 8389566565) (lf 8389566565))) (node (node (lf 104464276177038) (lf 14362386518) (lf 972886377472131142) (lf 104464276177038)) (node (lf 69823216672799) (lf 8855355988668131672116) (lf 69823216672799) (lf 69823216672799)) (node (lf 1777873) (lf 124809335013408) (lf 1777873) (lf 1777873)) (node (lf 1148555360443678910) (lf 7010591491709087449108) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 990910675210141716) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 13825065014) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 1022425978204897318) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1155085) (lf 3522871) (lf 846764694902669338) (lf 1155085)) (node (lf 11611234443) (lf 1144027563506122780) (lf 11611234443) (lf 11611234443)) (node (lf 6107521091) (lf 138552290541646) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 1044959922079203408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1220629) (lf 3514795) (lf 990896382364074016) (lf 1220629)) (node (lf 3959873587) (lf 1026907583170641950) (lf 3959873587) (lf 3959873587)) (node (lf 12396576851988690042896) (lf 8486529214475047567450) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507191877809) (lf 7969840193544191967244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85232590957989897477251082) (lf 10603446277) (lf 120958090985520) (lf 85232590957989897477251082)) (node (lf 33539064487963) (lf 16107044910) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108003719927611542) (lf 1022418280549646358) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 990896381156114446) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 565253) (lf 3293461) (lf 6493974572352735019030) (lf 565253)) (node (lf 8412526037914533249156) (lf 86867055984668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 981902372551442486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 124809335144496) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 25840603766799) (lf 3424579) (lf 855785088431357978) (lf 25840603766799)) (node (lf 95119232770189) (lf 1080989262411497500) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 126458467762266) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941613) (lf 6493920523659648335884) (lf 1941613) (lf 1941613))) (node (node (lf 84023517438318590189256710) (lf 3539307) (lf 990883188492779556) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 7896017206044386557996) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1022413881831981068) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 5903624714399380570126) (lf 974947) (lf 974947))) (node (node (lf 18144022454295) (lf 1026915279751708679) (lf 1044956072177893432) (lf 18144022454295)) (node (lf 1548349) (lf 117653516222510) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 124806918242330) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 828743699054936084) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598033) (lf 3211553) (lf 990888685111476246) (lf 598033)) (node (lf 1384489) (lf 1135006070465789980) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 139650460008506) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 1022425979681292348) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731791) (lf 3440975) (lf 120960238354458) (lf 2214731791)) (node (lf 8707709976289488437388) (lf 810734797969588254) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 8855365009061525962828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 747674506507796492) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 3424633) (lf 990888686185218086) (lf 3825410071)) (node (lf 103915996881045) (lf 9298077842039919706156) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 137998238957582) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 675618015739559950) (lf 2056419) (lf 2056419))) (node (node (lf 34636696838159) (lf 12483338298) (lf 120959030509630) (lf 34636696838159)) (node (lf 103916332548268) (lf 7600896326860307644468) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451359) (lf 1022418281220735008) (lf 69825364451359) (lf 69825364451359)) (node (lf 9335178535360133824700) (lf 8560009907512451268628) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384601) (lf 3457325) (lf 855766398881218582) (lf 1384601)) (node (lf 12416524453) (lf 15435874332) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 9298239979323086733370) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461608) (lf 1022425980218163268) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11879587985) (lf 3473751) (lf 6936768493214165762080) (lf 11879587985)) (node (lf 62125695688721) (lf 117658348077086) (lf 62125695688721) (lf 62125695688721)) (node (lf 113813078204559) (lf 8486529207877977800782) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 720652912501719052) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942553) (lf 3441023) (lf 7010609521500759752752) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 442414) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1022408384810631188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 7969714093854136991758) (lf 7852564533) (lf 7852564533))) (node (node (lf 1297054836638056472) (lf 14630469639) (lf 8560262142076933308496) (lf 1297054836638056472)) (node (lf 17047216314) (lf 1080962874132299828) (lf 17047216314) (lf 17047216314)) (node (lf 120960776274080) (lf 1044959918857977888) (lf 120960776274080) (lf 120960776274080)) (node (lf 2072817) (lf 828743701605318676) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 720658405899059222) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1035941173053407310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 15301640246) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 124809335062566) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000833945388945089052676) (lf 3309881) (lf 120957016735770) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 126450682986524) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 15301640276) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707))) (node (node (lf 83417800140907063963435012) (lf 3457381) (lf 990900780410650656) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 8043744273325080887326) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226405969936) (lf 9298240003512342544486) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177937) (lf 990896381021896716) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537319477275) (lf 86870478979102) (lf 990895284463042616) (lf 33537319477275)) (node (lf 94905178124558541550600218) (lf 963882476215304238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 1022425977131155478) (lf 5973385241) (lf 5973385241)) (node (lf 7986683961) (lf 8560181040999756775438) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1613957) (lf 3227927) (lf 7231844335302459260950) (lf 1613957)) (node (lf 56628003282983) (lf 1035914782559158300) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687948871) (lf 1035953265466703926) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 1022420481854636088) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81604190059559036492267526) (lf 3260741) (lf 855787287454646298) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 94568603549726) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 126459138850916) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 7674512144379207122956) (lf 7584194605) (lf 7584194605))) (node (node (lf 87421443301523) (lf 3441009) (lf 8560081973902582349860) (lf 87421443301523)) (node (lf 93091568025198314593222676) (lf 112161729380396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107619411) (lf 1022424876948422668) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 7010429358823966933006) (lf 811059) (lf 811059))) (node (node (lf 18144022421519) (lf 376839) (lf 855787289602146364) (lf 18144022421519)) (node (lf 33539064438813) (lf 981902372551442478) (lf 33539064438813) (lf 33539064438813)) (node (lf 137453719216330) (lf 124807723647002) (lf 137453719216330) (lf 137453719216330)) (node (lf 1711436586065756268) (lf 120956211380244) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 79791760605869320014184452) (lf 3178789) (lf 7674674279463350894614) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 117653515976732) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 927843783457488954) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 120958896332860) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473613) (lf 3244369) (lf 14764720154) (lf 3288473613)) (node (lf 26941189316623) (lf 10603642910) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1080976068271833164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 936825693675929612) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5972893717) (lf 3187075) (lf 8560118003799113007142) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 8412697176895033917484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 1022413881966198798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 792711602964217870) (lf 1859763) (lf 1859763))) (node (node (lf 86441664369572064459407374) (lf 13690830855) (lf 936856480941473860) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 12080283700) (lf 1564735) (lf 1564735)) (node (lf 69825364353055) (lf 1022424878290599968) (lf 69825364353055) (lf 69825364353055)) (node (lf 14093884496544902529118) (lf 6789149498030877360148) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1138699) (lf 3178801) (lf 891795195900248086) (lf 1138699)) (node (lf 15637881001) (lf 112155823800348) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 119860458373196) (lf 15638012103) (lf 15638012103)) (node (lf 1080992018976014504) (lf 124807723860036) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1543675923) (lf 3277145) (lf 6936804522011184791584) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 131951999451166) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781587041621250719886) (lf 1026938369496236116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911055) (lf 7010510422517748121612) (lf 16040911055) (lf 16040911055))) (node (node (lf 32437539397651) (lf 86863432089607) (lf 7969840213335401267248) (lf 32437539397651)) (node (lf 3825655861) (lf 138546787041326) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 1022420479438716948) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 990882087504740366) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805829785) (lf 15436144742) (lf 120960775340120) (lf 10805829785)) (node (lf 1597507) (lf 8855419039062914973748) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 1022420480512458788) (lf 811075) (lf 811075)) (node (lf 3227907) (lf 7969840197942238478356) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p40242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1474996d32d00bd23fe02f88ff04394d3e3b786c10bf60d841af8217076e18543e0934d923a25644b4534b91f620ee4af883a928f259c4a38742a6934d2459e83bd16694d261e083c717a94d1e02f881312a2220c17e534583ea33d667a883e91fb23f4418c96110614d0e02f809d26834ce4408533f90b207f294cc0ff026d49ae3db926a9a1f05b40a3481ba532206a299c53300f922564ac8894929325644a48742911b259c446482392be208a67ac95110b133c667a8cf11a1d33d62e785d919e94cf649488a6a55f1e4c2bb92af0c6d4cee46e933992c2206a99bc17701ee01f299ac0f900f94cce20b8558a66323942ad532f80be087c47fc8611021205602f881511fd4cb6409895111bd4cae195838690c72544431532981de01f2993c17900f933c62e98cf0a64b330c3648b48a647055c0b28578a64348343b886850f7d22ae1cf88ab0b6d4c7e130821ca63b0c9c19292da915722ac45a890ea6370a1c147821c91eb256447a524d8f66061c9265319916a22aa494c94312514aa63d983e525514c5e34f869909f617bc2c7497192e222843f0c7af0fc21cec1cd5315a476258a989c07b061d4ac62fe92b0a6231aac3ae85c0a5a710fc31b4907920e4b4a987c27b07214c3604d842309754c2e24c84d4a413121403e52078f76481c1d9920926130c9419392dc908f257c423530790b64c1640a805ea40f1eec35982990536481a44dc95111354c0e13c867c913f244c44f53018a7e15e297fc6430cf52036406887292cb1b943ef493392661a5a403c80712c94bf6284870e920b25cc48252d38f6216cc2d8868d25a548de3dd84a9246e4bea3f2c7af0fc94bee3dd829b07654be637d927ea5ef1e443f149078f5a25c44ba880d100e258c48385b30b621a1439987bea5eb1eec1f987ee861703141824307861601cc18345958f7648422c7c5950ea6163a979c6f30f5e1e441f687e0a5e31bec35a52ef894a128401752ed8f5e1efc95a92eb8f5e1e3437587e08c7717f431d52e98c0a1bfc22b879d0c9d4b9e24c92c08f931b1c3b887c8a5cb09cc136862a849f1814304824e925b203449686968f8f1f1c486c69712c625cc496480b90162432971c6c70ba61ebc97087bf12c62034482897124514b862e984950de21ebc39787330fbe48e42d752df92ce241a96ec4a9094e00ba96dc49f093600ba96cc7df247348e448352d787a61b6c16752d5924e25da969c7390fbd4b463038609005d4b3e3c785d90fbd4b364b588d39286234a965c6bf0a12123c04d84b8a5931c34963c96512ce24f2962d20b12754b0e35f92b30e1a21e44b9893aa5831b7493f52bf8dca4af63d787e0a577180c3bd86d30c554ae61098254a56f180c36b927ea56b4a8c4b8492792b2249a959c28505e60baa1c5c38b0d2d4ac621f863aa55f24a44a188f6a55b03cc18652ab8d2e242c4a18932a46748cc3f352a9862e0e6a953c28b062e0e8a3efc7af0fbd233e2d784b9120a25cc46752a5920a4a8e4b9896290fb250c43e52a181a2033c011807102910936026824c824f00e494b8126902b24e440a529f8812116a1b2c03d04da082c11b435b86b61d341b240ab80720afc055529d82b6040408f81f7253720c494cc96110ad065e2a285bc832b065c0058194a52f043c0868762a52b0c7c1d652938eaa1d842c6512da52644b423a9120a52711dc2399126a52300ec0b8807ca4e7190c23f9272a51f181432286b4a51b082c11a823325171dfc1af5289841608d2943c35f06b61dfc13c867aa50b013c207849908b14a0e137826d059d4a0623c847b09a949fe3dd82950d6949f637f927b89321ad2872c25b04c24392939c04d24e549e6026827100f949de1338384a4eb127435a5257a4ae0be2939c251005a1172938c175040549be027847f00f949b615f830ea4d71eec1fc52698c0a1edc3cc8762a4cf0b1492c5265869a0e1a931d259015a498636e82cea4bf03c4101525d8e4e0e3c03c867ca4b71224392867ca4b300e40555257910221864b08860a4ab09b492a4001801a000410e86c504414956026820b04a1494e026826f04a5230e4af88c2a4a320344b187c6a49f1eb445088a9101a202c4b1890d0b6216cc39986850f8d49361d087410b69492e14a83b2a493086c1e28808a48f1ebc3c883ef0fcd4916244807ca487490c3e38963101a22844a2839b0d261d0a921c6830d0e1d0c1cd924192922564452523f821604b2404c4230eea026c2fd8619123a202443a88d1247b487434a84ba926b235434b880b1269484e2a287b92426170c253845aa47725cc4505239900e25d291bc7610b85481690285c2a46b1144017521d8d964872919d21f073d48c618f83628c53180c314522f907e2544413522d842e0bc4155522b8f7212742e052298f5e1bc424a87df0e7216ba913c7af07d205ec1df8287073d48960c583a28b771ee42a284a30b75488e3dc9212a4431dcc36483c70f81487e4ba88a392ce228a90ec09b055d486e18a839aa433121433e52178f5e2414483880d100e258c4ba87bf0d021f7a90ac6510f49236e411895f11b5484e25192118a8a170a497c69712ea0e2e4b3892e87130e2c03b8388a41f1d9c36387c0a41b1ec429d85aea41725cc4b852098b821d841d952078b8248162a5854d005d19de0388077061d19d633a807b0ced) (ReplayFast.packedGroup 6 0x1eb49a748ab8f6622aa467c7b1119d492e3dd924aa4871eb4921526d80924e6a932c5fd255d4936249924ca4c71eb4990525d85e64b0a093c16f024d48a60cd929ca40b1ee49025225807a4a32909c03924c53f163c992d29dbb09ec92e4973809e484a404c6cb1011259e2e9922892c31ecc912495f8bfa4e2a4acc1a91db9255e3d98fc492a3010c94c494f8bfa4d5a4a6c7af26c9252e01a931a928b00d498f494382d60e1a4a0c6e9256524e602592a0926f0f8495349338f5e4bda491c27724c9246e079926c873f1ecc1cf46138bf6184a08fc033023d18de2fe8636843f00d410f4221806a088210ec0350439109e01b8426884b00dc2124429806e10a2050c03101410276018809c813f00c404f40a38062028a09cc043027104de0218136827b010c09e413b808604ea09ac0430269048e0198122817f010405f40c180820302061c041018509260228248849701141254247808a091a215c0370855088e01a8222824300cc0904443808e110a222c0470889110602384408893011c2244447808e111a3f1c7af0fc518e62fe8638909b259c42648e792ce239a48bc967123520664b9881891e325cc49148e192e623c2449c9731125200649c8800917f24e445f486f927221ba432c93910c9207e49c881e910b24e44424829927220a2464c93911c1231e49c88c88fff25443ff48bd92a222f2436c95110d920fe4a8883e9067254441948b592a2231a44bc8b5112d214e45a885290a322d442848f9922e23e2476c91711d9235648b88d4909f245c4274931928624ca48ec9431281101e4ac8406922b25644ab488f92b2223a474c95911d1244e4ac891c916722cc48a48c191662302481c8b31205238e45988e2919b22cc466431d92260c72443c913110d21c6489887090cf244c43347fd92c21ff245dc961117522b64b088ac9093258442447fb92be1fea434c95f10d11d0e4a78742916f25343a1488992961d0a40cc9450e851a5e49b8696902f24c434b4407916e101a18ec8890639017e40c805e9023205c02f480f9022017a402c80f00bd005e40280169003200400b48039006005a3ffc7ff002d1ff63fe8016a743108c36187750976025c16a82170c3148ce1f386f30f5e061c145923287371ecc1cd43a38f660e8a1cec7b307390e863d983a08f7f1eb43df47c58f5a1f12907c7ad241d1f9e3d787e68b671ec42d945b78f6216da2d7c7b10b5d16c63d885b08b6b1ec42da46158bf6185230bc5fb0c2d18662fd8618a4931b2c9245387809e4e1a277c04f09dd4e160249384a6f7181c9bd4d0f8096343a9acc60526b14dde2919376a573013495c539f84da0932055c0f301554b9630192e4a53f013c94f52d7852a4b5a967c6f1259d48463dc9210832f1ee40cb52958f764a52944c26d251149ce1399272a4b709fc92d4251809a094212ac04d04a91176027845c88c3013c230445b809e116a22cc04f08b1117e027845e8fdf1edc3f74253809a094a11ac03d046916fe3dc85be8b7b1ee42de43b58f760ed22e1c7b90b8517063dc85c0816300e405840ad807202b210ac609042910563038414825b00ec0964129807604a2066c0490199034602480d08c9f1814327523f807648fa0a4c04b0291052e025814a829f012c0a7414d80960532067c049019d032602480c88197012406540af807202ba059c039016504ae01d812a828f012c0a3412f807604ba315c6030c5518be301862e8c9b1814326464b8c0a192a324c6050c9108ce01e8232847700f411d4237807a08da11cc03d047110d601f8434886700fc2194439807e10e221bc03f086d10ee01f843a875b1eec1d643af8f760eba1d8c7bb07610ece3dd83b2a4431eb4910462d8c0618b2318c6030c611f5e3da87d6a71301249c44c718f5a31c2010c03d00414c463dc9310849f013412747fb8ff6005a9cec0e708ce4d429cdc0c901224e6604986b4a72f017c08f883110214e566668b9905e62d3a208c45d0c0e10443b140958ec6045404a4d619b3235846ec8e5d1cae06fc2728571161d4e4e356829b05321d8c9c8c5470a9200ba04ac6ad0d560254968538fa2aa45b41b89054a71b104c25580230a9d4e2e3758638a71303bc278938489df13bc9c3c40f08b54e1604980ca98e31ec43d98c70a7071b1410d82aaa703013c2c7537f8de61bac5e6537d894a031c04a537b88fa120c20a53798336069c77153778df64dd624c8500804301940108236a01f404c7a184e5201d3a9e7ad8ea703423cda9b9d09f208a072c7bc4f25a012433c0d08f24a4a31eb49285371a4162462951c5fd0dde1e54122863891431eb4951480d901a22829b7c76f0d821f063d687c0a6db0a541684877928621da9b5c49524194da60d08daca437424c7e381a11dd5424637d85270a051f0e3d687c29f8b0a2c90d4ee9a1223ba40d08fc4a6cf0ac435a53658a7e173c2d852a38f8225c6951897091b3250c46c53638b9e1f7a9b0cedd1dde068484b4edd8336069c76e5251a4a222822bfc57f0ec54d7e3d9828b07c20e6a43ac91d12b221d2920d2410e8521e64b98878a6bb09647115341a682017a9adc05f2682028a89ac03d007e44d48af860d22b54d6637b864a923f250c48f53578dd618da9aac7b70f760fda9a9c1fb11c224e442d481392a2204c02f485d91c607d4459885ca6a3)) (q (ReplayFast.packedGroup 6 0x924434885f100a197c10f54ad80ee52b2aadc1350022091a22fc47f08bd4dd63809374aab31a6435384daaaaf230441c532f82ea248a32dc0350cb6194c99752c98d764b22aaac46b1025554e03d830caaa31a7c35982ceaa9f1b6c3be87d6899b12fc26686b4aa9b057c07f85710271552e27980ccaa9324a444455478a421162aa2c20f046d0d6613c8029252e0d64aa1c623046d5506312867eaa7f047c005809caa7b16140a5553b8c4a10daa9cc4c5086554de08081a1024154d622d86690a6954ce1b88205049554c636b86b5056e18aaa97c323005d54b63108436aa57022c07480ca8fc3482c91d87e0aa531ecca938931114e25e43f055278e6e1cfca92d2bd2a47487c1cd5521811a03d4056551f8946170a91ad39129e616340a29234aa3b09d411b52c9a5921efaa8dc2770469546610282210496182c319867aa41300fc9044013a60a017c42088cd0272004c220551797d62d3c1dc8c54aa2b15142c855138b9e48caa88c55911ce2552a87c9150f4954362e79420aa171a0495e55099032254aa83c317248554169a68612aa07036406b90f8aa0302140604f6d81ca036c7b64a538aae294a28dc033006e00d47ec45158a2a015c28d54ff8df61402a7ec4731d2d53ee0b88362a9f336842b78e94a9ef01e403d838ea9db01cca764d078a7e14e468354f582d60e3a459c5e111662112a79d3910b214fee3b993faa9e31e3497592d5129d53be3aa87610b2153b6038838ea9d701e41c752af88f24abaa74c78d25d64f44a73c91512ed5396102821ca9c70af411a54e19b1a0cdc70654df877e2942a6ed4dd07720eec52154dd967a0f1453254db81da0c125aec6c10d922d72a6cc3c91485535e1fe83aea9ab0f2c477c6c90f8921460d9885111dd534e0968295299553460b9812ea99f0a541d854cd8e9a0ecaa65c3270765532607880b2a98f05a40a654c581d6033aa61c8311079530637f86b4a97f03a405954bd83963dcaa5dc11d067552e61329304a96f1d9c3e154b587964efaa59c53928c54efe3b893bea9631b0c30c54af903e20d2a56c071061952ae24984baa95304742af54a78f0a1f8aa52c5fb2565528e9c983aca94308f4177533ba6760282a4fc31306f1512e142944aa93b085c20b8630a93701c40945499842e1852a4bc6ff0f3a115c3245495891619faa49c21b0eee1852a48c3ef1265523e1898948a91b17ec4a4548b8e761f9aa44c3bd12ad521e3b887c2a90b1e1c4a45483882e13625aac6c716a92d8e36086c916c5520629d85b08c33108c30c547f84620d8aa3ec4950dea13b2a3dd2ef0d694f163bf93c4a8f31efc95a87e2a8ef4e4c1d954758f3a1d8aa39c52128e31264a07c6ff281d51be20b946d8daa51ae3bf8628a8d31a442d75467811600baa32c6c90f7d2f2e3798bcaa7cf1dcc9f354638266166c2bc54618b361562a2fc167028d517618f83b2a8b708c43154b558d922d52a2cd2d52545515e3ce864aa8ab17f43ca8948a8a70c7c1d752b38dea4acaa28c29b0761513e328864aa89b0f243b987c2a89702f437a82eca89320644b15307a60e07caa23c813104d51160999300a49f1acc1694c77a49e0e72605c16d02992f665ec8c0b077631da5ecc3c907862f62a21c6d504695106328862aa87f05d41c7543d82f60e72a1dc31f06bd50e63cd87eea11342240df8fa2a86f0b1c35a543582d2051a9f1c53927c550ce11894318dae18c2a17c6d5086d50b634287bea8570f443eb5429850e0e7aa13c5390ab1509614a83aca8470c7c3b1432f91d224544a4855b065e1e9a996c47504d64cb428c54218f0a1d9ca05541f92ea507640387bea8371b04a0cc76f0f7d505e04880d0a82b0a5494a5413811a4962a08c53b28054e2e24e938aa81f115c27d540d881a10caa05d2170b5e1a1434687bf256a1f7aa04c7791291500e3b89263242e16bc4ba9402a80f22d446f5405a41616bca01c68d0fbd5006328843d0c914ffe32885990f454ff695a87c0a7f704741e4855f0f824fe6476896ca7ef102422c53db8f824c541ce53cd91a623aa906c7670f124f342cd920d087a24249ed8648a7eb1da429f859b27ad4fce37e879908fa122c32453f18dfa1e64327864904e619fa9f7c147004603429f6c27304994fae1a2812aa7d34b7c2d753e787921f029f2c4251182017a9f1c59b0aed4f867e293df8f464f764788952a7b7245432887a288631b542188628a7b30df41ae53b78da64eda9ebc42326ad4f564038954a7a705ac0a353d18ed219543d253cf84fe19f29e6c53f0b3648342bb93cb91ea24229e4c88710214f1e32a931b8d864c6a9abd35725414f16118835ca78725d496f92a0a7834a943e053bf8d921f02931d2df100e498a9dec6d30c514eee09c93b9907620129dbc77b0c514ed6290849909f54ece30993b18ab223b449053af8d8e1efa9d6d2a50f854e8e36393a327574a943df53a98946171c2e053a7a62a0e7a9d2c0ef019d4e8e29f939d892616ba9cdc43d0c6d4e2e2e285c08f8f1eb414583c30f8d4d9613e8678a6b712542d753578ab24d3e4748908a643204444382fea63f15142e0531b8846184a97bc28b07454b4e13e867c91af235c47a8576a58703b406752b3850a24c227ec6a709f94abe204845ca54f166c3d152a18926483294ec04727394a66018935aa51b) (q (ReplayFast.packedGroup 6 0x362ab4cc033260a20d408f81230aae59fab24c7510eba163435186ab09f635cc6f38de31bd6590cb248df2ad2f0d44b1956858db658dc3a487d70bd25a12b4ac1712d2709ec1c75691acbe04a26aec04500823572b47c08b01995a1630286072d0a53dc22d5283a5060942b42c6a30d565a1413d85012d1b03b4186568b92b235fc0d58d26ad130d8c1c456858db61d24b1b87d70d5a5a14169512da25a5a1c23a84731d3d383e7078e3b04b6388a707c26904be383ab43ce591d2e36140d48abaad0b1a8c355850101d2022c2e480acad07567403e4d798c0a36346c28d791aee1c246c184e30c6a33eab40c19b1b9559fe6ef819b1b7d59f66f3819b1b8559ee0398071072159e674f8d871b8a066c55d567780f201ec1c856759d261c2471b4d158c061814688865d1a2924ae35c892aac6f58dc1ea8388ac93138c2b58ceeac6f58dc2f99648ace705a4b38c1e304055926b2487d30fee3a6c30286030cea1e847514cdd82de04ba66dccdd0caa336ab37c1590ade59ae09b934ba6961682194c56b065158deb1b96498fa6393255ac6590cba2ad2b1bc3d5053e59ac135966f2ce205843d087f715761f4cb1b82c5057e59246ba8d791b0e00d42f78d8508ea1c245029650ac9359847048e370bde0cd4b248e92ace31f4c6f74c078caa301ab37c3d52cd61f4ca689660acdb29ac537842314e959aeb3287d31d4559a641180beaccf0dfc52c56658c0618143fb8674acc71204b2056338c061824b1956619c9a1e8474d565f804602b2b2ec4f308b5596e3068dde9577181455d96598cb229dab2bc155026d59560bc8390aca7011c0218d9eaca3038c9904d018c061814680865519fd593e3a8875d0b21593653b865514e92aee3018605156f2aec32a8ab6ac97031428056498e122fa2b23c6950b695916301860904f208da9d9c6c308464ecab21cddf0aae37aab20c6030c0e10dab1fc4c5090210d2b1ec3711b252a7e7068d8d066a394a54ec171025d194e301860515422a7c3298a9cac7725d4451839cac7337bcb1bcd49033a371ab1ac8132c394f269e482f8ac6709dc11b4e9d9d123a742b88da6ac630f7c3f7562f8ef61f5ab16c6e50f0a4af2a2dc77f28b54bfe23f92fe902b20542d0432988e6138c22094070a2d084e1098328ac570d94b0a96298dae18a2a9ec16d2a79589e0b696258b0a588e23e85a6a5ff09cc97f5621881210da323c64704a116262c4858b0ec5587e418811eac3b21640fd561b8c1610dab0cc27104a1585e0858167029558561058232ac2703cc92c5611846e0d9413c864aac1f0c9414c83acac1b193c9f68648ac1718c413c8628ac131b7416a55ab8ed256aa38bc7230e2e1ad2b03c04b009207bab00d3092c015816aff83b2ac0712742e285beac0357fc1da53098ec24c22affc6b305320a6c90255fd82ea0e42a01c53b0ba6500aafdc791257957e624c8523281d57de405897b259d57d69fe87de9f8b17f47e2502d8b36410c0de902cabe71efc952935aabe31c0497a55ef8f7e57b69ea87a2abd7115ca4b95e10b2e193c68782732bd300a4126465b84ca196a9f0c6e70bfa19649f055e791e2258aaf2c96b123a1c2a984d3090b85578e2a2858cabc3115c3ce858ca6c71e3c9b1533f90264cfaaefc6d705a557762ca86b30769576e32e87a2a4fb181493e55d9882e184aa97c293052e54ba4bed31912fa4af2aebc49d2421575625184faab5356a430a55d384ea0c12ae8d5a90f45573e3d193dd0c6d57364468954ab974af4347839a8aa7223c48a89490676154c3d355c98f4a245449f55c78f421562439c92d10e557164988888ab87539c95e55c1a81a10cc204858cab7f247c48549218c2612d446ac8d5124156f61898818ab770a1c1cd55b98ca20bc438655b782d656be13f838e92571b943c2865d12564af2985c5212615506635d94192b5d4f664bc8977123e245430a87a5042e4f62ad7c6bb2b5e1f143df83c30ee22e12adac75506b95696ad28978ab5f1aecad783b70f8956be35d87c50f7e51341e587650e5e56bc5b455b38eaa0ecaad7cb310d761b9414a929507be4af44bc891d2b5e194438682f1172656c611886d7059d56bead78231172556beabd8b92ab5b245c49e550faa1e25daad5c65d0c2556a648b8954a933247ca4c55a7a4164af2ad2c91d0e19568e1e18a46ab431dcc1de87c0ab3f4b143ef545b8dae516a495d2c50e15225e95182451256225c1bd5547aa8e10caacec02900460504a79559ba52e55faaccc0d7037207caa60c45d08b24a14a6055978296565608981110ec5564e04580e901915646466882cab1f036c04f881d116a1394220558d80520784a1a558baaee2012ac4c5572b0f03fc09155858d321a9c26c44df89be1a7c26b44d389a6130c35a485d81ca217428b5583864a0a641d95581823e0e1444f8836aaaf119420081212aae1092abfc16f025155f631a8248aaf71b5c315557982d609c41c6527b886e10cc36a927aaaef20ec09a9575836a0322ab9c03101c22012ab8c63d09f2116aab7c63f0b061172ab6c0dd0062010c07f880f106255a2ab5c6a10d66136aab4c1a70241559e080819b024155963bf8630aac7233442255618aae1004212450380e202b227ec4fd0a05557e023804320fd557637e87ee8cbf204444382fa8cb7011401a82050cb6) (ReplayFast.packedGroup 6 0x44eaaaac0472aa95b9600c801f00f90d4e94b812886870d4c1a18762adc7119c271851697eb4ce45fa56e1808606dc98356df899e10ca9f2c04708024f92b6ec343046d5b6e13f867aadb3070cb2b56d78dfe192aab3c15b2acd5b56046808f0d695b4e3128434aa771214a9d561584da5852b68c4e501815b3e0e582df017d5b360e59500857b00cc15e56cb8066057c23982bcad930784ac956c7880218d42214a41810212cc0504a3b946a28ec2e98a40ad8b03a492c533b807203c403e451988da036c25980812676146227ac4f109ea1ad2b61c7010fdd553e1ea954ead83103421c56bf89ee13e435a56bd88c601d445c9561095a02b2b5dc571026d12fe07a84bf011e02bab5cc101066a047ab5bc2a50141261612e8984aa831214aa056b58c460d92b59c0452d632044b57c89f070952e601a8159008611dca5c56ad824223f647e85a0ad57009c06656a9804a0322b53c259040a0882b51c27f04ee18aab50c8c7260a0014220563581c658d2b4fc09101994a6e0fa929b024149161aa839081f703ec922569b804a0332b42c03708de4c12757c4812a7125664ac8eaf033e3aeab32d6a30356067c695564d859e0b5407980ac922f245c49256379cd2067c6e74e3f94a235d66ba8dfd1c7e0cdc6be559981ae359aa9fc7091bcd194e2ab8652a6bb5a646c94e3b9ae6057c6f54d098cb234226b7c4b301c2028a4c9c15301fe04d24c2c36d070922f632c8cbe9163181432e865519d6108c68648adaa7e3a042368e968c2f59349ae8e0c8b270cdca7243cd8e4e19d217cc16302b6361a15ed305106a04820f9c6db2c6e1ab414f87bd0b265a14b3282f92d360af416788b10c2e058445e8d6f1c76373c07189851b56264c1e688ad10ae56640f98d6d1b3306d4ac9499386560ccc91f8d8c930b05843028105036e07cc42a883b026a0dc492a8e2291631b6cb1b86070c061d243eb8437053e44b44c99699130a067c2f488b0930b373c6df8d8f1b6a11c4021969f0e1217a46e148b19cd238ac6cc8e592a7e1c24021969e857b5a6c3af96370e925994b428593057a0d74458912d13265a84a688e690f423972458c75f2c6e164c3a4969b057a0d74b32861711620c0455d89851cd15a6eb3296850b261b6cb1b86ad05a65a9c3fb969aad4f5a84b51cdb9033a34eab4dc6db2c6e1ab416a82d304ea59942c98abb1162394a17cc46300f201d4b3296850b261b6c3a496370fae1ab414f82f9225a264c0b096a305a65a6cb53819f1b9e36d46df826b01c600dcb4884cb2d32370cb548d8ead4f0584231807500de019c7348e2b1caa09ac07180372d4e02b496884cb021639646cc96a98e12010c99056a780f25a960118128ad4758dcb4282f9225a01e4b3285930e921d7cb508db9033a34ec15e835d025d5a864c9912d0ebe1d240d5819f1a56373c15e835d29a21e846e249939c7e067c6db42f980f659942c982f90c2e22c6b1b96652d0a164c14f87bd1ade180c3048e691b9e22c411b89859c1a0cc452848b19cd21d7c30186090e920cac1ae83cd29c622c46a7881f115f0374202c08301390be63af86ad2c6e0ecc231807b2cca5a142c986db0e921f5c30186050c120a7c3de82cf2d36085c11b832b0c2e05842028abb1cd23a0471d8dcf006e099c07183cd115e22c444d8813110a49dc021898513260be43c38317072a225a202c7bd0fe2101445ecd6f1cd110163af86ad076617e430186050e9235bc2028dce8c2f35bc729440586560f3453a8a6514ee29f445787870ed21ecc1ca839725d622f44bc897727b2247c48a89490d86185c3d18551080a1092b4fd69f04ce38ac0cf8db4ad3f0584b50819f1c565a7c72a56a182c236d46df969f806e5942a8ec6030c125472b42d6850db61d24b1b85e50fad5a76301860714a55a6e35686030c0e294c169569982ce042c09456858b261b6c3a496370fae1fdc2f696851bd55a1e0d28dacad0b17b430286030cea37feb428dd69aeb37fc6bf83311ae937fe19983351bfd5a163d08df6a9d701dc116812e8b27164c302860304fe53ac33d5679899602b2b29c2df148d53ee1c494fb071d5936132825f1bf154fe23a84711cf1538610288fea25b44b40d4819f1ae144b66bf819b1b7135be30186052c99164e36d87492c6e1f5c2f687f70b25358630186070871340606e80e51a852fd6418953e950f2a1c32a8a848b271b6c3a496370fae1ab4b428d61059e0b5413d859302e20e3a529c4cf0871164e3af86030c0e1d241b19677072205e40b58593099e10d22c9c7510eba164c3018bf514a6360c6c68d6f1b02361c6ba85710c1a345432c8d1294a71d743a487510b261d7c1b18a531cd2395c6cc8e551cba15c42ab8d0094a706a455d8e811d3e53845294bf58eba1d243a885930ebe0d8c6ec8d731bc637446c996431bd615c419b8bf49ac31b6c3a496370fae17a4b198351042e0df4b1b86030c0a358415e912d2d162aec53a8a7714f21da435c87872b524f42896cdd91bee35cc69781ad1575358636d86ad2c6e0b4cb1983512d0a1d243eb86030c0e17242f284391ac2592200ec01d00c202b26b0d63306a259e40b1968701ca1d443ae858d225a1a8c35584fb065609dc3028609071e0944038816b1c1e02b4b29808b03d235846bc96990352040455d8dce9af31a8c35584fb1af2)))) (q (q (ReplayFast.packedGroup 6 0x191e7f390ad0336056c20e80fd00ea01c4069864722fa22e48bf928b8aae4a1e94d8a41837a460a45ccfe702b60d0c82a8e2b1c5e10740888fe70066017401496270b4e45ec2b18587008e5654b879183100a550c94384e3118618cc223464781a642b40cd815b00ba03f40778f8300820af42ab917f0bc6460220ec34320aa00ac231974722f65d0c8bc846f08da45fc8be816d0b0a5b94294845886873f9c07e80230c8e45ec23f974322f20d0c237846d22fe45f48c1838d21ee1074bac815308de45fc00c80fd08da45f48c1847f071a43dc20e926f2e9a2104414805711721384b6690ac91730064937847f0056530220ec1c308da45f402b815301de03d47c18f03034e020420e885703e910760d38057267220c404f841d2ad10e360bb80f92dc90d0e323917b2e8645e423f8fe702a6010c019805d003e00a401588b92ade54d403880d3100a204c41d881d068655c487b933b01f203ac781917d1f06290414f8233046a0c8c94543438046007c00c80291c5638bcb8f939106860e32a9ac153008600cc02e8019005649bcba688412a6a4c12ba6c17721ee05e4ab8c0fd230604c40e196d9026a158c939938eaa6b05dc87b847f01ca035c8be8f8309e653062d284589173191c8bd974322f211fc7f3802922fe155cba6860b2e9e08cca9a916d2ae2187c305855708fe054c021803300ba03f4011802b1c5638bcbab842b117222ec460883b101e20e4ac4975b056e02b4a60856306fe04e2badcf0301c203548be9759aa963e0ababc023095a02b478184b3230217a48be55718aae054c021803300ba03f400f80d3100a017c98282bd1076230441a842b2b125d4c87b81a71e065bcc1bf8134aa6b00a4119860b08fe054c021803300ba03f400f953500be0af4460842b095a55c4ba99755aea243daba9c071267603e478184b322f95d460cd90acaae3054c02e8023003249bc05681751e0655b487b553588fe00640158e2b1c5e034c937817521ee037407280d71e0645f47c182b709e655c42669534ae9f5d34311860b1fce191c8bd974322f2155c0a9804300660174011801906560c8c118958906be20d445f93050856034c256926f015e05d478180dd21ed5d36323917b2e8645e423f8fe702a6010c098803300ba03f4014823706560c8cac4882f106a20ec982974d250e190c9c7973b02715d3600c80d324de00a411b847f005638ac717817521ee19ec07280d70c7e45f47c1834309e6152422c46479fce00acba3864722fe02e4ba0442981c245f205cc57102a6010c019805d01fa008c01484010aae5d2cac4832b046e182c21488b91176230c41d80b9101d5d2e2b8804300ba03f4011882f106a230c41d930501731104b5d80d309c202e4ba4c1b52e295d1e232974322f15d162ba9182ae8700aca9d5741aa7645e2b9fc153008601740118489090a45f48bc95732d7a3c0a917d22f0269017602e916d04ae0974af49154adcf05dc99d46478bca4602320c2b709a602b228cc6250cf5017628c905504ae00ac323917b07120cac191973f0c823f9cb7383632a760172b73c6411fce5cfc1c4832b0c8e45ec28c905504ae00ac3bf972b00bb45e402e97408c835cfc1c4832304ae00a47158e2f021e0d54b73876322aa1904128405d8ae2017402c95890aae23f2b9fc0292e7d5d06b98917eae7f095c8c2825f2e715cd68c084cf1e055cce32182508c8f095cb9a86471fce50fcb9990f6ae7b4154b9dc56f2305191e12b80291c5638bc0b89297071a5b9c3239154ae675ccc8bf851920aa016402a973710aa20ecb9d5735ae6a0e22b9dc51920aa03f48c1856f2db15ce61269154ae6f07f40fd81a72de63c0ab9ac74b0e8a38ac71783430efe44ec12c826522aa4bfc8c2573384ae5cc60bc838eae5f33d40fd572d83425c0ab95c485086d5ca623f845cae4f08ccb148236ae4b068478180f12e47133c0565721ae363c0ab8fc1792e33122c2d345198a325c62b8ec01f0032120499a571b895a5ad607880ac8a33042c7f390ad04ae00a4015825d04c609ac8aa913b230a0944321917b2a7645e428c816d02d245fc87b819b244a5c6a28cc26b230a095c014825d22aa0944321917b0056098c89d8e2b1c5e1904aca96b52a7645e4200832b0c66042c7f3805d00b203f428c917f0aae048c41788c3088a48962b591828a3300ac131913b04d646147158e2f04ae00a412e915504a21904aca953b22f2188c1be810b0222489414f864322f63f9c856848b0b4e1464b8e819b21ed5c762b1971b2e335c648b6571b82163f9c02e805904ae03f40148e2b1c5e0974131826b22aa44ec8c282510c861904319917b2b2a1004b5a84450656587eb0f88c48a33007c00c807d0cfe4cec07580f90e0a3c0c7c1917d09ca1462b8cc16b04ae0e3ab8bc0f124b15c560658f82ae2712b42599711815a3c0ab87c113005256541a19542ae1b06e4856570b8aae5c262199178ae0f102423c8432ae0b0384259809eae07020c04f57018f365b0ab7fc46708815bf60aa81b7268a04dab7dc89f10855be604080d501815bde23e8458adeb215c0fe56f3836a06fcb78d5931f055bbe04596ee950311b425981a7150621742e68a80addf03a405656ed8216079c0a456eb84f249ba4d7c1bd215926b64d789ad00f95ba613f8390adcf097412c916d06a2) (q (ReplayFast.packedGroup 6 0x550c87b80e5260a20d4aaa881d10b200ac6cc807900e205b40bc905522da4a6c8bc92ff10ba028a97fc1a71e065b7c8c040a3aa8643dc07283431fce03f4014811f06560cd489d8233053e028c78196f303e94a6e7f38033008e02648c2846b00ba0d0c072880f1176008c94d4d999fce00cc0238099230a11ac02e83432a8643dc072880f1176008c6cc96e5090645e494dc4012e26109c023805d0132461423583431fce00cc0729305106a201446180fd0052182c306913b046e0cac08f81a71e06564c7c184e5049a5b1c8aa4d9980ba02648c283431fce00ccaa190f701ca555442c80751b325cdc82a4d99aa8643dc1a18fe7298207f245ccf0312a236647c1485d895a10ca1c6c1a1010603849a0970486873f9c0ad815f2aae43da04ccfe7003e0e3404c815b02be43dca9a917e81330e3445c8099068644ec7f3803300ba007c00c885d22fe122ca9a90f7253601f42d380d301d203d42b18f8322fa5c349a2895120aa1614856917b010a119ca2396d0a537122c02e80fd005205b40bc916d066a047c417883510d221941269155271e546242ec38d117202647f3805d01fa0064015852f024220bc41a8869117e4a6cab684ad10ba45e423796852ac210ac212917b0c16005423f926f25fe19ec8aa8633049655c487b80d701ca3e0c8be84f32d1d55c60b48175271d55b67f3809911720e34015852f2cbe4a6e02e80fd01a603d4b65917c90bb03f4015852f024220e448188b900ba007c264917d2d9611cc06980e50b42482487b81692e7914be2ab917923021214b6f438d9fce026445c8f0310ba4a6c1c6917f02be55c407e8121106a1d1402e802b0a5e55b4ac782bd2d965a14234917d22f245ec31084590cfe148c21a558fadca45fc0af80dd01c2035487b917d1f0605a4afe970922f555c602e80fd08c6122421482bcaadb3c0c42e80991fce4a6c1c6917f0e8a007c00c96830a5f03f40af8121106a22e402e802b01a65b2cb42917d22f2188433f852f08690e3645c805d01fa007c00c802b091654b48bc957120aa054c090882f107655b403e85a701a6158c15e846d22fa0e348c196d921ed55b60a9805d02ee5d3487b917b08ca55b2ab8c48b1172017407e801f003205b403e80d32ae20af4232962722f555c685680830032122c00f816d00fa016c0ad815d21ee45b41c6975301d65c7c8be8f830ac616148bd84012b1d4a6e7f38e2b1c5e55c40a9815f02ba41548bf916d25365652ab8cf0310ba02647f380fd003e006401581212ae2034c06e80e101aa43dc8be8f8309120e3403e917f02d25c248bd84f32dce57f2b84d055105e20ec07e80232aea5aeaafec01f003200ac279959d08b155c6781885d013203f47f388b900ba00ac15e84632bfa12b4ab8846f2e1155c67f380991e062174afe84ad117203f402e82bd08c60484417883b005645fcb84846301fa00ac7158e2f08ca11b48bd917d2ade0e34aca90f723064154ab896d90ac65c7ab78c4ad08c6182c20f843522f157f607e8121106a207cafe56e78c7e116a42ec8b901323f9c019805d005621748bf815f0aae45e48c08485086612b4262917d01c211cc40793392bfb027c04190ac90bb02641a1913b1fce21748c05539ab2a161c2d3485d891600ac7158e2f2a7241540b690ad0b4e179cb1385870bc643dc8bd9595230645f40ad952d09c606f4233917909662172a9cc153006603f42f390f701ba54e408f832b066a45b40bc96e8aa73010c245805d01fa00ac417883510764c14afe974d22f6119423391792a7245f2afec5e721ee169c2b196d9230502667f380992eaa57f478181a1215957f6011801f01e202b4a9a917f0aae45e42679180aa6b122cb73552181ea132ca9092128c8f155cb8584cf22f102667f397551fce191ca609055068644ec8c080992dca54d42f3917eaa6b03e48be80d302a6010c019805d01fa11cc982883502460b5e19583352bfa45b204ccfe70686191ca6090552a6a3c0c8c08153008644ec019805d01fa00a40bb817522fe45b419a8123106a219404c821d29ca00548aa82d72e6645ea16bc4692e95026602e8099260a11cc2f5917c859b0b3435082d6aa6b054c89d805d01fa008c00f8029267603c492c8175053e45b419a8123106a2194a729738a983007c856819b034243dc78181692675191e03a846308fe1224245848522f645f48bf917902be191c82a841d2ea9191e245917f02be12148bc847f22f61004244917d08c601d407e80230ae25cfc461883b2dfe5aec27084e52e911076019805d004642b40d08f032d9202b47c184ad2e1d0d0e7f3803300ba008c00f834320aa42b420e864721ee05a4a6096f12a6a06847819181267603c4b6480ad09965c9423f8f83095a45f48bc917b2e1f036c9f256f1805654ec8bc95698aae555e8bf95438bce4602a9acfe706864154a6088b90c8e43dc0b4841d00ba03f4011801f00325d0c15e917901a601f4937848922f645f4aab80e1095a5c42a60ce2b1c5e057c0ae917f22da5c3c94dc5872e3d22e6014929a8c8f00acba08fe706864154856819b02b6107402e80fd003e00640148647117245f4244807d02da04fc8bf855725360af406e80d72de23c0a94dc047008a45ecb99915491730d0c82a90ad1fce0394945917f02da122c45c528b81ca066c0ad80fd2515) (ReplayFast.packedGroup 6 0x27414f823322760cd44a1916c800f04fc05c800f215a02648c280a322fe11dc1a18fe70066017407e80230052001ca6081a100ea3c0c8c096b52d925c8c2568f8322f20104982880f106a22ecaa18122800f003c09f8169017202648c280a322fe11dc1a18fe700ba03f4011801f00320af409080470082001c004883522f63e0c40f88bf01d601f423c91792e0a5c84212413f817242b404c9185014645fc1a18fe721ee04fc8be8141251645e20a0d0ad033603f494390ad033600cc02e842908f245ecaaa8859028110a68c090ad033600acb858647095a3c0c041809f2672215c0a0ca4103e904fe7f3800f215a43dc0cd80b901324614051917f08ee0d0c019805d01fa00ac09f8f03010610a42408141101e0af499c88b92e15050600f80190056011c020917b1f0613cc0778459028201f2214c0b901324614051917f08ee0d0c7f3805d01fa45e42ab8991057904fe7f3800f215a43dc0cd80b901324614051917f08ee0d0c02e80fd0046007c00c80f5085245e42ab82bd008e01048bd8f8308f613cc03e813f019510a607a95708173003c051917f1fce00ac05c855722f2460421490f701ca03748be8f030902191a214c0d3004605a4b8e9723085102e6069800f01324614051917f003e0064215800f107202e48bd800f215a02648c280a322fe11dc1a18fe7004600a424091790802217478196bd1186489416b8444a44b028c8bf80b922ef48948bd485d81a6037406a953721ee3e0c41781e10196230c2709225088120e68be80e501c2036c87b8f032d923e0a05cc0d3001e028c8bf8fe7004600ac28a80b902820514b72847b089645f406592fe8a2b155c8bc918108f25c1c32384c5085310a478140b9801e42b41a18fe701fa02e409095672a6e530487b8f032d9211eca2340b981a6003c04c9185014645fc00f8019017245e423c842b80fa05aca8c40b9a15a028c8bf8fe7005602e487b928b01ae45f47c1847b09e6116205cc835117e232400780d301324614051917f08ee008c0b496e508f645f407080db1e063e0cb8d81e12a5610ac270865d0a29003e04c9185014645fc1a18fe701fa415405c800f22f2155cb9d81211072240c23b85a0801f02e482a8099230a028c8bf83431fce03f4b9d917721ee003c090882f107621744a8400f88ee5b2cb9d8043001e54d2b65c04300660174240917d2bd3039499f400fa30211dc019805d00565c2c32384ad098a3c0c8be80dd2ae65554461881d11be027c28f800f0cb21112a9ad18108ee010c019805d01fa00ac8bd84790c8e3c0c06e87a1260a45b441a811f06560e228bbc02322ee3c0c078958ea2ef45dc8bd8479017241540218099230a028c8bf847706863f9c019805d01fa00ac3d0916d02ea5b9406980eb101e0af47c193392a6955362629180a2ef02e482a804301324614051917f08ee0d0c7f3805d01fa008c01596cb22ee553441e883b106204848c097231e0655cc8be8481098a5c2a8bbcfe7013246141a180a322fe415402180b92d9611dc019805d00520b5cb6f8f0322ee3e0cab8917d09ca036c22388cd00bd55c6011956ca2ef00a404c918505ae02e482a80a322fe11dc1a18fe701fa57a48aa938f2ae20dd48bb838703ca0caca95811f09c220bc4618446adbf00a412680b920aa010c04c9185014645fc23b83431fce00cc02e80fd271e55c4b8e838722fa0cac0709396ad9711dc019805d01fa00ac03a80d301e203acaaa82bd1e063e0c40e9535ae16020445cc4ad013d02e682a804301324614051917f08ee0d0c7f3803300ba00a445c917b0ae25d4487b80b922f254d406980eb01f220147c1917d1186139422382d78c6a5ce205cc0a322fe02648c2847706863f9c019840101725d2c89d82d72b1154d6a9a9683a2fa17ac8c0556d899202b2a9ac099230a028c8bf83431fce54d4ab655fd9e06563eb919180aa6b02648c280a32a6a45faab6c04308ee017401191812e463c0cab9883b12a226be0da82029173415404c9185014645fc23b83431fce01744d7847b08f245f48bc85572e7622e2aa1c42b0656182c3068237227522e602180330b42205447d80e101b620ec45c49afa0aa010c04c9185014645fc23b83431fce00cc02e801f003226bc2b1975121ee460caa18841260a034ca9a807caa870d0c7f3956d12a126be82a9543135e460cab6c1cf2159550e0158459008602648c280a322fe11dc1a18fe700660174011801f0032210498280d300fa550c8be84f31f06035478180ad2ac3132c8c0554381ca43dca9ac1752a331e848b65447a2fa4bfe06d8f82935f4154051917f068603f44bfd73b026d028e1a18099230a3f9c019805d01fa00a4aa190f7014645ec23e85ef22fa039423a897f2982069c82a8f0300865bcc402883b026e04d42b1824d271e05e42d3497f813246142f7917d08ea550c87b80e5014645ec23e83431fce00cc02e802b135e116427092ff20aa05b485696e512fe3e0c020970d268b511ca8052ff806601748c180e525fd26be072858520aa4bfc8c1497fa1ee03947f3803300ba03148c189af12fe4c1a97fc04303864c1a94dc4e92305028e05185ef22f9366607a967890bb070c8c140a38146017404c918506863f9c019954321ee0394aaa8859036a42b40cd81f48147011c02e8099230a11ac1a18fe70066))) (q (ReplayFast.packedGroup 6 0x20d443396b91172068478148bb800a01cc01180db01aa22ea520c00720aa42b4042804700b6042c7f38033000a01cc02e80fd0046231446187fd100a100406d80d522f222ee8be956d1e05016e003905502163f9c856800500ee01cc03d802300b6014c0af815d22fe45b4138962504fe45548bd91850c6a169c2b18145230603247c181d3010a13a40609591088d001e003800500f6158c03b88bb1323169c8bf497f88b25b5c22e48bbae76001a45ac7452d110d0e0408342801f03547814007801e001c2fa90f69073001403d802b0aae5c2caa691788c8359e4781434381aa027a007c00721ee45f400781592aad04fe36a862a801f010c002807300ba03f4011802b027e3f9c086810f215a02e4320800f068604dc420883b260a55cc01a8f0324b253ac89d4343800a01cc01181b503965c52007c641005604fc7f3810d021e02e48568043000a01cc02e80fd004638ac71784e1001e45e41a18137108220ec41493052d4255ccb66803522f63c0c92c80ad1f0644ec27c84f709a2006615b86b4801f1904856804300ba03f400c8841001e04da320c02b027e3f9c086810f01720014039805d01fa008c07080db1e063e0cac992592dde06d414f84ad026e210c41e8867117619048aa826d04e644ec8c291812e4645e43068427002a087a320c0fd1c5e036c7c180e11e0638ac09f8fe72b2606d409b8841118e210c433800500e6008c92c829f00ee017441c84e123025c8c8bc88b522f613e4320913b29ca0cac09748b588025bfa41cc00500e65a3a09fc00500e604fc41c80e101b63c0cb478f8290bb138cb7f4839827e010c41c88410066017400c930522f2001403d802b08ea119c8c2917b08b619b4b95413f8066010c002805d00562174432813f00324c148bc8475230a09cc13c827f22aa44ec8b68205066a0884305972a827f036c7c180e11e06015c42e8865118e001c87b800500e6008c8c0972322f204fc45a9154827f0014039802324b20a7c2708e2b1c5e04fc89d82790c82461427c96c722f504fe002807300ba008c10288b9043e45b4306813e91730cd4a72829f24b122d6002827104e645b48c287a12aad2176420883992a20d0e0da800721ee001416bc07700e6080a09fc27f2309001e8568155008603f40db9657108220ec42a800702aa07da051c4cd0159006601b846d2609001e002807300ba008c015819b033a3f9c7819181021a043cac780ad22f2132c01b917d01ca02e49824005813243dc00390ad000a45f4051917f003203d4781819d02e60d0c16b8f830216415407e813f0ac6169a09fc0d72df9028e1a1809921ee0b5c7c180d7000a45f4003810b20aa055485681b70086017407e802b027e45ec8c08eaf22f200dc2379685100a210441180a28853138422c413f813243dc16b8f8301ae001c085905502aa42b40db804300ba03f4b5d88412d0a04fc8bc4343813243dc16b8f8301ae00148be8007021641540aa90ad036e010c02e80fd08f6121c240917b22fe45e4b5d968510810b5e002917d01de0b5c78195612ddd0b5e003810b20aa026487b8155215a06dc06e819d05ae07d200cc01f003205cc243807c85af04fc8bc8037000e042c82a809921ee0554021805d10b2216c409968508c645fc0b996e4827f00148be802b1d5e4602002c09921ee001c0859055215a043c086805d004600ac05c81211e060d0c01b9179000a03a4ac740058686001409f91850056001c086810f0172026487b80e50216415485681b700523e0c214917b0282139441388b505ae110a214c343006e45e4015847908660d0c01b917900ba001c856810b20aa026487b802b021a043c05c81212e690d0e0158007021a043c05c809921ee0394085905502aa42b40db804300ba03f40148805104620ec09a81370ac60d0c8bd84291f0654042708459049a01e41c7938e8853001c0859055013243dc0aa80430056043408780b901ca0174402834322f642b40908f03003e0064074842922fe05cc215c47d00f910a607e805d000e42b40859055013243dc015810d021e02e40aa804301ca20140db883b12fd0d0e003810b20aa03f404c90f702aa42b40db883b2e8a04da0a0c0852da104fe0158007021a043c05c809921ee0394085905502aa42b40db804300ba03f40a08805107604fc09b917b0ac65aec8bf81732e3105060158037006a45e4a9d913a827f11fc07e805d000e42b40859055013243dc015810d021e02e40908f0301ca05540db801f0052208c41d8135026e158cb998459271e138494896cd01d23e0a05cc46308ea119c8c280b922f504860ce803101ca0554b7040b99c5638bc236847322f245fca96956f0ec5028ea80813709c2158c22c40998bda4602007c1cf2305001e02e80fd0046007c00c8fe7006602648c28343014645fc23b800f215a02e409f8169000e45f407c971d00fa45e423d855722f6011c9f282bd095a0684b884007801e04fc0b480a322fe3f9c003855722f20484023804122f63e0c23c80eb2dc904860118fe7215a04fc051917f000e155c8bc91812e4a02e404c918508ee0d0c019805d0056203c99c812100ea03c4b858f03095a5c0a090cfe701fa008c00790ad027e028c8bf80070aae45e48c09725068602648c2847700ba02e40199305106a047c195880f267200a4b918f030106) (q (ReplayFast.packedGroup 6 0x3db25aac6bb16a9257e35d8b628f1b1e344af495182a625424a7c78d129d24de3d98936923709ec48d552181b20bf4b34887eaa33022cb6254eb88f25882a60c0e92d1d51ae2419640a88f1e64aae54338efe50ca9fbc47927ed13be23d84eea53f11e494f5289807a4a224bec3e512fa4aa2a17c28707ca0e6aa11c7992c1924be2fe892f25d5507e0df81c31f214fc6a0f95fa975f0c8c5d753e5834e3fb29f0c2312866133cb04539f82be5ab29c7d31912de1f0a99ad7070c914c9e2d992ffa4721f9a340c6810d0e549294dc49d263d4a2e13d9326a50f161c0a5435582e204bc1aa8352a50b10cc09f8436a4cb11cc0738804a45f03d405952258db21f5a28cc4850a3147be2b881050271004e023857100265a84001884102714616014814aa2fb010c0ac8812a2f708cca358234a2f3097c3069177840a087a8aac6fb061944ee07680cd2d3e4e62837c4e70a2d41ae1358165102541a6368872ca0ab236c28b45058d521acc28244c5898a41a4237906f08da17bc836481b903607f2757d3f10ce938be34c86a9059d1316262906b08ce41b423485ef20dd38b620584329c57221442d4e2981de033207dc27d01f51316262906d08e641bc2f29070975f0c8401744c5ae0e13148384b17805a08d2520c20b273d26be37d84990d9e1ad24c8c169266923f63dd942291770c8419192ee91731b3c9bb88b581da49b2434c48f096920e6963870e90674f9c18994489043181c302875d0ea21634323c47b08b519060b782028c7f5b34082922e8c1f1ba4176456d8e021bf45d7452f8bfa1b8c49645158da658ba26bd2950efa119635087d68183030426a44298452085220ed42f09b5100e26b84db0daa5882174c54b0b810b963c9859b27c1092e3b395f484433e8c8fa84e523dd030636e925909bd02e637b8648813310fc32a926480bb13f49579707250a1bfc280405b88665c1c20584fa800f4fdc204927a800b001403d80770132158c4c880990ac6016c003905502163f9c01990ad000a01ec02e802b0172030441c970b22fa12b48c086471e060384b96881d1042204c47180470a2e10a48bd40b988d202e48bd40c1813245dc04c856300b6001c82a810b1fce00cc856800500ee01cc03d805d01fa00ac22c84e10442092c7c18041010a0af4409819b104e43dc4d780c084970884002805b000e41540858fe700ba03f412582bd008a4554138827322da1e848c2424b800e41540858fe7215a066c52081e121ed088600280990ac6001c82a8077044245f407280db21ee3e0c0f0814c844300ac002807b0132158c22c91830aca15b42798f830442461445c8099230615b42b28221230a0014320800500f600ac04c8563000e41540858111050222d44bf42218056001c82a9183215a074c0428051000a01ec04c856308ba18cc22c84e100b6042c7f3803300ba03f47168e291c5638bc139827904fe18fc8aa913b22da565410283350eca048c45d882f106a45e441188690ff62194061824b08065a9c17482e506d2183cae2409980b6001c82a810b1fce001407e822122f602e404c918504f209fc20e913b22da45fc19a846511fa048a232c005013246141399155008a08848bd841d22fe02e402d800720aa042c7f38033215a01ec02e802b0a2a14bcb85880f1e0612b499c972c81330014232917f117202648bc8b1708ca45fc110917b0172016c003905502163f9c01990ad000a01ec02e802b22763abc28a970b095a46042678f032e5a207441988132d7201148b6827122a93abe04c9179162e11948bf822122f602e402d800720aa042c7f380fd2d5933fe366862a962f001c82a810b1fce42b4002807300460684afe4099813211948bf8005117309dca8c409988ca45fc002864122761834110917b000e415445c858b028a11948bf810b1fce155c20b80990ca22c5c31686990d9a192c58d8659163102668c190ad037a026487b48b988ca45fc003905502163f9c2ab84170ca208848bd800500f600ac45c897f0e8a1e848b68277227618bc3068cfe917311948bf80050c8309c4a8c4465844210748bd40b9800e41540888113000a01ec01580b922fa11948c2847708e245fc8bc85852a8d1196015800720aa044c08880b922fa015c02d810b1fce42b4002807300ba03f4011827304f209fc8aa913b22da0cd420e917f1072048c41a881f10ca5394b53829f2de25cb42378f0322f21324057441d800e589c82a4221800e4154002807700f600ac7158e2f044211a4232846b22fe45e48c2952d2a71088602d800720aa042c7f390ad000a01cc01188b922aa09b4110819b034243dc8c08f032e4a54848bc917d2ad21072110c00720aa042c7f3800511724554138916d04da44ec19a805b215a01ec02e802b2d7220bc41a88c310ca460c3208441002a1004110961b22f11906023800500e6008c27084e91f0619040654a41800e41540858fe7215a0684ac98f02917322e47c18023000a01cc02380c90c83016c003905502163f9c01990ad00ba06d40f090f70336460498390f7000a01cc01180e501ba19048be48b9a536001c82a804700b6042c7f3803300ba22e400a84411186201406b80db2d0643da45cc04700b6001c82a810b1fce00cc856800500e601740118a41088e110431a8401230a45e413c827f227645b445d93051022) (ReplayFast.packedGroup 6 0x1b5c31657bfaf7e17b42f49124af7f47e42fa912e9c970c4c72557bd8daa18a2bddc101023d5ee601980370abd528637e8799288e192c1ef94a0af6f19643c387a4af6b105c36a862caf671dfca3b57b187be511abd7c0712cbd5eb694b812caf57128c2df57a98a1221a2383c4230eea17ec24986bd123e234c498931b0e0e12d2bd3c7870c6d235646a94aaaf4b156447688b69c97392c2a957a38a8a1d8abd0c6ed12594a9e3b592a6af3f16d434a839eadbb1dacb6e54618a725182bbec76b2ef95e763739790af37108ca815751aea23f9abccc1872e415e5e20b9795822e157a953c789254d5e4e03c80770cfd5e46284870aab5b1b9c32e86b908461424a8195ad0e155e3e48285b4af1b066c85d578b914a5e262da869112915e1e1189763004e5932bc2c53b030e5dccb905783ad3207aab17c64b2c5e193abc0c1a10abd4e6e494939aaeff21f448e82eb0e1a513e11e944eaefb17f43c396a0abfb0c84afe577b8a761ba414587b30d7a5c8495587370e7e5dcabbcc6fd0f32192abbbc59b0ab55dd6380973aaee71ecc484890f12924c6434983a28aa71dac2a95771890610cabb7d1b503a63e3abb6c53b092a16d2955c49325555dae8998f7d03b24122afec2932bf95cee24c973aae1b180c36b94332e1a5d8abb4c03d00720b32bb3c23d0c955d86ab297610c555d962069760aec750cca2d9761890a10ca674c6bd0d7233a2bafc5212ebb126426d547f8efe51fabadc73f126149d63679274a91f1e2ca475759838e4402babc79d26b15d563bf862aaea7139c7c7574f81361b2c156574d80ee01c418252aba5565c82ba5d0011e32069c8885037a1fa424c0e79036ae931b2c498504384f60c127bbd04303b23ddaba3c1ad222112ae20584aaa83f507c884903903b23dbaa0fd41f20ca071c7a55745a12a44240e79038ae87068c84a5741852a0c7c1e783b2a82b0f3ca0a573f8a761754b5ac4950b6d4bf637392fca1eb0914b5a50aba15643d2b9ec6590e195cee2908500ae7357fc98483b2ae6f16f42df87612e6b1acc1d950aba15606f48b94d1d9a3a195468f5733876a1aa435987ef2e4b1d4c2e14fe99fd242c40d08f0689a3130426886b4ae4314ecb8a571f823a4002b8ed0bb220e0674787571ba95a46a29d0c91f11a64e82b8cc1a903563b1ab8ac4930b695c4eb6a80acae2306a40d58eb891270de44498952ae1f1ae432e95032b5a1c32b86c40b0d695c2e07980b2ae131a6435384d4adfb102c21c56f38db24c2aadfc7750d72197429d84230926184cadf85b488cb11941d956f18dd21c32b76c22b005d3c0e78190f6ad6f59e4b5b8432a15b424c0d28eea9e073c0c0ce90acadcf11ccb72c05f11c6145ab70c62b0c5e11e420486d508655b7e03a807904055b763c4859b0f4d5b4e32882170c555b4687d8fe9033642c2b67cff52176068478756cd82e604aab65c04f08aa00bab64c07b0b4d4c4e35385c291e323c449d51b182da05228c7cf8909d2463a8d4c0f7040519de33b93130b4d393e7278e4b103141868d890610aea46a2b63c07b04a14c4e03a9312a34f46bc7fa8557234d5b1629d85b4ad7b5c1c314847f2c155aee33682750c55104e209854ead734a4c6878596ac17582c33e8628ad6f59e403d8485046618aab5ac7870dc6196431c93dd0f495abe35f82acad5b00ac94256a18f6214ec4a3569f8dae0aec3158631090a4b4ab47c38f06c15a2603b827102520d82b41c0ed061d0b963b582e4acf318c4b058232a32b46547f48557231559a636786fb09324ddc27d951929d61362926c4990d9e4ddca8c84da8d2f124c34b89312632242c92653e9a6c614fc2e793e912e948962e49224a93319743b486b92b4a58b4178897929320b3ab17c47f0cfd56d63a295b4818b031427e562582160522b10c6c10ede185296ec76106464b742e1561b8b7a16fc2a684a9005d57f61138214920f175c0be8906abf70a5416755c98cba5716a87962cab7709fc33f55a58dca1ae4b16865d2b4956ae32a92a2ab4311fc22c559d8eee1974abe52f98da2128c97c4cdf8d861ae466f487385e60a1443982acab235724386558f804a0a4cb26558987da55f49fed4e72c5914ce9fe92bc8a6314c42995489ab424c54a445581862a0eeca1e43b9862a0ee4add4d098cba3422abec37f0f161e92a3bc7bb28ed528e3dd94a2925f1ebc49753f18d764fc2009c469002555c613196ae800f11e4003556f82ba5602a98c6032a61518e3cb9462a7271eec9c94411809e1042467c493119d25f63c8897ca7c31dfc9f0506f88e641ba835c47720d5509e3b894268c7f072c31f556d820a5bf2125c785049555a604296ceaac301acace545f8216517a44bc795112d549e3449526a9671e5ca5953578a764d5a9ebc77527ad4976374925ca45300cc914542f862e50baa11c6fd284547be0ac91ee9323012c4c8555d82ba5ae20a0c0db0281555e06f96b6aa9b11c4b63554782b25aea174c4a705d1164e12c8592a48b05c4922554382b25622a6fc25f2af953661dc94de878f0f1ca6c53d18f0e4f42aa0c4830b4d101e2ff8406a50f05b4943451984f2146226bc3d109ad54e613b96dcaa6f059cb76553584f25502a96c4852da5539612c94e4aa071ae4ad548af833a22ba7e2c6ed1f89538e13a94e29edb036ca814b6381ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1efa449c8932db924ce3b584232ba115e62bc85dd11ea24cac56c6bb0f5a1dac3df944912d625a448f89150aa15d9e37e87992ecd62ae96e877f24d162a63bf92d2b14f1bdca00538f8bae05f49c787deb0bb52d40be985d12c55dde3b597769c971e2c1bf8e4ab14b1aec3df58a380c604aac50c691120a5b12c4fc37f023a0cf2a24c5fb2892506ac01c37f06260f24a5d45538f5a0dfc1e48552adfb0fb4c2052d38b361dacc01521986fe43d2216d45b2f0e5d8ca198231052e10b490c92d300e65bf2c45c383311551d62a29474b13b0dfc1f283170f0a1ecc45295270aa5626ea19976328b608c490c802700e609f4b7e5899877e50bac37d86f2c59625e143897cb12b19643c58927122a18e41b687a4adff230cb7f45798bba52ca0fcc78b0b365b741b7857883ef07dc02981f8b11317f4c44588d92d625a449489153119624eaca814eb1234ad4967588f86ce1e92c46d7b706da18e2c45c7fb24c9622632c9382a67b196449b933d25451e5e1e18796a83b50744aa588782d6052ac42c6e527e161b6145986cb107061cb23d647074515463b5865d0aa14efe14383c1277e4c541cd55d18cba5744a815881825a61fe19383aea79704cc2e8817d26024f2c2d8587d8f660a1cba4c48f2e914f1e3b593c692c3175c4b0587b84e6094a920c2450c7125861f183170f6614ec0c5987b0b6e1a54348924112c1542e3d68947129225d44b4950ab0f70f8c18b818b2ee561e632c863692cb1e144b25877929a61d691c9362b0e71b949b158478f621f7c4bb984712e960662cd85d121b959a62919668aeb70efc14386bf2eb54e0e3b585393031487e90f962c90eb1ae4179949310ea4e0ac02c5393009600e40c88e512a6600ac38c3f125795f864ba87e68abb166c29c876b11d22454bf0855caa4b0f9c379828b2a495f86bf092a6ac7705ec1f4963b25794cc63b585390b362064998432d8cba1ae43c2876b0659569617995a4865b25e44bb986f123e245430a832d0f492276464889c8b5f252448485aeb0df19742fd87850f5e1dac4bc8977123e24542a88948a63f50e4353931eb0db1bd4247892cafb31254bec479f8a7604743b58315030e0eec3cf85b50d2a1a4492083a085a71aa4169586b8d9a18a2c34c6d105a1542ea8587beb0cf10bc20a58658de2177c3ef58638caa1e329ffd49727fe5782c30c6d105a550b696f8807285a5b129d3c96d289922de9d387c28f3f0c543b58909121e202c474888f2632156c19d83a10f3e1a4c45b585f87861f0aa00c7890b3614e447a89150aee500495353bf87824efac2ec9052901255e1de8956861309bc184495f92be1efac2dc6fd0d695bf605682cc926725dc49956c1adfa5b042e146198d861862c2cc79b0ec55bb6c0996ec868f0d1c3b15735ae6a1652bfed7fd24213ffe0cd8ffeb0af1bc424795288c330df4211876b122623a430c931b042e1e841ad81170ac158960b39624b0ab115c3ce86ff2c194f0e2ab94aa925f1bac49747e3a7861f8ac29c3b530a31d543f753358dee4cd2c27c79d28ed4b6696c92a0a6e358b49b8979ab09b173c9fa53358cd24cd4314584b8ff6217c10e58498ba64daac23c94928d34b7ca345837848a60dac22c6fb0a461cb23a1c7af0e8560b63d988a33059610e2e79410b0831bcc95e583f92c6482cb16583d8de6569ead38962b077201c3e15839a4724d6ac1bd2d50c75229645298368e87549c3a18949263260de4bb95caaefb4bacbbe8974aa4f1a4ca93538fa47252024abd38f12ad60d62eb9410b067020406a80a08a8f16442c7854708b560c61378304af4317f424a97a0aaa701d4aa953aba7565f22455c18711555fce45197f2afef5fdc1da582f87e65cca926c523249960b6bf98946b05719a439658298f364bd2c13c6cf0a465d72c12c5233047126426c5441842e1deca205821a77204da76ac1ad1da9607e20b9432a7c30a549f0581d87a65092adec78b2b79606e37e8648b0331e24a8492a6926b120c21d4869926a21a2c0bc6d30c616056b5e858eb02700fc01e8630addb5bb4bb058118f3616329d8c76b08464ec4bcd580f8ca2525a999c76b11d224543d587a70ca21ce49998628a7af14ec9eb4e4f8626393abbbc5392eed60363d091c8b01725a448a96dcb0131dfc91658078bfa1bb424a8930ab8f4c6c21195c6a90b17f4a42522d8d9a1cb4916862ab00b166cc01d2a72fc21562bcbc2312aca5e5ca3f5801809e4e442c48114a61f05ac98757ffadaa02c2bc0c963120a5c8429d896911d225ac469978129555ff696e97fb8d561d8a3cbc3170ee21e5abfcc5210bed5fde14a83dcaeb75d6c1d052dd86424b72bfacbaf0ec55fce349873f07351e5e29c8796afe3141c2fb57efa2265fb62f691ccafd717349b557e9876a0ec418f83dcafcf11d440957e583423bd2bf1c42310d15f8632884170c515f7e0ae855a85df011402082eeafbb123c49857db83963e92becc6f512615f5e27186368f2f1e5c92157d5830e5db22a8c7a30aa2540abe9d23b120a14ec0c3979eafa3066c2ad57cf8a8a16ec2f295e0af9b0134027864e90df1acc1684247848e21bc420573d8dc65cf2a83c78b2a0d5f2e098858eaf9317549b557c7887a18ea2a9c78b0626154abaac2172ea918e637186590f0e18e2be2c79b2bc55f0e29084faaf83) (ReplayFast.packedGroup 6 0x1b6c4bb89150d020f943c5831707721df4aa792250b8e1fdc22485432ee631fc65c8cb50c3257222a1ca7530de29e2224c23128b650ccbc3989b2b1e1944b8386a90f4a58341be95b487730a3c11e83e5062e0ee43fb844906fe2292224c977051e0ee42a1823d0db6245444a888f0d020f943c5831706f21e9cb6e81310b321124c6b4543911e1e2c18b87b3291a62c4c6d85418bf629d2224c5c70a8a62d43eb43b9851e08f436d897525be25dc48a888f11d21a041f2878b062e1dec28a92250b8e60141dc92a931ae5dccbbe98492afa29dcc078a6c851f08f436d829f062e1e2c1f28977112a0dec4ba88a325be1a044f38a6f06762f7c3be954f12fa627464e83a3129a1a3cc4182830d0e0a441478c9b0ba614dc2a08543002e322c2f287f7244a240caf08ca32f0e3424224497d847a0a7c537833b17be171caa7433b92ee245444a83e50f160c5c1bf833a914b2f94c378be8877329cc4528be2847b08f44be98d50786290c11e897d077a0f0c3b38975100e25dc48a83e50f160c5c3d98a5114de5e2c9d78a7314d648b4328945b14ea17ec4a48539077148b695383b9abae29c211ec3b912ea228c4bb89150d020f943c583170f6629ecc4c8b4f194a1dacbb98cbb245a330c2fd89490a7232c411e95d70c32321aa3dc293049948b6652876b0f1608c4a2d94330ca2121495387a50f4632c41be85992bae56d4ae0423d922a22543c583770f4a08f4328945b19864f44ae48cc92eae33321dcc97511460ee44bb8915112a0f943c5831717d629ec1bf876d067755f41bc837704be0cea6f2c40908693786372870a96af1af45ab4ddd8de25d226acc6f7305534b6a8585370b851ffe39684d50ca25762307c6fb28f5144e0ac966a889358b44bb891512f22474372878b0e161e8cae28473070616821bdc04500860dea061c6010bfe1ff43ff88c510ae209440e844903ee030c6f08d590bd25c1ca5f8de51bba5c1469642ef85e61c3c30782ef0a261ff441295008ad3516cadc95b0867725dc48a87a712ea228c44783bb2b02549419c8743067648b42b4884312a15f7636397dcb1bf17ec3619896b1b30f0c4be58d5878225f2c4bc7b30de60a2c498587d8eda55f2a4ed49d24395dce0c39772abb71da4aed48a58da60f943c5831706fe1db41dd88a5111e245419c94412af95dce3d9876b0a765dcac1cc3f703d95e1637898d5264e5e144bc5327b1aa174cc1c468f87461a3c34a9326af0b1cf4c3e563b894a1402954ca5117b65e145f14fc59f8a29ea916c20531b13f160c38cba93c70e4c1ec46818d02278c1db8ca512fb1e2c3b392a8920319647e2468192020edc143897d0dca1a044f18ca28d031a04480c9e32c76278c480876d17bd1a0648087690eca1e2c4f183b7285e229c43b828712fa1bc437586e1062e0f943408c9f1942322c3348527245924064809896b1b321c4433824927a2087ac4eca6f030e3272c4bc9e30fee2f7c1ea8b43076e278c143897d2fc31b94651563b87aa2d0a480c3b70f160f9418b8743114a245444a888f2a4a278c1bf957d06760ce43d3837906ee097c07f815308ee15a410285a1273e240447d88711076092409b86eb2c752b560c3971493c7278c1db876b31a61e2c18b95251731278e4f187f70ed60edc1f2878b062e1d0cc4e853b17c632e41ea86e5312e2d1a4f1cad513c61fdc3b583b707ca1e2c18b97e10dca1d0cc4e897d0a762f8c14383d5168d5f8664a8cb90a765f824f1c3b731b20f543be87b50ed60f943c583170b8e1d0c29b853913c61bc44be8287032e2d12c6cc3b707ca1e2c18b85c7114a549c0cb98d8af13061cbc44ad589461dac1db83e50f160c5c3e987430a6e17024f1cb4113c62794646828712fa170437586ab0952129c56a8c92b1bb061c5c858db8ed61e2c18b87b3111e2524c58853b14e563663b5878b062e1ecc44789490a72635e53898b117c152365f18be50a765232c16c5d919515f86c1686f10ba65f82c6ac6f10ba61f9ac69c78b255162f637885d90fcd62c63b58317316155263799548a5530c5c1f286810f824aa4c5e57a59e1643fc0ce90b496e30eec5b855498de22ecaa3ac70d0e1649943d1466f8bfa5524951444f8cde1e7437b844f0c91295e2fd84232f490ee61f298990772295a56acbaf28e915e61f78578959f2b3cc2a8ad4b1a3180418c8818afe31e8c38585992fe1512e179944ab18f1b5496d98c7005d224e3c5837f0626224aaefc2952bbd633e1e598c4b19b5a642c858cb911e600a22ac79d0a8a0ba422a85e50b1962e63dc92dd3171632605e85df1f31631e21784d4b00b1dacc0258c5850a0bccba74397900e50b41cb87c2b18702f4a3e549f86fe527ac60c29506094f2e29d878b0b364f2ab76c6cd2d5f1dfcb764551922a1dac2fd8550885b5e1ca19842d05265c1ca11480d85160efc04d82f307362034b5758bf86fe04741dd8fecb17b1a04299578b8a76542a954c9630d1e48ec9545773aee65e2cc4158038ed6600ac5dc28b24a115462a8894891ff167c47f433d8ed60dfc08e957d2da60cf2c5cc60528e962de1189433099e0b32c5ac7450b2162ce95a941ab1630dfc08e83bb0675245ead58917278d62be3dd83b30ebe26bac51c78b0b361744a2257b3863e5ecaad3c01f31454946928839aaa17542c34186892b4e)) (q (ReplayFast.packedGroup 6 0x295e3668d5892c31e3cc5e48e78eea52c2460c771275d2296367982491271dd498d48698d7633a2419c6c52925203610795388fe349bc03e804909f91ea6022958a8d271da49ec432f8eda0cba33bc7731065186601a96b28c0301cc33f45ff911e245419c94410f5115a61f08aca88ab0dfc5f644278f32606a1d0c909121e252498c86930741090629184fa845704cc449418387860ee20bfca412dc104660c181190a7205fc3b58a7130be0f0c4b1923b07722e3a0fcc21104a9060e08c8539048205fc2b44119830608ac3b5878b062e1ecc0fc8969023225220fcd85f0f860ef45284183845605fc3c583170c3204663b5822b0d061efc4b488e92f72258c91d891511ea25ac46986010bfe1a442fe86930f161ecc18b94490cee166c29e96dd254e5ddc2ac8383070211c422a83c30232541c1d081f906de060c0d0857b002e23344608443084e138c25c4677845609040bf876b14e232b41e197b12a0d18663b587b3289225244b4985f0f7e1adc53898a914e90cee3fa8a78845708ac120817f0ad2166c3f98a7b12c22faa115c22b048205fc2b4859b0bf61dac3f98cc30676516ca198651082e5444953433b94f60e4c5a783db077e397c2f28e5a84570cec33b87b30f160c5c3b5894712aa090430c87a706fe1fcc3408beb198662241158cc886771ecc3c583170ed6090430c833b0d031fcc3fa8ccc8cef0c5c3b587b30f1620644728241111618642ac8417128e25543d1865102fe32c4c6b877d277a32ac19d87f1195d18660bf859b0ad31fcc658445588aa17942f485ed1d1a57a46f444559d3217bc2f98e912bd237b21d1c7f5195d08ae3bf82410f321bf43b5878b062e1ecc40c938311ca19442ac864b082e18bc115822f049909060bf80c3048214e4659424188aa09040bf876b01861e2c18b87b3196629f4644859b12c20e8c5f686cd0efe4b4c2fe86830d22332c334945b0c522d4420b809b0ab24f3425d44558c3215a412086cf0ed6030c3c583170f6629f44b08bed0cee3344a24985f08aa331233bc7f7048118660bf80c3196515a60bf80c30b3632ca2a9c77b300914f602380430af511564b4877f085b23a448a980484871dec36998048483030c3408cbd062e1e2c0bf8cb30b3629f44b08bed0ff21ecc3b58ccf1966166c29c833b198a1dfc36985c72a9e4b4c5a886910d123a642f785f30cee3a446f68e350e121e8c4ad89551146239cbe8975a82ff18643fa8569085a18643b5878b062e05fca2383df2bae4efc22a82410786617ca83896912c61cf491d855307722da45cb8b312ec662b45c94241a77e1dac53c8a47148662b44ab8a752ec629420bfc569085a1dac3c583170f66575c40683c330be25ac4b489631252247448a923b07722e5c4dd89bf172a1aec371865910d2515431c97b725921c2c3d1817f030614f41208243311520363b58a7914d629dc52393af2bce49022b4c6190fea229421686190f3615141c98569101a0e245f583d912c262fc2cc98cc901b10b4aeb8c87199a283c50586190a8a2034be78c972b5a62ac661480d990e333421686190f36151418b8cc90cb22e641f0880d112e245c5a7813119861b5c2cb877f2d7926263699812914b18643f98a7a8c33229430c876b018633441e1985f12c648ec1dc8b9a930f19a431646198fee1862452c0c314f921a63b5831730be62349ed468f891e21a230cc0c314fa333c50b8a13085a1dac3c583170ad23344c2f98ad12d2331444798b117da1dfcc5c8ccb312a575c9df8b512ec6129c9084569885a10be2e38196885b1dac452842d085e29cc3f88cbb0786617c4b1923b07722e42217c42d197210b44528b9114e61dac18b83e105161fcc65d83c30d764942216c8a50fea14ec3b5878b062e261c347876b0f161ecc18b9449114a29e44c4898d14ea1aec3df8a4712d625a41f086e912ae247447493bf2a0e294430c83b70dae50ccbcb8569085a10bca974987914a1e2c18b87f314f65dcc1f08b9892fb0c5c1f1943c92c31dac3c5837f316257343d348a581861a0465e468f830e14ec3d9985f12d2258cc5089488d03030c53e878b062e5dcc1f08b9a8a87506caf395aa8a83105c32893b688930dfc5b443b9862e4d7a1d1ccc514ae322219dc5fb2a12576a147c6bd25f90636a768534818706343fb828f0676030c1f2878b2c5a0c5c65c977314f10cee0c6833b06f7128c2e385be8677063406183e50f164af4378962d05df1fdc64a428f831a030c1f2962d047b1fdc651418d87ca1e2c18b828f0ed608f4177978b031908f6147876b07ca1e2c18b82ef1a5a128c11e42ef81861e2cb7e8b98851f29bcc6c8ca4847b0f943c580c3257a1bc464b98d914d9063653998d91975030e14789751146030c3b583b881870a3c11e83170f160f944bb889506f625d4451891511d225e448e887d0d020cec3be8449244a150c2e38619050e62641d18a6b14e65e14bbe89612d42063c0c685410c0217fc9128a6b0d96261c36998050fee17b453c86e505de030a30cca432ee62d1a2a1c28f047a25d4451868107ca0c5c28a87f70a8662645a6986f16911126147897511460ee6537989916850cee147897511460ee4521833b16690ee6a6c942e851f08f44ba88a325be1a041f283170db60a3c3b287330ed61f5c53798830b8e3272147c28f047a) (q (ReplayFast.packedGroup 6 0x233e365809b119d393e2e693a29c8f201ca0d4e3d8f0a1f7a6bdc5090baa43626a2c58f03c213f2665c44b09f92856108824c9423115cb5e495d8ed61aeca0e92a692234a9ca73936291db15149d448d584b25382448c83f10da556a446c081017d205e15d96148bc303b445a9155019d14be241803f009203b49454455839e418a20cc32707690cfe2c184fc867b1b3c296872c855f224c21188d484330cf410c8cd120de315c15785c7142e284c903433d855e0864668906f18ae0cf419f831f0efa119219fc33d14fa329c157906f18ae0e2422a8bed233e04741e28ff529a62d4219eca7d194e32f43d8878b067a32cc2cd833f071211545f68313023a4cc46bd94d11c8d0cfe65e8a7d194e0cf465993cb0b360abc10c8cd120de315c3c5832b063e1df45cd833f095a10641be852f022e0d8c13b943f0fee5b74667895512664b7c6629721046248a40d081a310123bba297c59b0ed65ddc476895d0f4d106624984ad0efa0c7c2cd8a7d0f620d741af8217022e5ddc47588e9123e239c66293c5076617943fb8b5110120a0c667809b0d9635143748816867f0864668877d055e223219ec2af194e29f410c8cd120de315c19e8117023a2fb418f877d06c60d7c10b8277071e50fc0bc816b067e331420c88e7111910662978918867f045c6538a7d023a2fb43be831f06c632f4369823116a20cfc4488c891012026c2f487f71e2a333c2c785092d7a115c64c433f96a229f408e8bed0efa0c7c0d681a30352223425686cb2e4220244858ef311a64f0a19ecca7197a14ec157876b0432334450b8a1320de315c3c5833f067a0c7c3be891106fa10641af855b0abe5a642cc85c91912108c66286d30fee1782488cca7197a14ec297876b11ca254c2af8891082e32242118cc5242a4eda19ecca70a7629f43d882af0ed60864668906f18ae1e2c1c4845517da0c4c1e28b510db62444b5095bd12aa222c472855f0b92322492584230e9a0cf46624911942e284c2fd85fd1af63314665812d021a1decc27433f994e32f429d87b1055e1dac10c8cd120de315c19f88e5083214bc1c48bed1c7a56f2297ccbd0f62285c509831f0efa224464484932e82613c1d98b510fee332c14186cb0a5e333a448c77d24491066157821919a241bc62b837d08aa0c7c3be835d06be085cb4c8419111b489464447d5848a1bbcbe3441991d6247c6538a17142612b44738cc50da6613c3fb85e530290cfe2b18ca70a760abc3b5821919a2285c509906f18ae156c2af8599082e1724644842308323314369877b276e18c43fb8651042e333c19f837d08aa50ecb4c85e18b1e5af43ce97b2867f329c29d8a7d0f621dac50a8a1120de315c3c587a512b625544a988d325be2234c68972125420cfc0be818503022fb4ba087fd16a2244496585e0855f329c3b58a7d043233448378c570f761e2c1db83d1071211545f68313023a52ec445889111da393c65e87b10a762064bbb82af0bfa17e46bd8cb30faa332c3ce97ac9c9f0edc653906f18ae086466883d117da1dac53e8455062652ec44888ed023a5ddc2178cb290134bec05846838e2a5b52157c78b071211547278bec843329f43de87f90ece41bc62b86830432322436382af19965d045a883cb0f8225ac4b4891f11a621dc48a88091bda33144498ca69bdb026c366877f0cd237b2404c09b0ca2202466286cd0efe37b6314862b082e085c91e48098ca2026c3828a151422198433188090c1a12ec25e8695091e5d3c64c80e7292e4d446598ca707065b72404c809194d0abe341906f18ae0abcba08b50855f086464486c70d061d9c1e587c112d621dc49482af1932149c37d931a855f1d9c10c8c890d8e0f2c3e0896b0bfa1eb424792b3173508663b3852d25a62d4436483cb04320abc37d86f719322e6c66582851cbd0abe1578b9a8fff14fc2e6935a855f14b4367821925a62d443648767079641bc62b86830f82258c482896911d225ac49488770f5a1eec14292a31996181415782f10e4e0ab43ff927d1bda326465e97d90bf6602466247ff8d6655ac26c85c5082e329c65e853b0ab2157c2cd81a119665db4a398c98855f247c3678a570e5a331432892fd0c261acca414219a5a62d443648767079641bc62b86830f8225a448a896b125221dc48f86cf0a5a12b438287ad0f762854508878b012e5464157934119961814b6a92592c26034c0788a570e5a331432885fb2c42184c10c87a30f4a11bc1c1930500be204c42d88e31106147c9af828525fa1acc3ff85c5197a5cec93a535f85fa3e1487c81fb037242ba9a0c6830d9e4b4c5a886c907961d9c3e0896b10ee24a404b82af0a5a4c6e5cd92a3850a56ac9518cc50ca26022157c6f70e222e6c66582852b560abcbaa8cc49cbf55642e287c1197a397c4b152fd8ca21b3c49492a31996181493e86690d6a3264662848d29494b4e341906f2e82315a954d621269a506a916c0b12a3248bc04785008d072fb41e4831308aa1d9c3c58683245a3222341c6832c0632f2341c313194e0f243d694bb0a76222c447881912d21a0c9f3522d8d8e48b43e05275afb23262916c969111e52ec653506f818604646534e99a68222ba746c4931261397e3d897a09cb71dc4c2f4e35834e5d1a6f6c7b924e937a629394fe9ab3036c8374d2d81b255a2674c0632ac1) (ReplayFast.packedGroup 6 0x2e8e44e80990b9e2dfe3be8cb08f1b51e444e80990b9e1df45e08ba3072e19549ef87850bf61df43b287a30f1a25544a996a124164bac1b98b7e97471bac1cb865527be1e142fd877d0eca1d2c3a285990b1a10f431b8925124e24a4b50897712b62dfc3c2988f25d52dd63b2874b292e5784328859927652276a3c93df01321e143d783970eca22745d1853b0ba6173ca24941b12d224545ba8c51188e292c6254b75872e506c4b589290d821d94976986306e62dd25d1cc4d113b51e45c8839727be1d94a0d896b11a622745d18a46913b02642e98b8b01324f7c2e983972836258c3b2832b0f0a1ebc29d944912d6247c48e8969122a482c44e8b970efe5d04b348b88913b1b043c286e50cba524ca81870d0e16576cb1696210f4a108413080e70b3e0d9c28b889d0709524ebcd9483a69a2302a3cd483296202641cb94790b9e524aa3cd4b10de64f7c04c8785072e1dfc3b294b529a6174ca3c83df283650544b58969123e245460b8c1b1496308411f93c7184659a460a54d3a962524c1cb54b5a9620e5c37983ed28f1524ea49941aa96302643be94a50ba6173c64b8cb1184a1e141cb877d25e625e44bb8929122a56ac5258cc8a94b1df465d549392c6482ca46d2f31839520e3be8c55072e520ca45c3ed1819520e37994798f0a5106c5992bca87b0fb4c42542fa4164bcaa02c6c907da0f2c299540195a24bcc57053dfa59a2e341cb98b325e630629ecc6f330e14d4e3a5951e9bbb1974bc84099872e02646ee878528021bcc5c64ddd8f0a02649ec87df0de64d4ca088ddd0e964e2c5bd53d9872e62cc04c53538e9637749c580990f0a50443b283970d8251e41f68b909f8b4bcc5c84c5da6a6147a3a3c905280902663be8ddd194a4f7c65883970b3645846668c5d19761dfc3a487470e8a026464b89af2cd22e6414a86f318aa3f14c3b40998b36458466685390f0a1bc49af809927b225da62ecc5d1bb94f7e6ee95d727bd4ffe0618c24a7bf1df46528ddd072e30949ff8c97184a32ec29d878527be4c9a9ffc78528e64f7c5cc8cc926fe1f9c96a95aa9bbb1df46ee8c2527fe0e5c3c292b3280362cc3ef52b38de21bcc95953ff9bba1e149ff941118394ffe60c8ddda7fe0e5c6ee941b12c6482c9798b8ca7ff4b346eec785072e1df43a587451bba4ffc6438cbb27ae613496c859919621bac378858d1992115c64b53ff9bba030c3be8c551bba1e141cb85fb0efa1d2cba0951f2a924f7c3f38979186b1ebc6438b99169e30d464b53df87da2e626eec785072e1d943608ddd27be51e41f68b88a7bf1b043b288c128f2258c1f6920b0fbe1bc4959c74b2a3e2e2a6eec78528221b040618c7f118251e44b5896307be234c9058c4d0fbe50543468b47261a29ca61ac2851bb930ae0618c349007030c61546c58d8a4aca18ec31d10054f66c538cc8979b2ecc5e0947317994f1660e8c1b2446305a9e1c45109f52e0e37886f317054efe64395d719614ef63a587450b1937a62518de8a747123cc6f534f878629ba966c77d194945863c2896529ce576a72dd1811f2a0b7c8b042a38d2a0a8a5d1c4230d8252acbc087c1034a06b4b90934f16b11a3e211868e8df31be4b184b5fa7824daa5acc53b0846157a555c7af0de2123c49888a712f2522c1cd47e58d72108c55588c08e771e3cc2145ab87ce625c95e87e50e7616acb234b538a7657ca555d2cd2f512a163d685fb2fb225aca0d4a67afae1c2a4fdc4532c190e5e1cb877f193d0e5e1cb8963241625a448a93bd0f0a4e8c72d877f277e1bcc3ef92bd13f627e41ef83e7189e580465a94030b9e32446558a4b8eca1d2c9ff4397872e4e8c460877f14962d4ca5a8a8494971dfc9d187651cb64ef43c28b5918ba2d7ca5a8aaa872f4ef43c293a30efe1d945d19741278a299c5258aab0de60f9c1cb978a97475d043bf93a3277a23045d18c5d8e964e2a5d1cc5d150a25c45d14b5991825044a0185cf0f7e51944af8b5916ba57e45a953bda7461d949ec8e5b0efe1fd466086bb278632d43df8963120a25a447a86fd0e961d149de92f515f6307cbe498a3192257ac65553c38efe4ef49d1877f27b21d2c9c58c81118225ac43b87f519822e4c53a9741319e2d22906c7650e8a4834a008685273725a43df53258dfe57aa116ca41045a58ba952d2a51181396e9e193bf27364e8c3bf877d0eca25c46278e5b0f7e5d049924e5b92c6482c9798c1e92e31bcc14583e7078625c472d539ba7364f663bf8cc4847f1bbc3c385fd0a761eb435d86590c724ea43df92c912ba011411f859f12d625a416c8929123a5f6449888e9122a18dc38584972f725bfca3a4397a57a0e5c4ba539ba77e4e8c3bf8cbf0dde1e1c3b2874b0e8a1fd49ec8cc10b32166c35d865919561efc2c6939b12d54f663fa93a919814f5635487eea79b4f5446053c59cb6313a9e1c77f14e94ef69de8c4ea77f1dfc5c9478d8f0e4f7c3c653bd8232307a9d4c7870d761964af746398d7618e4af387bea7471dfc3be8cc2a6bf1bc42e987dea5ff173c97f894c9ddf125477753418cb253c2998c7852a1e259298dc6e70dd22ed297ec65d1969343668586551a194bee651865d193d4b4e60a92a3a7163072151c2a3097549d61968964a47b1c0427d521589f6481e23e845ca2ab14b426f4eef8de24fa272fc6e527d1)))) (q (q (ReplayFast.packedGroup 6 0x81c2cd850b0eca2e945ba86c1063602643a58b0727164e6c2cd8789122a576c3fa8b268a1702643fa8765072e16b4103859b16ea14e43c4831b0efa1d2c66695ad2bb6142c4a9938b11c22ca42ed94631879142e3be831919d90c6e1cb85ad040e0c6c04c87f50a160fcc9a7865d12b9142e10387890b5a166c04c83970eca511c2a895ed28350c6e3a2877d013216b428582070b360e5c3b2831b0ada1bf497a450babe215b218dccc916ea325a175cd1f16ea33f2146c7f501310a2662881191841090608c8c46847f1264120420785d616b43be856d05120bac04c87f5040e16b41cb87650e964d3ca49828d02323144622823f26250a361cb85ad05d602643fa934f29260a2410387650e96308460a823f25450a26175809916fe1fd410385ad072e1df43b2874b269e1ae4374856d2926142c18c82f5271651cc1448c0d25a64b3460b42898f5a1ba432e86b90f1604644ec89d5189a311c29d941b150a4f44a24896b12d20a24146841b0636247447489150ff61eaca3a450b8d72197449b870c85d702645bf87f5040e16b41cb87650e960bac360941b12d625a44b1891f11a621f44748915120a10842cf8a051402308c3c58543198e1bf45259829192a2bfc37a97c9017a32e49c58c850676108c95997e3091e4c342b086510cc6142c99094a08b3f0bac3b283970b5a1b04a0d896b123e10844b1890516fe081c04c832b0e961974374949311fe4b24b1082f105ee085c2cf89170dfa0c64a399829271621e45a38b412f922afa48bcc83169621e614a83cf24c1167e01a86392752167c46a45518cba195466342eb81321fd410385ad072e1df41958765199a28346128a090d721974374878b122e32ec3d8853b17465c3c3869591083624fc49d83811226154443c98d10c2a0c6c1b4836705d64974146984a97471df4ba09394922f4efcad6891717452dfe04c87f516fe19842d64b7f96fe081c1cb87652e8232bc47f8b44a69f4d3c61146618cc2312a103c20701321fd45cb534f8232314a330c1191835081e3be8207173115b662a81191849081e10383970b5a02643a58660840f0e5c32e86b90b5a17ec19587650a76506c4b58969123e247430a82070ada197447489150f561b8c31c804527bd15b62d6856d24af04645bb456d813215b43a2925725ea2e0292bc74b0e8a2e545c59325171d081e48e87ad0dce1254964870b12620a84130850f24ae081a989d38b1899235602288d48cc319843fa9493172d4b361458a848cc32e249c58b90884310843308612960f0c645834e47a6261fba3e3c7c7269e4f6a3e3c17b14dd16b62d68397259a1b04a3c85fb0eca31247238c9d171a1f1c5374e478b5a0e5c96686c101321dfc3a5938b0fea31ec65192fb0a121b9c38589379c8e24f22d6c74b0b5a3274a8f8c8a8b5b51e462492cd01320e5c3b287f5171a1b043d685fb19463064374878b28360c5c145896b12d2258c4988949247616b449b548387ea5b0a9f1c5fb27c624ec6ee4b758f1210fc3768b74a8f351e404c87f5194551e63be8ca5171a0e5c3b288ff28975d045a147c78dea12543e34ddd8dce3772a20c4172755509e23f845aa7ff1bbc31b46c58bf61b129f1c7b330d9081e13082a1040e08729efc6c10e1a1c2c073962104c2184c210803525665b923d5c59f2fbe1eaa14ec20d05394f46360950528354eae367852d093a171426a52b3a906224a906c3c314f930d635984d498531e249f149ef81da60c204cc0990433086461349df823230a24eec11918290c6663d8319182a046462243198efa0c6464348ff8cba1ba417992c8863302646449447063231ec1cb86c10eca0fcc47f8af113ba4eac63c49dd8e961d1499248ff87e60c6463d86fd15e231f42e8920c863331ec1cb944707e60c6463e8af1182a04cc29c87890b36506c4b58969123e23d448a89ef0af6194421e842686330e5c63d944718fe0fcc61a86c106561d94be7941b12d625a448f887d123a24545788c7913be277460a8b890dea1e2c3fa8c850cba4b24c56870b2bb61434a25962101ce0bd418c88fe986b0f7c04c9447191115862cf811b0ac12e8e64b8cb12f9e33224a7c785174516ae32a894e813302643a5951f0b5527be44992a718f9026604c85ab0e964e2c9ef83970efa30d495989ef191a1e3463c49ef8efa026461a92b3072e16aca0d896324161e1437885d9257a27bc4f883df2c024ff2959cc970bb232c261ac77d0b561d2c9c58785072e1d3461a8c8718f2506c378896324164af41ef95dd188a030c60a4c358efa16ac3a5938b27be1e141cb86c327fe30d495993d10186509c4608c24a84f258c90592bd0de2305a959c7650e9a4accb9a8b99076e14ca9e8cc5527a2311a61ac6c30f0a17ec37992bd12f225d440388c1192e30d42479741312e31529ffc5ab0e9a0f7caee93fda7fa2f045c053fd87ce522a9e8c6f128814ece4b5896912522454c31836d27a12f361f78c1c8f1b166c5d245ab8b561e3444ec0c3183916ae44e878d072e17ec36093df0a76506c4b58963120a482c91d85ab1783030c5bb45ab8de616aa5d2c42311824fe4a134ba3a7fa576a5bac6552b9d22763be93ff0f1b1df444e8cbb113a51e404c877d0ba6173c3c68b75179a2e925bac89d0132174c3be8c9717464f7c3c6889d0a760e5c3be8b751991) (q (ReplayFast.packedGroup 6 0x5ac0ad96711bbd496e0b58073071d3b76b6d88ac910309eca7a42fd82d6385417e82dd2d2638c217ece1511023b74718825b24b639e407382fd24bf180c30287050e1219d4740525b9c2a3b74718825b008a00cc302925b1d025124a7e880f01c6497aa7ec15b24bf17d46ef4edd84f605ac70a80450066181476e94fd1d025cc412f8e7b02be203c069925f1cf25586395830ca4bf039407080db1bbe34fc6b281e124bd556e070880eaa7f096c12f8e312a123a02a9cc5630c0a181c2b785751cf6481c73b5523836a548c6b280ed1b7e06dca97d2711bbd548e0ec8e7eaa3b011412f880eaa23542474087a10be639eaa87c0312d6153f6301860508c65124a7e8e80a893118ca24846b2a1b4d3473b550b8ebe1d24969835f2a394e5e07f9396aa13180c30283ccaa0f0b14a8c55058116584aa7fc08b0155502630186050cea502438282fd1c6153f613e87270cf1539e0ad811ea59b4b4c9668e55053e06ac04e54e19ca638341988e689abf035c0718d5e906727e441989b0a997532c0db81b91aa5536638692c70aed534e0f28202a94b52946eb54cd81d61902a65cd930396356aa5ac1e7022952c63028609277d5296b1e8dd2a943180ca755475a8ea378aa45d48b08ee11d4747548ba9fa3a7aa3cc6030c0e58faa3acdd30c6a37daa31c4ad0871513e03c9640a89311c423b8e7aa88b380cb538e14870f05c41c3542f8c0a1824b0c5429ac8635caa13c34f15394c4e9898df6a41b315c9068cd0a83b315c1f08c26a817122ca045369a6d235c60d3819d1ae1502613e8662a59b180c30492cca7cf34bc6ea82a51ba14f7e16f8dd2a7a3363c6aa81bf1b594efe1398250a753244c4b49220a73737446eb83311bb14da69b48d72a71709bc1274dfb84c6099c6fd477d892a1df29c1c6a30d3617d4396535384ce038c17f44c9899210d29a6c6050c0e161422e532982d2080a989d65b1ba14c063028607284d4b4e301860905764b3613a8234a56359d475152a39bee54fc6ea52618d56180c34d86070902497626d84389d33377c69f8dbf01ba056c74c525189c2033a921c333066a452243ac28510e947c62448662a383124c24a8c78a05b121c9944f99a1d643ec1528ef49c8f2e441798b469c7b5fdc1d74d1f890a016a1c3c34f070d346629f950c99fb1b1c3b386592bca4eba676d1f91f4a13948f84cd98a4213f266bc7672751165e3cd85450b2d33563788e3c987b1bf43cc97cc974b11f424384fa964f0ba4b0d442f807a5baa1aac355164e10bc6678ccd0b8e5eac64a8ba38bb232ba217c42f1999165e025804f0b2d2dfe3aa96b8964f0d546678c23172e4bcc4ba88072c062c1e64288c119452b8e36e930a86ab2b8c1aa83f318a50d561aa8aff1846488cbd5951f0bca17b42a6814f195e328c099902c86ab0d543f98ccc86ab2bfc64a8c230bb632bc53c95d7190a280c50388e117d2328c1aa98cb12d12b8e5718b07288e50e4370931f2bae1794be2843d19461a046638c85172e1e1c460896b125218ec1228c22960f2c1c57f85db07452c1e64a96c309465c92571cc5313db60bc3aa87611c8d27a64f489ed00f910ae027842a8faf1b6c3eb4a8584ce5942525d2110d4e50e2506c3bf285128268e090010aae4722500d29f0b1d167e379859e93ab1b6c1e98295299a1f5a4adc6c907961f024a0c1b91f3124ee29f96b4926f11ec22e4917862a1dcc928441b8f26106a486c0990f721aac25497f491cf1ee4bfd85c291c302643dc85450f365ff23a1c5390f1e1d0a136c54b0a9a1a7c13648a189525aba43cc53b28111df62ea85b28e6f17ec360890d26dd12f639e87310e6e1cfc92144b7897a1a1425b46638c0a180c33d45b7a85e258a2d6c8c1269a239a2cfc8a10b3e1cd4a91459fa57a1cbc45045778d761f022adc7912b9514f613c82348a170c9414c83b4884302641b1835f04ee50fa20dc6ed25610e5e29f85cf0f1e502a1b5d4cb02590d5636393e6863b1ee4bd1431b813201b401e803b00d65a3a18ccaed02322b8a175c09906ba0d541b1426d89521274b57420784da5a220bfc7990dfa109c0bf864a8313046452c810787865f4a081c6e90d761efc4b5887d05e62504a2792c881330cac3b283970132081c2d6831b0f1214e42cd82eb0f62041c360941b289225ac4b48963123e23a447a8915120a10842ac855b0f4e1e8caed841b0206057432a8189051b1fd457f42098aee4c04221836b2ac604d20c4d7eb0a7217442bb9481088605f4b0f4107872e1df414681070cba3332083c28d05d616b4103831b01320e5c3be8765065614e42cd87890f46254c470853d12b6247c449895525be17ec3d8938314122c046438ccd0ba2511435c95d1260215dc30a841b020e10f410481892e7e16dc64b848d0e025f0a0c4c18903160c72175c50b0b3e1d2c9c5831926a616b4103859b0f1202641cb877d0eca1fd43318933174a0baa331c0990fea16b4103859b0efa1d9466a8cd92752335a18cc5ad040e166c3c48099072e1d2c9c5831912662e94340459f872e16b4103859b294a1b0404c87890eca5074aed87f51971142e2d682070b3614e43c48099072e1d943a5850b16ea2e942cf85db0cc623d448a85770f46576c21e8651084e21e43fa8d1890f31fd49c58cea8cc70e5c28587650d824e6a2cfc3970b5a) (ReplayFast.packedGroup 6 0x361c264c4e509912a1e46d946b0ea21d742c649859a8206846c148dba8f210d635186ab0c0a10d2416c015126e51e46e180b51b8213946e086ab002a51e435184ff28d637143a8875d0b1a372c264c56b1919050605a80150d461aac30284c9028210d6280929e828300544c284c90c06181c2f688db090610d42568dc703a63a1c74980db028220b447196e291b7180c3038439095a3a6c6e381d31d0e3a4c6ac88db02812616301860714a63a82264c6030c0e120426449819d423a1c2ba8da4926f4984b2040b7816e3a542728e8892433a74490856b0ade367a490ce850aea368a09cc6030c0e5caa05bc4e709d23a0a010c47d2699005673e80b71b7e00546c096991cfe06f40108d9d027220ec42a85e91cf203940fd4021802a00846c048ad820a04da442c04928cd20de16883dc8e6f0b8ca90459382164b42257c6030c0a2a1a1b2d6a524b10bf6195923e85c31814303893682730414a9c813680430554b4c8d9c802b005401085932cfd02de2f68dde802b0054720811704ce098c718950b1c0500860108e79002a39040ae80b71b3a03fc1708d3f06ca047c41a813910ca0bf21b2c0151c82180c304832b066a0ccc7018e55058a08e2170c0b71b3a03fc02180211cf20054720815d022e00cc69086a30c061a6c30480e10272047c19583350666380ca8583652c8a08e47188e151d0222b4396829f03e60dc438492991882197c62184af05c20b6439b413981fe010c73c80151c82057401986050c0e20bc41a883b260a118c45684671cee11742b1813906e252c470a40b7804239e44428837106a02dc00a8e4102ba00cc3018609130238c44908e031b7e040408f832b06660d94b2282391caa3854740829f058a547469f93390129248641b8835002a2484720421d854a08724c0c0151c82045ca858e03124355746df4885802a390407380e51c6254446ef4837804239e4432883705fb039c17e8e312716385241bc033004239e405b80151c82057498280451c2a00547208603106e0d947018335130120de08b875f0c0a1d2492a8360816f118c23984672a1a39ea010c0151c82057408b80330ebe18143a489211b7e0404010832b06c2047ca85882f106a38c44118885016e359402080d9260a118c92a8e151a5a0b7c6ce940928923a0205bc0ef1b7e040400a8e4102ba0084195811f106e227c08b875f0e920d8449086052ade495470a898506e239ac6ce81e7016e4ca46ef40b79b7e040400a8e4100420cac08b875f0e920d840ae811f1062215ca8580b6804336fc08080151c820574010811f1062215c2fa8ddf180e02de71880e3016d301e00a81172a1636fc0808e4102ba008408f883510ca1814a84938b1d025114395865d180d025604180df013900866df80151c8224840ae811700661d443ae875f0eae180c30286090c0e1d2419a83331c06395401e950b046e5914010823906ca0b14718807b1d020a7c70a8d3f01be0114202881d10265554a248e772cba0252490c6030c0a095c13582671d0238c439484890cf1220614f8306888f1b0c4904015802a17a473e40b79cfe06f40fa4015802a218408b80330eba1d7c30486071cf202dca178e15008a0bf42238e3104b6164c6ef815b1dba39ac8f882df1aca0124440803901d2022c01794b5019122062c9942f1c2a111c718825b008a02dc0198d3f11023a628f8ce7924be02dc9a34edd84b6011416e925f268d250e07592709103180c304829f054a546c7014447888e377c2c9c5ed1cf9111e2238d650b2634fc040801510c250bc70a82fd008a02dc99c803302b64b340d38e0304b2204c42c81f5037236fa2c9c27b01e6164c15f83048b27182430194e31c0609ec00a8831022e1d7c3a48e5506c60cdc6df81010346047c0a989431b39121e08094e6888f0054430942f1c2a0bf44188049090e380c2238ddf02b6164c01c808b25a203f4a7f8e55066e06a408f4593806650bc70a801510c20bf42438e0304b202dc02284470b260a7c74c459381da410a243c27b002a4ce430186092c6608d4a71834d053e34fc72a81ad080a36fa223c0ed04f60054430942f060a38547018259040a05d413d829f2656087217ece790c06182407380db01c238c46b28d3f29fe538ca828e551c060a7c2c940b788c63b7200ad42f107a00cc70a804505fa36740a9953f23e2203c00a925b1cf1005600a8e1505fa36740a9953f0066011441e91f1101e034c07f888101a620f4462848708f6122473d8e771d02551c2b88635036a02dc22392511ac9005670a82fd1b3a054ca9f8033008a20f48f8880f01a6496c00a8e78a4b7039c0728e311bbe09eca1f4015907a0bf48f88d9d1c2a21ac4628881090e11ec2448e7b1cee3a042b894df0c6a005422248819c2a0bf46ce81532a7e00cc022883d23e2203c07f87510ebe1d5c3028749110239ecb2784111cee551c0da95231c62038ca9748819c2a0bf46ce81532a7e00cc022883d23e2203c44089512a4638c407185f11bbd47c66ce86050c0e118c76e91f11d0211ac73b845b08ba13cc2b18e7f1aca07644a851f184fe47c276ec6030c0a3b72440d5391cfd0bf617e88811c610bf617e8e6b24b6034c06f80e301b234fc6ef8d650116078c064525b9c2a096c92d82fd1cd6385402280330c061814a7e880f08c65124b6d8e80a9fb))) (q (ReplayFast.packedGroup 6 0x22c024803925a203f404f84e109e6091c3af87490ea21d74473938b03e2014c35186ad0fde07ac1da82190b26063c6c18e171c0a066c395834310ca20d408f955d066e390c48d8e56868700544409178831f012401c808b25a203f402c938b0c12180ca71805100a6015c00a8401031e35dc0cd872b068620bc46184410ad617bc70d4343a716182430194e31bf2012401c808b25a203f408f955d066e384448d8e12831f005420086050c6a553462888c5031e38041f383e516f9063e00a80370c061814102860d0ffa063c68b42478ebe1d243a8875d11ce01649c5805101a6005401b86ad0c0618147108e0b1b96369c7448ea5040a55d4200860d0c6a55345958d17118a079c3fe83b5031e31d20fec4891059027e045804900724b4407e8d9901a6371c0db809f019904e61238134813f04c40298057002a138427989811d0e04dc2008841118e110202cc0e301ca357c4c28e330116366471b4015802a51ac00a86030c0e5cac04f852f06860162090c6030c12383ca71861680b3027c090825f03fa14bc09c805900aa095c3018609285e35dc69986172c6608d4195829f034e2042090c1fd013e016402a82570a5e04e430186091b1a0484b19823506560d3414f8e69035210e46a7881197ea5bd221cc52f013e0d0e09086030c12538ca178e0e83fb027c2979697024350bc30b409f802a2a1ca3c948b0272180c303809f1d1e07f45298d471b8a0484b4c8da283fb027c1a18e850272005454394791d1e039474f86030c0e0be46c380332aaa216421c84cf03fa351a04fc0150c06181ca318015150e51e409c881d150e0054a3c948b0a5e027c1a188110272058c1be8c4315263104407805f2672238c54a94792c82370c03a807b0a3e1c14384830d1b693106408813902c60df4549805f11c63102621d69d0029310600a94791a863504b718d4c83fb04e40d381fc952b0674b814a93806600d40188a931a4d2046a178810857b066c15e481d81a60bf4680808b2e450d0ea508014813f005430194eb0272005454394791d2e03940b1948b0c06181c7458047103a353c0188c41101e017c409933911c621640fa81b52c8210e403a84ad013e0d0c28b807f1ada1384065481d802a5a74543452f802a2a1c3018607103a14bc54a8a531a9d0af608082bc952b0054543881d0a5e180c3038439099e351c3d08d38903b1ab4301869b0c0a182412b881d04d209ac132825f1c4e37f4708823525a64a0a40ec2570c0a1824729825d04a2388a297c1390a5e0054543947929162074620813901ba00c400a860329d62a547454c41827206746e7481d82722074620819d1b6d310600a8a8728f2207409c80dd006214bca4594a11c862a56023933e903b04e406e80310a5e005430186070f4210e4a7584ad1d0a55546e2881d033a2a52543c0152cc62a1a603c27f24112a5604f80831b892a4e69896971a712a1e09c81f10bed164e0258592930b038c06e8d36926f058c0aa8da29023011c0228e168a5f058c0b08e4885fb0394acc41418d461aac27d94c08273005417e8139028214bca35944f01d6080c40887510d461aac3ae86ad0ebe18140f281e1075a164495789210bea13ec6e38e931d0e39bc7508e6109c60e5463048db9b8a236c6e74811a89e03ac3a886a30d56180c34d8607040607942fa87ef10224e0ca7f925c91b71e846db48118d56180c34d86070ff207cca8c925c8f53345432c86551a2514be2f682fc8283050417e85ed1ad10bf60a080150c06181c6ad972b2cc637dc46d8dd104ca00d4024803f0c0a18246f384750a5e51ac6f587a91baa37fc073881110c645f46c9810b25a2022c9f396191ba60bf4a7248119b5a20746f786030c0e294c21c8d2f095a020caab47a9a8d6379c30186070f5203846978a530bed1ea646d8dd12716374c076852f28d637ac6fb8de708ea099401a8049007e182430388111a5e022c01780fd0216364c0ac87a906e25a546eb48119ba601146fb8de708ea37441328035126e204443889851bae374c6fb82650c0653acb4c94752a66364a4c2c0970d5a09ec6b083872c120c1249bd46b1bd605649ae452f9bee379c23a8d73126e34bc0708985150e05740af8dd70a5e37aa543c8db1ba24e2c6e980451bee099401a86030c0e203c99c8dad28c65cb24c2c93711b61a8c356869b25461cb49f382d11a5e4da45224937adde133c6f748db9bee236c6eb946b0f4237aa46dcdf72cc6379c301860904ee58ccb4b823506560d346b9946b1bd6057c6f788db099e5bba46dc0331bb20a7c23a8d2f01c206b45fa951d049e374a0a0c0150c0a0504270929f2c82120405b464187ca086221ac0812a4105060a08641086913fe35186ab0a0110d600a9663002a10d409cc139002910d605a86a30d5610d427f8e8b0c06181446d4641828202d400a86a30d56180c302843d0c8204e4b3184ff1d2e236e54a8655152520b630186050e524d92320c1410d5610f435180b50a0e13fc53644c981e219020a0c01502821324b4e8dee899336b430186071a5e4da40d2946b1bb237aca13972b1bfd050605a80150d461aac0a0893728d651e446d84ff150e1324b4c8921016e3232264c015016a24dc46d882d150e1aaca3c86a309fe261400a947928d6301c0d08d471a8613246a64c07802a51e4a358d851b16) (q (ReplayFast.packedGroup 6 0x1047ab834301de42140748ed301da4164039804520a2557c1268253148208443228643209a0b44847872d054a0bf44dc434380823d5c02290512abe36a46d383432d7e08441ca824c85fb0bf43849058872b557c0229051072a190c8478da900823d5c1a184f909e6421413790590e5a1c245024395aabe01148288da900823d5c1a18da703f25afa1a1c0cd004e00940488093251e5b1c22d42fd8e0a011482880411eae09bcb46424788f6087e279853483fb03bc23d84f32d56116a0c9c3e91701063e04c83888283534405dc09906a5027e03b807b025e04a404c96ac81131ed43dd83d880b30acca094053a92e3142028c7950cdd005e00080171b26014c00a84170d561a6c2fa8da101b6354c02896ee802f005c2fa8058810f38dc06c8d6880b3014c02c8015082e1aac34d84d52dde3a4c06d8d6880b317b400b4055857e0f72028c5ed09a9005e02980010eba1ab43af86030c12016400b8de701b6039c6ad8dd52716015ca7194ff022a0ecc0438a9d1bb24e6ca528bcf0786293a00bc0011b5a041404480011b5a014c01c80d3002a105c301860900ae356ca6580d9010a3754a7181fd1ba24c4c9c58017009e0b8423d964f03d24a2ca528ae6802f00540008de3080237dc0288055006e374ca3a8205002e1ff4466886b2a9a02ec124405980a6000400a84170c06182402c809f00ae356c06c8dd529c607f4989814103e61cac18341419b5a532c30181e91659027e02c80898002014c0118d991bdd016600080530eba1d7c30186091bce036c0738d5b1baa4e2c02b951929c653fc08a81f300b2021e3af874906ba0494b494059953a52949cd8bd280af00e430486071109014e043800100a6015c2f885e31bdd015e07080010be6379a029c7510eba164404380010112016402b809f00a6364c2f58da4813f37ac2f58e9a80af005420b86ab0d3617a426e405381be00040298057002a180c30285f51baa378c0fe938b080215c4a3a844519c63444461842311f6168202cc089010e037c06a80e10002005420b86ab0d3613646f38da11d06359c7198e8f271615c404f80591d29027e70c86ab0eba1ab43af81e51cda0ed46e185c306ea304452f8187186d016602b80588113021c07080010ea21d7c3ab86050c0e1d241709729082202246f3405980b2370a044c07b1d2e17b4a1f9660810f000469785ed1a9101662b780150c0604140e785131642108c582400180ae005406e80d700b200046808d2503fa4e2c6a78d33011235042008635010e34a46958105036e027c22295632cad027e0448d410aea3532043c00101ba016406b8d25271634cc68081fd1a9e02246a08635009200543a8875d0d5a1d7c30186051a56021c01d8167013e34ec1d98c51072a34f40f395370b1a353481681bd04ea2cac3068d30813f000406e805901ae34949c58d331a0207f46a780891a8218d400a86030c0a4b4c698860d197d021e06e80011a56016406b8d25271634cc68081fd1a9e02246a0863501a600543a886a30d5a1d7c3018605010e4b4c698860d013e10e469e83b518a21fbc3208c3e813f000406e805901ae34949c58d331a62081400a8d0103fa353c6938101033602246a086350802014402b8037004601fc04f8d3d0376005c40088cd1096553422281930b9a353204fc01503fa353c698860d1a4e1d7c301874903ce4f4c6a68d3906c206f419a8ada810f34ac693819b271634cc0fe8d4f0d5a1d7c3a48d3b0766027c01180871a7a079c9e98d4d2a160d746ba81bd1455021e3028395037631445178635018e021c6a0409fa71634cc0fe8d4f0092181421c8d3d072a06ec4c18c51145e4b4431a814505c23502000c05901ca034c30186090072538c00082fd29fe381c0458e591b86027c2c984391b0a39b419b81bb2451027e072800100b20054304860329c6381c04f860d1d2e0bf4024803901164b44069875d0ebe045413e80390ea21d74302860702825ca493781730b21027e072860900b2180ca7180011c0e0bf49c58e19009200e404592d101fa53fc72c8053013e39b40c7885f10ca20d410f8da10b2644b46c28337023d087e02980d306ea55da0c7c20500aa087c14f9612813f016404f827b01ca182430194e30002381c17e938b1c320814024803901164b4407e805300aa034c3ae875f0872536c06481411b42045414f81b52522087c74a847d10be3a3c41d856f026d027e00080e500b20bf49c58e1929fe3964304860329c6381c02980550ebe18143a48e4506ba0cc460196a710c222641c2824516dd000606b80010bd235a2044c4f3010d000604580d300020332043c6050c0e191a000c09f009200e404592d101fa01649c581fd0c12180ca71805100a6015c02a80d3002a00dc3a886a30bf213842798247031e3a2c6d58e231b9e383469184010b2610e40de82051b1a1fbc73a819b04321f6c3ee872b0686047c41788351186211c3fd88650882022404380012d4e15cc2e789310c2206541cc888886873634304860329c6383419b8a9f123639a20c7c60900b2180ca71808b013e138427980d3031e4e2c00a87510d461ab43af86051b6636c46c78dc12a9a081421c863511961fbc1da8dbb18a221c410c83e729bd063e045809f01a60d0c21c818f019110e60f380c8868736646d2418f8c12016430194e303fa) (ReplayFast.packedGroup 6 0x21ce35f88728cef1eb433b461984c218624e9c7b12555273e3b6958891731bec45c49cbac8249ea4e2c79d264926f604c928c93731eb4bee49b787e263224dac779297526c63b495d092af1dcc4ab479f8f621e7a4cac7b12fb1263e366933493131db4ade49878eda523a383c7b10e0d1dfe3bf9760930b1e14ae249838f0a5722009c159002522c6458801493031af4bd4481786ae205a4bec2672c69257e07f811e878f0f1c1e583c9166922de1e188b6923716dc9d748fb878625f247bc3d30a2915f629f857d28fa236447b48cd87a21452465c16302c21e9a272d07f09ca4212462c521276a13f4ac9955886c302641b04095854e069404a48c3836e04da1e3c3c714a122be07f9546915705c49f548a9838e07d244cc03101aa2012444c4f3019522162778716910301d4039867c90e317642ef8b1e828305cc0a048658bb24582147caf715e20a3c57f8af10d7a14243738b03259e25e448e870b0ca2234c24787f91bba2bec9db841709690a3e57f86bd10ca24743f98b011bba0a3c57d486b95be2bac08c8af490cb2bfc35e896b0fe62c04419c7670f7d0a3e5658af715fe1aec3de86e709c21d9c3fc883315f2580c5788509051e1c2c17986510cb22afc57e86d72ef2109c9fb8a410c5920ce35d881d8a7e1734af94377922a22543c5837f30fa0ddc32897669037123c37384ea8edf0b8c16f91628e3b3e1c7c082dd1f2d1be6077954a8d0b036406f8eac8cdf05640ab91ae8aab1b7414b80a705a111160ac81368773067440d88ae863722a498c880b12de16d434287c485fb0dbc4c9406f8ee24f04b62401b80361112036c3b9262a483a035c3b9263225bc3e2401b8636006a01ecf7d05be43ca01dcf8923120b9c8ac40398d66136200dc2fd142621c44de803b00d6006c17882f30d7627143b68039007a26c41668865076e1b5c3e089f912d2197448a987d139501ae01d89c50ede282c4de89d713961aec034c3e1291100ee01d8a02803700ec5018871138a26f435d8773003601b4374824d13960dfc3c590f52b2227f43289778807f1db487a403b938a0bf4509806d00d60e44034801b00de21c43d68773137a1c7432886f913f220744f4825113fa272c3c3803b007e0c4c1bf866f048a456c2aa8fde8df31c74328806d00de182c33d86f913ae1c9c38c886513624ea44194865807200f49b646f98f321be238ec71d13f2220400d806d10ca21ac4fe4865937a006c036863304a22192440c9bd003601b43cc825113fa21964e5837f10c91be636089bd0df2522238ec03d007e1c72438c76f141521ae126935890cb091489a485f834e066c76c482d8d724f8a34bc7b10d2d1dbe17e87f314251c6e37d85272ba911061f3828b11550bf63c2882d12f22474034806d08820c343b782fd137a1bcc01e8a0313f21ae432e870d05e626c438d976925ae27144eb83b70fb520b641689bc888311043fb8a0a8fb70c54a92476f8882282a38dc06900da0f54186976888831c6c22087650ee21dbc3ed8a20888326f44e5943d08811c6e4de871b0882217c43289cf307e2302432c767310a110242fc76708821b949f889d2905f0474bbb459f87ce167a416d2f313951c6e1f689ca8b3f0a2c2cf44418e36110240ec6cd10391c6e4e58a030e3626f240ec03d007e261a38dc81d105a030c38d482da5e625d440388c112ee223c01f98032756263a40ec81d0f221dc44de89f5138a0fb4189978a903b207404c87910ee200ec01e89bd13ae0fb4c20923112ea0edcc1d481d862e0f943c887712f1627d2408d2a525412006211900a8fb700f401f86d50c611e56372870c8e471b2c986471d8d9a18b238dc9c50636275a33cc55723c9191624993e886730dfc18983388c83010c9dd431b863e0c6a30ecfd11de6068484e46118d761f122fcc1d30396411a2c9cf7b039e3d1a2b9d099297a40f2297cfd32fca427a26ecebb1f9606747dc44c782c23fca244c79b2a29111622089d70232272a220c06b00d201b403789e888731dc44af4395a79a4a9a0d7c1c3035d0c2635d92ec85fb1dec4c4421f843e26842ec899c843f17742ef8a1c84230114020955f20a23d5c10884391da6087c1ca86cf0daa4a24244904d211e0c2482c82a5137226dc17e860d210a131c83d430981da0c221cac2112abe11043668395088a42140229051043e084422086cd2512413421c8ed3096626d450c82a50c1a416438e908e888b0114828821f042211043669289209a10e4769955f08f61c8c38d8de520b2423c83d82a50c1a26da220c0411eae557c2209085048f03bc12344418882423c17e84448883110410f84391da608440208f57008a4144139861d0c3e41ec82684b3136a0a94b419058888b087c21c8ed31372286c04d89948883087c21c8ed3008a4144aaf92890912413484782fd1452286c30684411bca41ea10fc4391da6084402290512abe1b7436886d70912423c10f847b0882421417e8a1a843f084436b86d10dba01047ab955f1bca41ec222908501de087a222d55f008a414410886d10dae122484786dd08723b4c17e84b3143510e610880411eae0114828955f298213cc84284450dba0b2436886d7209a122484782fd087228a2244c27308fe190c33c4445808254647ab444188f611e484284b320f510e63068395a0f60d0e23c8de48423)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23526fccef3034a42726f2c04500823daa6f0cde122e209848a14de184c6099c89e4ddf9bbe3784134825b22bd37866ef915304be45d26efc25d04d6099c8ac4ddd8e4e52b26e8d0f104ba441a6e1c16d0855370613597e69b7f09bc12642fd82a60dbc17e8dbbadf60e126dbd451005d28861938a2092b313740d5895885b30b64b9e4db58a121502572d4dd14a12b760d181a51d6113769b084dc945b40a484c81bf1ec524c649881d1037607347a349318ae606e40db8f4e8e7b2b745728a2c80170b7c00545f98b2617e40db81bd1ead062e5328a31031629ca2c9c73d0bf2164a39ecf5b203e0764850473383ca531237ac6c9050a1eb424a86f50e7a24c4485896b26b61ccca32473d8e7a1cc4af94db3848a18e26d8ca5907c2291a6d4c67508fe4a7cb054d9f823229ba6cec4092525297e3c78a5e9b330c7c532454192f212d635e891d11a612d42a0870a9b1f1de4a544d878a7e17442d84d838c061b5c35a455ba476482c18b83e50ab50d1e04c83469b035164979416382be058c0b28fc89aef2bdc58185cf15f135d615882c12d7d2c5e3128b172a5935b604c942a9acf0dfc61145f9837217e26b2cf5f212606fc8114d61a296468c19a90069abf445c803819b219525162118945169135660989373036e06fc7b24ae5830e2b923f8c0c50fe1354e79890df0342406a6a7c04d04e601f24bec16112f914a6294852500f92d9651d85d70bbe2a4256bc5cf0ba62a3a562c3ed148d18368e190030aae472a154c2a90c1a2d221f8cac516ca0fc456b4ac587da0fbc5624d4d806e00d40188efa9a8f5aa41264d43830e61da6a0d031037e3d9a232c099063e0f4423247db87761f6a69fc4a7095200ba69dc321046933d62a2875a97970344067802500e60932517c28b07ce0e7a486c4a71219159e3c48927122a521431b85670f4527a63b48913122a18543d2821706fa0d724dfc37f0f161e9a4ddc1ad1dd926c6972824c928b026c08e8ec28e871de418a87428cd34a243349254923309e413f836092231d1c4b146698cd261aa43fc6eb0dca2f2a214c34d046502fe1498428801b0364441887f10c6208c4a2800d017d232e13d82770599219607b82bb2ba520661ae832104990ade07a82b701475b54051440581aa1012309c03101be4c12305c04323de11a49dc439986de07ec67a8a288543197435c87690bf626fc4dd83990dce1fcc5cd87af0f0a182c5c8849526be174c4bc91612662247c48e893102ca184c30a8de10f2a11bc13082a10a1e4f22305cb8d0fe62e6c1cc95ad1712575c5c7859b10c90e661cc87f317350e665c588cb17221b943c287af0cba1ae43b485fb171a244429d8b8f0c162e2424995bf11264dc448c83df103224b4188839905060ed45c0460b8f0a182c2e48a030a4234ec20b94eb136213f42cc97f9126707842c748cb8f0a23b45c68b8f0b3626c4499841714062e22344c0e50f4e1e8c465932c8b5f1a3434485ae912332141798b888e73175c2d8472f8e5e1ce45174139a63227a2005c25b1122209c05f800b001a04e269ec27506b928360c38a0c873b1d041ce4d3b940653ac4624d398dd225ac4b4891d2efe245438582f505ee1e943d184731a6f0594b584d33a6ee564cc1348b7830e22da698c7f3160114ae295964a896f026c4698877293a12da696c2f32de134a63d88e8c882b126c20a4d25a8b6348c267946c9a4702c40598023293534860188035006e00cc7ee8eb3099e3f62671c77119c64fe4c524d17890214d268ac77119c5344e36594aa9a2307fc100807c9a034a5cb66441b87da106a671c53b2f7131d63c7932691af1dc448d4793839a055c1b78a292df649da376c25304aa01ec016845a89d71e4c21f86ed0b9a125429f88d709d523860ac815f1f5d006e00d88e0921b006c486442b803610aa593c01b164d1fc600d87f09887006cc5c4c418036631a61fc01b2e7130de00d984e9823006cc004c0380365b2a5fac01b2c012f4e00d92dc979f006cb024531803614c24c8c01b132122ee00d88ba975f006c5d74b7f803657fa07dc01b01f52df600d930896eb006c91a4b6f803651da5afc01b29e52d6600d94a296a7006c9c84b2d80364e4a590c01b266d2c1600d931c95cf006c9774adb80364b6a54fc01b25a12a5600d92049527006c93c4a87803649ba017c01b005d01f600d807c95033c1c8c884b32315294e2598ed08837091420d4989b0fa26244a94a4f8d821da4a0d93b325d91d6e3db98588c1f006c3ad8327064a0a54307441b88364b544b04a2fa75a16c2515c75d0ea61d643a598929453055c09a409f813e01dc03d8129025e00ac117843690e71ba443948798f6221e21dcc0dd0771245e1de891694431d845bf45618ed6158247fc76711fd235601a88d48d0f1b0cbf142a38d0e0a8a50ec76916e92446372891094371e3c97f4a198ee22d4a509c77116bd081e04c82068ca7194c00a481b8a12206a0c9c3f10325282e3b594608eeb1dd45ac42af8d860aba31cc7670c7128163b8942c93071da44c1495f82a6257a444c0ef1111121e0cd848693db0fcc4f64a038b925bca4fec6e52635223606a888c93f30264a1d48fd813223f21aec09906b90d8e04c836286bf02641af478181321e02108c043042127d60ad8a808d27026434949e98f665d6a4ebc7692b8d) (ReplayFast.packedGroup 6 0x1c1435983b507b25c340bc817306ae169caa9886e868f22f4b8e91d91e8e3ccc8468edd01ba0e62113c1eb222e427c8979045220e076c1b7873c82f30ed41db8fdf148e299452c828b1b620c5c434409d8be617bc2f2809d0dba55acaac8f752ebe137c3f7849b09063e2421b85a700e23e149c281792a76377416841798be617bc3828e552d3e25bc57e8af515e60b9457b409d8f6e17942f981410bde1c1404e86990d521bf43808ab105a23d2456e8959023f29bc5388a7705ca29b204ec7f30e0a1fbc1c68f8907b2027424585a700ee525433e9763286600b4b83960c813b1fcc1ec87ef07be1edc0a085f30bde17941db829f0e0a516c49a82272f56047c5588e4510de2b745d28ab912b2169c0bc809c823f0cac14f82bb1f720d341a38e4515ba39042098ab912b207d407e8857267220c408f9009202235bc76142278fe60f643db8141076e089c3f785f30bde17943828ab11c8a21bc2df8add12b20fd4a2d83df0fe617cc2f2829f036a0274148c1792d925cc204ec32b1c820d8473581f50622366442b886926722184148894b013a3bf2113c7b71f720b1c3f787f30be617941ec8347044e4e345458b2700c23e121c6c7ef1f1217cc2f785e50f6e1c141e792f51d0234041c48e9709165d942d3807700e2525436b9431045226c4936838d12b228c46acc5f91ab240ba1c6ce6d1d7a39048918fd31dea446c84f8dd107193a5e3828ab10be617bc2f28e8995ba256455c8a309acb28c456e8ab99dba3aec4534ab1aaa652b42d34a8b8be617bc3db870505763ee49c684a901a23bea4b7cd650b25229e74481c3036e42ca434c8690736229c98c896f0f8a2ac45458ab90e0e2a8a73ec2c126cd39d673a8e7d227209948ba4e79868e39e256ece97224525669bc8fbf033a3b0a26ec95909ba2b7476a8fb0a0a7217c7da50519db6069c7db4f1d94623b1e57583c3160135c6b8c8f1d034e4012609c3bb0792304a695c19b033a3b1a693d3691a5e35c4693819b1a55413636b960a86633fc47b583310cba2f9281cd66714a140ceb1d80aca05b06ac771502ba2223bd40d2909ea047411488b81cd213d1dbe3b7871c89d713ac80ac3bb07923152275c4eb07862f52060c0a7015203027b5cf6b1fe13db61b08e3d07b13bc677881a521353bee7b68efaa01744c479981ab239d3fe606080ac947b3ff40cd90c0943b28fc51e8a39143a28d27f8d131239e06a480e4fe58d3e493a169c69905a538d67f28e351fa53f96ba581ab03523b0a71ace351de93be688a8fd7035a3be2672c65d0cb233927efc8bd1fb744c4870819b203939569f9840e9c83390472a4fd99fae3be40d090a29f730ad4a1b4fa983423bc2595c593165644c27c4c16d1c0d3e163f687b703d2033414b93989efb1c1433a9198881f1edcbbc8427081e4a3a7bac6dd09b53db66b2828e9ed71c24b684f6984fa5a0a737c6b90ed256a4aed4d1b85422e4a164cb3b20de2cf200cc2c9003121be34f886e9813056c0b08e6e9803056c0b08ff0866f22f480a4335a31e466a198c331066e3ff419a914697fb0cd48d64331866e0ccc1988fda96af1aec35f8b5697e7196432e8d1a89d72fcc6048c0109d62ff219bd1411fe20cdc8ce4f5f932e58d27a7c2bb060d3d2624593029de71b4cb3c4ebd806600dc0188ebc9cf35c9caa28e789c8b39147794f4782aa05848334e559caa3ea40ab8fc8917b197445e4f4584ae094c6ef4eb19e8a3ac273ace7d1ce93d160aa816120a61c248334f39808a010c81a4efb8b263a2a722c0e31c893bce72280e701be3bc2775cacb05e62afa76ecedd036e06f48474edda066070c8714e99839e41026b2c5f91aca3a6475dc7091d19117627e847d08b92cae32e8659165539ae735826304d64542759c36f06ea45722b9ca2d0ae530d63508c349d6305540b0905e9d3b045454f4e99837e3da2746ce8d036e06f48424e97a1f61c248984e6d808639b274ac1c71e89128633e867504f2605a22ec7010a0213f4250845c9d1b43640e1902a9d171c141474b6381c603948c9493181c62d8a2b9c57312623d6c0eb901e9c2f385c5b14e89a04606f482c4e85836e07040e190cc9d0741940de90249c83056c7204e818f6e1fac73fc3a50ec5385e0738e169cfb09a413082671cee451273ace771ce939ee0238043210139e630487629cef095cb158dde9ceb098c135913e9cdf3f943848ff8881f103c22c4e6d808a01047a44e6ba28609948db404d809a09bc03e4e5980823d5272bce0f045e0d0a263c163098d39560ae815b02a640e2516c931145a07140e08f449c9303540708f849c8b391406e80e51e09391677580e121f1390e3fc87eb03d539060b081551f5535962fc8d6496c73db45b18f849c672bac1f28b029c6307a470381ec9c4309d413d8360851f0a3c5794e1b8cba2bea70cc6bb0ece53624e0c9c105e626ca70bc0d91ee9385670a8b3f0a122d0270ac70505e622442848b8a9c2719f461e807c9c1f013c23c807c9c1b04140e7966e9c17008c0a54e078f6e052c3f595949c0b2d241798b92837f071c0df908e93ff19644ff48bf85ba0b8c79c479382da052a212c1050f250af69fe8b9a8013056cab382bd106a002445f84249c0736b46eb8d7306be376419981a314a10e36236838c9c031a6c35584d89bff079ca2f48d582ca)) (q (ReplayFast.packedGroup 6 0x137c241841c8017055c00540398d4200e256ec0cd03d1107626f8027093e1072558c31f10111e4e3c981e8951740ac5458f19033a4312545c19f205928b66b88ef8943b34ac50e8fc290bf414c42f819d1d6d28760d38ee680d329ec5288a59148e01a4532493587e607b40f580cd02da382a48bc19b034e3b7a218c29b0199103e34d86ab09a90a3e147835e8663583cc3f8db685cf0a6c017428f9a760d6a08fc425230102a652182f3148d02761739156800f047c14785e50be6001c0b994d12d32169c04c97410916120c9f9843115c622f4a60913103d23b7443540078fe6179408f828f013a1edc054870109324ed45718291081e4abca358007288e4b9c14183df2c0631c449a856d0d761d9cc52833112c62f8c5ea810717bd15b62b68ca486631db4c528917079225a46068e4b189102a6148828f0fe617cc2f28227023e02a436e87050662194424583470cc6169ca23816d29823e1427545038ece2072275cd59065d0cc6113811f0e0a4ab408f8a8b0fd653043f687f30be617bc2f2828f01521b7404e87b70b3213ac3c08503081e0304a3594eb1f1200642138f8512de0cc450e4503851e1b7408f86b30d56140a275ca8b0fda17bc2f28399023e0a3c05387b7145a1d2c3a684eb1b06030414984831882169c0b6811489d71edc08f828f15161fb4516874d28b6580c3f985f30bde179436e809d0b321acc72a83b308563dac27591c6951717cc2f785e5023e0a3c04e8599299e2a2c35380c12982120c0f685a702da15cc4354a8ba88e1fcc3db87ef0e8a28b445e8ff1085528b6b1484c12a6127d63af875d1d3926c61498a949317068c84f48698ebe44b4701428f823e17bc14781732c4621a4b7784fc92af412489981cf21450a261448ca090d317942f98705023e0a3c0b985a709164fcc4fa88bd12ae44c43f98599136221a410b8291023e1faca6081730b4e4fcc45e87f30f02122c2f9809d0f6e262c1ae875f1c0e38c476e832e931705cc2d3848b044e34044c58609046e53824abc9572c2e07aa4fad45b29a10a3e14785ef071a047cb77870120650cbe57a8af712ba2c02147c28f0fda1fcc2f985e50e0a17bc113838d023e02743db8599015a0cbc0138297011e5bdc6c194951fe2109c45e49b18f121e1c656428f823e5304147498b97ce2f745f082e517bd0a3e38285f3071a047c0f680ad051e008c8d8857292af5894147952b0ae5252eaa88500881f0d7c1ad875f0031047e04e87050b3217942f785f30fe6047c36e975f09be55ac16a84832a6a169c20781731c6a10ae53d8cd714ed047e04e87f3023e05cc2d393f3085521a67378cc31956327c1ca8c80885705cc2d3848b0be61794a68945b117a402c0bc411f813a1fcc2f985e51c6a047c328817994d629bc53d839514e1047e2f285f3013a38d4113838d0bde1c1408f8ebd0e7a5eac55888691c8a2b742158dc302a22ae40bc898b0cca199c983473d8fe617cc2f785e50b320cbe5358a6d14de29ec53888c10a121eb429c878912d2448c8fc8e9121ae404419785db2451047e2f285f3013a38d4382838d044e1cf42f784832e0e016c213811e80170dc4005493594ca291c528895714f521a691e830d1fc91cf618682d2813b1c1404e8605068e027430286030bca22f475146238c0a37cc6eb8de31b26374ca3a857506e230e228dcafd19ae34c2209c1c31f4d089e03d82268733019c03185a684a30c841b041799e6647ec90191e713ea407204ec38d0be617943db8705013a0ae416581790ca2122c1a385a7288e05b4128927d29823e1419bcd5915ea34c44ae8af684a31c140bc8347013a1edc16586fd2daa0e340564179813a0afc3f985f30bde17943db870502f20e6419b814102e65a64a1387990b4e588c0948e43117a01ec23180292b262cac7be825112de3ac46ef84131ebd0cde3f9809d02f20e6416582b9058a0afc19b85030eaa0a441b045038fe61e041c685f30bde17943db85990a061fb47c484d115c6530472a8f850a35140e2f985ef0bca1664b6187ef288e530435388bd03da03047ed8483143a169c0b6896e866f1fcc04e817907320b2c15c82c5057e0f6419b87550fd638f219bc5f30bde17942cc833702da140c3f683f325ce564c72a851b92de22f47ed8a1c8a075b0ca238fdf03d653044b78a1c866f0a443f987810be617bc2f285a709064fcc73a88bd1fb60cda1ccc2cb05720b143db945b2af618b41ec874d09a21fb471e4179813a0b2c1628178866f146c2d3962300f6118c1cc8c0b029606d4014825115ba2d8c20993071812056c19b4413808e01148b243998a36390456e8ab916c607d442c8e7b102505e61c685f30bca1edcb778179015a18b4b6a87ed0dfa1c040f688bd2406438489881bd1d150e3603a80710b4d05e624184330b4e009c281409d8fe61c1404e80990f021b5c0bc862307b20a5455882d082f31fcc04e85e501321d343a285f30bde1edc382814107b238f41f98ab118163a2204ec7f30bde1794382809d0eaa1fac3cc834702f255ac7ba84df076a126c2419285086e08c41ec4347891619f4113c0770b4d05e604e82910bca1fac3f487f30be61d4c2de87990eaa1edc2cc81791f7255ec7b694d102e65a641e785a7025207ac1138075174a008c07e80cb145a0d1c50e41798ea616f43cc87550f6e) (q (ReplayFast.packedGroup 6 0x3a7416e82e31eb93a767b182df214d22fe45f8fe105be3cfa6e9cdd31f8206747624dd3834e066c772433f867e374a173c1150a160b9c1da4e99a69e328a74bd08b2fb6437a25fc4bf1d2b1c7c35a41d783a2075c8174e918686295c94f41c1a0463a440e081b721953a4681781bb20e93a2e233846d23b53a2674490fb01be3bd2744c0e301ba3c1a73fc655255139ee629906f184539de60b837f17b92fe63b6876b17f139d6024804f09f939ce1ee830386020c0c03e4e6f8d9e6112736c451047d39ae97087c312c6241490589669cab1dc4c698c1c886b0b8c21a49b5862626d2725c36107b9350624f80cc92ff022473f83d890731aec41c86108bf3074c7b9432592fe373a190c32506420f5a15ed3fd283a0af22c9c5f90b2635040e18e949c5712649c24df5aa3207ba461c1051185376e24c923c9b5f38ac6fa8daf03aa376a6b7c6d52eb935963b38532915335946b787091d31183e3af860e81af035c4544e4984de0c32263c15b098d390e3d898068ad30f8c2b44d2d8baa630a295c6fb0a5522ae35f8d2c821b043445548c382aa230a44cc041113121c62e988709c6b054cac34b5781e22d5a58bc279162d37b612c91768e83126cc33423f8df608fa214c2770851165e2cb801a84131d0410445ff8d9637b2118c6d30bfd08b6118822c982300a460847ab8ed61eaa67ec6e319f9310e04c8c429c6341d486581cf23ad38ae71581bd039236f2715ce730376373270bc6bb1425382e0e38f648f275b543c943d587aa5462703d69903d1380e80690d303423c9a6f1c22709ce2e926ebc6430dd9374e27e84ff0afd374673b8e748007000cb2b4dc386de0db48274db7af564e142df4db18ea21d3c3c9c79324b13666359821515cd2b5e162926700e608d2548cd9915ae2a442ec8aa49b332aa455985cd152d361695f92c50f29360e71581fa9ae3564c61c4c099812435a6b7d13321fa1c248924d65a126428c384909a9a77585c0f44d3194fa29cc2e78a709a57473486f819f225d262e695898b1fa6067c7df498b9a5606a44c54d2ba00244440cd90c498e3437c80d819b225d30e679890df033a44ba604d0b10e1243825fec15b1fe91c3eacf870e851f1ae435f8b4884770a3c11d4ba59e823ab40d08f6480d32e9403481bd038640ba5d2d09f208a073c8974b63a692545a5abd65f2afd13a627491ea855346641548f0696570f6c1ec82c506c12b8e1148630837f06fcbb54a3799ae0a224abcedd12ad28d606f8e4892ff06f40dc8fa689d313a47d0496f8a1229b24acd051033a066c75c4935ab2e07a248bc9351f76245c84d4935926a245c0ce8ebe926b3ea47e748a7914e40da154d181227a0aa48c54931877e0f0c5a746278c4e1ad245dd6451c7d220607080e701b63aa242fc0a713ea1e4e36e82b90d691dbe42f921a8e7b532c9e8471da7be356a324c9311c2d186ea3d8a4105a115ce7c39057039642c2297c0b309b9146e0cf819b2009120e870819d1e6511763aa811488570afcb854347a29e2ff4808433792b214ba197d67d1b0902763b7871d013a461a148d7e907b5089e8088f290342435a034d0df036e422a003c5ef065e001c0b9838d00d204bc09480990046043c086926901921172003c5ef00d2302c3f98069065e1c0400387b70bca17cc1a382270522194419b94bf07b6120a113c0070bca0cbc38087b70a360d1c003838d0e0a089c18785e50be61fcc034842b297e0f6c26e8d6488570d1c003838d0e0a089c18785f300d225bc4354347800e0e3438282270be617943f98069065e1c043db83470916198c215867f0ae60a46b9d9593052115ce32887012f561edc19b94bf019249b401380230c36153c740848389ba05e219bc651066d0d1eb9884830e020d1c06487eb004e0094049824d174a25fc27d448388ba5de451b84828a37044c1484483ab0609321a3c7ef0ea21edc1a3985288571c043db944730a6117444083478d4249b2034c069065e001ca8c81130be203d42b94113aa321c042809375094a02c2034c5e50bde01a42f98173000e1edc382812f02525a6404c810f021a07ac93487eb068e0c1c958814080d317943f985ef0f6e0cbc38082910be6001c2cc806902da052c01581130222146c26e85a727e610aa148c4df2ad6126424189cb081213ea034c5f3000e0cbc0f583f307b613740f480c700921c042cc8b57052201a41af8baf117613ec229842a8a371c041ee83db01320fccc2992690d664852275cf33034a473a197c0070bca17bc2f98399044e0e34275817300fa4fcc24584830a360d94382830f2c4a1fcc09781290132008c065896f065e28d445e8a8b06ae18ba28dc4eb02e60e342f981292d32008c56e44eb800e13ac32495190a3613ae60584ea8c930e342f980070a3615ce92c80230f25146e2f7822707320e34275816d00fa120c2f284df0fe617cc003873d126a0f6c71a441397aa2f7c08c8bd0837f06fc2098f5889d70e342f9859915c613ac3cc87eb019e15cc28d44eb95c60e3406787f30c92194457185f30bca13aa51bc3dd07b60c7c52083608c932b8c003838d0e0a089c18785f30bde17942cc896f1d16192492c80272dee109c28d4649aab2137c9fb86490a3528d651f8a39146e0b9451a4ae3871a1fcc2f985ef0bca001c49a81e915ba0f6ca6084dd0e7a) (ReplayFast.packedGroup 6 0x2e2c7f08b8e874332cc65e8bed0f120e821f2c3b7077e14543eb8b3f16822cc44168b4885fb0a2c1f3952884975a6426e40fba95a03ea035c06b0ad901b65f98d1c80d701ac17e87f500da092c1cf8c53189631241f298a512ba31444b486510cba23a4bbc8c4f14162904bda424b80da0e7c6298c4b181a0f946228c49314a3144a49839512d2313c328888f02fe600c04c8bd480db24c40368701276a10f41e181b51d32580c8068c19183a2ddc29c824a80db0f0c03683c31d32403474c8c191392166c51b431593ba31ea036cc1b171e01b463e42fd85fa0862125c28b0b360c540c387890786092ca5b8a0512d223cc4aa88e90af65b749538ee72eed0bf603587970b3e0c6c1cf8785036a1c6cb01843d188a4ebc4b4896311d223d448a920b1892312c29c8b812dba166c1ca9777308209ac17e857a86370c6c625459f8b3e2e14615897102322de22cfd6030b3e2f025c2cd19113925c64b88c9a8b3f0f0c2cf89710d8e31ea49dc6c718f91e8e3b387a28f2f24ec62b893b1966309c5cd83e10f2e329a49dc93b18a63f6c657493b9276312c3c78b84981f524c6274b85a7fa4afc4ba8807073e629249dc3c312763f5c64d493b8f1e24ea17ec11d05f924ee9fe8faa87cb312c69c8c48873f1dc4624431b9a32313218ac7670f120c547d4944c84970f0c29f818706360e7a035c06b0fea01ac12583e519a2315465d8cb119e2325cafb893a87cb092c1f28b8518e631b4633920d1fe12e166268c4b1dde311a1f2c21907862e140c38d19191a0f9460d4b85849622721f2c5d3062e0f9463b444199522e3c64d84950ba614ec2204b8398fe48cc5c449df8f1e323ca898b8a8497092c2b649d7984a106c664455b8bb21982125d6030ab6315c6228c4b13ae092c3b88eb9123630324ebcb85181e1d9c48d4229845233fa125c6c71706092c623455b8ab632cc4e6c0c31835156e10c96030ab5200e4ef8ce08ab7156c2ec83c30cc1156e1e18c790d8e483c4b5896912c6247c474855b1006273473b853913ae0e545058099185e194420b986a939b200c3b8980b0f81198666a8577a56a52da035c56d0ff215dc62583a30786306c330806a8aef1fe42bb8c53188e30345c09005139a3142802c767200a25a4c525005a88e0f7c3cc86fd0ece1e2448a837717aa31242cd92a70206576c3288b3d28b6313a4e6c2e5189124064808cb68aef1fe474c89cd0aee27341e1811920164012806c11900d515de1e18c170aee3082805cca10aef1d9c48095e70aed40166498c8b1a73166c66b49cd8786511c1ef89c90f2e01ae0358b8c9393511c1ef87990dfa1aec4e68b7713921e243b3828b291215dc5e88d390132194432e817f183d102ebb19433004e00b42058a949fe31ffc405896d296d3f86c3a8fc29fbf48e44b24fdb9846328c1f287969faf1dc4c698c1a9f87173449d406b8d7601aa7dcc6bd30ad3eae1e186bb257e167c4ba880728313ea64b1890512d21eb429f9788874314fc0c385cd074224ea7d3d3f92eed3e8e2f4891696d72ea44178b6a97632fc43ed8bb08497176412548f191e25cf27c4c8a5255e08fa1bbc31306ed0e761ce979e9efb14fc2e68f7d26b53e1e92088f11155159ebdb83690acd3e16251923c959323c438549b186d21e9214bc4a315920a5c4d84f7d90164e9a33bc77307921f0433b89630d225e3a7b5cf6b25793dd697c875d2a3d3dce3b9891a9edb036c82a950090f325dc4ba946910f13dae1ef8ef89ecf1dcc1cb4ef9ac0e2fd21d0c3150eda1ecc1d0493b830e24ea2d5c78f26de1b044b589692bea24a448a86551df216aa517c3e7243e28ba77cc56b0f4525664ac8ef89ebf02cc92c84cd09a61344367808f09a93d763b395ed296d3d667ac819f03463f5a7accfc30352428a28dd0c90a3644527a4d2af00713d1e89190d7033a3ca27a0d12d1bb13cfe19b87d309b93cce1e994ce9e270f4c3eb4efb9f720d8277ccfc91dda068484a400b81b2002a77bd0bf1ff606847894ee784d60bf224ec7b90d3e1a9c24e97129d7b425c0e7903a97b32f6475e91189c033afc84c81db203d154600a84171c01075e45e8551198107360e68f9720ea072c86541cd83ae3d940e68f549197232c1668351072119ce339867100f91206240940c9dbb04540174d6f886e35bca064ed58d3e1a9c3964bd99d7a2f62718d0df21160734718416582b2057c0b28faa9b4f11dc23991fa928324844618da6838b3e8c0dc90dc837707140dd8940838b43340e28f669d7b3af47429031039240a2762c6a10d521cb275fc1cf03aa40f275ec1bb036e41da4d8c7b9094626c45644a2986de28a202ed28100b93aee5e9835e8d2719743494ae38dae2b8a266c0f5245e504c2664bd9a14207348234abda36a480c3d091fe94d344bc0d4901a94ab2f6452a8abd077a29a2300c0750c011a0e3419612853b1ad4b6a829c970f1e043b14a1584e228525b8c7690f4929365268b71170d397e2498e5e9263198464d43c7878e29ec5a783c517d50f061e08931167a0f2c62a43c194ca290c1e08a7a9d732e04ad18b989d2b1c4c74a4ac98da24bc2563cad1158e04645644eb79b9237c66f8819d1a953ac6611837f17d1360e56f906f15d5227610c889d1899038e9a980e31b053aa680390cb03423c7a6e9cdd31faa3bdc0d090a09d3b)))) (q (q (ReplayFast.packedGroup 6 0x2fc42fe944d12d2261c61848d787e6511c417c6bb0ece207435d87670f7e25ac4948b8b1926490460b482d93da32a441689ed0fea32e44f683f3282a233c41794470dce391c70c8659196d233e1e58b46905f27b4647482d93da323c1f9944713da1fd42bb8cb90d7620b44b587c4905b24a4480480397320fb461247db8ece62923e0c3c907962cda3d9c52d0d9e136a3cfc3b70796200a391d20f290e31ea2cfc59f289a23bc59c45338e461ecc391806b0a661e7c64c8cb30ffe202c4b6974129aa2d423cfc72300d614ccba087c1168232341e5879e8f83125473586f107964fa45a247238a6601ac3e0831f19a232c465d8c97141e4b3cb018bcf12f25d046528c8717320edc4698877169e123c96589d70e4633342ff8cc28f8308640358533063e1f043ed87e10ab60edc1e58b47100726cc5e747e19952580c64d8c7d171e235c60d47db991e580c6458c791716235c60b47c18a665d04035479f91de14fc3c785cf122114ce035879f0a661ece6688cb11dde325a3cfc06b0a661e7c1e48bdd17da2f8497083968f3f01ac299879f19322fb47be8cb28f3f39ac5ee8f67191914ce29983dd0e7e32ec39f8be3195232f46478b473122488239fd603246e5cdc61f80b10bda569c26e4533852a14cc1db857719761cc6b019737187e0dac2f6801d09b915de1db83c9138e30fc5f145338a6632ec77c8cd107be552464b857712ee24546588beb184a32945fc859b137d15de96792bd0f2230ea299c5332c061cc465e96030aee1cfa398c5332c06323a299c533197a1cc42998ca9259e1d0e4ba8807241e31fa39fd2cf19511cc664785339df20f7c39882190ece1bc42ad8785127614ca398c76719321cc46698bab123630b2398c7310d8e31e2398c7670f821a1c4b486f311d22daa347cfa3066d1a1e3c785328b3f0f2c1e48b388a8319644e7406b80d61fcc02e446b91d25dda02ec46b189611ac62b806b027211ac2a0805d0fee0dec6298c4d1cbe31122a9c0e12dc915062a087f718920c1c1eb8b3d17022f54629859b078a0474179917f29a23f9a2a0cc4b0a821fdc62b86db0b9e314c62489650b3625dc8b088e9122a154c627454198ae1fdc3c28e9927fa4afc2cf85412a9d167e4bb88e9189220bc5ea45418b8e3132235c06b0fe611aa25ccc1d02323272235c21900d61fdc0358139139a11ac0c398770dca3a6225ad06f18310f5668d8b9680bb026436c84990b921484501975f244a0f5402e8cd888d70dec44e444185e62e3a177d249196904e603587f302710826405897b19a904e6035813904121fdc62942098272315c09c81b505de08246308c690ba63f7cc2442098f0a1b949b1897525be08241f3d84918910826372936312ea4b7c4bb891511ea23a429f85cf18be1dac2cd96dd18524a9c4a68a0b308e4c8c23584010cb2060410442ef82720bbcb018c4c85df01ac09c83e71896176437292cf12f2234c1778c450a12123c35e84b923f2025c2fa8c3887cf317c63089db18b2318c29c859b0b8e0ba49d88b2718ca009401486d30ef61454b57812d07ae2f5c571811d2ee2405a177c8d30b8e31ac62d848f0a120bbc3438c6e855b1afc1798285055904e603587f3027201aa1f2cc8b17ba2d0463c924919210e2e9ee97b685df142425a4139871604e45cd8b8b0de2167a09cc13907420e2c09c82ef07ce1fdc3c2984112ea4b7c65197d519710e2eb01838b02721fdc5cb438b82720e2c1d0c7f7199d0e2e2e3838b07761fdc1d0809917d10e2e37983e70516171c3d987b50fee1f84a9388e512a61e14c2087db12ea16f42df93110e961d4c34f848d0d4e0e2c1f284412a9e5ffc64a8ba31872566c6a9444187ce1e14c2089790fb62ec45f78bfb2746601460243e594462fdc66f826d1a1504e64fe83e5088204e45cd89fd0b3d04e62a08139076e0eec912809917d904e62e481388a830f9c2a0868f030e286c51783b70776489404c8be08d1f1b6434783b70776489404c8be28d1f0f9c14587e111ca254c3c287db19522f8c9538099300a4bf22a0cc9d0a820edc1dd922501322f7a2a0c187145d11061f284410a822ed45e18ba7178e2ef428487891a0e17343b5859b119e1e7c9fa935716662dccc0f8bc88a8327f43a1868f0a825e64405897b0e62174c4b24731b0e62eaa2a0cbbf175a56b42ec848f0a1233542a08bc48d1f2ea45dc8bb7091e4fa2220c9fd0f660a2c22088030d7a326465e8ca70d1e123c28497d5096a242a220c28b13fa0f9c220882d0d7a1cfc39883e7191e2554b16848f1b691cfe35e83e70f0a322c95f848f0a121cfa398c1872ef61cc44e949558d7a0f9c4aa848f0a1258b439fc3e712f225d44699897114612e439f81a525ed25569b88cf2905b0f9c63d8c7f18f231f429d8c748e872e846a18b9e88830f9c145874308821e3c2ec8961170625d435e97f315551d0e4ef8c8c87cb0f9410c468f991232646538cc50a1217ec34743e593fa580c2e383e50e861f5e5c48b8b171e0a842478509259e15045c943e58b8e0edc1dd83e50a2a02645f28bdf17b656b45ee47438e86553c2df848d05fa1afc35e8b3e8e870f9c14587430f0a1f6c7dc8bda8e872f74646874319151e5e63c98c516810e861db83bf0fae2d3209ccc99196632f41d08187092a3f0caa7890b121e04e45a8459f9722) (q (ReplayFast.packedGroup 6 0x504c1d9464d86f61cfc3fb830704321594326854b0d03460c87e819f216519362e48d2a8aef0aac035803f0432193434087d30fa21fdc1bd85770aca1b8618391968aef17d40ff87f706f61eec3cf94c92e2e008c24f8785029613546fa841707be0054b6a86e1257a25d496f83890aca46d475886871cee61242bb87c185e62e323cfc56519ba354a2b2c5650ba6173c6464577968261245a1454b8a9615da326c21900d60aac01f86810fa60dec1c4879f247e1f5c3e0864c8fc343ec858819d1e0d19363268c388faf48fc1bd971d0f8354640f4454b8de6152a3cfc2ab0fa60e243cb864d18e11e5e883978d1fe91cc651a88811e191a063e987d10f9a0edc3fb837b0f760e4cb018ef90b7a4c442df83df0ea61a9cbd697ff1aa63cfc1aa85f503ca27f410c8785257e25e443b87d71bc61e5a326ce770ba61a1a1bdc3d3052a1cc41b5837a8b57328ca4c8c9e8acb60b4647437b87a60a5410c87850fee07cc3dd8f3313aa0ecc1ef85c90f9617b418887550aee3cfc3799841298225dc0f48935111e225409894ad25ae085c1bd91c10c990dee3438379183900fe03582ab007e0decba082190f0a1fdc18f83d10132489423283b3075e17a414186a90d660f7c28080b50ac9167e856819f03563b622b2c5770de661044bc887d05da152e2b28e4705e6152a2b2ccaf0aca32e201fc2ab007e01aa2a0cf0b27ca43fa299c1eb094b48fc79f42318bee534419b403f84620dec3fb84a5007e1b642e4852114065d74957951919b112963fb823106f627542e4803f84321ebc43f8577007e129429f93630c8a4fa44bb8c1517b61a444c344a597c2306c6578541195900fe3438be31972307401f8cb684631fdc37f837b0f76086425283070b3e15dc29982308b3f1bfc36c85c90a425cec93e95192ad514ce10c86f3245a152c2998caf0acb191464245338712167c1798c1517b631f41bf85cf22e508c618387850f5e0e243438be319722d1c6548c1d291a273c189876d078a391c4bb897525fa08c471291730aca251a252c2190fee1bfc302837b07a60a5436d92e724fe1294b268577042e1bfc30286db24fe123497387f706f61bcc52085ab0c9a4fa4299888a8c9b4fa45f08c1b19360c4c3b6989e8b572f8c65c8c1d139e194497e93b72e0e19322cfc2f30f62026c69a8f090f3e173c1e28be08aef2e6c5cb8b8f1722397c5c4454b96a22d143228b3e855701ac18583f3288e152ca0a82ab089b1a046128cc9169e2e6416cc6591f0d0aae03582d906160fcc2a595f10ea21e0c3a2944713da1eb4a0a87f50aee0aac5988b97171e2ddc5ca83cb11de196431c87670a7e25a4a42891513610aaea0a87f50e021eec155859f093214846ed844d0d6a10f494a86b70daa0edc0eb87c52bce4ffa2cfc6ef0bfa2d543b387bf12d624a448e85ab169a167c64245ab8cb249044558b3a8557331c5a586bb0dd20f2c179828511de23fc70c883912d632fc328850710ee0aacc62821719065b846ed45779972233c65b86590dc6391c70c454b86160b6403595f10eaa0fcc71e444d8a42376c0898f48861701ac16c85770b5602643fc97410ee60c2c2268ef919a232c45a78c871976026c2e788031e41113666887850a950c2e3b986fb0a4e1264367823f1f1222942a88453089a10dc52b96bb0615152e1ef97410ee632c45cc8b4f0de6152c65d85cf0a7e1f9c4bb897511ea4b7c9ce8c87047e10f46148ca48a97149c73a96032a3e1c6cbd5854d0a962dfcb838ca526fa321cb76859b0136330c21185e51e451e7e04d849310e51dce37d951926ee48b22d5c06b05b215dc10c97410b561dcc68c8b8e8ee71e143798d19168a306c3b394048b571fe4ba08785063e02643f0877316622e443b383cb2c06547c2d58b8d17121d4c4c7878d17251dce3798773119e30745a383ed0d9235923b9d6031df21e7c39183df30791d0e95f882c8b6f1db490c45778aee0b6403587430ff216dc1c487af19622fac6128cbb17320dfc29f85cf25e639444c389768e8715dc668468797c60dfc60e430b8a0249fc185459f850a34a22bbc59f05b201ac3fc82190aee1a1c68c8be08d0f1dcca2683970ffd16de2938e751eea2dfc1ee87308aef15dc3b387e10b5716ac34383df1df216da2d5d6030e862e4465b86030dde16ac65a46878f821bac34386c90d8e31fc7ba8b3e8f832e54610891b19051d0e37d93771f124b9ca8c459f80d60b642cf82190ece1d0c3e087ff0f851d0e37f860525ce306c5c78be11ee631f22cfc7f9043234642bb874307ba1cfc2cf896324163f1441747438dfe18147ba92e70b6f1d0c2db882fa91a2dea2dbcb910b6e52da416cc2325e62e5a3ffc9630a67482c60d92f3171d117e1e48bec85b301ac29982d90ffe32c43fa8ccd07e6511ca0a8cc90cb227b41f994470fea32ec1839395105a173421f919b08be4632416c65917662d6c455893f124e490461947ff85b214cc03589ed197632c43fa8ccd07e6511c29f87b117d633242fe86591312309237ac6e70cb2299a16cc53300d60fcc41687ff282a0fcca2382d90fea0fcca23882f169a32545cb85cd0de91ffe0358533105a0fcca2387ff05b30e8c6468767314a25ac48e86bb171e32b431c82d91c851ffe3fa853f11ae23943ff880b12da51345f448e58fea1eb41f9944719f6) (ReplayFast.packedGroup 6 0x4964a0980b3093e0ed425684d50ebe4a4c268863d07122af447291ad217646dc7c78475131d04fe027970708f21024707929f086e3104336813e867f0cfc2f7803f0f6a48fc44081e90b1e1e740fe47b5867e17bc0528347066e31c407a887f0f6a5bbc29083890f2e239647286868f6b31c419b81ed07121e5c34382190ba639dcbfc8911016508966128c1518324acc60f413f844a04fa2dbd117033a3c7a19fc0a50bee534419f83368aff160c2bf433f814a17dca68833f07121e5a19fc0a5007e17dca68887f13161f3463887b5068e1a1c10c85d31cee16dc48883d72a320e9419f45b7a9a20d1c0f68d5f2a32275415e40038086215442c883b0006204a274c5b709d124464ea83f691cb39dc2e9821890ff0d1c3fc45b789c6139c7ce44718b6e27348fb847123b9131e2639102808f011c02088e51f361e847cf41a7834e3b040ce8fbc834f069c0cd8ee090eb21d475a819d1f6521d60d3819b1dad1b1601980371f991a06488909287770eec4c345178a2e16de23989d2898f44843d0912682c7131c0b189d6855b4a7c15684d900ea4e1a2d5c25504a6009403980cc8a6738bc4a544c590aa216c41d88c9026e131428b906c88bb2d4c5ba845d005d12964b8910e882b443c4a690c287cb162420a42adb046350426c40a5868e1fe4156887f247e00fc0a181450f961f3c3e985e90bca272425285ed2dde21d405281ec878b311c8378c16814b0f7c3fc83f72b060a541d99293087a029410c85ab0a66115c1e283e50a9614242e98bdb24ea32021f2c3891d622fa446b893512750f166488e7713063252052d7070c624edcb5e842f014a300a156c03f10fe48fc1a387f90f961f3c3e985e90bca272425285ed2dde02c443a81ed004e0094b5b80b300ea01cc33f80b1004e10cc1ef970b0ff2025c1fb8809252610f410c82ef0b6e115c1f285d30d8a1a041568e15078a2fa22dbc1d71eb253c48e285b71906108c65f487f939212942f696ef03d114ce0eb94f1197e526466344a5868e17b43fc84a5007e14cc1a387f90f961f3c3e985e51392163c21e970713b62204c40836b2b061e0c3ce83df052a59e410c81d710fe53c495e8cbf198e32841968be68a670d1c3fc85ed07ee14ca4edc3470ff217b479f49c9868e27224ebd10502ba05847e849d388da11d48f149cf89ce3e6a4e6c46f08ee47824e4c5c90ff1271e01f88810e7e0fdc15e910b217e066c7fd49bf85a2494c10a49bbad4653aa4d9d4c1307126c6bf78f71212e263e2738f6c930f28f488649719ffe430a002d1b9218241b40028425233925867d6902703423b324aed6651bb125564dd8fc8929b067478b49479e2a43040ce910c92773edc0cf8fc8926b06a41999742924f11cc3204875877621d2488c1a31f8d20be4178ef1033e06ac76f482f9e2a43040ce882e86f70dec5a8487383e621ca119c27904652296138824c90eb28f44174703857a3bda31ec63d0e050eee1dd819f03523eea1ddd09b03463f3a1a3c7f5007e0eec911834710e9146e7ac851a868f1fcc01f879b077657c41a383d9202a220445287012e021e6c3db85e50bd2172c73a973b03ce031c26e8b5f13ea044c14984d2920329a48e643bb8fe60eec01f8b6912021bf4c14841292032f445f58be91b662f9a47fd109034e3c421ddc7f3077523be1bf8c0c91cb011c0208f8c91170dfc60a481588e620521ddc3bb247e0e241a3888b07e6079c1ec9015131617a446b8577023a400c79e8ffd09ce39da46bd0b51fda066c87f488b868e00fc3cd94470fde292c0f686a92982137419b83d90bca17a41da9293253e56142e543bb868e00fc3cd83bb07e60f64440888a914b5c7c1c48577233d222e0f494c109b92206097812d29a233a21ddc1eb068f0eec01f834710eb1e6caf88412877700fc1a3879b2be20eea1a3c87507e60d1c209487d9412396c5b648758fe600fc3cd87ef0d52511c1c4834719ba17b42fa85f316d221d40f08413076a0ec495c809d00aa354cb678de31ced21d601f879b0fde1aa42c884130ec20ed21a3c34707e60eee3f9838907b2405466e85ed10e90d1e3f983bb071200fc3cd87ef0d461a9c3548699288e1edc2f685f50be6080443e923f03c2142c1da83b104aa1d343b09293253e36a4314970911020d1c03d845b004e3fe42bb96ce868f0c3473c809d0a8e0d1a440c11d03ae407243ec79b0be616443b08e3c8a8f2e745dd850917510eee3f98389007e1e6ca2383bb07b217b42f98547247e21d68cf971f0aed151e2c7854708fe473cc06919e90e70a5436d82d31fca1ad202cc0f300b2134a41cc1a1200120be89187d3221908261049848905b068480b44b5896a3122401c12d0a9a48aa01fc7e7007d1ffe62a906f18491b864018cd08b6f1b845a143bb879229541dd8a4d182616dc62847e78fe60aaa3ebce471971148e29186fb052a4b9c2a882bf315d1e7e1f68c1c8e7f40545ea83c317d5117e22f8cd085df0bbc63f46c5966a2d345a1927516910ab624a87af0dc261244858877055a33043628b96855b0ab468d46e1a5f6328c5ef8b8d10ea327a326c53f0a76326a2bbcbdf06fe3062177cb4717c60bbc64e454b991e142463f437b96760fb4598403f80d60aac01f857706f61cfc3fb864d0bda08041bd82190aca1e7c2a586e08f3f489466e874d1aa6))) (q (ReplayFast.packedGroup 6 0x1b44b7794c1261639b424c8e6f0df64adcb9540a381ea028a119c4db003a029401f8563071218342f985f503fe08cc025923f03c2078ca67863d078e19e2119d583007e163c02785410eaa1e7471e83b304aa079435486b3052a3b1428083c704664a7c09787b48c1b00fc545898b247e22040f48755249654622a0c59109ee1d845b745138a2642ea26dc3d90e7e00741a383f7099f0af48de44cba33e42ec0d28f0e898755ac26d8b0507690f962a097110985007626585c70039038e2a2858f07ca164200ec4cb007e484425484a7244600740528705036a133c0258145247e00bc2f685e50d1e0e2426e8dd30ede25640b183dd07b239dc14f850b09ce079c0718ea6899f48442a285e50bd2163c2c889351da90f963ce8972842b079c8484047808e0f947764047833e06ac76d401d808e029401f801d2dde133c3e983dd058a0ae41ec85ed0bca17a40f481ed028a0e9430685951bd2129c2548ed5005e08546eb987b0f3a578a306c4cf0fa6011c2e5458ba20a42e40cd8ff2899f011cb77801d068e17b40f684cb187e0fda265c047014a1fdc2e544c7927606a4ba144c591fe3fda261c95521fd0ab62bb88e50c19011e02385ed0bca130c05287250aa21fdc01f95d70e220d1c1c482ad247e13744ac8dd307ba0f6497388e4855b02941c487250aa21fdc01f95d70e221b3c1a381e90b1e13141ee83d925ce0ab43ce88810d49131601f858f08fe07ac72284ad0ac606d426e8881025a04bc3a7879d005600a407e807702a2116c9df867b09c2608c4e583f70c4a0a541e38415098a07ec43a90e9006a3ce4b73910c898717942f680a50fee011c26184cf014a1c443678347007e131c0258145099602241ee833f014e2a7a265c03f068e02943678711098e48fc1c495d710d2132c46b85770c1a239411f877325ce162c4e344cb8e7e21f41e344c783d207ac024808b2a3203a41fb887d24fe53046d8860916e90f960d29094808f17b41f280a50d9e011c3fb852d067a3b1437b8945247e290441b84dc808f132c0528e6f0d9e1cb4a6086490dee133c1f284ad0e0a06d42f281e910a211c4abc8a410dda34847a28163008e204c42c88df0a3e07ec26343e58bda00fcaeb894b247e0294737834707120f94352c95911ca374a1f2c347014a1fdc19e86a30d4a17944a5923f007e0e240b18ddf0a5a3b140a2804b1cde12b438281b5099e53044d9847103da1b141ee82c5074a029cbe08215005e2d4c3c083e48d8b19241dd86c518ba26c2362c3c7053e31746f286c4929717a42f680a5007e5d5c4a2c0a50d9e39bc01f81e929820ab42f2858e90fb1eec43e95fa926b1e7423f897290ff3c14857819d21f121f6b2280188d8b21f434086c5264121f687b8fcb00664c8243ad0e521da0964873485f8d561272428d23f03d1029601f80a5032e02941a385c70ff120e627393508fa321d4774433f85720b2c35a40a5867e337405247cd8a920c9c08a47b5a002467c921887c8cf3467c8c08267141240048c08f952392471c019815f01ce010440a463d875e367419844f78e8a1d2c2c844d181b6139ca8042139e3220e486240a5814a084c19f83470ff2145401f85f30bea0e2427b94eb0b1e078427e863d09a113de0528213067e0d1c3fc8515007e17cc2fa84f70cea19e42bb845d25d2115c9f6858f2b1a13f233cc3890426029426844f78712145401f84f7292e19e42bb87b48cf314540eb83d689ef0e2422e857709a3467c7fa81a3217511761c491a711ca406c33c91fe8183137c56d80c087af4074900855723cd084e19f85f3007e084c2c7804f068e1fe43e880890bea02941c484d10896344412b83d72d9e13dc15c81f307a65afc22e44f7ad9e13840da951912210f5e19f85f3007e084c2c784d108ae0d1c3fc87d10f9a17d405282190aee13dcbaf82272d7a5c1c33a8f2508e20f5c1e9845d03ca0af4754445d87ee07ba1ebc03f0b1e115c22884e1009e10f41eb885103ca031c285845c90a306d40f78ba507be21fc4a2811d1eda3efa27bc03f067e15dc26885f30426163c027808910a25464b7784f909ee217a428c33f0d0e14ec1a382190ff208042f981f103de21441e983f690a300fc0f783df012e163c22b843d076e02cc501841710a221fe5f393411d61214608e88511b1d144e8178f652162002c85444d1836a00fc2b180a5067e17d42f981ff04020d1c3fc87cd0fa2084c2c7838906430c8483191ad21763fd48d780430cde2544082803308e6144c41d91a7253e53ac70796bb04ae49948b84321868e1a1c10c8e7711ca08242bb4213807e0cfc1a387f90f9a02242f985f5014a012c0f081e309a213f427f858b0b12084c754887f07ae0c841d4937d16e9084e025833f0bea078426884fd007e112c688825709c20e242f980a5036a084c488d1ad21763fd48d78f8f0066057c239804101b64d12109c03f067e02242fa81e109a213fc1a387f90f9a13f42c4845703c605140528687068e0e243fc8911058a0afc1e98213057a02748658d61030e2d9a488c321060e095404e844988922dda268c389014a0d1c26884d59aa62394b6744d1868e029419f87f903c61354268887f87a60af23dac1d7236d18f673b88e519d913561c491d711ca468a268c33f007e078c0f083470ff21f4404482010be617d405281b507ae) (q (ReplayFast.packedGroup 6 0x244447f8015006e1a8c3af87570c0a181c3a484e1276a5ca4208807b049e21d440296e511b620ec6f38da11d1e53e446141238eba1d442c886050c0e09aa079c75d0ea21d7c3a488e710e1017e3af805f25a60afc1ee87b51281017e3a8875d0ebe1d24091894111ce172c256875f0d461ab434d8b2b076a03cc382872d0fea21a414f82c51102121c3af87490eba1d44473891105f223fc00a803709fe52c49808d5d0b1a017c0ad88e31522147c19740f38d5a1d7c1da891105f223fc00a80370c06181430486750ff20fcc12a95931e8a357402f88e308522aec07983251bed10a600a8417065e22fc46b84e70a2d048e30484290d461a6c4a081232b6e1cb2091d42f0ea21a8c30186050cea1fe430b87ef29ea01ec1c4832b0246121e0f39592824718143018675285e244417c88ff002a00dc20b87510eba181c27f8d5d08b6203c2c696491af220c4c43848701fa048c6e249418ebe1d743a886050c0e04542c8805704d707a42c984ff08c2248457b425f928209ac12f8e109283394c12e8e228473180c30482c506ae08e20adc015006e37cc71c965102b605846be40098aae002249dc9c1140d24de00a86032cd924d6356875f0d360d8c1678ae4922300046f380e71ba923964908a3891770d7c45d46538b8a5a42324ce5d1cd2194c6bf40f38c920be447f8015006e03cc98388e5149122064408dfb04c237f243ec93710f923fe00a846d08de3a3a17cc2f91c7503ce00a80370c9203cc6ae82f9260d239600a84172851235e6f996811b15048e2ab8122917f35546ad819b1aa102de303860509fe118405b8c8c911737cc4a08dca910337ec71348719a4607cc2e540b7816e21c46b5487d9bd605646c94875808a010c6ca4429858a10a2434c75f0c06182429e8e4a90a33d048968dad034635ca41bd66512ba5a1c697482d9b8e35240d08d88853b0074101401980320a72175cbaf05d5007e00f80630251146626c85190e590efe1df83cb15dd1ed671094f506c10946520825104991e9e01481288e3b003417d47158e122bfa218c3db08620a420bdc17d02f6313233dc67b15bd1bb6a618e348d8b290412893ec8d4b0674780468f9e5a20b486d456995be15a4575468387da2b7a340ceeb15fd19ee33d836f06da3b2c810819d206919ee31e83711dfe43bc0ce90a68b3f167c7814047808e5e9233ccad906fe2b7a31ed03d1d9e0674814461d8f161e14574460fad1634bc6ec81ad1ae5110e2338443280e1472306c18715f1148e74e819b117d00fe01f912889b7457416f8f8e833f136c340819f03523ed226dd75121ed105620a8df90356067c77044d5a502116a267d6371bed131e59683b489831e14ae187a685670acc8d044ab8f0a08621a3c4c711ad0c064458bda856744240d48ff685630fb45c642ad852a504a118cbeb06fe30920d3c1a70c3903ce38e8dd4811328747ec4055a296461c1528f1e807f0674796401d87120074118803f0112065c052872b068e0154079804b028648fc0f081e31aa65b3c3fb88e509fa112c2288e7306060cc415e83c71ded03ce02a801d046217cc01f8089032e02943958715068e163c02787f703fe33746a996cf11ca15dcc13844b00b639cc18183c71411015600e8231007e02240cb80a50e420d1c07981e30fee01541568773078e467c4728e651cce1a0a156d4cf0e7e133a079c03f014a0074044823119ba17cc07b8197068e1fdc0ff805501e60f1c73182b081e7163c02782b306020c0c07983b11c1e112c39f82ad233d0ac639083c71cc21a0a079c58f009e0c0407983f684630224052801d0e5608c401f8089032e00740528347095648fc638898b0f2e10ac15f924d11c902262f6808881e76304ad9854081131304052801d0e421c541a3803f01e613746e98f3f1a4e256404483dd07b239f42f284d5009605140a18e73089e0ac40f68e3d0c1e44ea158c2b105760e9492989bf1b3234fc47244d583d2163c6ba913a81e700740528347007e12ac025814301e607b4a6095192dde0c0c225823e81e71304052801d0e421c543fb80f30f76016402a886881e70d1c1fb405981e60162255c1eb095607a2260c03f068e029400e923f03d607a4a68858f0e421c549aa83f711021d4489d96bf052a5d3409744aba9825464b77852307ed11762398475236510d601b80352299016602c9712803b02943fb801c81831304255401d803a00fc0cb80c086433acc6e190628467467c8c08f951e3208561338434827f04fc0b08bfc827f441c0ae8fd2818300740528347007e06d426d823307ba1b441c482150be617d40ff82010642012c0a2923f03c2078c71e850b0e9a183c94984d507ba0b140608e910712378422e8577236a46b4ba989108183029c09f80c08643085410081ff0bea17cc052838909b608cc1ee82950da200741a3803f0b1e337419082d11aa65b3c21788e50df641a2190c03f09b6029411983dd042a17cc2fa81ff040233743e6858f009e1b4416283210df6183c22590691c7a353c0f28d990a010c8611983dd007e007410a85f309ee02942fa81ff040233742c783890da2158c0da8320842b02941c4823307ba1b4426d801d068e00fc306804b028a48fc638879711ca149c30785f71c7a54f410a460d814a0e2400e8347007e07a43068c392e3a239429382308c1b) (ReplayFast.packedGroup 6 0x5f141618c3f03e50b0e2e582c30b2e0f62161c001076e11fc3cd85cb0a8a194447e8a6b1496488c4b983df12fe1d9453d87c3058625a41678c2285871af43df896b123a5e7453640d18b96075c3fc97c501a230fc1fa8a4a81a3172c2cb8001076e11fc3cd85cb0a8a19442d48a4b2446170c4b983df12fe12a43b280d10586308c1678969296e3332167c37717d10b0e1c482c3160230945cc8c97194a2fac05e811d06fe3cea161c5630d7618444b58969123a2454161979d1cee1e943c593c4858730541bb8bda85534b1cbce426b89ba097eb7781ba849f151c5698395159908e65918b2f16360e545844225839238020ddc225037607540e481dd1eb506ee11281bb214207447bd4225844a08e42fc9098847306f40e38f62844b06ec88c41f5ae822ac20ebc65103ae05e20f9ca6f14b2046453241d78b9607cc0eb84dd1d7653b4a7b80b3286656ea0ebc1f303ae1fe42e583db286619d4bc987990dfa000404c87b902462464473838f0b723bea0f9c1d707b21fe42e584dd03e60d1c05b867883e700043dc967b2dd259dc05980ad093a5e4c9e786d7011a616a0ebc5cb03ae30fc00083cf076e0c7c04c83930ff219443dc8bf516fe0c1c3f68e810b721ad436f861f06c20df4a7680b31ba61dbc1aa93950c221d9c4b489150f4a1e243c58c1a83af172c61f87f90ca2172c1ee838917ea07cc0eb87ed094602dc95b81a712b215dc112837f0b362f820f9c3890726075c05b8dd312b2245c1aa8e770a12176c63e41d787122bd433c858b02b7166c57b414f8de64af49798a5e82472df45e983d88243177c2ee8a8e822b2c4c2848b0a81f7491c52c40f396020f2456c40c185865c2a05bd6ef0b260534bd7814e810f1bcc17e406d8e5203ea02fc1bd1d7d00de04780c08043045c26e4017859a0aa200ac68b0b5d00260ac860a800717342be40018012005420b86ab0d36181430380211d46017c000840f261614b426a80b68003005400080090006352401b80170012371c25781a51cc2509cb30403780123a6c00080151b12155c08a8017896617d4749400380022d5c00180168043002400a841700be0084207803680bf17cc00040378c0a180c33a87050012005474d846f000635240108e930966038428f88df11ba4ce401b97050106371a01bc0090c0a180c33a80031a92005474d846f000200dc02f957f19ba042c6e38da5034a45f4730942706ae39341318e0880bf002441640218bea0002001c01500123a6c23787f700022d5c6c493111b8e155c080800303464e7c54d8aa31a321fd410c400380125bbc6b480411d3600045ab8d8902be0054a64829f08de1c1401b8e6108560b1471b80871c120984990400180021fdc00185ef0ea21d740798016800700040048015082e103c30286030fee19d47498ea11d46000c2598d492dde35a427f84e71162180c3028cf70cb233e2000c05f0bde0002001c6050c063394673865519d500060048015082e103c02f86050c0e37bc749800102423a8c750806d240e11f4010845b0ac6369427084ff02aa070c00181f52dde58e2001c155002a11b4000885b00062324333851c80db002475086ab1d46005474986a30d363a1c27d840109c601b4382872d088618d49c58e1e80db002474984e31d46005420b840f0b32180c302806d02463394684842319ae33da091c0150802180c221865519f1048600a80091d2611b400080370c061814a058675091638dc38287f52db6198c10c8e4d04ae09cc75081611c3e01144be85df26a10456301860519b5017e02f87f504320024355875d022a149c2e08ea11042159208ac0090bed03ce05b98cd05c102de0048ea10c0a180c33a8ea31d361d443ae858d1d0e15ac3d4405f80121814301867502463a8a00bc6050c0619d400480151d363a8c6c48557002d00262f485e50011005e30186051a120452004c5ed0012172402f87f70fa602dcb4c80170c0a180c33a883715763a7c6fb8ea51b56373c2b7956c816f183c49b405f8b8e17240f98015082e1a8c3af869b0c1221c4b8580b300ea01cc331917b0e5a1f4c4048851126a192202bc1e128bd00262f680f300125a64004805f11fe005401b87510eba1ab43af87570c061a6c30286090e92005c43e859100ae02dc1e694e32d2a0d74941887504be201441d812f025a01e407e84111242188c44596d91b46365c3d08daa816f017c02b86ad0d360b3c10b80b70c06181453b8a7b1cfe29d205bc6ad0eba1d442c8875f076601ac3af87490eba1d4447386a30c061a6c30280b70e5a075c26740b78eba1d442c886a30d56180c30286070cea5ca43fa84fb12420864a9580b680af1d743a885910ebe1d2447386ad0766181430395190e7a13fc0f4846112422b0c51c8b1f15da0efc0c38db88013017c3a8875d0ebe180c304874900ae214447385cb095a0024a718363261e38fa004c85111fe005420b86a30ebe1a6c3a4891102420d7c0ad872d1ba200220adc75f1175048648888ff002a1a8c34d942f2b6e1cb4090800995763a7c6fb8d8d0012373a08ac6030c0a343202bc05f0ea21d743af86050c0e214408a80570e7a164427f81e908c22392091c6030c0a075a02fc05f01e71544355875d0b86172a02fc05f01e653fcb4c812281e75a6411c942701e6048ca6084ad0eba1d442c8887d1102))))) (q (q (q (ReplayFast.packedGroup 6 0xf963688c9919a232243b393af091e25ac65985db07ca0edc22f920d28660a5465393a119890f9666883bf2e820f9214bc5cb1ba60efcba080ca838b06bc0e28b0304be09a65798b010ab62bda0e2c1af0b960a5c2008269038910061db8c3f07810a5eb7780b10166164c0118071029109a614b85df19aa374c3308977022e32c42358ca4838b32646538cb304d2176c2cd96ef038a44aa14bcb4118f23234645809b049f17741274269993232246538b511966166c04d85db1e5d06be000801b0b961ee414b81af0036172c6f496ef04d20f6c0ad841484d3000437d84a30f722dfc35a86cd15ea2c045788af70f1a2bea0adc15b15e9097e55f83cb1601093e2cd8f2e835f000400d85cb0f720a5ca8f8de92dde1c6c0d7824f07b60f04125c24b04bd093e000951f0a9a1bec25184e10f721c145bf8c3f0d6a0edc1ee87210e3211c41278785081d093e7228dd32d320d5c0948211114e255c6a6815104d24d447469124835f10f46688c890ece06bc9d7896911ea10f420081bd039e28ac1274411968a0f2c658440f8bba326c658948712c6482c9ec8b8e835f1d9c9d7896d109e25a447a8ca716a232cc200809b0f1214e42cd857b079606ba200cca7185232ca1f2cca7191232cc5f6811d1f4e1f221dfc0b71ba658941fd8bd887772c942e78b28807700ec6bb431b87860c6a1c5c7870cb223c49ff437987160bf2192c767314a25a448a87ad0dc619642b3863885fb1e1c11542f98002306c6568799288e23f41ef837717c10ace579940f15f909ae0bd8dcc84bf0c6417c424f9d924104259903e847329cc535864514e105e60bc8aa90ba22aca0bcc5d70bba2a9201dc5d70bba32a200dc01b14f2006c01d85cb2d32045c3fc8a7b09121f6c4b488e914de5ddc538401b8076006c2079699022e172c6678489199a2c1c4b488e919465ddc65740cbad3204bc096807100461534a8f80cb0b25006e01d96990b96006c0eb817900d508ae3719878803700ecb4c85cb003605e624487f88037006c01d822b1602172c3dc81790ff103060608f77038e070c7a9422b803600ec3fc81170b961ee40bc80d112d223a457a81a7aeee2bda0bcc0012d32164cac982c30fd6100403b80bb025d0306844912a814b184417e98a480b362943b88c9a808f0f7c5fa403b807629e401d80470036172c02c81d703e5016600087f90132172c0f9831f19ea08e402c4047807629e401d804703e5022608c8a58808f00ec3fc8a7b0fb625a444a85cb13da28c402384890262291c5288a5906fe0c4c3c583eb06f1011e02385ca80b3511cb2c8178808f1fe44f68bf507be28c45378a5114b208ac538403d8b36406201dc03b0b9600f40eb8e98807b172c01d801b007a011c5fa8e98808f2bfc3fc85cb0fd6011c74c839306aa374a023c5cb064a151405b403d8b96007457f803d04be0e2475884c5049e0f9201ec7f90fda1fac1c48eb112b2172c01e83d9068d00f61c9803d06aa0aca01ec3dd074a030201dc5cb0076075c05285cb00d6165c3fc403b8b961fe401d85970b961fe401d8a4b0b96006c3fc803b0f721fb401e83d900b100f600087f90fda1e6c2e5854524222df461f869f0eb60f743c080c1077e18b201dc01b034e0eec02387f9288e172c5e9803b016e09ac04483db28b622f201dcafd0cb2146c04496ef165610aca7680ad004a2294563803b0a4600f2023c01b034e0eec3fc87ed0fd6000404c85cb0f7201645e988e707b616e40608e7d008d0eee3fc85cb0f720f641dd838904d619e41a343bb8fda01620d3c5cb0036069c5fa823980020c7c04c87f90f721fb43f58b7f0ec616e451586b52e8230fc35b86df076e05fc317822f08022bf432c8238834f172c00d83890ff22fd45be8c3f0fda1fac1ee80c1033f069c04487a112b1030600087b9067e0b142dc97c1170d016628d83bb09ba016438480c1033d103e3ec87f88803255c2c9968d114e2ae445443cd8786314a1dfcf4f008f245c0238088864b24342e142e1a372139c7c94059800213741dd851b00b21c240cf424f93c60d520d8c0b71ba5038e2ab81b081a362943b88af4808f1c243b7401b8b96194400d80d1008e05e2068d6990b1e11fc07140478036172c3dc87f9008e026417083252866093c38084a30fce14047b480d12a3e1d4ca4140d18b965a64328800107261ee461f8b7f076e1ad435b8239114e4e54a5b8969122a0efc1aa8c2301a204cc1d143bf865e4a9c1acc7c116850cbe2208b44847308e4775832f296e2c02197c96b12d2247448a870d0dd22b449538ad2849f172c12781d70271093e2e580470ca20456b4c824f07b60f044a382f9022a0c6675e81bd0386409a08ac239022a52dc4b4891515ea4a9c18c4325800219d4bc9879906a5093e0008bd301325a643dc97332e8230fc18387eb076e0d4c03880cf0b2608e4775887f022a3864374824e808f0004b4c87b9025e04b400e8a9d00f201dc03880290046153433e80ad152a547c3cc938506b2164c6ee886f07ba19e402342fd87860e7a17cd0c72fde067478d42e19a4650cc30097930ca5017e5ec805f1c023a1481442c397b2380474281c90c7903468188ed3033a411a00dc5cb01a2075c16181f3014a006c3fc42cf89520514b5742c38b96075c328806b02f1075e4f687f881a3172c0eb80d10ff2) (q (ReplayFast.packedGroup 6 0x5afc93684d9053201cc03892af049a1e64b6b862106a6374a0a7d41b0872327a071c17d1b0e242447a8c172966322a05dc80b12da029204fc005013e02ec2e28cba8177027c10c80bb000a1e143fc8c2501c651cc11f8cc9087a4dfc5cc983725e5038e071897525be3294c248c9681c7325c612879126bd027e10c80050b8a038c0a780050b8a0864071809f03361e142e28c8f15f21bc400e8401257a25d440394b72e82233a0cdcc8f0bbe19841e488cf2e822f8a071c219013e038c3c283c51cd6500c1e18c4881c706c43b380e3003a066c4ba92df100e256c0cf85d326d6512a0cfd7411681066e3c2935f182e4bcc5c540e381c625d4403944d296e2b64ba0825e81c71e149af8af2813f086405d80050b8a1fe404f8785029e000437d947325ce233ca5b896324161004071409f81761fe410c8005013e25dc4ba88e9100e506ca268767296e0edc1e1819b17aa0f0462798b70e4e516a0cdc001100e256c37d86cf09321eec97386b50ee62d0c01c853b140a105c0d1855e813f51cc3fc87850336000411f844b1cda1bec367849928e61eec97386b52cd21dcc14c829b007200bc193819f003a14ac04f419f800239b436784990df61eec35a829b053200bc19392e70ee600e420b87670f0a06c49bb84e1117249b4a00825f157e067c28c94ed0a7652dc36493fb12d20fc4474979506c1027e04c8c11024a19cc04f807c81cf039c69b4297b14a51344ad8bff2e822d820a7c14f189a395464e4229969a5d045f441d7992a51cc66341c581320c7c263414f8786313208ac17d0e71032e32c8cd705fa5cf438580e7065102ee00285c506161fe405d80cb19761c142568115163a1e144d489a7164a0eec29d859b0ed63bbc3a391f52256254c344411582fa32c4c3b86f31731032e38280cb15f232a43b38785095a17744f989f7193a166c8fa912b022a25a44b18915241633543444115a83652dca268cb5076e0c6c46793e117c5032e0d88d1915ed02ee1858b03196633443b380cb12c6241465e85d10175032e4ad94b716a24834ba0845e817f0bcc17640bb82fa52046c38d04803721e492340058036105c00280bf0b965c1cbe28a7b0fea02ec419896b12d2234c47481151f0a032a08aca0b14e102fe00280bf04d1032e53f8aa113022a3205fc01b2e0e172c00280bf01964ef42c78115187e16540eb81452d82103c2548e2d038a00bc242822907b9045653d85cb2e0e1fe438d8a6f187e0edc1599486819702fc2e580050036105c5fa8c3f07be0edc523814f12ee25d447488070e462a9c5058aa2817f001453e40bb8d761b1c54440b78de608e2059ca3f0bae2ab2002c01b0166172cb8397c5000a27b403540058166172c00d97072f8a103c2198075090a02fc00280b701960f6439f9677068e146c3d084a4816f0f6c29740058b9602fc2078433090a01ec03c80752d821fd43db9699008e349409480bb0656032c2a687eb07b60f04187951f016e53dc2cf80050e2a045205fd7070b96103c2198485084e01ec03c96c10f6e2df461f8b7f17ea53dc0a687eb0fda094c05d829707ba4adc05f84a90b723b7214bc00111fa0d842dc86268177000405d8046816f02dc0dd8939058503ce71096828167006c2e5970701e602cc00e830b0b1e05143ff81c58b2a5b04207869f114102ce0598b0101e7172c00d9707059e03cc00e830b1886163c9499699043207141db83c128fe0a5a167c01b2e0e172c079801d0616075c2ca858f2d82103c36682ce81e702cc58180f3296e258c9058adf25e62b2a200c79f1721092e04d8d12833f61049758ace8293202426e40cb88165b02059c001003606d43fc85cb2d821b34207843300ea01e403d848501665d8c0658391033e5bbc056849d0b26008c2e18545029102ce20784010166092c1ee877f06ae0d340cf440f804e00b42538a94807706d401d8cbd0ba232ca1f2c5df191d011e096812f005601e4219401b808e1fd400d43bf82f60e7e3068aea808f011c53d8a7d14d629643b3891b148d0ace4b1920b146229b43c2986484d329948378a58835f2a0c2eb8a32808f006c023801d0616172c62181af043209a41e094330ffe0a5e1e18c51181a293c6274269808e0c2c00d85cb003a310c0d782190ffe0716255872312c6482c0cd41af80020c2c2a2801d01322fd461f88fd07be0edc3c181af296e258c90580e3043106be10c8c2519922e646c086510caa61ac661419ba7fa038e97598411729011e02380e30b9503ce079825e81c7066c071856c83370f0c10c80e3073e3114606891b1701038e1db8c3e808f038c58085cb01c606bc00d94b712c6482c4b58929123e2c0c3c28af115ea066c57986f1257a011c6c1419b80021e143dc84e109461bec6f4871b056610f437593c70c6e09a457d40e3835e08642e581c5190e32943c29223192e038c2ef86f1091e61944bc897511b221340cd912b223a449425981b38aae06ca0cdc19b037213b421e858f2d32374cb778f4281c71e146528c970bbe61944ba884d21b2434486e84b301c509a632886cd116a1cb20e2c1af0b961c8c4b1920b04321e149ec986524462e2a0d8c5d70f0a1d9c90b8906835f06bc0e281b1160609a4079cf1d2e8203ca0d8c01b035e07141f282970362177c64641b18b960efcba080cb03610a5e05b85dd052d) (ReplayFast.packedGroup 6 0x25ec9238c14807b00142e485c704321f2c3e785e90fa60abc57c8cb9193a011c14a974117c60dac08e803d1952093c17b831b0896115c65a92fd2e0e1284400424f991e152c2ef9012807b177401e4047ab062d1c04d824f008e0bba127cc9d19722be4558824f19520c742c7970705da2844225845725fa12844ab42ed991e152c2ef8f2a855f1f4c3e787cb055e0bb217bca1106350abe14a849305ee2bfc57a86e501964fa45798af72e820dac18d844b2e0e115c50882af117a128404b8a2c86370a5417cd2930765011eb3c96b7008e009c05884dc85db0be457f8af5157e0bb4065809b1aee2bcc157858f25260c6a157caf515fe115c50888bd055e2bea18ec31f0637517c0a442f989260bde2eb817d0b660bd6405897b2922259461142ed8dca187496c40058bd20012175ca7b14b229dc6d98a78859f2bf456f82451595028e5368a71083629da000c00101450b0e000857e856f000419f42b380023d7a14bc001099909060008e948033000400c423f800212fa116c0010f2508ae00097128453000415b4209800234020efc0011109075e000875a828300040a041b380020c720d8c0010bc1069e00097ac833f00044d7419b800223f20c3c0012da9061600084f4830700041a9418180025afa0a7c0010e2d049e0008588821f0004aca41078002566a079c00124d9039e000812681c7000493f40d180021ad202cc0010ec500e657892e315e50016002805900721714539403980b229ec02c803903e501be3c386f4807301bc02c8005007203441f9944714de0cec5368a770d761f6c3c38a1912d624a448e86f481a31fd4518876701a20cec53686bb0baa2862068ca8d1542175435d87db2be625ac29b853f11b22a64c088a47087a34b201cc0010f6213843808ddb09324b9c21e811301c628c41f9982925ea511c3aa92af304600e435b83ad10660f744b58969065624744748a6f0a76345419d80d114ed038e3b38a6f067629643ed896b12da23e43c58929314608ac53880f314ed01be02c806f14f5032e2e9820880df0164134800500b201bc537853b0ff2032c53685d32841032e000873b09321bec9608a7128e21dc453b8a430d924bb405dcac514b1029639d8a7080df29f402cc0050b8a0164037809f89723132037c059013e00142e2806f07e6511c00e9415183a1fd45a38cb719720b645c8406f80b200142e28cbb00b2027c00285c5183a2be400085c50fea1d9c14b8969122a223c474896b12521edc64e8cb930062f8c04c831f00de32a43cd8b2d17220fac9208cb70dfa040c2698b47079e08b4b04406f94164a9c20b86512f7a4bf202cc09f00b201bc2b68b01003a0fcca0a9447089901be00080590f62027c3db8005095a02ec065801d00d60cac04c87f50f3602943b8853b00de3a644b5896912c625b435d8ce3123a23a448a8905109e034414486fd288e51cc1ef8107188e2e0460689d9092a2864373976d02061e2cc688181030a2cf411680e70f564b2438587a305e20bd417b92650aaa038c3fd83b707fe0baa073c6510cba05fc62740e38dce245447486bb0ee21eac38587a30f4a1434271926512fa203c3fd9339080e02840d940d1922a1aec3b886e32e7a18e466b97b70cb2521412d80450b3a1c2c1b480e6814b3a640528963247630645c681831891032e05d80591d8e52dc5758963030e241491d8569073902ee04f80bb003a0fcc3f3879b038902f616c8b8a8177016404f80050fea2bfc068876712d625a4494888f01761e6c57a8adf1596600c9208ad915fa1bf4a2383df02065d0455f40bb81a225a448a88e90ece1fd405d81a715ee04749538a0b15b21944a378e1a8177000435d8b15017620743cc86fd288e2c341ef92e715a2040c56040bb962a2c6c57083251631016604f800500b215b400087f5199a05f46528c250a764f2c6588b9901761df42da8c97091a1c04a3992c1089902ee1f5890b121e2364494885324823324a398c970baa02f469681df087a5f2a02cc09f00b20012037c0a5079a521a02cc05900de1fd40be84ad1d321aec052896b12c624a448e890524761df405d94812d8a1a3424b80cb051251cc05fc241182d01be02c806e8177312447d8c1880df1fd40be89311d3202ec6c3405982fa01643fa806f0baa1df4071880b194625b43ed406f8fea05f403787710a76281443d8925127a038c05f8c23192a2e5c0eb878b0faa376a05fc4ad0d7662944b189050b6a1a54246868d092e032c07980bf184103ce000879b0dfa511ca3992c107be2e2c0818b40817f00046498b950e025dd41f592e7016a02fc5a540e38ee205f4c2e9481101625b4a2698a5045101be00087f51916328c60c8b8d0e0251cc9738ca105b22d0a02cc17d0b8a01bc3be880b12da1fd407180590745038e0be877d101625b40718771314a4f2c61140e399461aec281406f81c6174464680010e025dd46ed92e7082210f40da95930fea05f43d8864d18360e8c64d87670f1652dc35d8a0500de25a433b89250d2225245f082fd062232b417c84530a9e043c079832f0edd038e3fa80e3191a00040be81b50e025dd46ed92e7033610f42088b5d0e5e1f144b5896912c624a448294810b62340c29b822b05f1038e000817d036a361c071880b0e025dd44b692e7029e066e00087b72b2612646ed87010daa))) (q (ReplayFast.packedGroup 6 0x15c440d89e080c3012402783f109fa0ac4208806300c2019403389ad043e0fc4208804f009206dc110859b133d06de1588398803f012402783f109fa0ac4208898d00c601840328067082a007c18589a1133a26ac4d692cf12ea201cc528771133d007e4c682b10822012402783f109fa101c031806100ca019c61e81b7003e2684512801d0272102c70981c3282a0c341f58334836f30f44c682b108221054024804f07e213f44ce8a1f003a04e420589d1282a270c16c8b40803f10541588007187a263420883f1009e012420d89ab134a1aec21f80ed036e47b4284899b0b8a007c17c900f034643520dbc3f1009e01240db856f04e5106e61e898d05621054024804f07e213f4203806300c20194033801d0272102c7099415061a0fac4ff833487d7101c49d42b1809e012c2c7841105620fac4ce83f1009e01242f280ec87d70fc473a42b1856217cc1f543f18bea0fc220ac407140d10460da806300c2012402582030b25101e1f8806300c2080c1f887f5080e1ef44c6804f00960c2c207c5f30b1d0fc6024804b07d60fc2205c3f30271101e3fb8a0e87e3164c4cc43eb809601240f443cd8dca1c3a139c9cf23d1070e32c8a26836f013c024804b20fa139c7a840ed89d233b2062d7451d06070c0db90bc80ab1e742cc86ff25d2525cbe682730ca2122c2d283cd0a5201f43fa909109f6031407480ed0d3e1abc4e28a410c361fdc2f2874b0ec25cc402a81410d8901561fe8055076e2d645b1405589563d745a786e100a90f36a4b848b25d209cc3ce86ff2f9a4ed42d294950a521fc427d8d1f0d3e2714520874b0c610f0e3fa83c281eb007453c40af81ea02ba1e1c7f304890bae5b8837d13790a4e3fa8245848a0f3474c428b81322ebc02c40d18dba0a4c0684245848a0fac6cf83cd05d615b435d944707be091415583c3244651cc05b809f01f61ba414584bd0d2d0bae1e6856d0ece0fac35d8245062e0fc4b80922307be0bac1e183a131ba4f6a1f8c3eb048a04643f38a6e87d70914612876707d65c049118b7707be307414588b714b10fae3f38a58848b0fc41f583cd048a3122200c7e714c909161e6824518a21e645c0944707be1d9c3808a6505566154a398103005a311459e9763181d09161e68c0d0c7209145c043f1879a31521f5c3cd003a29921f4cbe106fe306a1e6c7f507990bae1758a46879b0fcc38098290fce291ca2382ea86771cfc53d873f06761cfc52843c98a42093a1dec4b30aa50eee2c1814086272f941bf8c1e802b1de429d8791062600521d6c90b12f2259a1d1d073036e444a112c59328be0892087d435298e1e6c08742ef85de161c60543a18d761d9c1e198ba873b4d2c09d437988e655ca1b4cb6514762acc2ea8a9686a715bc09d43478692016219fc40119790ca6943832886770ef453243298b0201620fac1f520c10c762728f5686371ba432c8ac924810c5600e8a5085f3267c50989a285ef38cc1f783e318ad0bbe0878d0e847309bc11c42ed8dda2542158c04b2701006e249870705064e8200ac0150035017602e830a855f1a4cb16424f800a17da11cca411031017600e846500b9071e00e8a46816f02dc5c641b983723d947d281bd1ef106e611c81b9038e437a11cd12f03a6427a112c2251faa3cdc0e98fb0844b08947a181b91f8108960e381bd1e6907d62b8856f235506ae02f93ef037506a63b395ee807700ec6bb403980722be201ec895007905ee53e8a73014b0294537405f97b2089402f40e38da2038a023c047161a173458a402f95ce4f0c01741498562306205bd2571701011e2e885d519dd00f63c5949e800b00143f98021800a1fdc01080050b8e29cc00285c70042227401e801d004200142e485c707a25d0400e830715621f5c2cf4021800a1fcc023802104d1014e328865900a5011e01080050b92171c3fb87d314fa29ac05b8047052a29e45378a5914a21b941bf8779019608e453682f9087a115c1bc8a76808f011c52340b7ae82291c5358047808e02dc3c28a7914de296452182d901962b141798a7714da603c6c240478d7a1b2c5224021800a1fcc01e801d000a172401080472e8203ea023c021000a172402380fb862a3112023c021007a007400285c90fee0f4400e830715622cfc448859e804300f401080050b920fdc0f581ed2d325bbc79f4021800a00f4023853b003a0f443fb831f092602642e487cf0bd25d040fa83b3075e00841838149105e0864255828307be167cb4c87e30b9e1dac3a1897711d21dd42af84b1125e03ec6578c37198d03ee1978e151c0a28442c74047807a001400e83d10fee0c7c2498099194e2e3465197e127d2326c60c92f312f224a49208c37194100f600287f3007a1fdc002403d800a17242e3803d01f6011c07d85c70b921f2c3e787d31b0605ec0d485d70bba177c63f8c4d197232746548c8f07d258b49b88975196a228c50892272b024a4c2c78b4717c6517ca3f41a9a142431c0d581a91dca3f04b7796990b2503ee53e85c70b921f2c3e785e916060e846448ca7197a05ecadf8d7b3032331464c8cb31422163c27e945f2b263cfa023c0fb14d500f601e80050b92011c53585c701f728c453c8a7314de175c37292a1101625ec07d404794fa00f6002803d0b8e17246448c7f0b922bc46428c7b0bae05f437294811016) (q (ReplayFast.packedGroup 6 0x40bc07c81a1022e025c19b800b001a09248178175035a084c49190a5174a035421c8951108252e4ad790e08493078c13240f98342081207bc1a1022e025c21c8827107e254407b82050d1d03de08b80970be60cda005c117012e0cdc0068ba503425b3c07b9673205e002c41380f902bb17cc347400b822e025c006833702ba354c00e81a12d9e03dcb39902f06e242a45d284392df2378c128800b04de42c20aec1a1012e045cb678337001a03dcb39902f174a10e410181770d1e03e441385f5088503e60d08371215203540208439012e045c019883f20d62544457825a81ef025c08b96cf02ba0cdc0d68213174a020406a80410872068401980f701f23fa4113820104920db4854851305be531c4468563104e109c409868f08ce1614701436d822e025c0d081ad04260924113815d174a035402084390066110c4138823102637041b6926508ce4384817868f1c0616149394443812e2e94b7c84419bc6437a1b6c15d01aa010421c81a1012e045c019883f102637044a8846704b7096c87042fb8c864382006c117012e2e941b68097022e3aa421c81ad04260cdc0d081750886080c00e832b069a429400682e3ad2642c2006c17501aa0bc41718261054a003417d85f50881110e04b833702ea035407b80f92cf63fa4195834d05c6429413082a5001a0bec220d5af18110db604b81171d5210e45d2833706da03dc1008fe905c62b2a1b6c117012e0cdc0d096cf06de40bc0b4836d2152057421c80330406007422090b104de0942220c0d50082085413382e3111a209c40984630cca353c8704439812e045c2208ba501aa10e2220c1b5022e025c0d0843f866e03ac16b820324e205a4b67902f06e2351c8544439836a06846e48117012e0cdc5d284390d1e17c46a981d91bc640bc13294c70b0a0bbcb6784fd013239da21cc117012e06845d2808100820cdc21c81b5084e107e20f902e884f045c04b833705ae5b7c0af81a1006605a41328147132246a4b67802b044e3fa413387a1084e205487093390aae3c94219953b095a555c85244398ac606d409994c7205d107e04b8117034210e45d2425b9c06158c9394249866e099c13096cf265e4292005c117012e0cdc0d085f10d1e10e40d0800b2152035404b8153022e0924420883b10525be42708a41214a0984a5c889921c211a46eb8e02849306844a882058ade437a005c08101aa045c04b81ad04260cdc0d080ff02a600cc021825b05be002cb678175087e2234413882b104a218c40988872672248c8529557054a08146f6824929ca0bec3fe841f0eee14442488446887f068421c400b801610e60ec90de885759ec10144299da23c1c7718f1f084a3c3a201ce2b08050996a7a807324e10926102803504b6011406c82650cb6220c32f886310da37b432b824884cb099406c82df0cb60bea191c32306b9109e0af803308e6556a13ac4ad162d018613a8060882b17ac002406784fa019a187ce21061d0f368d281d91f1502a60548a78810f29b404383cd084e29ec20a8a7c884f021c53d83cd14da109c21487850dce61945188f6b04d110a64ba8807118229ba213c3cd14f9106e2ef85db155110569718a72879b0a2c1e642a98d7a0aa446043cd94da021c1e68a6f0ed61af420a86fd14f629cc50c8e4f0baa29c452c8a31023260a4532441592de105467e8a76882b021c53d43cd94de29b4043876b12de1b9c35e82e914f633f49d7896b123a1c2c3288a77084e0e740038a7108b2166c23d91f2810f021c536828b0a2a0f32043c08714da1dec1e6ca752b5a29ba043c7d312de29b41db87f314fa021c2e985d914e6065c538408794fa1e1424786bd079a02a45238f13010e29921cec28b032d0d66239856f07390bce536843f14ed008601085f6847b14ec6c7421b83de07ac07580cc829308f414589d50fe6329c10d8a6f003a0e242bb8705060e0d640a483fd22dd086e19a821b193d0a8614584648437086c3f98ca684371ae43c287690cba0a843ca893f122618541798bdf04362d0a179c3d1063e27a2150cb4305e60a8200ac5d700290ef623683bc87d708641f583c9003a0fe41c485c90dca12d4209811d0f0a360c0c9938f257e22744ba880311463fbcac088ee87d70fac3a6981d013200741fe44119ae231c408b8224880f1bfc4fd43f19972175c57f43eb87a648921e4c28b2a9d015622b805487331aa435080ef01e50cd6466828b8bd217b42f2824e803f007c1454331803e0f22127c01f049d00be00f802e8043007c0104005803e0012091c01f0245071600f81c4863b007c261430d803e1502036c01f00d90c0e00f8d1085cf007c17342f9803e0c0a16cc01f1b310ac600f833084e7007c603426d803e09b2110c01f17e9087e00f8b268387007c62041b7803e30fa09cc01f0a6102f600f8bae80fb007c99d4067803e4822032c01f16a5018e00f8b2c80c3007c590404f803e2b9a025c01f00f9012602787050fe6091400e804b07e650546498049182d012e38287f3048a311c5c58c1707c2012a027d44707e60f7c38287f3048a012e64b8c471716305c18b83a080930f0c05e8b40803f007c3f98049056227c2024c04b0092013c1f884fd13c9012e0308a17082a4b3c4bc88d90092013c02583f10bb20c744c6801d0132007c27e82b1027206dc1e88221244a) (ReplayFast.packedGroup 6 0x2c545801d06ae081400481e7035a055c0828043065606d46f8810d00ba03bc2b18137019a04d403f8034808b005cb8e8df1151600240058045014206d400e81e706560d5c0d68205008604140ab810d01de01742b18137019a01fc0498091026a00d6113813d0fc23a2401a405d8816017201ac263006a20f4420883b267221549828463048214d4256955703f63bd209ec14f1c9104d60ab8371026a047eab88842821b005c00481e7035a055c082800b151600741ab8205065606d46f880e50bee01740a085630f3a04dc42185ab044e0dc4ab840a1808a005c6f8800900164e9405080e58bee1fac0a040a187fa0022022c009002e37c4b8e80a1001601140a087eb07f9028600b8a8b0012002c00e81e706ae06b4102815704c60f0c00b800b151600741ab8205006a00240f381ad020a010c1a48099036a5d7c6f8805d0ac604dc420883b01423d1c2fb8173058604a401597711d164c14ab9810c81430614036c3a707ed01162fb8399030900fe0b99540802f002400580eb02de534a004c00b2d32011400b800b00ce07040d681050b6e028401f8159023e5c740048a291dea20ec42a87a1090607ec74480e500da3d1a08fc271070d028600b8045001602841a782712ca9028600b804500ce002c6f881ad0b6e02843f0971d084a0caca6840a184de27bc1608273036100260058017008a019cb8e811f035a04140e085b7145220ec0ab804306f23d1c077800904de5582004c017008a019c0058df1035a010cb8e8157020a07042db8a29108220f499c811f0106067441d83791e8e028410280311086221c1b787e11d123e64aab800905fe12b488f8705048d02860778357102e585400e8e89053e0ad416393892d0a02841208185223612b468b411f84c6099c10288170fc1045e239884110764c141bc810d81ca3bd2033c00b01d605bc2f98203003a02641a480f900ce1d3c3ac859080cf05bc0ae80590f3a060c12a404580162a2c075816f00ae0a741958045002e08e408f404580162a2c075801704e204349389245003a0d44a7d40178016096c04c826501d605bc022945300ae0034021810500ce0d141a892710bea17cc0da806b022e158c2c78159026e56bc420883b1b4e55fcb7094fb2d2653dc015843704ae005c6a692650c263ca2033c00b04b6099402b804528a603ac2f980670279047e265800d0852069408f91bc827b05bc2c7806b0405019e02281170996002c132816f01d6019c21787a109d5019e022800b04ca096c191957e808b002c132816f01d6096c19585f306ae0d3c07b82030bea06d407c8563008a45748b1904f22d244dc78091670642010c0828157027a098c12e4045808a0aec03391431e1e418c8d791ad04b20414337813d04bb20ec1bc4067808a0974033904b1da2421c841803508e6038469b406784ba019c78f907523aa474c01880e1020a055c49342bb864241d41b891a284cb099400582732d3206b2139c13103d50996005825b15160d3cb8e8357040a098c195945f038206b4033826484b7002c12d923f0712070400e867b2e39096e12d800a84cb002c78f819d299a445a12dc16f01d60a72113c6a521e10816875819d1df906b6768819d2089060e014957e82bb1d4c0c141179e5a06948e4400d801a3b42033c10506de055c6dd8a28801b0694838400b80160cdc07580f7001a02f403381e51d520dbc1ba96cf02ea092407fcf0103423f8a033cd53066e03ac00580f7017a00346db80670bea089a05ecfaf03423b42033c337040605dc347847324e25b3c0a88043020a0dc40e7856f026e0e0441d8679132e0e7cab992652e823c04c188f06801b0cdc07b800b01d600347618faf0062069408282130be61a3c47080bd040649c4b6785f51aa6089c2b780e108e6190413182671fba019c7f440bd866e03dc2f980ff066e03dc075800b001a3b0c2f9868f11c23ebc08281b5026a21044648d531076010c0ff85f5044e03841ac84732ae6095c7078a8720120f5c25986670a3d003619b80f7001606842f9868f1da2003408b81b5003a354c195856f05da155c79284792e0e1024a7586d5013217d4181841d2d4608bc05e8360822f002c0d0833701ee3b4400680eb0be61a3c0af96df0bea354c11381cf06b2155c79284032e0d003600581a11e4e0cdc2f9868f026247bc4208845118e240c00680ff8b1e03e63f3805c801b1a3c0d08f270ae204c4234815f066e5b7c2fa85a11aa6163c1138557039e138c42e8f25161e0ffc462843280170cdc0758ee31f7e002c10181e1205e00340ae400b866e3efc771811702ea5b3c0d6821301f203fc0054117866e05dc3478169040a40ba07fc26704c642c403390a481f3038407c400b82a20cdc0b4902f1f7e3b8c00580ff02ee1a3c018864108e603e62fa90d680cf0aecba6400d822e025c19b80eb036a00740ff8117012e0cac0058993107a20c4aa18f251086227c420815f035a084c0d08067001a5b3a033d2772162019c3d090e0801b0d3413990a521c252e406f82e28017045c04b83370342002c075800d1d5203e4817836f06ea5b3c8548175049353dc54940f9822e025c005833701ef03ac0f09328801b0cdc0f2843e801710e408b8097066e06845d2800d0016092481780f72df203e434785f1088103e60d08117012e0cdc005800d0492)))) (q (q (ReplayFast.packedGroup 6 0x580c57893af072a25a432888e902a21fe20c0c59b15f61b043c6941b03522bc44b48e1b11d22bfca208a0a82a314e42ac9777082e61ac04c8ad9023a28c206dc5ed03fe05dc7968181146217d4794816f01a23b0c080803302d23b440ba8f0f0302054479880db08e6010c273856f0c7e0e04c1041818bda06040e78f30830317b40b48ed082fb49aca6d968d0da206c20a3c5d50bae3262097c4e108b603b2069c01d0bda17cc10180eb01a65b7c16b807d028e04bc0404173803a19e43438e9702fa05867b281d9205d020600e96cf1aa619e434780d1017a01040e994c71f7e3b8c2b18081084d057e2f68d5282bb32e457f8ccf002a2fa205ec0d102ba072c05e415d9dc6107c7df4147803a10aa056c07300ee02b44c580231462051c6ac415986d6172c4c585cb14a2291c5188e5b1ab20ecc112832706664f4c05390aa81cf24048cb916b2ca63e92053ca470b96136a023c5ed052a0ecc3b08755064e50d403380f1040605dc2c896df05ae1eecac992710e9a5d0407381b72b06029c11b95fb24261b74013843b0bea14cc22c80ed008e39dc8da40a7852a0ecc03387bb01e20c9ca6795830bea1b5c053822b02ab1fb41fe40a7814e070a023c14f234e011c64e414f8cf239dc2ea8686828b333c1aa83f082872ad455b4067852a61840a180670ff1050e16981430fd605120a6c28b18f60c048d3414585a6050c14a9861059a577c1d983f3041e0c9c18f9545101a584413c8077028e0b5c09584dd146229440628957117a359a0a1d851284905065308a6314ba16b452d413d842a3d9209dd4c907ba0f1c1094135879a416a094c0ff2151047e0218e58822f1b4416a40a394fa028c523410f837607b4518410d8c9e568432540f3819e1bec079400f821a0364007410d9f06037c75540f9865e32ba074c13103e90376389823e81a300245d240c7877e062a050c74b02b9022e3b6833880ff1edc08740678f7621ca02ec6b1073101662f1841480af057c0d197ba808b00246f1403f82e2232a017c22d045500661148296802f504c1594011828e05342a4811103ad002e36e87f52eea002c122959280170a2cbaf40098012564c004951900160074a0a802f00221edc15e401181f20024a8c8017003a0044005802f282a553c0458143008a00fc3b0801900c901163cd82bc807f002400b801d0022050c0a296ef007e546415c86dd0b1a0604a60403faa32553c04c82bf2a0e5bbc36e808b01d21604a9e8587003e1d0402c849b26f60d04116804b007e0a043888eaf0ff100fe01692b9080e5302017c01101ee002cb4c8d5e803300a4afe8129040e0e3c595401180160024a8c801d282a530400c801101f1006600581eb0012546400b82b92dde1b747388181005d005e00495930012546400594cf002e00fc00c87b7057a39c201fc009002e530407b84f9005f103c07c4019adde530424c9519003a0264a6786dd011603a406880190a4207fc98593b501f2383c01789bb0645005e005978313150046b8082bc80170024a8c808b01d2564c00e81e503ce553cba083f705262b72004c03f002603e4004800b1b9237fc8178043002e427c00e8a8b069e42ec0b08357214a098c77180dd065606d401881fb10aa215c42c883b10c2226c409838506e242a4008814121b6093c2c7847705f607f2008c5630f3a595c9298011043a1f8201fc009002e427c0058013003a2a2c1a790bb02c20d5c85282631dc6037419581b5219600fc1c2889b2c3900fe1b79699205d005e009800b0012372400e80991dc603e400b90b1007e1e6c083403f81d6015c0f290cb007e40bc0218183057a514c1e89741069e0c1c18284312176149c37d825704fa031c017815721ae438407e957708ea55ca00bc00b001203ac02b801303ca432c00b803fa05e05bc1b783752176092485440178016002400981e521960bc402b8ee316ee0b748548a41214a0a9459d80670599004e00594cd00262f2c004803f0026002c5458017069e42ec1ab90a5213e517c817815500860114012802929360322022c00921ae427c77180311b7e4fb43f090e118120a9423a8a84807f004c00480ef09e6437cbd580c9004a0954c2a94230075004e004800b1516005c1a790bb06ae42941958ee3213e3724a2f902f02aa010c85483710026436c0a08045007e435c27990df00d2434c2ba811f027500fe02e846708da434c8678583007d017613180dd2a1d01168178371213e03740aa85ef21ae0114233846d21a6433c2c193f6802740bc854837104c63b8c84f80dd02aa004c02e93a521ad017623980458c324b0c85840139dc6427c06e902f02aa010c01884e10026434c27990d721be01a408b8352802f002c096800b01fa0024771909f01ba517c00b94d10015005e03490df205e427c0aa90db0ade5cbc22240098016005c5459427001100d62068d6e8013005cb8e80090016011401a805d274a37c407283fc80bb005cb8e800b1be2011401a945f0d3e1a6403f805d0bee0eec27d407f8016005cb8e8045006a517c0d6815700fe5eac01d8c3880ff138400b81ad020a37c4004800b0fb2039461c806909e601fc2ba88b3026d01fe88f819d1e4d00d607c869f0d4200d400b800b151600741a480990d3237c403f85f7058613ea03fc00903ce1a7c350803500bb13cc98b4035802e) (q (ReplayFast.packedGroup 6 0x1c40228037055a0eca01bc3dd056e0b14165885f006e18c40b9867f2176469c8d791ad236a418c22e8e0c808b1a14040401380161ccc1f982d7287e17d43f587ed0fea0a2c3db8099063e01fc08389f906c20f3c43280a700b63fa46a98045017a004a053d71729920094a218186806b09b42df40139dd62c42005c5f30bea1fac3fa828b00160fcc04c807f03360c7c16b943f2dbe1edc08389f906c20f3c4328113006a137c053801301522a048ca8c7a814f016c05e801a80b728c4054857280170fcc16b943f0fea0a2c02d80d3235240e4005807d815245c202dc3f319ba0b5c3f687f505161fcca56805b2e76002c1ee9583049a04ec1ee8a47078e396a02dc7f5295a0fcc66e82d7287e0a2c3f980b52b26002c06880a9078e0f7481c916c808f28c481c807280170fcc16b96df0be617d43fa87eb0fe6002c07987ed0516337402385bb00fa029a023ccdd07e65b7c3f9800b0fda17d402d85f301e60a2ca638047207246bc8da91a720c615bc54c4073a17611548da40478be617d43fa87f3001603cc3f6828b01a652b402397ab001205cc03987310101029e02d97ab01e600e418684f70cfa01cc82680a7001205ccb6740a782860f5c537407d85ae5b7c2f985f505161fcca1a945f298e05a407b80292b82034c8d4807d049a05345409039014d01ce1d282950f6e5bbc15b82c50596000411584fd00ea01cc03880f1049e03942d3962700721f3412982d8808f0a2c3f9800b2f560fcc14a804700ce560cb77836b02b202b412640f3ae820e22073c59303d228c2057c10b015d030604c8346815f0ca4b0b40878376006a03bca83010e2aba031d0cb1e3e06948de4055866a071a027cb9b25d6529c5ca8b770f221d0c95e86f11716149c01c8b8f0bba006c52387f7061500e622b805530aa13f42c7958d049d00b60a98038803317d438f8725003217bc01689f9009e5894031801b283e03043d081be80c71eec07780f2809f149c016831f003217d44fc83b30536018a016c7f500321fdc293802d036e0c2c548804e80c738a469d404f805a17a429385f50e56006418f83b30536285471481e92c2e039a016c7f5063e535a00cc7f5063e0ecca2986a10d520c7c027835d0f7600642f7802d0bea0264031879d000a1fdc09c8a8b045e291c53a8a7b14ee150c52c404f8bea026401696930d421aa41c7827f063e5a8c1be83df00c61e7414a829b0bde0cf405780051516086453a94e914ed00b62f7831f0e261c9438f802d02e20d8c29383b302d601dc14a8299142a45eca2b8a00805b1c7c39287130bde0c7c04c87bb13f20d740b381250032045c0169497009e083412084ef0b1d013e38f87250e2601dc02780e322f65c1c2c741178e261c94395833c805b1c7c392872b0e2601dc033858f2e0e45ec334802d28ae191a081c0a314b1032e13d8d3c81770d7c1b182772e61026e05d81750fb20df404b828b0fee29e44c1962d14ea25d43bd86d30136228cb5183b707220f246b6834d1486299495d82870ca20e6c39a898481771e143ec809714f61d9c05d8a47308225d440383892e82519452140bb8fb209a204dc28b0a29025e05d8a7c8073010c01993968037032c578801b16021b1c57a87710f5a026c57d85fb08461e04a498aff0206194432a8afd02322c0c0a893af0b5a2bdc4b58963042e1e74a4b88d315e600e424786f1036624b425d82830546025c55f8123022d046604d8afb00362c0457a80cb15e2524c146410380362c0404d8afb15ea032c9598af0813721ac04d809915ea006c580877101962bc44cb974114622afc12f895b12d625a44698877125223a45658285318a4874ba78aff042e098436685ff2aca33fc25b8afd082e19442fe86ef0ac25e9c4dc929c81372b6400d8b0101962bc457a88c112d22b7c44798031461006e0658af115ea006c489809b15f6224c70d81808137026c3f98d828137006c4478a3115ea040c57c809b051623da081c5c7066a145456f8ad90cf20edc4da409b81962bc45188abf01361dec00d88e915ea0a8456c811d047a105c77980250052560c058812d0fa63b0a00dc01b02322bea00dc18101962bc457a84230d86242446881031462260457988ed15f214ec56a97152956092c57581a1157e1dd436d83d3003623aa08cc7f302322be448489771606259c579828b1462032c5788af502322be429d890915aa2bac3bd86d3020625dc3fb800914222bfc282962d14420f7c1da41199462040c46880cb15e21fcc2e388ed0a2a1fdc5798aff259604646c1410381962bc457a8af70a72056c08187f30b8e2c0c3fb8aff27622bec369877b085a25dc96797ab15e504661e98abe82072bd40ad8af701962bc457c810325424f5c4848afb11d2245412141038fe600ea065c0cb1606060c5808af50fea2bfc56f818515fa511c1ef8acb0f321bf408c8aeb0ee262940818969157e0ddcba08ad8830b18cc16786391601032e57a818316021dc4b018af9072e2bdc0658af328e62bf4565818515fe1a0c1844185851634ca0c1caf50b921fcc3fb8b0315fe580c0c18af914620fac0658abf15e61afc29088c528e210f457e8eeb07162b2a0c1c6d92c062be457a8af703061dec3fb8aff30e610b44bb418382b6580c3ec803b15f645840c0c7f715fd05462cd8b031602346457c878f0302) (ReplayFast.packedGroup 6 0x1ae606821912ea228c913801b00d60e7444e82bd1419014628a83b70432553c03b82690036064cb16897712ea223c451805117a2560460640518432030c5ea837f136a12d2023c003096a000c02887f71cf60864023801b032658b44bc891f2a06105c4958507129e0fe432e828b26e20cb42ab80fb0826476480384df07921804bc98364808f000c028828b00ee011c1644077aa9e0042037c06b04d10146627906f183d011e3fb8e99000608641ea82bd2b4901163fb80470f5e011418a801d14e629e453a853b0bf619744c48a58808f000c10c40458fee006c022804719722f8c65a832d179a58b2023c01b0a76175c17a8114808b000c5398a7d14a229e453a85d724e9009600187f88047161c0cd4011803a09a2003c2350f4e08ea001c0030fea1fcc003856d1d32306462487ad0ece1aec18b8011048a322c0118ca1288e0f7c05b83a114dd008e0da8c1918920c5c4f389eb0cb2008c2b180b707c243d418d933d00a2225c1c083830a1e14340849820804701ac5374011800e000c3f9856d1892306400d83e30ece0c5c3fa8e990d761f1a003c003000e02fc38080110fea3a643f9856d0046027c93188f3124a009440880fa804b4ed421e8c2905fa24c4a3982888047000c003800b017d001e00187f30ada1fd474c801109c20a2c00380fb0a12008c8fc94f70319001e35d8a19013e4a6c00340238a120aa48fc86510bde2af2003c0071262166c8ff401180061fcc2b687f51d321aec3b8828b0f6e004405f86e70046006c012809f0b9a6294498896b12d21e6c494891d122a0114a2383df008e30343c58377082602640378c4f315a197418897f1020e0baa037c17f0ca219ac33683032fe1011e3b8944707be62940c48962808b01bc14440258516000c00880bf0046006c3fa8e99004a511c98f806b12620b9453b40258516000c3f9856d002202fc011801b0fea3a641ef8025181a011407d88c10a121f94154896919fa313c3288c5106ee05fc04c8412808b4a6c200402580060a2c3f9856d002202fc011801b016e1fac1ef821f004a0ba43fa8e990d761edca448413003e15143f380888047176c2ea8931032e027a008c0030fe61fd4122801107ea5c02008c0030fe61fd4122801b1262174404f800b85165eaa001c7f300161fd4023802300220a2c02481eb026209140f694c1016a511c4f69415063e514c1da8045014e10c435086a9066e03bc18e943925ea291c53880770f060bcc00140478046002c023805b80be006a023c01100161fd43f98221008e614c1da83b10e020c7c1db8eb1046239dc343814f1c2e15da023c02300161edc35487ef0e8a0bbc127805d010d008e0058023008e002c0118169288e17d400887f505161fcc12281e1008a0124a0a97e90d5250e40a5802b08c203b2011c0110016008c024831f075e002c00880230092505410087f50fe60914218800b03de008a024c01d2071011653680491929008e145800b00fa073400d401180161fd4145805b0046011404c831f00fe01f41da82d70d5250fc00840458046016c0058045008f50d4a6381110f364f541da404580b60e24011800b0516088403e80470089004611087ef30a61e6c14a801080fb03ac06780c90e020244c2940238046016c10081ff0fea1fcc122800b288e17cc145850b04aa02040f7807d282a0c7ca29830f05221aa4a099439029602740158a4708c2354c701868f1fd215ac07c407d8016511c00e8315148e29bc3bc807c8103016c10087f50fe6091400594470be6078406680270122614c1da87e90ec20c7c2c88389003a11840408a708047016c0ff87f50fe6091400580a703de086c013802301220ac409583490769029eb0b923f0f36071203ec7f514ee29e487a8a5880b7029c03e800b0516016c3cb810e80b7002c02d87f30f6e38f43a68755034d029e03e800b0fea0a2c05395932e3a02a42fb80ad0b4a5c040d58a30815b302c003805f15fd02a602e93a50e02614a053c00b288e016c3fa87f3003a029c53d8a7714f229c41928a58814f1fd43f982452982016c005944700fa1e6cc1486a9076a0ec43a68761014e093c0fe858c814f1aa43cd828b0fe61edc1048291220e42ec787813f053e0ee2040c0e920c241942b5905c80fb0e2402dc31f001650543fa828b0fe60ed4a2983070d520a6c02d82452872086c0f696172a3210c419b94ed00f9016e0059453063e0ed4a0a87f50516016c0dd805d282e5c042fb8c0b00bd016e1838a310d025b441a79170806f073c0e98f5480270c7c2104011860e45c43eb868101f2174485e8f9103964192005c00b07e60a2c0088013082200dc0e981bd00123de201bc4110012382c84f401387e6006a008c00b07e61fac3f687f505161fcc5188a7b14f200442cc806919ae343cb138a7700525832008c3f31462002c145824f00224e940dc40118fea002c12783f314621fac145833100d2004c01b818f02d6004201bd107217606f48da4013a8be40e40cd974109020c1c054919514dd002e00987f507e65c6c005873305ae50fc14580370b7a01140698169008f0a2c0b980730035011651890392ede42ea01bc3f30e9601fc009800b0e660b5ca1f828b006e45c42b98678806f004c66e800b0e660fcc2f985f50fda1fd414587f30e9601fc3b082d7287e5b7c3db804701a6))) (q (ReplayFast.packedGroup 6 0x505c02e84fa800301ac0019741003a025c000974107120124056406b80025d041c4804900d601f405480ad8516468a054c0490712006c0ea81db204901f614a806b2e8201241c4800100fa006c07b80a903aa072484a40a9852a01acba080490712000403e80f7003644040de90b680fb006c03e80a9015a5d647c540ad83ba07247b740a9883250d203ec13503ba076c7a54001ae820e240248001247e01f400d80a9299a0312054c07d00365d04000923f07120124035941f02de034c05e407dae82000400e80ad009e5d0400e831500020f7c02481e50152038c04994d1049d000603e810b0002079c0f280d72e820e24720806b036a01241c9828b01ca03ec42a81f7220d03ee41d8847032a173c456906281af5d041c480490291024e04984f11c510006085804f00fa01acba083df071201241c98145029a0524042806b036a5d04528838900920a543dd8393053e0a2c07d80a90202212c4248829103e215c07a8405029e17bc000816301ae3bb20a7d1031802035a0a6d741071201240a64145836a05240a2814d85163e3a0a4c28b21750516042828b0bea46b407a8825109204060c881011fe9042e00d807d00d602f60018a7d0bae177453880ab873a29ca054c0e50de6042c127876d017901f61459741003a006c1c4804900d601f47c781d920c6033c3cb407dae8200741c480492b265b3a035d74100920e2414591b4802301ac0a28011003601f4054923f0155051603e81f3014f0a2c4c5407d815201acbf680a903e6004400d80a700fa033e0b480d2814f02a40f98011014e3d84ac980cf02de17b410940cf8152029c7b080eb0022080a053c0a903e6004400d81cf01a605a40b78f4d2b26258203ec1d303b2409a008c003002101260018049043215dc0538687095660d403e4025819e009200cc0190049050e8aa8024828361a401240e381c6009209fc7b3004902e605c8024802f005c012413b9d8a009209cc2410049037606e802482670be4012413183be0092096ccff004904ae2278024824b42440124123867a0092090d8270049047609c80248233067c01241178ce2009208ac7270049044e3928024821f1c84012410b8e260092084c6f7004903ee368802481f31b3c01240bf8a5a0092029c72d0049012600580491cee11241ce8679000608641fe8053136d01f60248678809f03e4523801d013201f43d680250fb203ec02783df0f0a1d9c77c808d06f60cfc1e5895b1cd625ac4b48929171a2e2c5bb94110a76033c29387dd172a293ca2a8b9306e60d9c36693330c76166421e8d45017d013e07d8a4700fa1f64598876712b64ad402740fb948e5d0400e40f980062e6a022c525008900d601a85bc81eb074c26840a18eb20282079c17b00ed014ea628052812b0c7c1ae4057812a52bc02b40efa37a401c0d190ca81d30e7404640379d2e00dc0b040e78bae437a072c00314f9033e29380388193026417740c38e0a009205fc527004102f62cc84c0816f420c5299078816b1a7435882d100fd02b691f8cdd01cd02ae18c83a3218d005600a81408153005419d40a7802a08c204fc0150555023600a830a811700541e34089802a0a42043c0151c79020600a97e8804b0054012407f802a0f6a03ec015173101de00a8a7a80df037c9a1406b802a0f6202fc12108362a5a02dc01501560afc046829080ab00541e040539272017a028c28b21bd011e00a83dc808b168c2258933199500f6b4c858e807707ac02d40158fee0a2c0018219008e0054028803b195e11941c98be901ea006c0a283ef292204cc01e89768077014400a8047000612ac10c828b0dca015402286d30ef614541db806f00761f7c4bb807700360fbc0358053029101ae0358a5080ef01ac18a403b80760074698406f800608643728051008e12ac03792bf1ed60fbc00d406f8516011428a83b70ef61b4c02a80030432014400a897700d60c545f0801b0af22f7a035c915111e61f4b69808a808b015400a804512ee01ac48a831319565b7464f404580aa000c10c8051008e12ac95f83df07de006c77c804480d701540288015000608644bb891500d6007400d83ef12ee24544c1894f2b3a0fa42cd8bde80d7567452840558542011a028c047000612ac10c87f70516308c028800304321fdc61180151836015460f8bd114b2007400d85dd24ea306202acbd1000608643fb8c23002a306c369877b14b2007400d85dd12ca25dc60c811d0ab900560238003095608643fb839d002a308c60e86e500aa29640a4801d271e006a02ac28b00a30f241e884d7063e0cd414783df055e307a00ac28b008e119400a839d008b011c0228148802b0e74023800304321fdc14586d30ef6233428a83b7029200541f783ed00aa006a00ac4ab0432014400d801502ba014e37292bf271e25dc3438be3111e26d200aca51002a29ca028c049062a00743bc8a79130a4afc32889770c56223c10b808a808f000c0358047003608640618051189615e425a4051800601ac02382f707f2006c10c839d113a175c06390cc808f000c02387f7051639ec02882c900d601dc4bc891d0432030c037807d00a622ac5c0406f800601ba03ec003073a22741e287f71cf601ac03b897525be086406183e680ef01dc10c406b80061fdc14580471cf60144164821904d201ac03bc2bd2c59) (q (ReplayFast.packedGroup 6 0x285401787d10ede0b74027802c8023001400780018002000c15e4005800e000c036801107560ff400e8013131602ec002401180060fda007c6b30d521ac435080070516357c077802d040200bc75440078516001a006d1bb237e3e4c8dc90bf08e60b847b64007801a003c001801d000e03c40b7969906ca5d0400d400f801a1324003400d801a00b2003c00f005a007454583491d6e026400380bf049e02bc00481e8801f00b400e8007024205bc0a1813f013e1abc24d849f0142007c2f9879d253e00f2003c02d000e00360048e06800f002400e832b036a030c0b78003013e08042b1802b0022001c018800f1e323e548e69181001a0d44a7b838f1526452412b8e5b054a1c72006d0c51f2a00740da80c3099608cc03181e3001a055c4568841105203d48e3801907ed00c60b7801d036a030c01a8ee31eca00e401b806303c6144c018801a807342c4a7b803f1526015401c90a8806b06947838ead010a00d4a7b803f15260154780803985be013a01ac01d036a030c26582670e6e548403182df07ee3c04018ca41012900467318dc9034a352a003c5f5003a027c015816f2d2600c4004810f022a00d4003831f06960042003d6930402027c001801d01320d7406581271cae07bc31480072e820fda01ac09f00060494076858f2526078c1d783c4806302642d180612b6a041a015c5f3001205bc04f8201006200d400e832b0132000c1ab8349069e00e43dd97410142066c182827d0076078c08f83a7025a095c03d879d0ac606d42c7834302623534238957f005603f409780430cde04dcc10884110520114b7c80e11f4101167718ead1e6203d47944043a05e3d5484180b71ed900eeb4c81ee807301fc1fb82bd00360a7c0998e711f2e468c78f9163229602bc23180d511aa475201ac04d0256494a018c01d069e0d5c0b7809f0142158c0018009065606d46f0803101821e7401a807f0726013c01c808903c600ec3d3825480773784289803b20ae455c8b88157115a0dc46dd403b8076010c1528ead05be3c02021cf7f05be44da01dc68500062cec5a8804305be00ec89b40439f023d541b88f8e8077021416f82db22ba3c048278e1d02ae04144568843107a21044339339109220a41119833033254043618995075900e61d381f9013900d600e832b036a030c14f974102820fdc15e81f922963e5c8c3809d01b21c72018c7bb016900a6100802c804b0a2c19b401b87ee0af40184015a8a60152005c0770016039400a80a48017002c5394015815607cc00080e50fb2290c3b386c9002a174c536802514ee025c976401581ca1e14a088a6e8023004404c95b5020e0d6a005c28b0006006c00582e9005a03a410f9603032e16f42df81f30ec21d4c0db8001008e00d4014957f0d4e039404d8361042e082c00a810d0145006e1ce8003003600e402c80930b7d00e600d802100160a2c10f838d2d35006e01c803b003500e601c81e88077164c01cc28b0072093c0b69185043d00e602c802d000603a410f802905d2002c2de8753029601e422c81130172040a01bd0bb027a42c2018c0310bda00ea018d1d70062006c0018037011a07cc1108d30806f00c400d800303de00dc0048268806f00ec018801b03de03ac0008df501021a8414d80cd2ebe17cc01d8031003607bc07581ff019a0114025825709c2142c032858f29de1be422883af010e0b9c1ab834f2e0e10d48d190751e3e474c8e8815700860ef2018c1b5005b00b402e8003009203ac101817701ee564c01c801b005a073c018839d0b1e0a2c2fa80712e0e002405b81af14f900c6024802d0bda017a016c02d00060ff2016c02d0072012400d828b23ae074407b8fa4805b006c016828b1c6100b6028803900920b5c01683b70062564c07594cd02fa080c06d81a5000600dc03482a700ae290c1958067002101a61459196806f06941db8feb054e290c03383fa805b00b4018c037003500b60249593299a057c0249593007203ac10180db05ae05f44a194cd00a2006c034828b02ca08440f885f500e6465c84582672036037c0418031005a0a7c03784732f7d00b603f8047074a0cac1b0895f005a20d423b846f08e6207c8fe91df04ea5cb2034d7ed0091014602485f3051647fa01cc051009217cc14580030bea017407580f7128636dc02f858f087a000c145801b001242ec81790db06d203940ed803901661e84a78405f8036002402f405d8036017401bc28b006d0176145804900ba531ca1a8069022201d404c812700d501d600d80cf017901ae001801b024a051c1f28cbc80bf05e4bd5805e80bb49ac02e87bb0f72006c1358049003601ac0ea81d3039e366c07b8d6280d7012400d8dbd03b607746c880f71aad01763dd87b90f6e006c5398a7d018e175c6e64049803601243dd87b707f236ba024c05d0092006c00281b880d316f40cb8a2a80bb012400d85e50371012600d804928be01d400d804928be00140344049ab26006c0358049073a0174002833701ca031c0738a7280bb012400880c90076000c1fc404980ba4e2403e8049027101f69c48889012204e202ec06b000201f412780c900ba16140238049076501f600d8003004201d62f2806880d7564c145833700d6000c07940719c5604fa035c0030b7e36dc9c4807500e2169c010405d8e9a0bba024c6a90d66) (ReplayFast.packedGroup 4 0x2c0008003001e5d04003828b0009001e1458001001e5d0400183f70002003cba080c30006001c00484b5057a03bc75491d71f2e401c15f82c5008200cc08d91872296036413085f30bea47548e984731071001600382bd07ee357a000c0050002003403f80890f76004ca6480f12e2e004400b81192ce6009c04781090bda03e426a840f013d004e002807f008e0c7c0008089001a001c01681b5013e078c0f282010f9a013c00a85ed000e3fa406882df0026081c0944013800e50fc12880ff0a2500360038025000a01fc00187bb00020374a8c8005008e01fc01681e90042027c2c08022800b001c0538001001e517402a802d000606d400380052a32532425680bf07ee0af407785e700190016007800128ba000c00240118f7603c40aa8016801f00740164005800e0fdc02a8702800300140078001002200a40038013008e01fc1d480150532004435486a1005a07fc00c89190bea014a00cc11d287e012c09d8361022e14f200ace210609004e0088013000a001c00a828b0425005600a808a802703c4a094011800a001c008801309ba54640f6802c8027004400286a90d62001c03f804707520a6414d801306c20064058829700b62b5c0918625051630d200cc0070049004e008807f000a003c35986a90d621a8400394ed2086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40242 : (runProg 6 (evenMask 217) (s40242,get4 s40242 0) p40242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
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
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h60 h64 h77 h78 h87 h91 h96 h106 h111 h112 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40242 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R Z7133 u46 46),(R u1 Z4 1)⟩,⟨(R u112 Z793 112),(R (R Z4453 u32 32) u96 96),(R Z7844 u46 46),(R u112 Z793 112)⟩,⟨(R u1 Z1663 1),Z5395,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6366,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3546,Z7276,(R u1 Z176 1)⟩,⟨Z1018,(R Z4840 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1857 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z6622,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3730,Z7435,(R u1 Z392 1)⟩,⟨Z1221,(R (R Z4989 u32 32) u96 96),Z1221,Z1221⟩,⟨(R Z2027 u111 111),(R Z5756 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2846 117),(R Z6814 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z606,(R Z3987 u78 78),(R Z7648 u46 46),Z606⟩,⟨(R u60 Z1403 60),(R (R (R Z5222 u32 32) u87 87) u96 96),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2219,Z6138,Z2219,Z2219⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6967 u46 46),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3380,(R Z7175 u77 77),(R u65 Z26 65)⟩,⟨Z888,(R Z4566 u106 106),Z888,Z888⟩,⟨Z1726,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1726,Z1726⟩,⟨Z2600,(R Z6438 u111 111),Z2600,Z2600⟩⟩,⟨⟨Z251,Z3589,(R (R Z7304 u77 77) u111 111),Z251⟩,⟨Z1077,(R (R Z4864 u78 78) u106 106),Z1077,Z1077⟩,⟨(R u117 Z1909 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R (R Z6690 u46 46) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z462,Z3782,Z7474,Z462⟩,⟨(R u121 Z1270 121),Z5023,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2058 112),Z5923,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u128 Z2900 128),(R Z6853 u111 111),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z657,Z4088,(R Z7694 u111 111),Z657⟩,⟨Z1472,(R Z5250 u87 87),Z1472,Z1472⟩,⟨(R Z2264 u48 48),Z6210,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u60 Z3072 60),(R Z7023 u46 46),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3427,Z7196,(R u4 (R u1 Z89 1) 4)⟩,⟨Z926,(R Z4750 u78 78),Z926,Z926⟩,⟨Z1787,(R Z5495 u91 91),Z1787,Z1787⟩,⟨Z2648,Z6502,Z2648,Z2648⟩⟩,⟨⟨Z303,Z3641,(R Z7356 u77 77),Z303⟩,⟨Z1117,(R Z4911 u106 106),Z1117,Z1117⟩,⟨Z1957,(R (R Z5639 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z6743,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z523,Z3829,Z7516,Z523⟩,⟨Z1315,(R (R Z5116 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u57 Z2100 57),Z6002,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),(R Z6897 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z711,(R (R (R Z4204 u32 32) u87 87) u96 96),(R Z7744 u46 46),Z711⟩,⟨Z1509,(R Z5283 u87 87),Z1509,Z1509⟩,⟨(R Z2346 u77 77),(R Z6266 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3180 u64 64),(R (R Z7065 u77 77) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3489,Z7243,(R u68 Z160 68)⟩,⟨(R u4 Z982 4),(R (R Z4807 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,Z5533,Z1817,Z1817⟩,⟨(R u60 Z2680 60),(R Z6554 u46 46),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u4 Z347 4),Z3692,(R (R Z7393 u46 46) u77 77),(R u4 Z347 4)⟩,⟨Z1136,(R (R Z4956 u91 91) u106 106),Z1136,Z1136⟩,⟨Z1977,(R Z5671 u106 106),Z1977,Z1977⟩,⟨Z2806,(R Z6774 u77 77),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z3868,(R Z7593 u46 46),(R u4 Z563 4)⟩,⟨Z1338,Z5168,Z1338,Z1338⟩,⟨(R Z2162 u46 46),Z6062,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2944 121),(R Z6922 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z736,(R (R Z4424 u32 32) u96 96),Z7806,Z736⟩,⟨Z1564,(R (R Z5343 u32 32) u96 96),Z1564,Z1564⟩,⟨(R Z2426 u48 48),Z6321,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨(R Z3233 u64 64),Z7098,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R Z7148 u46 46),(R u1 Z11 1)⟩,⟨(R u1 Z819 1),(R (R Z4461 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),Z5410,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6386 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z193 1),Z3560,(R Z7284 u111 111),(R u1 Z193 1)⟩,⟨(R u53 Z1036 53),(R Z4845 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1863 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),(R Z6642 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3737,(R Z7441 u111 111),(R u1 Z405 1)⟩,⟨(R Z1231 u87 87),Z4998,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2033,(R Z5774 u106 106),Z2033,Z2033⟩,⟨Z2878,(R Z6826 u111 111),Z2878,Z2878⟩⟩,⟨⟨Z614,(R (R (R Z3998 u32 32) u78 78) u96 96),Z7658,Z614⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5235 u32 32) u87 87) u96 96),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2230,(R Z6154 u46 46),Z2230,Z2230⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6980,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,(R Z7179 u77 77),(R u65 Z31 65)⟩,⟨Z897,Z4679,Z897,Z897⟩,⟨Z1736,(R Z5453 u91 91),Z1736,Z1736⟩,⟨Z2607,Z6453,Z2607,Z2607⟩⟩,⟨⟨Z270,Z3595,(R (R Z7328 u46 46) u77 77),Z270⟩,⟨Z1093,(R Z4875 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1917 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6719,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3789,(R Z7479 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1282 u91 91),Z5034,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u112 Z2065 112),Z5962,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2904,(R Z6870 u46 46),Z2904,Z2904⟩⟩,⟨⟨Z664,Z4115,Z7713,Z664⟩,⟨Z1478,(R (R Z5258 u87 87) u106 106),Z1478,Z1478⟩,⟨Z2295,(R Z6224 u111 111),Z2295,Z2295⟩,⟨(R u60 Z3076 60),Z7038,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3443,Z7200,(R u68 (R u65 Z115 65) 68)⟩,⟨Z940,(R (R (R Z4774 u78 78) u87 87) u106 106),Z940,Z940⟩,⟨Z1791,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1791,Z1791⟩,⟨Z2660,Z6514,Z2660,Z2660⟩⟩,⟨⟨(R Z328 u87 87),Z3647,(R Z7360 u77 77),(R Z328 u87 87)⟩,⟨Z1121,(R Z4923 u87 87),Z1121,Z1121⟩,⟨Z1963,(R (R Z5645 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u53 Z2762 53),Z6749,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z541,Z3837,(R Z7527 u46 46),Z541⟩,⟨Z1320,(R (R Z5121 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u121 Z2125 121),(R Z6014 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z6904,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z715,(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z7759 u46 46),Z715⟩,⟨Z1519,(R Z5302 u87 87),Z1519,Z1519⟩,⟨(R u112 Z2388 112),(R (R Z6280 u46 46) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7071,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3498,Z7249,(R u68 Z164 68)⟩,⟨(R u4 Z989 4),(R Z4822 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z5542 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,Z6562,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z361 68),Z3710,Z7401,(R u68 Z361 68)⟩,⟨Z1148,(R Z4965 u91 91),Z1148,Z1148⟩,⟨Z1995,Z5696,Z1995,Z1995⟩,⟨(R u53 Z2810 53),Z6780,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3876,(R Z7623 u46 46),(R u68 Z577 68)⟩,⟨Z1343,(R (R (R Z5195 u32 32) u87 87) u96 96),Z1343,Z1343⟩,⟨Z2193,(R Z6086 u46 46),Z2193,Z2193⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6930 u77 77),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R (R Z4430 u32 32) u96 96) u106 106),Z7818,(R (R Z753 u77 77) u111 111)⟩,⟨Z1569,(R (R Z5348 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6329,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨(R u128 Z3242 128),(R Z7114 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R Z7159 u46 46),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4465 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5422 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2580,Z6406,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z213 65),Z3569,(R Z7294 u77 77),(R u65 Z213 65)⟩,⟨(R u53 Z1043 53),(R Z4851 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),(R (R Z5602 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2731 53),(R Z6657 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3752,(R Z7449 u46 46),(R u65 Z427 65)⟩,⟨Z1235,Z5008,Z1235,Z1235⟩,⟨Z2042,Z5802,Z2042,Z2042⟩,⟨(R u128 Z2890 128),(R Z6836 u111 111),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z620,(R (R Z4011 u78 78) u106 106),(R Z7674 u46 46),Z620⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5239 u32 32) u87 87) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2238 u111 111),(R Z6172 u77 77),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3012 57),(R Z6989 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3413,(R (R Z7185 u77 77) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z908,(R (R (R Z4738 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨Z1750,(R Z5460 u91 91),Z1750,Z1750⟩,⟨Z2611,Z6462,Z2611,Z2611⟩⟩,⟨⟨(R Z279 u78 78),Z3602,(R (R Z7339 u46 46) u77 77),(R Z279 u78 78)⟩,⟨Z1104,(R Z4881 u78 78),Z1104,Z1104⟩,⟨Z1936,(R (R Z5623 u32 32) u96 96),Z1936,Z1936⟩,⟨(R u117 Z2750 117),Z6733,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z493,Z3805,(R Z7484 u46 46),Z493⟩,⟨Z1299,(R (R (R Z5060 u32 32) u87 87) u96 96),Z1299,Z1299⟩,⟨(R u112 Z2073 112),Z5974,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2916 57),(R (R Z6878 u46 46) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4138 u32 32) u96 96),(R Z7724 u111 111),(R Z677 u46 46)⟩,⟨(R Z1497 u77 77),(R Z5264 u87 87),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2318 u46 46),(R Z6238 u77 77),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7053 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3458,(R Z7224 u111 111),(R u4 Z144 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1802,(R (R Z5516 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2666,(R Z6521 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R Z333 u87 87),Z3674,(R (R Z7374 u77 77) u111 111),(R Z333 u87 87)⟩,⟨Z1125,(R (R Z4927 u87 87) u106 106),Z1125,Z1125⟩,⟨Z1969,(R (R Z5652 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u117 Z2783 117),(R Z6760 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,Z3854,(R Z7562 u46 46),Z546⟩,⟨Z1328,(R (R Z5126 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2138,Z6030,Z2138,Z2138⟩,⟨(R u121 Z2936 121),Z6910,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z719,(R Z4328 u91 91),(R Z7772 u46 46),Z719⟩,⟨Z1533,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1533,Z1533⟩,⟨Z2414,Z6294,Z2414,Z2414⟩,⟨(R u128 Z3199 128),Z7077,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3505,(R Z7253 u46 46),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z5564,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,(R Z6588 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z371 68),Z3716,(R Z7419 u46 46),(R u68 Z371 68)⟩,⟨Z1182,(R (R Z4979 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2007,Z5723,Z2007,Z2007⟩,⟨(R u53 Z2820 53),Z6787,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3880,(R Z7639 u46 46),(R u68 Z586 68)⟩,⟨Z1349,(R Z5206 u87 87),Z1349,Z1349⟩,⟨Z2198,(R Z6106 u77 77),Z2198,Z2198⟩,⟨(R u57 Z2952 57),Z6936,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z758,(R (R Z4436 u32 32) u96 96),(R (R Z7827 u46 46) u111 111),Z758⟩,⟨Z1573,Z5369,Z1573,Z1573⟩,⟨(R u112 Z2498 112),(R Z6336 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R u128 Z3292 128),Z7122,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7164 u111 111),(R u65 Z21 65)⟩,⟨Z877,Z4491,Z877,Z877⟩,⟨Z1717,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1717,Z1717⟩,⟨Z2585,Z6426,Z2585,Z2585⟩⟩,⟨⟨Z242,Z3582,(R Z7298 u77 77),Z242⟩,⟨(R u117 Z1067 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),(R Z6673 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z447,Z3775,(R Z7458 u111 111),Z447⟩,⟨(R u57 Z1250 57),(R Z5016 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2053,Z5828,Z2053,Z2053⟩,⟨(R u128 Z2896 128),(R Z6844 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z625,(R (R Z4072 u32 32) u96 96),(R Z7683 u46 46),Z625⟩,⟨Z1459,(R (R (R Z5245 u32 32) u87 87) u96 96),Z1459,Z1459⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨(R u121 Z3036 121),(R Z7006 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3420,Z7191,(R u68 (R u65 Z62 65) 68)⟩,⟨Z915,(R Z4742 u78 78),Z915,Z915⟩,⟨(R Z1763 u106 106),(R Z5476 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,(R Z6482 u111 111),Z2635,Z2635⟩⟩,⟨⟨Z290,Z3632,(R Z7348 u77 77),Z290⟩,⟨Z1110,(R Z4892 u78 78),Z1110,Z1110⟩,⟨(R Z1948 u46 46),(R (R Z5628 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2754 53),Z6737,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z517,Z3823,Z7501,Z517⟩,⟨Z1310,Z5080,Z1310,Z1310⟩,⟨(R u57 Z2086 57),Z5986,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),Z6888,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z707,Z4175,Z7735,Z707⟩,⟨Z1505,(R (R Z5269 u87 87) u106 106),Z1505,Z1505⟩,⟨Z2326,(R Z6254 u77 77),Z2326,Z2326⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7058 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3471,(R Z7235 u111 111),(R u4 Z155 4)⟩,⟨(R u4 Z973 4),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,Z5521,Z1813,Z1813⟩,⟨(R u60 Z2671 60),Z6546,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u4 Z340 4),Z3684,(R (R Z7385 u77 77) u111 111),(R u4 Z340 4)⟩,⟨Z1130,(R (R Z4939 u32 32) u96 96),Z1130,Z1130⟩,⟨Z1973,Z5661,Z1973,Z1973⟩,⟨(R u117 Z2787 117),(R Z6767 u77 77),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3861,Z7576,(R u4 Z555 4)⟩,⟨Z1334,Z5142,Z1334,Z1334⟩,⟨(R Z2157 u46 46),Z6041,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2940 121),Z6915,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z723,(R (R Z4371 u32 32) u96 96),(R Z7792 u46 46),Z723⟩,⟨(R (R Z1549 u78 78) u96 96),Z5336,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2418,Z6310,Z2418,Z2418⟩,⟨Z3211,Z7087,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3536,(R Z7268 u46 46),(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,Z6606,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z378 68),Z3722,Z7428,(R u68 Z378 68)⟩,⟨(R Z1203 u32 32),(R (R Z4983 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2022,Z5739,Z2022,Z2022⟩,⟨(R u117 Z2834 117),Z6791,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3884,Z7644,(R u68 Z592 68)⟩,⟨Z1364,(R (R Z5213 u87 87) u91 91),Z1364,Z1364⟩,⟨Z2212,Z6122,Z2212,Z2212⟩,⟨(R u57 Z2956 57),(R Z6942 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R Z4446 u32 32) u96 96),(R (R Z7837 u46 46) u111 111),(R (R Z782 u32 32) u48 48)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5380 u106 106),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2507,Z6350,Z2507,Z2507⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),Z7126,(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R Z7134 u111 111),(R u1 Z5 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4454 u32 32) u96 96),(R (R Z7849 u46 46) u111 111),(R (R Z805 u78 78) u96 96)⟩,⟨(R u1 Z1666 1),Z5403,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6370,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3547,(R Z7279 u46 46),(R u1 Z180 1)⟩,⟨Z1023,(R Z4841 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R (R Z5593 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),Z6630,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3732,Z7438,(R u1 Z395 1)⟩,⟨Z1224,(R (R Z4990 u32 32) u96 96),Z1224,Z1224⟩,⟨(R Z2028 u111 111),(R Z5757 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2857 u87 87),Z6819,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨Z607,(R Z3994 u78 78),(R Z7649 u111 111),Z607⟩,⟨(R u60 Z1404 60),(R Z5224 u87 87),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2223,Z6142,Z2223,Z2223⟩,⟨Z2999,Z6972,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R Z7176 u77 77),(R u65 Z28 65)⟩,⟨Z890,(R Z4576 u106 106),Z890,Z890⟩,⟨Z1729,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1729,Z1729⟩,⟨Z2601,Z6442,Z2601,Z2601⟩⟩,⟨⟨Z254,Z3591,(R Z7305 u77 77),Z254⟩,⟨Z1082,(R (R Z4866 u78 78) u106 106),Z1082,Z1082⟩,⟨(R u117 Z1911 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),(R Z6694 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z464,Z3784,(R Z7475 u46 46),Z464⟩,⟨(R u121 Z1271 121),Z5025,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,Z5947,Z2059,Z2059⟩,⟨Z2901,Z6858,Z2901,Z2901⟩⟩,⟨⟨Z658,Z4092,(R Z7701 u46 46),Z658⟩,⟨Z1473,(R Z5252 u87 87),Z1473,Z1473⟩,⟨(R u112 Z2273 112),Z6214,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7028 u111 111),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3428,Z7197,(R u4 (R u1 Z90 1) 4)⟩,⟨Z932,(R (R (R Z4755 u32 32) u78 78) u96 96),Z932,Z932⟩,⟨Z1788,(R Z5504 u91 91),Z1788,Z1788⟩,⟨Z2649,Z6506,Z2649,Z2649⟩⟩,⟨⟨Z307,Z3642,(R Z7357 u77 77),Z307⟩,⟨Z1118,Z4912,Z1118,Z1118⟩,⟨Z1959,(R (R Z5641 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u53 Z2759 53),(R Z6744 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z526,Z3830,(R Z7518 u46 46),Z526⟩,⟨Z1316,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1316,Z1316⟩,⟨(R u57 Z2102 57),Z6006,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),(R Z6898 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z712,(R Z4212 u87 87),(R Z7745 u111 111),Z712⟩,⟨Z1510,(R Z5284 u87 87),Z1510,Z1510⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z6270 u77 77),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7066 u77 77),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3491,(R Z7244 u46 46),(R u68 Z161 68)⟩,⟨(R u4 Z984 4),(R (R Z4811 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5534,Z1818,Z1818⟩,⟨(R u60 Z2681 60),(R Z6556 u46 46),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u4 Z351 4),Z3696,(R (R Z7395 u77 77) u111 111),(R u4 Z351 4)⟩,⟨Z1137,(R Z4957 u91 91),Z1137,Z1137⟩,⟨Z1982,Z5675,Z1982,Z1982⟩,⟨(R u53 Z2807 53),(R (R Z6775 u46 46) u77 77),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3873,(R Z7601 u46 46),(R u4 Z564 4)⟩,⟨Z1339,Z5179,Z1339,Z1339⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z6923 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z737,(R (R Z4426 u32 32) u96 96),Z7810,Z737⟩,⟨Z1565,(R (R Z5344 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u112 Z2491 112),Z6322,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R Z3234 u64 64),(R Z7103 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,Z7150,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4462 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5413,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6390 u111 111),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3563,(R (R Z7287 u46 46) u111 111),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),(R Z4847 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2727 53),Z6646,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3738,Z7444,(R u65 Z415 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5000,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2034,(R Z5775 u106 106),Z2034,Z2034⟩,⟨(R Z2880 u64 64),Z6829,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z615,(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7663 u46 46),Z615⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5236 u32 32) u87 87) u96 96),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2235,(R Z6158 u111 111),Z2235,Z2235⟩,⟨(R u60 (R u57 Z3003 57) 60),Z6983,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,(R Z7182 u77 77),(R u65 Z32 65)⟩,⟨Z899,(R Z4735 u78 78),Z899,Z899⟩,⟨Z1738,(R (R Z5454 u91 91) u106 106),Z1738,Z1738⟩,⟨Z2608,Z6454,Z2608,Z2608⟩⟩,⟨⟨(R Z275 u78 78),Z3596,(R Z7332 u77 77),(R Z275 u78 78)⟩,⟨Z1098,(R Z4877 u78 78),Z1098,Z1098⟩,⟨Z1919,(R (R Z5619 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u117 Z2747 117),Z6721,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3792,(R Z7480 u111 111),(R Z490 u106 106)⟩,⟨Z1288,Z5042,Z1288,Z1288⟩,⟨Z2066,(R Z5966 u77 77),Z2066,Z2066⟩,⟨(R u128 Z2905 128),(R Z6871 u111 111),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z666,Z4116,(R Z7715 u111 111),Z666⟩,⟨Z1484,(R Z5259 u87 87),Z1484,Z1484⟩,⟨Z2310,Z6226,Z2310,Z2310⟩,⟨(R (R u60 Z3078 60) u64 64),Z7042,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3446,(R Z7211 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z941,(R (R Z4778 u78 78) u87 87),Z941,Z941⟩,⟨Z1796,(R (R Z5512 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2661,(R Z6517 u46 46),Z2661,Z2661⟩⟩,⟨⟨Z329,Z3649,(R (R Z7366 u46 46) u77 77),Z329⟩,⟨Z1122,(R (R (R Z4924 u32 32) u87 87) u96 96),Z1122,Z1122⟩,⟨Z1965,(R (R Z5646 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z6751,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3839,(R Z7535 u46 46),(R Z543 u91 91)⟩,⟨Z1322,(R (R Z5122 u32 32) u96 96),Z1322,Z1322⟩,⟨(R u121 Z2126 121),(R Z6016 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z6906,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z716,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7760 u111 111),Z716⟩,⟨Z1520,(R Z5303 u87 87),Z1520,Z1520⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6282 u77 77) u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u128 Z3196 128),Z7072,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3500,Z7250,(R u68 Z165 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),(R Z5543 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2695,Z6570,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z365 68),Z3712,(R Z7407 u46 46),(R u68 Z365 68)⟩,⟨Z1151,(R (R Z4966 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1998,Z5698,Z1998,Z1998⟩,⟨(R u53 Z2817 53),Z6781,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3877,(R (R Z7627 u46 46) u111 111),(R u68 Z580 68)⟩,⟨Z1344,(R Z5197 u87 87),Z1344,Z1344⟩,⟨Z2194,(R Z6090 u111 111),Z2194,Z2194⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6933,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z7819 u46 46),(R (R Z754 u77 77) u111 111)⟩,⟨Z1570,(R (R Z5350 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u112 Z2495 112),Z6330,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u128 Z3244 128),(R Z7115 u111 111),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R Z7160 u111 111),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4466 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5429 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6410,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z214 65),Z3572,(R Z7295 u77 77),(R u65 Z214 65)⟩,⟨(R u117 Z1056 117),(R Z4853 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),(R (R Z5603 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),(R Z6658 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3756,(R Z7450 u111 111),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5010,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2046,Z5803,Z2046,Z2046⟩,⟨(R u128 Z2893 128),Z6839,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z621,(R Z4031 u78 78),Z7676,Z621⟩,⟨Z1447,(R (R (R Z5241 u32 32) u87 87) u96 96),Z1447,Z1447⟩,⟨Z2239,Z6174,Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z6992,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3415,(R Z7186 u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨Z911,(R Z4739 u78 78),Z911,Z911⟩,⟨(R Z1760 u106 106),(R Z5462 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6470,Z2613,Z2613⟩⟩,⟨⟨(R Z280 u78 78),Z3613,(R (R Z7340 u77 77) u111 111),(R Z280 u78 78)⟩,⟨Z1105,(R Z4882 u78 78),Z1105,Z1105⟩,⟨Z1937,(R (R Z5624 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z6734,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z512,Z3806,(R Z7486 u111 111),Z512⟩,⟨Z1300,(R Z5072 u87 87),Z1300,Z1300⟩,⟨(R u112 Z2076 112),Z5978,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2917 57),(R Z6879 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4140 u32 32) u96 96),Z7725,(R Z678 u46 46)⟩,⟨(R Z1498 u77 77),(R Z5266 u87 87),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2319 u46 46),(R Z6242 u77 77),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7055 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3467,Z7227,(R u4 Z152 4)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4789 u78 78) u106 106),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1803,(R (R Z5517 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2667,Z6526,Z2667,Z2667⟩⟩,⟨⟨Z334,Z3675,(R (R Z7379 u46 46) u77 77),Z334⟩,⟨Z1126,(R Z4928 u87 87),Z1126,Z1126⟩,⟨Z1970,Z5654,Z1970,Z1970⟩,⟨(R u117 Z2784 117),(R Z6761 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3858,Z7567,(R u4 Z548 4)⟩,⟨Z1329,Z5132,Z1329,Z1329⟩,⟨Z2140,Z6034,Z2140,Z2140⟩,⟨(R u121 Z2937 121),Z6912,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z720,(R (R Z4330 u91 91) u106 106),(R Z7783 u46 46),Z720⟩,⟨Z1535,(R Z5325 u91 91),Z1535,Z1535⟩,⟨Z2415,Z6298,Z2415,Z2415⟩,⟨(R u128 Z3200 128),(R Z7078 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3527,(R Z7254 u111 111),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z5565,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,(R Z6592 u111 111),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z372 68),Z3718,Z7421,(R u68 Z372 68)⟩,⟨Z1186,(R (R Z4980 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2010,Z5726,Z2010,Z2010⟩,⟨(R u53 Z2821 53),Z6788,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3881,(R Z7640 u111 111),(R u68 Z587 68)⟩,⟨Z1352,(R Z5207 u87 87),Z1352,Z1352⟩,⟨Z2200,Z6110,Z2200,Z2200⟩,⟨(R u57 Z2953 57),Z6937,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4437 u32 32) u96 96),(R Z7833 u46 46),(R Z779 u32 32)⟩,⟨Z1595,Z5371,Z1595,Z1595⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z6338 u111 111),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7123,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R (R Z7167 u46 46) u111 111),(R u65 Z22 65)⟩,⟨Z882,Z4499,Z882,Z882⟩,⟨Z1720,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1720,Z1720⟩,⟨Z2597,Z6430,Z2597,Z2597⟩⟩,⟨⟨Z248,Z3583,(R Z7301 u77 77),Z248⟩,⟨(R u117 Z1069 117),(R (R Z4860 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),(R Z6674 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z453,Z3776,(R Z7464 u46 46),Z453⟩,⟨(R u57 Z1251 57),(R Z5017 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2054 u48 48),Z5855,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2897,(R Z6845 u111 111),Z2897,Z2897⟩⟩,⟨⟨Z653,Z4076,(R Z7685 u111 111),Z653⟩,⟨Z1469,(R (R (R Z5246 u32 32) u87 87) u96 96),Z1469,Z1469⟩,⟨(R u60 Z2245 60),Z6200,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u121 Z3037 121),Z7017,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3422,Z7192,(R u68 (R u65 Z63 65) 68)⟩,⟨Z916,(R Z4743 u78 78),Z916,Z916⟩,⟨(R Z1764 u106 106),(R Z5479 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,Z6486,Z2639,Z2639⟩⟩,⟨⟨Z291,Z3633,(R (R Z7349 u46 46) u77 77),Z291⟩,⟨Z1113,(R Z4894 u78 78),Z1113,Z1113⟩,⟨(R Z1949 u46 46),(R (R Z5630 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2755 53),Z6738,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z518,Z3826,Z7502,Z518⟩,⟨Z1311,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1311,Z1311⟩,⟨(R u57 Z2089 57),Z5990,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),Z6890,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z708,(R (R (R Z4201 u32 32) u87 87) u96 96),Z7736,Z708⟩,⟨Z1506,(R (R Z5273 u87 87) u106 106),Z1506,Z1506⟩,⟨(R Z2342 u111 111),(R Z6258 u77 77),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7062 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3472,Z7239,(R u4 Z156 4)⟩,⟨(R u4 Z976 4),(R (R Z4801 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,Z5524,Z1814,Z1814⟩,⟨Z2672,Z6549,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z341 4),Z3689,(R (R Z7388 u46 46) u77 77),(R u4 Z341 4)⟩,⟨Z1132,Z4946,Z1132,Z1132⟩,⟨Z1974,(R Z5666 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2788 117),(R Z6768 u77 77),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3862,Z7580,(R u4 Z557 4)⟩,⟨Z1335,Z5146,Z1335,Z1335⟩,⟨(R Z2159 u46 46),Z6042,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2941 121),(R Z6917 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z724,Z4380,(R Z7799 u46 46),Z724⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5340 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2419,Z6316,Z2419,Z2419⟩,⟨Z3230,Z7089,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3538,(R Z7269 u111 111),(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2716 u124 124),Z6610,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3725,(R Z7430 u46 46),(R u68 Z379 68)⟩,⟨Z1205,(R (R Z4985 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2024 u111 111),Z5743,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2835 117),Z6798,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z602,Z3885,Z7645,Z602⟩,⟨Z1367,(R (R Z5214 u87 87) u91 91),Z1367,Z1367⟩,⟨Z2213,Z6125,Z2213,Z2213⟩,⟨(R u121 Z2977 121),(R Z6943 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z4448 u32 32) u96 96),(R Z7838 u46 46),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5386,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6354,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3327,Z7135,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z4455 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),Z5404,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6374,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3548,(R Z7280 u111 111),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R Z4843 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),Z6634,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3733,Z7439,(R u1 Z398 1)⟩,⟨(R (R Z1229 u87 87) u96 96),Z4993,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2029 u111 111),(R Z5760 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2859,Z6823,Z2859,Z2859⟩⟩,⟨⟨Z608,(R Z3995 u78 78),Z7650,Z608⟩,⟨(R Z1415 u32 32),(R (R Z5225 u87 87) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2224,Z6146,Z2224,Z2224⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6976,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R Z7177 u77 77),(R u65 Z29 65)⟩,⟨Z894,Z4604,Z894,Z894⟩,⟨Z1734,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨Z2602,Z6449,Z2602,Z2602⟩⟩,⟨⟨Z257,Z3593,(R (R Z7316 u46 46) u77 77),Z257⟩,⟨Z1088,(R Z4868 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1913 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R Z6702 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z469,Z3786,(R Z7476 u111 111),Z469⟩,⟨(R u121 Z1279 121),Z5027,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2061 112),Z5954,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u128 Z2902 128),(R Z6859 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z660,Z4104,(R Z7702 u111 111),Z660⟩,⟨Z1474,(R Z5256 u87 87),Z1474,Z1474⟩,⟨(R u112 Z2275 112),(R Z6218 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7031 u46 46) u111 111),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3430,(R Z7198 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z935,(R Z4764 u78 78),Z935,Z935⟩,⟨Z1789,(R (R Z5509 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2658,Z6510,Z2658,Z2658⟩⟩,⟨⟨Z316,Z3644,(R (R Z7358 u46 46) u77 77),Z316⟩,⟨Z1119,(R Z4921 u87 87),Z1119,Z1119⟩,⟨Z1961,(R (R Z5642 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u53 Z2760 53),(R Z6745 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z532,Z3833,Z7520,Z532⟩,⟨Z1317,(R (R Z5118 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u121 Z2121 121),Z6009,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),(R Z6901 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z713,(R (R Z4262 u32 32) u96 96),Z7746,Z713⟩,⟨Z1517,(R Z5286 u87 87),Z1517,Z1517⟩,⟨(R u112 Z2376 112),(R Z6274 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7069,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3493,(R Z7245 u111 111),(R u68 Z162 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5536,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u60 Z2683 60),(R Z6558 u111 111),(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3707,Z7398,(R u4 Z352 4)⟩,⟨Z1141,(R Z4958 u91 91),Z1141,Z1141⟩,⟨Z1984,Z5693,Z1984,Z1984⟩,⟨(R u53 Z2808 53),(R (R Z6776 u77 77) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3874,Z7616,(R u4 Z566 4)⟩,⟨Z1340,(R (R Z5193 u87 87) u91 91),Z1340,Z1340⟩,⟨Z2190,Z6070,Z2190,Z2190⟩,⟨Z2946,(R (R Z6928 u46 46) u77 77),Z2946,Z2946⟩⟩,⟨⟨Z739,(R (R Z4428 u32 32) u96 96),(R (R Z7812 u46 46) u111 111),Z739⟩,⟨Z1566,(R (R Z5346 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6325,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨(R Z3235 u64 64),Z7107,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,(R Z7154 u46 46),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z4463 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6394,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z207 65),Z3564,(R Z7288 u46 46),(R u65 Z207 65)⟩,⟨(R u53 Z1039 53),(R (R Z4849 u78 78) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1871,(R (R Z5599 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z6653,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3739,Z7447,(R u65 Z421 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5002 u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2036,(R Z5779 u106 106),Z2036,Z2036⟩,⟨(R Z2881 u64 64),Z6833,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z618,(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7670 u111 111),Z618⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R (R Z5237 u32 32) u87 87) u96 96) u106 106),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2236 u111 111),Z6162,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3010 57),Z6985,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,(R Z7183 u77 77),(R u65 Z33 65)⟩,⟨Z901,(R (R Z4736 u78 78) u91 91),Z901,Z901⟩,⟨Z1741,(R Z5455 u91 91),Z1741,Z1741⟩,⟨Z2609,Z6455,Z2609,Z2609⟩⟩,⟨⟨(R Z276 u78 78),Z3599,(R Z7333 u77 77),(R Z276 u78 78)⟩,⟨Z1100,(R Z4878 u78 78),Z1100,Z1100⟩,⟨Z1924,(R (R Z5620 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R Z6727 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3801,Z7481,(R (R Z491 u78 78) u106 106)⟩,⟨Z1290,Z5045,Z1290,Z1290⟩,⟨(R u112 Z2070 112),Z5969,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2908,(R Z6874 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z669,Z4118,(R Z7719 u46 46),Z669⟩,⟨Z1495,(R Z5260 u87 87),Z1495,Z1495⟩,⟨Z2313,(R Z6234 u77 77),Z2313,Z2313⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7043,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3452,(R Z7212 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4782 u78 78) u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1797,(R (R Z5513 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2662,(R Z6518 u46 46),Z2662,Z2662⟩⟩,⟨⟨(R Z330 u87 87),Z3651,(R (R Z7367 u77 77) u111 111),(R Z330 u87 87)⟩,⟨Z1123,(R Z4925 u87 87),Z1123,Z1123⟩,⟨Z1966,(R (R Z5648 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u117 Z2780 117),Z6754,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3840,(R Z7542 u46 46),(R Z544 u91 91)⟩,⟨Z1325,(R (R Z5123 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u121 Z2128 121),(R Z6018 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z6907,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z717,(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R Z7763 u46 46) u111 111),Z717⟩,⟨(R Z1526 u32 32),(R Z5305 u87 87),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2412,(R (R Z6284 u77 77) u111 111),Z2412,Z2412⟩,⟨(R u128 Z3197 128),Z7074,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3501,Z7251,(R u68 Z166 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z5558,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2696,Z6578,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z366 68),Z3713,Z7411,(R u68 Z366 68)⟩,⟨Z1153,Z4970,Z1153,Z1153⟩,⟨Z2003,Z5700,Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z6782,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3878,Z7633,(R u68 Z581 68)⟩,⟨Z1346,(R (R Z5198 u87 87) u106 106),Z1346,Z1346⟩,⟨Z2195,Z6094,Z2195,Z2195⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6934,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7820 u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1571,(R (R Z5351 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z6333 u46 46),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨(R u128 Z3246 128),Z7118,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,Z7161,(R u1 Z17 1)⟩,⟨Z859,(R (R Z4467 u32 32) u96 96),Z859,Z859⟩,⟨Z1706,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1706,Z1706⟩,⟨Z2582,Z6418,Z2582,Z2582⟩⟩,⟨⟨(R Z225 u77 77),Z3575,(R Z7296 u77 77),(R Z225 u77 77)⟩,⟨(R u117 Z1058 117),(R Z4854 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1885 53),(R (R Z5604 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R Z6662 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z436 u77 77),Z3757,Z7451,(R Z436 u77 77)⟩,⟨(R u57 Z1242 57),(R Z5012 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2051 u48 48),Z5807,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u128 Z2894 128),Z6842,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z622,(R Z4035 u78 78),(R Z7678 u46 46),Z622⟩,⟨Z1450,(R (R (R Z5242 u32 32) u87 87) u96 96),Z1450,Z1450⟩,⟨(R Z2240 u111 111),Z6182,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3014 57),(R Z6997 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3417,Z7189,(R u4 (R u1 Z38 1) 4)⟩,⟨Z913,(R Z4740 u78 78),Z913,Z913⟩,⟨Z1761,(R (R Z5464 u91 91) u106 106),Z1761,Z1761⟩,⟨Z2623,(R Z6477 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z281,Z3620,(R Z7343 u77 77),Z281⟩,⟨Z1107,(R Z4889 u78 78),Z1107,Z1107⟩,⟨(R Z1945 u46 46),(R (R Z5626 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2752 117),Z6735,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z514,Z3808,Z7490,Z514⟩,⟨Z1302,(R (R Z5075 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2079,Z5981,Z2079,Z2079⟩,⟨(R u57 Z2918 57),(R Z6885 u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z705,Z4143,(R (R Z7727 u46 46) u111 111),Z705⟩,⟨(R Z1499 u77 77),(R Z5267 u87 87),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2320 u46 46),(R Z6246 u77 77),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7056 u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3469,Z7228,(R u4 Z153 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4795 u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1805,(R (R Z5519 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u60 Z2668 60),Z6538,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u4 Z335 4),Z3677,(R (R Z7380 u77 77) u111 111),(R u4 Z335 4)⟩,⟨Z1127,(R Z4932 u87 87),Z1127,Z1127⟩,⟨Z1971,Z5658,Z1971,Z1971⟩,⟨(R u117 Z2785 117),(R Z6764 u77 77),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3859,Z7568,(R u4 Z551 4)⟩,⟨Z1330,Z5134,Z1330,Z1330⟩,⟨Z2145,(R Z6038 u77 77),Z2145,Z2145⟩,⟨(R u121 Z2938 121),(R Z6913 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z721,(R (R Z4369 u32 32) u96 96),(R Z7787 u46 46),Z721⟩,⟨Z1544,(R (R Z5327 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2416,Z6302,Z2416,Z2416⟩,⟨Z3203,(R Z7079 u111 111),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3530,(R Z7261 u46 46),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z5572,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2713 u124 124),Z6594,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3719,Z7423,(R u68 Z373 68)⟩,⟨Z1189,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1189,Z1189⟩,⟨Z2013,Z5730,Z2013,Z2013⟩,⟨(R u53 Z2822 53),(R Z6789 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3882,Z7641,(R u68 Z589 68)⟩,⟨Z1358,(R (R Z5208 u87 87) u91 91),Z1358,Z1358⟩,⟨Z2207,Z6114,Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z6940,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4438 u32 32) u96 96),(R Z7834 u111 111),(R Z780 u48 48)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5373 u106 106),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6340 u111 111),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨(R u128 (R u112 Z3298 112) 128),(R Z7124 u46 46),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R Z7168 u46 46),(R u65 Z24 65)⟩,⟨Z885,Z4520,Z885,Z885⟩,⟨Z1723,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1723,Z1723⟩,⟨Z2598,(R Z6433 u46 46),Z2598,Z2598⟩⟩,⟨⟨Z249,Z3585,(R Z7302 u77 77),Z249⟩,⟨(R Z1070 u87 87),(R (R Z4862 u78 78) u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1905 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),(R Z6678 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z459,Z3778,(R Z7465 u111 111),Z459⟩,⟨Z1256,(R Z5019 u106 106),Z1256,Z1256⟩,⟨(R Z2055 u48 48),Z5858,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2898,Z6846,Z2898,Z2898⟩⟩,⟨⟨Z654,Z4080,Z7691,Z654⟩,⟨Z1470,(R (R Z5248 u87 87) u106 106),Z1470,Z1470⟩,⟨(R u60 Z2256 60),Z6202,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u121 Z3039 121),(R Z7018 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3424,Z7193,(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R Z4745 u78 78),Z917,Z917⟩,⟨Z1765,(R Z5486 u91 91),Z1765,Z1765⟩,⟨Z2645,Z6493,Z2645,Z2645⟩⟩,⟨⟨Z301,Z3635,(R (R Z7350 u77 77) u111 111),Z301⟩,⟨Z1114,(R Z4899 u78 78),Z1114,Z1114⟩,⟨(R Z1950 u46 46),(R (R Z5631 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2756 53),Z6740,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z519,Z3827,(R Z7508 u46 46),Z519⟩,⟨Z1312,(R (R Z5102 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u57 Z2091 57),Z5994,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2926 57),Z6891,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z709,(R (R (R Z4202 u32 32) u87 87) u96 96),(R Z7737 u46 46),Z709⟩,⟨Z1507,(R (R Z5276 u87 87) u106 106),Z1507,Z1507⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6260 u77 77),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3158,(R Z7063 u77 77),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3475,Z7241,(R u4 Z157 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z5526,Z1815,Z1815⟩,⟨(R u60 Z2677 60),Z6550,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u4 Z345 4),Z3690,(R (R Z7389 u77 77) u111 111),(R u4 Z345 4)⟩,⟨Z1134,(R Z4952 u91 91),Z1134,Z1134⟩,⟨Z1975,(R Z5667 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2789 117),(R Z6769 u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3863,(R Z7584 u46 46),(R u4 Z560 4)⟩,⟨Z1336,Z5159,Z1336,Z1336⟩,⟨Z2160,Z6050,Z2160,Z2160⟩,⟨(R u121 Z2942 121),(R Z6919 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z725,(R (R Z4421 u32 32) u96 96),Z7803,Z725⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5341 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2420,Z6317,Z2420,Z2420⟩,⟨Z3231,(R Z7091 u46 46),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3540,Z7272,(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u124 124),(R Z6614 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z387,Z3726,(R Z7431 u111 111),Z387⟩,⟨(R Z1207 u32 32),(R (R Z4986 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2025 u111 111),Z5748,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2843 117),(R Z6802 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z603,Z3886,Z7646,Z603⟩,⟨Z1394,(R (R Z5217 u87 87) u91 91),Z1394,Z1394⟩,⟨Z2215,Z6126,Z2215,Z2215⟩,⟨(R u121 Z2979 121),Z6944,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4450 u32 32) u96 96),(R Z7840 u111 111),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),Z5388,(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6358,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,Z7131,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,(R Z7141 u46 46),(R u1 Z8 1)⟩,⟨(R u1 Z817 1),(R (R Z4456 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1680,Z5408,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6378,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3550,(R Z7283 u46 46),(R u1 Z192 1)⟩,⟨(R u53 Z1032 53),(R Z4844 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),(R Z6638 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3735,(R Z7440 u46 46),(R u1 Z401 1)⟩,⟨(R (R Z1230 u87 87) u96 96),Z4997,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2030,(R Z5767 u106 106),Z2030,Z2030⟩,⟨Z2865,(R Z6825 u46 46),Z2865,Z2865⟩⟩,⟨⟨Z609,(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7656 u46 46),Z609⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5233 u87 87),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2225,Z6150,Z2225,Z2225⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6978 u46 46),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R Z7178 u77 77),(R u65 Z30 65)⟩,⟨Z895,Z4608,Z895,Z895⟩,⟨Z1735,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2605,Z6450,Z2605,Z2605⟩⟩,⟨⟨Z264,Z3594,(R Z7323 u77 77),Z264⟩,⟨Z1090,(R Z4874 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1914 117),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z6716,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3787,Z7477,(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),Z5032,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2064 112),Z5958,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u128 Z2903 128),(R Z6865 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z663,Z4113,(R Z7708 u46 46),Z663⟩,⟨Z1475,(R Z5257 u87 87),Z1475,Z1475⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6222 u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7034 u111 111),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3441,(R Z7199 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z938,(R (R (R (R Z4771 u32 32) u78 78) u87 87) u96 96),Z938,Z938⟩,⟨Z1790,(R (R Z5510 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2659,Z6513,Z2659,Z2659⟩⟩,⟨⟨Z322,Z3645,(R (R Z7359 u77 77) u111 111),Z322⟩,⟨Z1120,(R (R Z4922 u87 87) u91 91),Z1120,Z1120⟩,⟨Z1962,(R (R Z5643 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u53 Z2761 53),Z6746,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3835,Z7525,(R Z540 u91 91)⟩,⟨Z1319,(R (R Z5119 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),Z6902,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z714,(R (R Z4264 u32 32) u96 96),(R Z7755 u46 46),Z714⟩,⟨Z1518,(R Z5291 u87 87),Z1518,Z1518⟩,⟨(R u112 Z2377 112),(R (R Z6278 u46 46) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3183 u46 46),Z7070,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3495,Z7246,(R u68 Z163 68)⟩,⟨(R u4 Z987 4),(R Z4820 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5541,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u60 Z2684 60),(R Z6560 u111 111),(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u4 Z353 4),Z3708,Z7399,(R u4 Z353 4)⟩,⟨Z1146,(R Z4960 u91 91),Z1146,Z1146⟩,⟨Z1986,Z5694,Z1986,Z1986⟩,⟨(R u53 Z2809 53),(R Z6777 u77 77),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3875,(R Z7619 u46 46),(R u68 Z574 68)⟩,⟨Z1342,(R Z5194 u87 87),Z1342,Z1342⟩,⟨Z2191,Z6078,Z2191,Z2191⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z6929 u77 77) u111 111),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z748,(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z7813 u46 46),Z748⟩,⟨Z1568,(R (R Z5347 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u112 Z2493 112),Z6326,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3237,Z7108,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R Z7155 u111 111),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z4464 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R Z5421 u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,Z6402,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z208 65),Z3566,(R Z7290 u111 111),(R u65 Z208 65)⟩,⟨(R u53 Z1041 53),(R Z4850 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z6654,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3741,Z7448,(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),Z5003,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2040,Z5794,Z2040,Z2040⟩,⟨(R Z2883 u64 64),(R Z6835 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z619,(R Z4002 u78 78),Z7671,Z619⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5238 u32 32) u87 87) u96 96),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2237 u111 111),(R Z6170 u77 77),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3011 57),(R Z6988 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R (R Z7184 u46 46) u77 77),(R u65 Z34 65)⟩,⟨Z905,(R Z4737 u78 78),Z905,Z905⟩,⟨Z1744,(R Z5458 u91 91),Z1744,Z1744⟩,⟨Z2610,Z6456,Z2610,Z2610⟩⟩,⟨⟨Z277,Z3601,(R Z7337 u77 77),Z277⟩,⟨Z1101,(R Z4879 u78 78),Z1101,Z1101⟩,⟨Z1928,(R (R Z5621 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u117 Z2749 117),(R Z6732 u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3803,(R (R Z7483 u46 46) u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨Z1291,Z5052,Z1291,Z1291⟩,⟨Z2072,Z5970,Z2072,Z2072⟩,⟨(R u57 Z2914 57),(R Z6875 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4120,(R Z7723 u46 46),(R Z676 u46 46)⟩,⟨(R Z1496 u77 77),(R Z5263 u87 87),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2316 u46 46),(R Z6236 u77 77),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7049 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3456,(R Z7223 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z966 u87 87),(R (R Z4784 u78 78) u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1799,(R (R Z5515 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2665,(R Z6519 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R Z332 u87 87),Z3671,(R (R Z7373 u46 46) u77 77),(R Z332 u87 87)⟩,⟨Z1124,(R Z4926 u87 87),Z1124,Z1124⟩,⟨Z1968,(R (R Z5649 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u117 Z2782 117),Z6755,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3841,(R Z7553 u46 46),(R Z545 u91 91)⟩,⟨Z1326,(R (R Z5125 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2131 u106 106),Z6022,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2935 121),Z6908,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z718,(R Z4322 u91 91),(R Z7764 u46 46),Z718⟩,⟨Z1531,(R Z5313 u91 91),Z1531,Z1531⟩,⟨Z2413,(R Z6286 u77 77),Z2413,Z2413⟩,⟨(R u128 Z3198 128),Z7076,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3503,Z7252,(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z5560,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,(R Z6586 u46 46),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z367 68),Z3715,Z7414,(R u68 Z367 68)⟩,⟨Z1154,Z4977,Z1154,Z1154⟩,⟨Z2004,(R Z5708 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2819 53),Z6783,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3879,Z7634,(R u68 Z583 68)⟩,⟨Z1347,(R Z5202 u87 87),Z1347,Z1347⟩,⟨Z2196,Z6102,Z2196,Z2196⟩,⟨(R u57 Z2951 57),Z6935,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4434 u32 32) u96 96),(R Z7824 u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1572,Z5359,Z1572,Z1572⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6334 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨(R Z3263 u111 111),Z7119,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7163 u46 46),(R u1 Z18 1)⟩,⟨Z864,(R (R Z4468 u32 32) u96 96),Z864,Z864⟩,⟨Z1712,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1712,Z1712⟩,⟨Z2584,Z6422,Z2584,Z2584⟩⟩,⟨⟨Z228,Z3579,(R Z7297 u77 77),Z228⟩,⟨(R u117 Z1059 117),(R Z4858 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1888 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),Z6666,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z440,Z3763,(R Z7457 u46 46),Z440⟩,⟨(R u57 Z1248 57),(R Z5015 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2052 u48 48),Z5823,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2895,Z6843,Z2895,Z2895⟩⟩,⟨⟨Z623,(R (R Z4069 u32 32) u96 96),(R (R Z7682 u46 46) u111 111),Z623⟩,⟨Z1453,(R (R (R Z5243 u32 32) u87 87) u96 96),Z1453,Z1453⟩,⟨(R Z2241 u111 111),Z6190,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3015 57),(R Z7005 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3418,Z7190,(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,(R (R Z4741 u78 78) u106 106),Z914,Z914⟩,⟨(R Z1762 u106 106),(R Z5473 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,(R Z6478 u46 46),Z2634,Z2634⟩⟩,⟨⟨Z289,Z3625,(R Z7344 u77 77),Z289⟩,⟨Z1108,(R Z4890 u78 78),Z1108,Z1108⟩,⟨(R Z1946 u46 46),(R (R Z5627 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2753,Z6736,Z2753,Z2753⟩⟩,⟨⟨Z515,Z3809,(R Z7497 u46 46),Z515⟩,⟨Z1305,Z5079,Z1305,Z1305⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z6886,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z706,Z4167,(R Z7728 u46 46),Z706⟩,⟨Z1500,(R (R Z5268 u87 87) u106 106),Z1500,Z1500⟩,⟨Z2321,(R Z6250 u77 77),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7057 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3470,(R Z7234 u46 46),(R u4 Z154 4)⟩,⟨Z970,(R Z4797 u78 78),Z970,Z970⟩,⟨Z1808,(R (R Z5520 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2669,Z6542,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z339 4),Z3683,(R (R Z7384 u46 46) u77 77),(R u4 Z339 4)⟩,⟨Z1128,(R Z4937 u91 91),Z1128,Z1128⟩,⟨Z1972,Z5659,Z1972,Z1972⟩,⟨(R u117 Z2786 117),(R Z6766 u77 77),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3860,(R Z7574 u46 46),(R u4 Z554 4)⟩,⟨Z1331,Z5136,Z1331,Z1331⟩,⟨Z2151,(R Z6040 u77 77),Z2151,Z2151⟩,⟨(R u121 Z2939 121),(R Z6914 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z722,(R (R Z4370 u32 32) u96 96),(R (R Z7791 u46 46) u111 111),Z722⟩,⟨(R (R Z1547 u78 78) u96 96),Z5329,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2417,Z6306,Z2417,Z2417⟩,⟨Z3209,Z7080,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3531,(R Z7262 u111 111),(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z5582,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2714 u124 124),Z6602,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3721,Z7424,(R u68 Z377 68)⟩,⟨Z1192,(R (R Z4982 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2016,Z5738,Z2016,Z2016⟩,⟨(R u117 Z2833 117),(R Z6790 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3883,Z7643,(R u68 Z590 68)⟩,⟨Z1363,(R (R (R (R Z5209 u32 32) u87 87) u91 91) u96 96),Z1363,Z1363⟩,⟨Z2210,Z6118,Z2210,Z2210⟩,⟨(R u57 Z2955 57),Z6941,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R (R Z4439 u32 32) u96 96),Z7835,(R (R Z781 u32 32) u48 48)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5378 u106 106),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6342,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨(R u128 (R u112 Z3304 112) 128),(R Z7125 u111 111),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7173 u77 77),(R u65 Z25 65)⟩,⟨Z887,Z4536,Z887,Z887⟩,⟨Z1724,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1724,Z1724⟩,⟨Z2599,(R Z6434 u46 46),Z2599,Z2599⟩⟩,⟨⟨Z250,Z3586,(R (R Z7303 u46 46) u77 77),Z250⟩,⟨Z1076,(R (R Z4863 u78 78) u106 106),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z461,Z3780,(R Z7470 u46 46),Z461⟩,⟨(R u121 Z1268 121),Z5021,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2056 u48 48),Z5864,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u128 Z2899 128),(R Z6852 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z655,(R Z4084 u106 106),(R Z7693 u46 46),Z655⟩,⟨Z1471,(R Z5249 u87 87),Z1471,Z1471⟩,⟨(R u60 Z2258 60),Z6206,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3062 60),Z7020,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3425,Z7194,(R u68 (R u65 Z65 65) 68)⟩,⟨Z924,(R Z4746 u78 78),Z924,Z924⟩,⟨Z1782,(R Z5494 u91 91),Z1782,Z1782⟩,⟨Z2647,Z6494,Z2647,Z2647⟩⟩,⟨⟨Z302,Z3637,(R Z7353 u77 77),Z302⟩,⟨Z1116,(R (R Z4908 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1954,(R (R Z5638 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u53 Z2757 53),Z6742,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z520,Z3828,Z7510,Z520⟩,⟨Z1314,(R (R Z5115 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u57 Z2095 57),Z5998,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6892,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z710,(R (R (R Z4203 u32 32) u87 87) u96 96),(R Z7738 u111 111),Z710⟩,⟨Z1508,(R Z5277 u87 87),Z1508,Z1508⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z6262 u77 77),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7064 u46 46) u77 77),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3488,Z7242,(R u4 Z158 4)⟩,⟨(R u4 Z980 4),(R (R Z4804 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,(R Z5532 u106 106),Z1816,Z1816⟩,⟨Z2678,(R Z6553 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z346 4),Z3691,(R (R (R Z7392 u46 46) u77 77) u111 111),(R u4 Z346 4)⟩,⟨Z1135,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1135,Z1135⟩,⟨Z1976,(R Z5668 u106 106),Z1976,Z1976⟩,⟨Z2805,(R Z6773 u77 77),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z561 4),Z3866,Z7586,(R u4 Z561 4)⟩,⟨Z1337,Z5166,Z1337,Z1337⟩,⟨(R Z2161 u46 46),Z6054,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2943 121),(R Z6920 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z731,(R (R Z4423 u32 32) u96 96),(R Z7805 u111 111),Z731⟩,⟨Z1553,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨Z2421,Z6318,Z2421,Z2421⟩,⟨(R Z3232 u64 64),Z7096,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3545,(R Z7275 u111 111),Z175⟩,⟨(R u68 Z1016 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2718 u124 124),(R Z6618 u111 111),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3729,Z7434,(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R (R Z4987 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2026,(R Z5755 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2844 117),Z6809,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z605,(R Z3975 u78 78),Z7647,Z605⟩,⟨(R u60 Z1398 60),(R (R Z5220 u87 87) u91 91),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2217,Z6130,Z2217,Z2217⟩,⟨(R u121 Z2981 121),(R Z6955 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4452 u32 32) u96 96),(R (R Z7843 u46 46) u111 111),(R u112 Z791 112)⟩,⟨Z1659,Z5393,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6362,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3321,Z7132,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40242 ok40242)
