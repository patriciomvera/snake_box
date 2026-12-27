import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28739 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (node (lf 12416524453) (lf 11677859886) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172896167501956) (lf 6936669404126758780942) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909411) (lf 104464745218086) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 229381) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 12483166266) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 10738630676) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 1153049060707205182) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 918828887084204060) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 1144031961552912470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317923927) (lf 8191183113528157863958) (lf 65427317923927) (lf 65427317923927)) (lf 9445872513900345131196)) (node (node (lf 4228079631) (lf 138546787516444) (lf 4228079631) (lf 4228079631)) (node (lf 139100906021037) (lf 140752723689542) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248690337) (lf 846773497706807344) (lf 17248690337) (lf 17248690337)) (lf 3260709))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 113261777895476) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 7305658328797149446158) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 104465416306736) (lf 1859787) (lf 1859787))) (node (node (lf 81000833945388945089052676) (lf 12080021511) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 125358016593996) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125297862) (lf 1153022669609173012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056419) (lf 1153040265150922822) (lf 2056419) (lf 2056419))) (node (node (lf 954862087250813060) (lf 12080021532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716906541208) (lf 15435956326) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 1153049058022850582) (lf 122609976533143) (lf 122609976533143)) (lf 140204310388927)) (node (node (lf 11476967587) (lf 11543167020) (lf 11476967587) (lf 11476967587)) (node (lf 1040447) (lf 81373255860236) (lf 1040447) (lf 1040447)) (node (lf 57731139018789) (lf 855787294031331388) (lf 57731139018789) (lf 57731139018789)) (lf 3522863))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 139650057355316) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 104463134605326) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 7969885253729721565240) (lf 16980484325) (lf 16980484325))) (node (node (lf 927820697673220230) (lf 13690830853) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959873587) (lf 9371909873022863589454) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 122055723565076) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 17181769832) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 1026932871938015260) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 1130506870629826582) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 8560081968405024210970) (lf 14564368537) (lf 14564368537)) (lf 3383707)) (node (node (lf 125906229502117) (lf 125355869110316) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650796044462) (lf 7231916387398939181068) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003056068993060733092) (lf 13288865862) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440955))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 15301640246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124496039062568972) (lf 1153043559927758862) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 8191291220809935880252) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 14362386518) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 9371972926716181774420) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 10738647062) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1040507)) (node (node (lf 10403070090) (lf 1144030862041055260) (lf 10403070090) (lf 10403070090)) (node (lf 68723570860085) (lf 2056352) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604055) (lf 127553684439066) (lf 8523604055) (lf 8523604055)) (lf 3293461)) (node (node (lf 1035923583015338118) (lf 9371783754641110941742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 17181016076) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 8560118002699601379364) (lf 62129454243941) (lf 62129454243941)) (lf 3375437)))) (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 98962086740020) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 792721504877281294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 17181229094) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 783720902088310828) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 927853680941187148) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364581849158054887438) (lf 6493992585651732906004) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811091) (lf 8191291225207982391364) (lf 811091) (lf 811091))) (node (node (lf 29139004465171) (lf 94564040146972) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638441930791) (lf 126451354222682) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038389123694614) (lf 7969840199041750106134) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087)) (node (node (lf 6375530511) (lf 1144052852273938460) (lf 6375530511) (lf 6375530511)) (node (lf 138551150198956) (lf 16846143582) (lf 138551150198956) (lf 138551150198956)) (node (lf 140752388227232) (lf 936845490254381104) (lf 140752388227232) (lf 140752388227232)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 963869282344288308) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 6936768483318561112078) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 114361021104176) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 774698310208405636) (lf 102263507337270) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494582086001678942224) (lf 13691125836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092566125265038) (lf 104463537258516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859763) (lf 8560262142076933308496) (lf 1859763) (lf 1859763))) (node (node (lf 118207768879251) (lf 116553870131228) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416516248) (lf 17046683760) (lf 12416516248) (lf 12416516248)) (node (lf 8191327264458147414166) (lf 855771900465889306) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445881521099734106302)) (node (node (lf 1351717) (lf 918828889500385324) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 720660612170072076) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 999902482107449404) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424565))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 12482723894) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 1153029266276384782) (lf 13893214411) (lf 13893214411)) (node (lf 16980484269) (lf 8191291218610912624696) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 113258623877198) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 125358150811726) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 1153049057888632852) (lf 6107586627) (lf 6107586627)) (lf 1135041811574325428)) (node (node (lf 10805780629) (lf 1135019264605519900) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 1130506870898262042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844702937114) (lf 8191183115727181119514) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260681)) (node (node (lf 8412526040113556504708) (lf 138550008840236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926021685304) (lf 7674674273965792755724) (lf 175926021685304) (lf 175926021685304)) (node (lf 108203214782563847118798918) (lf 1044949473497514064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935))) (node (node (node (lf 1384581) (lf 3441021) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 17046683702) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 6936651393026784149524) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 127555966140476) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252850316) (lf 15301640197) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 1144030862041284692) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 7305658333195195957270) (lf 134704738771141) (lf 134704738771141)) (lf 2089211)) (node (node (lf 102264984453258) (lf 1144031961552699420) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094074925) (lf 15235055652) (lf 4094074925) (lf 4094074925)) (node (lf 17114587343) (lf 792723705108496420) (lf 17114587343) (lf 17114587343)) (lf 3375389)) (node (node (lf 7046766631) (lf 113261375242286) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 6936642382528994508814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227497) (lf 1153049058962374692) (lf 62129454227497) (lf 62129454227497)) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 837768492777685044) (lf 3959808043) (lf 3959808043)) (node (lf 7896134315035445444742) (lf 936836692953399310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 7010591507102250238000) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 95666437537838) (lf 13624369291) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 116561923440716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945487) (lf 96766955749396) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023669) (lf 122058944790596) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 1135001672419213340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508503) (lf 139646433362010) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 8191210135125922136086) (lf 122610110881943) (lf 122610110881943)) (lf 14093884496544365527102)) (node (node (lf 1288081174635429910) (lf 7895990184446622285868) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 4228341807) (lf 720654015100207116) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 140749300826160) (lf 827491) (lf 827491)) (lf 3440941))) (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 12080332852) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 7305739393590442262542) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 17181311024) (lf 7584194637) (lf 7584194637))) (node (node (lf 918828891648401540) (lf 1089590) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318457409704) (lf 7896161339924160348238) (lf 97318457409704) (lf 97318457409704)) (node (lf 12396576851988690042896) (lf 107762072190996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566565) (lf 1153043564356943952) (lf 8389566565) (lf 8389566565))) (node (node (lf 117657878806662) (lf 139646432886812) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 1130488178395004942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798001593970114710) (lf 10738679834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249067261)) (node (node (lf 88253503491431971867082756) (lf 9371900847131911159852) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 846764700271607820) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644037) (lf 12751994942) (lf 134705812644037) (lf 134705812644037)) (lf 3408183))) (node (node (node (lf 335879) (lf 3359091) (lf 335879) (lf 335879)) (node (lf 130304812916909) (lf 13825065014) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 114358739402766) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 127555697705016) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 116557158760532) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 1135020364117442638) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916691) (lf 84672461881366) (lf 14295916691) (lf 14295916691)) (lf 8523800631)) (node (node (lf 14563942553) (lf 113257214492700) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 1130525562596212762) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 1153025968546758682) (lf 52232909938767) (lf 52232909938767)) (lf 3244301)) (node (node (lf 88858040197222780681601030) (lf 9297969756748374245422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 107761535320076) (lf 1597507) (lf 1597507)) (node (lf 135805324288167) (lf 2097312) (lf 135805324288167) (lf 135805324288167)) (lf 3506497))) (node (node (node (lf 1646737) (lf 3359103) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 9371900854828492554298) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027697860) (lf 84672327663636) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856913489) (lf 1153049060572987452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 917509) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1026938369496268886) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070630109380) (lf 7010555464011580047382) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 14020088513050675347516)) (node (node (lf 33537050976269) (lf 139646433181724) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107757) (lf 15235219512) (lf 8389107757) (lf 8389107757)) (node (lf 17248805081) (lf 11007164452) (lf 17248805081) (lf 17248805081)) (lf 3490077)) (node (node (lf 3825606697) (lf 963865985285799982) (lf 3825606697) (lf 3825606697)) (node (lf 117111747322053) (lf 720658413281001486) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108541542568) (lf 8560081975002093977638) (lf 128108541542568) (lf 128108541542568)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 9371783757939645825076) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 140748226936846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 1153022671488221232) (lf 1958115) (lf 1958115))) (node (node (lf 42333143965709) (lf 11678031918) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 9371909871923351961676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 7674674278363839266836) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007219) (lf 1153049061109858372) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 837768490630152220) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 15301738596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976631495) (lf 8191327228716233981974) (lf 122609976631495) (lf 122609976631495)) (lf 141304358953151)) (node (node (lf 2617548835) (lf 6862999537914772619308) (lf 2617548835) (lf 2617548835)) (node (lf 516151) (lf 720657313635139596) (lf 516151) (lf 516151)) (node (lf 1859779) (lf 12349341752) (lf 1859779) (lf 1859779)) (lf 3359023))) (node (node (node (lf 1220741) (lf 3539303) (lf 1220741) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 126455917625396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 1153022669206519822) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 104465953177656) (lf 7315693613) (lf 7315693613))) (node (node (lf 113809185431691) (lf 12482723845) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318323159184) (lf 9371900865823608832078) (lf 97318323159184) (lf 97318323159184)) (node (lf 14027448465) (lf 114359142055956) (lf 14027448465) (lf 14027448465)) (node (lf 7852564533) (lf 17181638744) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 1135009369000722460) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559987) (lf 140752723230734) (lf 105016045559987) (lf 105016045559987)) (node (lf 1549287205854838808) (lf 90170288537626) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3416479)) (node (node (lf 125906229436579) (lf 9371909854331165917228) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819316910) (lf 1044923083876270092) (lf 12819316910) (lf 12819316910)) (node (lf 134705543946405) (lf 936856485370658884) (lf 134705543946405) (lf 134705543946405)) (lf 3211577))) (node (node (node (lf 598057) (lf 3539315) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 117653784674358) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1153040261392826382) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 107764756545596) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456911) (lf 14227767303) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 117661971955796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 828750302433181718) (lf 1744981) (lf 1744981)) (lf 17114783975)) (node (node (lf 6107144219) (lf 963886874261880860) (lf 6107144219) (lf 6107144219)) (node (lf 4094124061) (lf 138001461280830) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 1153035864151556122) (lf 6376087631) (lf 6376087631)) (lf 3162383)) (node (node (lf 783718705347707014) (lf 11677384750) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14161584323) (lf 118756651761676) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 6936768495413189017636) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260741))) (node (node (node (lf 7379454317793767374980) (lf 3473791) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1135009369000984634) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 828750302298963988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 122058542137406) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 17046683653) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1144031961552732246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 7305739397988488773654) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304224719037)) (node (node (lf 10478020865789331144716) (lf 1144039658134208540) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570810909) (lf 1130525565012131902) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248805025) (lf 936839992696242214) (lf 17248805025) (lf 17248805025)) (lf 3490079)) (node (node (lf 11879653543) (lf 11677679662) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 82472901722126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909421) (lf 101166210285606) (lf 909421) (lf 909421)) (lf 3244369))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 1135002771931398190) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 84671925010446) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 8191246172719034187814) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 1089564) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 1135009369001164858) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 999887088139354132) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 8560181070686570725444) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 927836086473162780) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930803) (lf 138552827412566) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232775720983) (lf 1153022669743390742) (lf 52232775720983) (lf 52232775720983)) (lf 1153060609606975676)) (node (node (lf 6375563279) (lf 139646433361948) (lf 6375563279) (lf 6375563279)) (node (lf 139100905971885) (lf 15235416144) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752388292816) (lf 855780696961564720) (lf 140752388292816) (lf 140752388292816)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3375461) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 8412670159695316156468) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 91268994875406) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 1153025970023153712) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 12080701492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703087) (lf 9371972922318135263308) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 103364025614356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056403) (lf 122059079008326) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 1135006070465789980) (lf 1237015) (lf 1237015)) (node (lf 12416614568) (lf 138553901154406) (lf 12416614568) (lf 12416614568)) (node (lf 135804653068439) (lf 792721505682587674) (lf 135804653068439) (lf 135804653068439)) (lf 140204310257855)) (node (node (lf 12013838499) (lf 837764094731173932) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148527) (lf 720658413146783756) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 882808891795603516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309873))) (node (node (node (lf 319495) (lf 3539307) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 927843783054671926) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 1153025967741452302) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 108863999754296) (lf 15906676941) (lf 15906676941))) (node (node (lf 927837190414786694) (lf 13691297868) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550840499) (lf 113257214591054) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 127553281785876) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 1153049062854688862) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780631) (lf 1035940071326973980) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 1130507970141470742) (lf 105015911276715) (lf 105015911276715)) (node (lf 977398781112287384) (lf 1153018271965249562) (lf 977398781112287384) (lf 977398781112287384)) (lf 3178761)) (node (node (lf 6641602578041397330052) (lf 126455380754476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228325425) (lf 96766418878476) (lf 4228325425) (lf 4228325425)) (node (lf 9003074083391570215076) (lf 1044943975939375174) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473723))) (node (node (node (lf 1646727) (lf 3375485) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 15435874358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 1153049057485979662) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 118759872987196) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879587985) (lf 1144031962022789206) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 126458065109076) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 999887088273571862) (lf 119311307530437) (lf 119311307530437)) (lf 1007707)) (node (node (lf 12483518610) (lf 117653784674332) (lf 12483518610) (lf 12483518610)) (node (lf 33539064438813) (lf 138003608764510) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523604047) (lf 17181130778) (lf 8523604047) (lf 8523604047)) (lf 3326229)) (node (node (lf 1384489) (lf 918829989012013102) (lf 1384489) (lf 1384489)) (node (lf 55530505150531) (lf 1153043559793541132) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243913) (lf 8191201135623248773156) (lf 62129454243913) (lf 62129454243913)) (lf 3391821)))) (node (node (node (node (lf 155659) (lf 3211609) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 12080037940) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 828750301896310798) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 1153043561538371622) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 94566925910060) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904783) (lf 113263388508236) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644899552838074382) (lf 90169885884436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811059) (lf 8560226106682844512324) (lf 811059) (lf 811059))) (node (node (lf 29139004497941) (lf 1035922479140667420) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638441930775) (lf 15435874394) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110882003) (lf 103364159832086) (lf 122610110882003) (lf 122610110882003)) (lf 14093884496544902529118)) (node (node (lf 6375858199) (lf 6641611587432091074604) (lf 6375858199) (lf 6375858199)) (node (lf 138551150149804) (lf 15571116136) (lf 138551150149804) (lf 138551150149804)) (node (lf 1153043564894748832) (lf 11812470832) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 8412679166894570913844) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094345) (lf 7674638246268285353998) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 118759067680816) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 116557158711350) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524526761) (lf 1144026463994773580) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781650092016033906830) (lf 7305793440084505690132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1728691) (lf 122059750096976) (lf 1728691) (lf 1728691))) (node (node (lf 83573018345606) (lf 117653515976732) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716906541208) (lf 139654889193596) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571222) (lf 891800697484918810) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445881521099733975230)) (node (node (lf 55528894275619) (lf 112161729380396) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216705583) (lf 84671790792716) (lf 69823216705583) (lf 69823216705583)) (node (lf 134706081112293) (lf 1044938478381236284) (lf 134706081112293) (lf 134706081112293)) (lf 3473717))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 13690830902) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 108861181181966) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 118759604551736) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473615) (lf 13825515598) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 126457662455886) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 720660612841160726) (lf 6107586579) (lf 6107586579)) (lf 2023543)) (node (node (lf 12416393365) (lf 1144026463994478620) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 1130507970409906202) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 1153022670011826202) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293449)) (node (node (lf 8412526040113757855876) (lf 139649520484396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 175926021685296) (lf 101164465455116) (lf 175926021685296) (lf 175926021685296)) (node (lf 108203214782563847118798886) (lf 14496825432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375425))) (node (node (node (lf 1646725) (lf 3473789) (lf 1646725) (lf 1646725)) (node (lf 26941189349415) (lf 112162668904506) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 82473304375316) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 17181409340) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 15301910628) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 138552693194836) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 91269531746326) (lf 119311307415701) (lf 119311307415701)) (lf 2056379)) (node (node (lf 15944730714125) (lf 7516930076) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 15235072038) (lf 4094074909) (lf 4094074909)) (node (lf 140202699579599) (lf 828752502127525924) (lf 140202699579599) (lf 140202699579599)) (lf 3391773)) (node (node (lf 3288670245) (lf 9298086850338686091310) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115941660810297348) (lf 81373390077966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 6789194543922755797030) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539277)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775267) (lf 8412553066105004310580) (lf 3959775267) (lf 3959775267)) (node (lf 8486430125394151096454) (lf 10738581518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 7231952435987167510576) (lf 2056429) (lf 2056429))) (node (node (lf 7453250302387237781643) (lf 837765197128482862) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 9371900864724097204300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 8191147083631627206676) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056437) (lf 127556503011396) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840614172431630340) (lf 1144008871808172060) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 16912449626) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 1153025968278323222) (lf 135804250415303) (lf 135804250415303)) (lf 115457101795695841518534718)) (node (node (lf 1288081174635429902) (lf 783720899202629676) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 516155) (lf 6493893502061884063756) (lf 516155) (lf 516155)) (node (lf 843875) (lf 846777895753318456) (lf 843875) (lf 843875)) (lf 3457325))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 90671650296583557193433100) (lf 1144013269855060020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270279) (lf 7674674275065304383502) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 1153043562209460272) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 442375) (lf 1171471) (lf 1171471)) (node (lf 797232803100295312) (lf 954876378217087054) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396716465226540187664) (lf 8191237155624174780436) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566549) (lf 1153049061915164752) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 1026922976333217820) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 124805308334094) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 999887088542007322) (lf 1777753) (lf 1777753)) (lf 17249059068)) (node (node (lf 88255274414894044227608580) (lf 963864884297777196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341879) (lf 936836692819181580) (lf 8523341879) (lf 8523341879)) (node (lf 134705812644005) (lf 999903581619077182) (lf 134705812644005) (lf 134705812644005)) (lf 3424567))) (node (node (node (lf 598023) (lf 3391859) (lf 598023) (lf 598023)) (node (lf 130304007577741) (lf 963886874261880886) (lf 130304007577741) (lf 130304007577741)) (node (lf 927853687049044106) (lf 1153035863346249742) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523751535) (lf 17181376568) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436219409) (lf 1026937272199315540) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 138552290541646) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 8191048005539336503318) (lf 14430134467) (lf 14430134467)) (lf 7986798679)) (node (node (lf 14564139161) (lf 13825064988) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 124805711134758) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 107762474844186) (lf 69825364451415) (lf 69825364451415)) (lf 3260685)) (node (node (lf 88859811120685952419553286) (lf 927837185984872494) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4765294659) (lf 108861046964236) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 1044957170078908510) (lf 128108608413863) (lf 128108608413863)) (lf 3522881))) (node (node (node (lf 1384601) (lf 3383707) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 963872580879171642) (lf 34637770711055) (lf 34637770711055)) (node (lf 936861435992506508) (lf 1153006176934510612) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722499121) (lf 108864402407486) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 917511) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 117655261102166) (lf 134702859460757) (lf 134702859460757)) (node (lf 972894631594852500) (lf 96767089967126) (lf 972894631594852500) (lf 972894631594852500)) (lf 1711436586065756220)) (node (node (lf 10478020865789331144716) (lf 125351842578460) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107741) (lf 15235252284) (lf 8389107741) (lf 8389107741)) (node (lf 14967054497) (lf 1044925284241702948) (lf 14967054497) (lf 14967054497)) (lf 3522845)) (node (node (lf 7046832169) (lf 117659421818926) (lf 7046832169) (lf 7046832169)) (node (lf 125907840344261) (lf 6124994650483552600078) (lf 125907840344261) (lf 125907840344261)) (node (lf 1049465172316979368) (lf 1153018272770555942) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 112162266251316) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 6936714440123032567822) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 103365904662576) (lf 2056431) (lf 2056431))) (node (node (lf 42334217707533) (lf 954862082686615559) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 112157702963276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 101165002326036) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023651) (lf 114362497499206) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 918833285130780700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1144039658134306916) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 122055857782806) (lf 122609976631447) (lf 122609976631447)) (lf 141304358887647)) (node (node (lf 2885984291) (lf 98967589650476) (lf 2885984291) (lf 2885984291)) (node (lf 8523341879) (lf 6051198665889813790732) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 999900283084193848) (lf 1859747) (lf 1859747)) (lf 3408175))) (node (node (node (lf 1351813) (lf 3260777) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307602444) (lf 12080513076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012101) (lf 7674692289463813898254) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 1153025970560024632) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198713999) (lf 12483338298) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 963883575995449422) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 1153035863748902932) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 1153043564893814872) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 1144016568389681180) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559979) (lf 140754333843470) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384981) (lf 91269800181786) (lf 14564384981) (lf 14564384981)) (lf 3449251)) (node (node (lf 99517413531813) (lf 94565516918828) (lf 99517413531813) (lf 99517413531813)) (node (lf 17047216314) (lf 140748226920460) (lf 17047216314) (lf 17047216314)) (node (lf 9003074085041039229124) (lf 13154648132) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277113))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 14362001462) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386436) (lf 122055320911886) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 7969885255928744820796) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940559) (lf 1144030862041055239) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 9371909876321398472788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 846764700942696470) (lf 46734814781461) (lf 46734814781461)) (lf 17114783959)) (node (node (lf 50031738724379) (lf 1026937269984591900) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107771) (lf 124807858618438) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 118757591285786) (lf 8523604059) (lf 8523604059)) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 1135002771930923054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624729795) (lf 8191327223218675843084) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 96768029491236) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342661))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 1144016568389943354) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027648652) (lf 846764700808478740) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510795824) (lf 127556100358206) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 125358687682646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070629994644) (lf 7674674279463350894614) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 141304224653501)) (node (node (lf 1812127759) (lf 126451354222620) (lf 1812127759) (lf 1812127759)) (node (lf 68723570745373) (lf 15235317828) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248755921) (lf 11141382182) (lf 17248755921) (lf 17248755921)) (lf 3522847)) (node (node (lf 12416524455) (lf 1135002771931217966) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 8191029986742780477454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893027) (lf 8560118003799113007142) (lf 893027) (lf 893027)) (lf 3342673))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 12416589993) (lf 138550143057966) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 8559982882616152113166) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 8191291208715307974694) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 1105948) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 138550948364346) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 1044923084413141012) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 1153030369411907652) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 954857684640038940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 139652339056726) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 7305757412386998288406) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609606910140)) (node (node (lf 6375858203) (lf 16912449564) (lf 6375858203) (lf 6375858203)) (node (lf 103916332548268) (lf 15235481688) (lf 103916332548268) (lf 103916332548268)) (node (lf 122060287901856) (lf 882802294725836848) (lf 122060287901856) (lf 122060287901856)) (lf 3326245))) (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 116560312827956) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 8191102044336818536462) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 107763951239216) (lf 2056363) (lf 2056363))) (node (node (lf 112711552835723) (lf 1144013269854748677) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 126457528238156) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 8191201126827155750932) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056371) (lf 1153043563685855302) (lf 2056371) (lf 2056371))) (node (node (lf 5838921751) (lf 1144013269854748700) (lf 5838921751) (lf 5838921751)) (node (lf 12416614552) (lf 139653412798566) (lf 12416614552) (lf 12416614552)) (node (lf 135804116066455) (lf 828750302701617178) (lf 135804116066455) (lf 135804116066455)) (lf 140203773386943)) (node (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 4228341815) (lf 6936651388628737638412) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280612) (lf 936852087324147772) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375413))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 954865381221548086) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 107761669537806) (lf 6107537483) (lf 6107537483)) (node (lf 15906676909) (lf 8191246182614638837816) (lf 15906676909) (lf 15906676909))) (node (node (lf 927837190347636870) (lf 963883578881130574) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148170915) (lf 13825163342) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 17181081620) (lf 6107603027) (lf 6107603027)) (lf 16443547829)) (node (node (lf 12416393367) (lf 112157702848540) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 15234940950) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002698) (lf 7010591495007622332442) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529)) (node (node (lf 8412490009117514285188) (lf 11543642156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094107697) (lf 1153018271025725452) (lf 4094107697) (lf 4094107697)) (node (lf 1892455) (lf 13959954512) (lf 1892455) (lf 1892455)) (lf 3506491))) (node (node (node (lf 1187973) (lf 3391869) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 917558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 720658413683654676) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 8191327249606954909756) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 737285) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995749) (lf 9371981933915436531796) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530389) (lf 1044923084547358742) (lf 119311307530389) (lf 119311307530389)) (lf 1007675)) (node (node (lf 12483518602) (lf 117655261069340) (lf 12483518602) (lf 12483518602)) (node (lf 68723570860077) (lf 127558583844968) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967038159) (lf 1153043560733065242) (lf 14967038159) (lf 14967038159)) (lf 3162391)) (node (node (lf 3288670247) (lf 112161863598126) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 1153049057351761932) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243881) (lf 17181212708) (lf 62129454243881) (lf 62129454243881)) (lf 3440973)))) (node (node (node (node (lf 286731) (lf 3227993) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 7527109350565335220276) (lf 3154485291) (lf 3154485291)) (node (lf 127007486173379) (lf 846764700405825550) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 1153049059096592422) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 11543085061) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 9298086866831360507980) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 6789194534027151147028) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 8560262135479863541828) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 94565516541980) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170178103) (lf 917594) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311441748119) (lf 8191201127926667378710) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 6375858191) (lf 7527055302971760164908) (lf 6375858191) (lf 6375858191)) (node (lf 1564735) (lf 2097379) (lf 1564735) (lf 1564735)) (node (lf 140751985574048) (lf 999895885037682736) (lf 140751985574048) (lf 140751985574048)) (lf 3375405))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 96766553096206) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 122057602613296) (lf 7584194661) (lf 7584194661))) (node (node (lf 7527046280383705464964) (lf 126452763508790) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526737) (lf 138552156323916) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 7674728321559367811092) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 17181573200) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963853893275631750) (lf 7516635164) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 124805308317708) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 936836693758705690) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099197104318)) (node (node (lf 55528894308389) (lf 113261241024556) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 792721504743063564) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 140750106132540) (lf 130307766132933) (lf 130307766132933)) (lf 3522869))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 954876376337989686) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 8191246159524894654478) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 8191327247407931654200) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5435957263) (lf 1144027563976278094) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 9371981930616901648462) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 6936669408524805292054) (lf 14430150867) (lf 14430150867)) (lf 8523800679)) (node (node (lf 14563877013) (lf 954876376337989660) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 15234973722) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825607806998102042) (lf 103364428267546) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326217)) (node (node (lf 1368103) (lf 810743596478529582) (lf 1368103) (lf 1368103)) (node (lf 175926021652528) (lf 103363488743436) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563297027211302) (lf 14899478622) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408193))) (node (node (node (lf 1253521) (lf 3506557) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 113262180548666) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323533) (lf 1153003977911222292) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 8560289152679581302844) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 15301640199) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 139652204838996) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 1153012774138593302) (lf 134704738771093) (lf 134704738771093)) (lf 2072701)) (node (node (lf 33537051025429) (lf 737308) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107765) (lf 1044959919260631078) (lf 8389107765) (lf 8389107765)) (node (lf 139652943757518) (lf 846766900637040676) (lf 139652943757518) (lf 139652943757518)) (lf 3440925)) (node (node (lf 3825541157) (lf 116559910174766) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311491) (lf 8191020979543525720078) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659625) (lf 7010555472807673069606) (lf 128108608659625) (lf 128108608659625)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 3959775243) (lf 102266661453876) (lf 3959775243) (lf 3959775243)) (node (lf 8486466154191170060422) (lf 999887087736700942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 101166881374256) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 918829990421299246) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 963882477960216652) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439695047) (lf 1153018271562596372) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007267) (lf 17181474884) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840616371656237060) (lf 11677319196) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855654) (lf 17046683738) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 8560181045397803286550) (lf 119311441649815) (lf 119311441649815)) (lf 141304358953199)) (node (node (lf 10551960982613441822734) (lf 95669054717996) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8523341883) (lf 6936615359831718608908) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 855785095008075832) (lf 1876195) (lf 1876195)) (lf 3506477))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 101164599672846) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 103366441533496) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301985295) (lf 954865384510095418) (lf 5301985295) (lf 5301985295)) (node (lf 97318457409680) (lf 116562057658446) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027448525) (lf 1153029266679037972) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 122060286967896) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 102262098051100) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 1130507969604599822) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691760790363645214744) (lf 1044923084815794202) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162371)) (node (node (lf 99517413499043) (lf 963864885774172204) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 10738565132) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 1044939577892864062) (lf 128108474179749) (lf 128108474179749)) (lf 3473719))) (node (node (node (lf 598033) (lf 3424627) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 14227767350) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 118756785979406) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1153043562746331192) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 14227767301) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 139651802185806) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 1153006177068728342) (lf 14430134419) (lf 14430134419)) (lf 7986798647)) (node (node (lf 1269787) (lf 1135020364117164060) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 124806382223408) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 108861986488346) (lf 6376087639) (lf 6376087639)) (lf 3293453)) (node (node (lf 127005338443943) (lf 954858784151748654) (lf 127005338443943) (lf 127005338443943)) (node (lf 13356277955) (lf 114358605185036) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 140752387833950) (lf 131407143297191) (lf 131407143297191)) (lf 3547567))) (node (node (node (lf 1646745) (lf 3408255) (lf 1646745) (lf 1646745)) (node (lf 91276186993368266130636814) (lf 117660227125306) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 738678309751390228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 114361960628286) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 16912449541) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 14362034262) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070630109332) (lf 1153018271696814102) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1711436586065690684)) (node (node (lf 1279055281468424212) (lf 15301640220) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 33538661785629) (lf 1044959920737026108) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248805073) (lf 792724804620124198) (lf 17248805073) (lf 17248805073)) (lf 3359007)) (node (node (lf 7046897705) (lf 9298122879135705120814) (lf 7046897705) (lf 7046897705)) (node (lf 125908377215173) (lf 6936651389728249266190) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108541313192) (lf 7010591501604692099110) (lf 128108541313192) (lf 128108541313192)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 9371864822732938641460) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 90169483231246) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 8191201142220318539824) (lf 1958091) (lf 1958091))) (node (node (lf 42334217805837) (lf 12080021509) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 13690945612) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 8191183112428646236180) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023635) (lf 8560226107782356140102) (lf 2023635) (lf 2023635))) (node (node (lf 954846693886673028) (lf 954862082686615580) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655861) (lf 138553766936676) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 17181098006) (lf 118211661586583) (lf 118211661586583)) (lf 141304358887615)) (node (node (lf 3422855203) (lf 9297969755648862617644) (lf 3422855203) (lf 3422855203)) (node (lf 516143) (lf 6936642381429482881036) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1044936279357980728) (lf 1876069) (lf 1876069)) (lf 3440943))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 1144013269855240244) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 103363622961166) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 107764488110136) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198697611) (lf 963882479369502796) (lf 113811198697611) (lf 113811198697611)) (node (lf 3691421747) (lf 8486466157483194499150) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 118757188632596) (lf 14027432081) (lf 14027432081)) (node (lf 16980549861) (lf 1153049062452035672) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893717) (lf 954875276826345500) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 15234924564) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384921) (lf 8560036932408750424090) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 125905692598437) (lf 11543461932) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796044462) (lf 6936714439023520940044) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229092) (lf 1044942876427747396) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359035))) (node (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1144031961552699446) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 127552879132686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927727) (lf 8191246184813662093372) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 117653784674309) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593222676) (lf 14227816532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 855771900197453846) (lf 48933972254741) (lf 48933972254741)) (lf 16577781975)) (node (node (lf 6107389979) (lf 116555749425180) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 124808529707088) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 8191327230915257237530) (lf 69825364418639) (lf 69825364418639)) (lf 3195157)) (node (node (lf 1035920284480454790) (lf 102266258800686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14161600707) (lf 122055186694156) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 8560081973902582349860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227975))) (node (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 125356808634426) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1695823) (lf 855771900063236116) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 17181425726) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 810742494416699420) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 126458199326806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 7969822184643240591382) (lf 1761367) (lf 1761367)) (lf 139104664527037)) (node (node (lf 4228079639) (lf 15435874332) (lf 4228079639) (lf 4228079639)) (node (lf 103916399665325) (lf 1022431477910601798) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564335777) (lf 1044926383753330726) (lf 14564335777) (lf 14564335777)) (lf 3195173)) (node (node (lf 15637749927) (lf 125356003328046) (lf 15637749927) (lf 15637749927)) (node (lf 8412670170696942895236) (lf 1153003977508569102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893003) (lf 1153022670817132582) (lf 893003) (lf 893003)) (lf 3375445))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 15637815465) (lf 954862082686631988) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 1153006176531857422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 1153040263003439142) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 139646432673799) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 139650460008506) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 140748226986004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974899) (lf 7969930296323065118788) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 963864884028997660) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 15301640282) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232641372183) (lf 7674692293861860409366) (lf 52232641372183) (lf 52232641372183)) (lf 1139548161054703804)) (node (node (lf 4228046863) (lf 17046683676) (lf 4228046863) (lf 4228046863)) (node (lf 138551150198964) (lf 15235530846) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752388292768) (lf 891809493980594224) (lf 140752388292768) (lf 140752388292768)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 9371900851529957670964) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 1153012773601722382) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 108863462883376) (lf 1663147) (lf 1663147))) (node (node (lf 112711552868493) (lf 1144013269854748679) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 9371981929517390020684) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 1153024868632461332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859795) (lf 1153049061244076102) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 112155286749212) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716906541208) (lf 16912449648) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571270) (lf 846764701211131930) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099734106334)) (node (node (lf 8338730055520019054755) (lf 9297996777246626889772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705591) (lf 82472767504396) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598382910851810972958756) (lf 12617777212) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3391797))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 102260621656118) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107553867) (lf 8191237152325639897102) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 114361557975096) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 963883579015348302) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1144027563506221134) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1153043560330412052) (lf 6107619411) (lf 6107619411)) (lf 16443416757)) (node (node (lf 14563877015) (lf 13690830876) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 137999447965722) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 101165404979226) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227913)) (node (node (lf 8412526037914533249156) (lf 1135001672419770412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441185969646010416) (lf 7231952416195958210572) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731273252903) (lf 999913477223727184) (lf 57731273252903) (lf 57731273252903)) (lf 3522875))) (node (node (node (lf 1253509) (lf 3416479) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 16912449590) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 6789077440436839301140) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 122058407919676) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 1089626) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995733) (lf 14227996756) (lf 103915996995733) (lf 103915996995733)) (node (lf 117112149942421) (lf 140748227002390) (lf 117112149942421) (lf 117112149942421)) (lf 2072827)) (node (node (lf 102264984453258) (lf 14362001436) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860061) (lf 17181728928) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114587351) (lf 1153049058291286042) (lf 17114587351) (lf 17114587351)) (lf 3277079)) (node (node (lf 3825541159) (lf 7896134300734210031662) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 720657313769357326) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 1153043561404153892) (lf 62129454227529) (lf 62129454227529)) (lf 3457357)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 3959791659) (lf 7600896326860307644468) (lf 3959791659) (lf 3959791659)) (node (lf 127008023109831) (lf 855771899660582926) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 6936804530807277813808) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 11543814188) (lf 11476885643) (lf 11476885643)) (node (lf 131404458745999) (lf 9371873843126332932172) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 6936768486617095995412) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 1153040265016705092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83417800140907063963435012) (lf 11543085084) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 138546787516506) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 104463671476246) (lf 135804653084887) (lf 135804653084887)) (lf 14093884496544902398014)) (node (node (lf 1288063580033433614) (lf 7822203208151649861676) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 4228341815) (lf 2097403) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 1044931881311469616) (lf 1859683) (lf 1859683)) (lf 3391789))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 98963563429940) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 6936804512115580141582) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 127555160834096) (lf 8389533805) (lf 8389533805))) (node (node (lf 918828891447050372) (lf 442373) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 797232803100295312) (lf 139651667968076) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434573) (lf 7969876226739257507860) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 8560289163674697580624) (lf 2007157) (lf 2007157))) (node (node (lf 117657945956486) (lf 442396) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550665770) (lf 15234859020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061472918) (lf 972865490777735194) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9408965512754617893054)) (node (node (lf 55528894341157) (lf 116559775957036) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 828750301762093068) (lf 4228309039) (lf 4228309039)) (node (lf 130307766132901) (lf 936853186835775550) (lf 130307766132901) (lf 130307766132901)) (lf 3359031))) (node (node (node (lf 204807) (lf 3506545) (lf 204807) (lf 204807)) (node (lf 103915728511117) (lf 963883575726948406) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 1153030365788028942) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 122058139484216) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 963886877416013908) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 13825343566) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916739) (lf 7010456384819777716246) (lf 14295916739) (lf 14295916739)) (lf 8523800663)) (node (node (lf 12416458905) (lf 113255738097692) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 16845586458) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 104463939911706) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 56628540203047) (lf 98967723868206) (lf 56628540203047) (lf 56628540203047)) (node (lf 175925887434800) (lf 104463000387596) (lf 175925887434800) (lf 175925887434800)) (node (lf 131407277777095) (lf 15570567272) (lf 131407277777095) (lf 131407277777095)) (lf 3473729))) (node (node (node (lf 1384593) (lf 3539325) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 116560715481146) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 720660612706942996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040714415) (lf 1153043563014766652) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 15435874309) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 9372081013107238862932) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 6789194535126662774806) (lf 134704470204565) (lf 134704470204565)) (lf 1711436586065756268)) (node (node (lf 33537051025421) (lf 138546787336220) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 15235153968) (lf 4094009373) (lf 4094009373)) (node (lf 14967054545) (lf 936838893184614436) (lf 14967054545) (lf 14967054545)) (lf 3473693)) (node (node (lf 7046766629) (lf 963865983809404974) (lf 7046766629) (lf 7046766629)) (node (lf 125908377182403) (lf 1153002877996924942) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108541542600) (lf 96768163708966) (lf 128108541542600) (lf 128108541542600)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 9297996781644673400884) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 1044923084010487822) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 8560118009296671146032) (lf 1941675) (lf 1941675))) (node (node (lf 42333143932939) (lf 954858787440328750) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959783715651726) (lf 117661435084876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 6936804515414115024916) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007251) (lf 1153043563551637572) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283283) (lf 1135002771930857500) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 126459138850916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1153035863883120662) (lf 135804250415255) (lf 135804250415255)) (lf 141304358953183)) (node (node (lf 10805772432) (lf 9297942734051098345516) (lf 10805772432) (lf 10805772432)) (node (lf 4228309039) (lf 78074720927756) (lf 4228309039) (lf 4228309039)) (node (lf 1892579) (lf 936849888300892216) (lf 1892579) (lf 1892579)) (lf 3522861))) (node (node (node (lf 1155205) (lf 3506535) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 9371972909123995729972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 8191183109130111352846) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 8191201146618365050936) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723237347941498886) (lf 963872583764852794) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318457376912) (lf 9298113889528636407886) (lf 97318457376912) (lf 97318457376912)) (node (lf 14027448521) (lf 108861583835156) (lf 14027448521) (lf 14027448521)) (node (lf 7852564565) (lf 127557845188696) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410071) (lf 12482723868) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 15234875406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691760790363645214744) (lf 140748227035162) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326211)) (node (node (lf 125905692565667) (lf 117659287601196) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866543) (lf 999887087602483212) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307497435301) (lf 140750240350270) (lf 130307497435301) (lf 130307497435301)) (lf 3522871))) (node (node (node (lf 598041) (lf 3506547) (lf 598041) (lf 598041)) (node (lf 130304812884133) (lf 1144030862041055286) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921869) (lf 8191327224318187470862) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 1153049060304551992) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715087) (lf 14228168788) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 963886876006727764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 963886882651390098) (lf 792721505414152214) (lf 963886882651390098) (lf 963886882651390098)) (lf 7986667575)) (node (node (lf 3959660571) (lf 1144027563506122780) (lf 3959660571) (lf 3959660571)) (node (lf 4094124077) (lf 138001327063100) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451407) (lf 114359544709146) (lf 69825364451407) (lf 69825364451407)) (lf 3326221)) (node (node (lf 127005338427555) (lf 95663551856686) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624713411) (lf 1153035863212032012) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 6789194542823244169252) (lf 135805189808295) (lf 135805189808295)) (lf 3227973))) (node (node (node (lf 1646761) (lf 3441023) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 12482986042) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027697804) (lf 792721505279934484) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992464) (lf 1153035866567475262) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 16912523388) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1135024762163773526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 7010591492808599076886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675347516)) (node (node (lf 1279055281468424204) (lf 1135032458745249820) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 68723570810925) (lf 16845881406) (lf 68723570810925) (lf 68723570810925)) (node (lf 14966988961) (lf 828753601639153702) (lf 14966988961) (lf 14966988961)) (lf 3408159)) (node (node (lf 11342766245) (lf 95665028546606) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 7305586271203111387150) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108407095464) (lf 7674674288259443916838) (lf 128108407095464) (lf 128108407095464)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 7822347327737772490804) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 1153011674090078222) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1153024870511509552) (lf 1958059) (lf 1958059))) (node (node (lf 80999653353768227677749252) (lf 12080685108) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719405) (lf 1144026463994593356) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491791) (lf 8560117993903508357140) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023603) (lf 1153035867104346182) (lf 2023603) (lf 2023603))) (node (node (lf 954862087049461892) (lf 98962086723612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511025036863824265240) (lf 139653278580836) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804653068487) (lf 1153043560464629782) (lf 135804653068487) (lf 135804653068487)) (lf 141304358756543)) (node (node (lf 11208532131) (lf 9371756731943835041836) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 7231790286609372577804) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 140749837697080) (lf 59930430971941) (lf 59930430971941)) (lf 3457327))) (node (node (node (lf 122887) (lf 3391851) (lf 122887) (lf 122887)) (node (lf 103915728511147) (lf 138550545711156) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638143177) (lf 1153024868229808142) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 7674737348549831868472) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 112159112249420) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 117661569302606) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 8191327227616722354196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549845) (lf 17181687902) (lf 16980549845) (lf 16980549845))) (node (node (lf 5973155865) (lf 112156226453532) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 1130488178931875862) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 96767358402586) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 125906229469349) (lf 1144008871808548908) (lf 125906229469349) (lf 125906229469349)) (node (lf 17047216302) (lf 6936768482219049484300) (lf 17047216302) (lf 17047216302)) (node (lf 8707908163813707907236) (lf 936857584882286662) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391803))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 737334) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386380) (lf 17181032462) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 114361826410556) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 117656670388310) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 125358553464916) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308436063486623812) (lf 936836693490270230) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1024123)) (node (node (lf 102264984453258) (lf 14227767324) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504349) (lf 1859744) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376054863) (lf 122056126218266) (lf 6376054863) (lf 6376054863)) (lf 3277077)) (node (node (lf 1035923583082487942) (lf 9297996778346138517550) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14161633475) (lf 127552744914956) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 7231952429390097743908) (lf 1908841) (lf 1908841)) (lf 3342663))) (node (node (node (lf 2885787659) (lf 102263507337244) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155307) (lf 126456320278586) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784583) (lf 936836693356052500) (lf 52232238784583) (lf 52232238784583)) (node (lf 958547) (lf 1153043563148984382) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 837764092583575580) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 14362214486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 101165136543766) (lf 52232775721031) (lf 52232775721031)) (lf 1153060609606975724)) (node (node (lf 6375563287) (lf 917532) (lf 6375563287) (lf 6375563287)) (node (lf 139100906021045) (lf 15235334214) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248755873) (lf 828759099197292592) (lf 17248755873) (lf 17248755873)) (lf 3227941)) (node (node (lf 11879653541) (lf 126455514972206) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 720660612304289806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 892971) (lf 103365233573926) (lf 892971) (lf 892971)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p28739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc414f86f51fcb0f2c7edc86510ce1f327eac1251a213f46368870e9f7b1b7c43888750e821ce443188151f2715242a385fd0cfe1bba7a6c0fb02611ebe7b687108f431afc27a42b5899e134401641e1946207845208553145a155c51087a10436266c11089cf053e0e7c33086e10c46187c1058a0b0da23f447a641e18f4208844e7821b1336089c11286270c46187c2a786eb114628c415a833b141615542ac8a2d14421b6c7ed8fd10e4e07846ff873106e228fa15ac9cf1336153c451872f0db2282c51c81e1039e0a7c1cb8ded05630ad403782b08f431e84516855514611e865188fd514821b6c2a786eb0dc61564510866b0e5e1c9c1c683b70e62273c5058a3b147e0a8c32b862f16da3f447f284411f2628d43d786790bbe1e8443187410f32204c417827b0166060c7eb86850a951e8630a86eb1146227c37a86ef06e21abc35987a1133628940db84cd1fc20b2c35647af908e21243a087390f321ebc432827b0dde062433e8fbc9f2718bc32b82a30d621bbc43188650e821ce43cc884904f619e47c980b30bc212a42078a3896db28ec50589cf114616542cb859b146a28e40f085ef039e17845b64fe58dc61bac7e88fe51fcf1bd437783710d62266c7bb8a349fcb218c43288730e721e64424827b1f2614be05984a68a5314bc34e85289fc7198437086d107621c327f0c451089e00b27efc6e10dde3f767a78fd89fb7103c36e85dd0956128414680db017d3f6637086cd0cb21c327ebcfd11f2612a4201840f147217362c985cc9f2712b451d8f93054619ea7e8c1cd039e3f4451c4fd58ab628c27e9c5970cce3f4620786dd0bb93f3e2248f889f9b0edc3944fcb83fa07dc2de4fc99dae1c2a7e3c5450d1218327e2c741107a183240dc60d04ee20fc433879a8e7b1cf440d4fc38a8201e27e0c8630ddd3efe31d8fba9f7b1a0418c4fbb8aae1b847dc86ef10c61d0440988711de53ee62ab84470cbe1b8433e867f0e163ebc2a24fb790ce20527dac37312413ece226844b00593ec63858faf9df220527d6c02902c13eae04883df020600b27d4c3810c92097a7d3c2cb00593e9615286789f4717842e54fa18d0a1c2a7cfc5990b3600b27cac6470c8628fc7ca8a349f3b21ac3f3c84d0fcd3e6e7af870a9f33191c382445f8c6612bc221809d08bd3e5e32986e11ebe1c327cac6b10de13e4e31586310c52112450d4f918cf23e3e432886710913e3676688469f1721cc4234f898c963cc27c3c1250a113e160ac89209f0721d439c881510e21d0443186ef0cfe15127c0c6531eff1b843864f7d854a19ea7a6cf4d0e193dee2ca86bd0c8216f27bcc221052d3dde2ca86451e613dd61d88a0a9ee70e9c5054f4f9e9e21c27b8c99b06f624823d0c6af0d6216f451a473f8e7e1e827b7c66f14413db61cd8a0a8f3b172c3ce8f6b90ba20ca7b4c21104ed3d9e10682a104ed0c96192860c9ecb10142e64f63895a19ea7b0c0df056d3d7e3688a0a9e9b3d3413b4f5d8dc6151433f86f29eb70b04197470b8dc21c2a7acc6bf0dfd3d5e2a2845f1eab204c43987e09ea7151c37a8f5190263d3e43988628f3f21343cf4f4d8f3e213443c4f4b83b219a40ee4f49809607643348f0c9e8f00dc7a0811a8e9321143a44f4587aa104a180c03b03ee067c0e342f785ee1a641804f43809607e414181d8815300dc12780a89e8303e407b86ac9e7f0b0c1a44f3d9e7a35fc0fa8d8e9e7b07c40f98d9c8bab165c2ea86289e77067c0e24f39809a0f6c22484109e6f07e40fb825e9e6b3cd46de84231b91125624a83db08213cd621584271b713cce217843108e13cc6375821b0c513cbe0a9843f1e4d3cb62cb864b13ba27a4375821b1e57199c794c4490c513c7e10b8f1e8a3f012c28f4f27809607ec03c4f2581ea046a791c3b90cda0eea28fc1dd0056105228cc51f0a321ab2790c14f032d3c7e33482949e3b013421a80789e37363438f8d909e331bac1dd4f178b2e1ba436c86ac9e2b09547874f139e1e02ac325825e9e2303740cb4f0f806e02a23bec8610ef9006602580189e1b07dc025819f03b900660ee801900f13c2e25d80788def1d0443186f69e131b7c3de87c50e821cf4431881b0a8e152433f85fd0ded3c1e346854a9e0b06bc1ba82389e071b9c32086bd0e013c0637086d107661c4a2fdc5fb0dee218c3a087bd10a20cbc304868e8bf717ec2ff868f065e3bfe42a885d0f813bc6079811e8e771b841d68ef11dca1c4a11cc3e70d6e02742c885a9104e1cec3c887e50472182c2304efd8cde12aa77dc8730f793be639c8874847318fc11c4ee18b221ae431c8ee09def0c741e44ef585860bfa2ddc5950b753bce370865f088e1c2c34285449db3056476c4ef18dc20eb40ab8363041e0cca777c87d07961f4e39f87d29ddb057419b4eeb824a0642774c1c11dcf16541fb85c286ef1ad431e83770de13b7e19886811dbd3b9643a87bf90ce1efa11cc09d04713b8e15f832e9dc306bc2d44edf866617fc3784edd887617d276dc6e1102620543a0873910c621d437785f90e153b6622285489daf183443a832590ce20fa191c32500e60c8a76ac2c106693b4e37184c50a893b46371815d06653b3e3e58ecd90e621c2765c6bf0e0d3b261b7809d17613b1e1b7809d02ed3b160368073057117c61ab8359121d17be2f780770be1) (ReplayFast.packedGroup 6 0x12bc30686771f1620f27b8c62b0dca0d9451f8a3b0c8228d42c886491336083c3238a1b088a3d6c520856910813db6420854f06ca28fc3238a1b088a19244cd820f0c8228d42c88a3b0dca18ac308860f0bbe178451c86d90bb2100c7af856914413d7e32a84af0c1a403424347f590421fd2451ce970b42379a420c365147e191c50d84450c92266c1078641146a164451d86e5062218ac309860f114628b47fd8a410ca61834420884d10f2156c7cd48a386ca28fc3238a1b088a19244cd820f0c8228d42c88a3b0dca0c4431586130c1e3d6c520872711461b643e18a39109a19447fe4f5b8ca6154c3678fc891470d9451f86491336083c37283110c26183c396838d14160b041ab832e90e31f543e3436590e2153c1b2899b0c96286c37288a310c621cc4098a31088a05742a448719eb62904451886310e621c47af8a3b0ca63dca7adcf711eb520d642688349eb70d944cd83110c26183c3938a0b05823fec51686cb0e5a0e343228a350d621b942fd84c714610d961b2887310c6228a1b2c36514613b5637283a71eb50d963de820f06ca1b940ae8ed4862328ec1888a410c9e2854370862b1eda21c443988631f2a3db4438887310c63fb451a859110f2213442083111482194c518864f142a1b8431584450c1a083c4cd86491fbd3fb61888a410c9e28543208fdf914628fa7cbc6150c1e3f7a7b6c31114823db47cb4fdf894215ec2944f959436192c3238f9513360d9451f470d8dc21c34343832e9ee71b847b9870c86230c445184ed59daa282a7d3cefb10c53e0e14e82929ee30d9c4904311862228543988a3f1146218c7b7c8730f7a204c7b2c35b17013c1e372838f1eb52e06372839302ba1c94198860b1e0d228e372862b0dde1bd43588365146a19144cd472587263b42188c61714620c4451084470c2a1c9451f86df03c218ac30788a30a92204c43988631fcd228e7c28a30862328c47c2861714620c442b58a2d098e18543928a3f0dbe07843158547102621cc43186ef0dea1ac451a86451ee11c96518864f1482402437585690ace1cc47ab88a30c5219b43928a3b139e3d941c082a305620e7471148a3945a288445185970b3228e420c840517013d5e3278a412012159c51684c70ad2288422386e303c218ac3238649143628ec4cd84af124202747ab4f658dd61c0434c83488fdb18cc7be47af90e61fb239cc5931ec9193e32788150e7221d437081e11eda3fb2327c6e103c2193c80f86031462151434283a10e1d193e3278a1b202628fc0f08f828e833db43708fec8c9f193c3159013147e1b84325899b14760dc43298f951e9e1eba388c0d90181193e8098a3f0e22273c11086eb2032193c2ca85970d5228d451c83510d6218d41c68fde8c9f1b848008353203228c40f086eb0e22273c1108f6f0a8a1a1433f9013147e228c44f86f310c61d044388ef3203e1c3c510864f071a18a41a8844f08a20b247d3501f83c23e6a80ec1250631406e20285c8a03305548099019147d40068098a3f2002055480cc1e114623e867de8fa09f073e0c5185001a02628fc38889cf04421b840f086eb1146227c1a6834f071a1aa416482cb14163f445188f8314363ecc8008628a027404c4904f6f8882111c7b78628a02f178433c5013874228ec809864913360dbc80b501383c21b8451d86530f5e21d439c881520321c444e782210dd63b2c3838a250d320d3c0aa9013146140661a9838113360e8451d90178dc2194c1528eef0f5d3e4e7628f75840a0caa388c921146205647c983531eea198437081e1202e28fc1c0899b053e3bbc38850178dc23ef4388501586e20a7c1e54fc7889211c241fc815107e3f1a7c9ca311eea198437081e10e2221d439c90151f2628fa80ac1e11eea1984370871110ea1ce441f881514621bac80a8ecb144a131480550158c56191c32486411436266c51a8445041a16443064ed994363b644904f939f0a3e4a809c4c50a8d40463a4805aa01f080c2fa500d907e219c3f7500b9f0a151a7e0c53b1f8140260f083111d7d400651d862f2001401e37583b70e5940162e985f2a0071d043c64b6d8ca62db2800c66d0cde29047dd8a209fff1a7c1a44ffd908218327fdc6db0e4d0c461888a309ff31acc51248658e7221927fbc4af0cf53d76371887110ea1d0439c8863102a3d742fe86f49f071b8c222863b1f053fce110862886233e141884ff18dd608841db866d0e5e1a7c1a84fd787ee11c25b6c6e31f7a2db47d04fc1899a14aa7dac6990d5613d27a9c6eb04420edc33683490d3e1cba5b6c8130e161d0433e8fc0862307847f88a3f1f261ce442488310f9a1ddc3758fb5147618bc7f98f53139e0a8c7fb838d0e3a3fa41e68a0b16da266c0c8819304360c4409280b3016a28b47eb8a209fef078473c839714153d4e37181e10dd608841db866d0e5e1a7c36d8349145a0d4c2638f529feb21cc4094ff38dd6193c32886571472273c36c83b70e5d3ed60f08ff1147e3ef43718a411f42204c3a088630f5e17e47da86f49f431b8c2a485470c063e827c9c6e3102a21947c94ff18dc6078444f8731148228ec32987af10ea1ce440a85490a8e111422384c1098a131c50d8a21144a28b425a853b0d7e13d42c28d5f02923c923d7c1e10f5d3fbe37087109fdb3f445054feb8cbe1c427f4c6df0c7a)) (q (ReplayFast.packedGroup 6 0x27a050c02f0141049e0208126822700c408940b7807e02da0e8c04303a104560188114836700cc0d941d38086074a088c031022110260228408880f0114203470f8dc21c3a3c7c8670f1d1dae433876a8fc7219c3f1482590ce20923a5c8730e952086439882e8eeb21cc3ba47d9908a1f623c4c8450f111e0642287808ea721143a947dd908a20ea3ebc85b0fad1f5642d87dc8f6f1f543db47ad8faa1eb23cbc7d50f2d1dee3ea877a8ee71f543b9480990422022401c82110051fa641087e88ef320843bc477190421dc2413c84d1ff9207e426884a8f5321743d447ff90ba1ffa3edc85d104d1f263e487da90231f2440847fb8f921fea3efc7c90fbd1e8e40f87a28f17207c3c54783903e1e0a39ac85f0e691e1e42f87868d1f2164347474d90ae1a3a3a5c8510d1d1836421860c80b71d3402d47458e96016a3a1c74500b51cde3a1805a80271cdc009503b87ce18dc35b8461012a09940d485a89f4719442c98fa2902b156c1d6815d06621a3437083330c161a1c302871310ea219c40a854c9fd71b847f5432f8dca0cba19bc6e5066d0cc63728330866b1b9419a46ef8dbe1bba37ac6df0de91c4e37087128a931b8c2a4454d8dc615322a2c6e30a89151e37185468a971b8c2a545a58b2216922d3c5910b4d16a62c885a89e0b18fc7825025808e40927adc0491eb51c460238710a00f19b48034ffb8dd23fea7a4c1f71e913d2e0258f4a8153037c0544ecb8dce3b2a7e5c5951f953d160268f449f53086c7d44f4d80923d327ccc6e71f313cfe3758f3e892b013424a4f3b83ee3cea792c0391e49076602581d883b7012c0ed41dd8096077220ac04d082910660268418882701342094411809a104220bc04d082d1cae374872a8e531ba4394472d8dd21cb2393c6e90e4d1cbe374872e83bf012c0ef41c5807607121a8c6eb06a11c0e3738702815f00dc05740ab806e02aa0d3c59b034d047e01c811e823b00e408e411b8072046a062c047018917762cb85dc9de300e4778412d809204b2098c049026104be024812e8187011c06140bf808e02fa060c047018102b601b80ac816300dc058412b809204aa090c039024116f62ca85bc8b8316542e045db8b2e176a2ecc5970bb1070e01d81c2839700ec0e541c78076071a0e4c03b03910fee01e83fa87f300f41fc43ff807a0ffa1fec03d07f9100601e840086931bac1a4434b8dd60d2a1a6c6eb06990d3e375834e86ef1b7c1bb45bf8b2a16fa2e1c5950b851c1e37387068e0b1b9c38247018dce1c0237fc6e70dfd409e023902694f31b7c53c47358e6a004a81cc41d1c3d40de05f808b1407023431449c780b6043c3ae8744932f271c15182a5132d271e501829f138d40d650282a3164d40ce20a859907ba1ab2818cba318ca05ac665502f8c46089c11286ad205b134c26a802ca057188c31080931f3d40a6014802108a50f7e1ef84530042135a813c0db091a409604680c094f31b8c3728a78a04718e40d78234a043166c31181c704c13d6601284511eb1407e0a98320a03b112425350199a6233840bd8c12a007007400f81609fcf32c46a9816b17a11f1e3e387d51fcd1bde36f86f68b97164c32e86d5039e172a3ded0030f79403635886350de31b7c378500b813a2ed23d5c7ab0f2721343c95009888e3b4a767cecf079137d60e78df48de71b7c3794ee384223b8a3f9c84d0fe540062a9870a9fff2ec40b58d268def1bdc3de4fed90de1f4c1e34fdd8dbe3f743784829835e20a27f3c87d1fb120a631c85910d720da415e831d0b4a0b5c414884d0f553f7e10783571e0d3f36413885d0f213e2e14f8f8a9f930af418e83149dff3bfc347479d8cba1b540e7879d04f51e6643987989f37187c1304f959df61f2a7c5c20d04ed20ce419885d0fe13e1642688288e8f216c3a3805a9c3f12cc70f805a9ee7100c2524f71904e2174434476590be1d92429c86710a61a3a430c80b0ebb21843ae4f6d80b6027c3a787449e331ba478c4f5b828e04aa7acc41509551ece42e87b2933b0dac1b7899c9eaf1ae442ac85d10aa1a3a3d3c8670f4d1d6642f87588e9f21843a74ef982a2038c03c4ed981ca01e23a4c05b0e92203a70fce1f0e8d20364068e1f90b61fe23bfc85b0efd210676783c682cb054c03c416382ca00840b145fd9da61acc2fe86ee89f70ccc315854c89e713cc34b84fa907f0dcc6d348138c7a0dc437a464f8dd219b47e6462b8f8e1f5440e46138dd21b64332872886cb1b5c80e43118dce3d620f0c365142a28c40f08f57147d078651886e306ca28540f0862b0c2a183c7f3886310e6204c76c8365142a193c520860f0c26185c1888841107e0edc4e7864b13360ac41b8829f1c3d21061a98a310dc60d9450a864f148240240f0862b0dea218c43988131082111c510856b145a131c805484194621b8c1b28a1503c23e142a4483f9ffe1ca241ec8170a12201642e880486cb28c41b28a3f0c92266c1078647143628ec372862b088a21042a78f5b145a20f4510856b1482194c7cd8ef9107d20f67ad8a2d1082153c1b28a3f0c8e286c22286491336083c3208a350b2228ec372862b0c22183c32a84af1ebe1834201883d10e6211c33b85df0bc228e436e85d89eb70d9451f864714361114324899b041e190451a859114761b943158f5b14823db47b88a210caa) (ReplayFast.packedGroup 6 0x2aa8e3c10101060cfc0b351c18b6a0ff23c1c1010d591d8607681108eab068c0e342e985d2046a02cc5b3038d015e0fb81d880ab16d42fb401180ae015402c81b10f061d843aa800b821e002c04f400d80ae015400680112381471607a811ca387174c2fa51c1813e457c08851bf810602aa8dec3d521ce10428ddc5b10bed46e60478160a36f1e0c3b051b58c8a18a412285bca36701ec05b51b181020354060470d9d9a3bec38651af8f9a1f2c3df8ecd0e1946b63728683104e1f0c43c870c8d071a0c34591ab9efe3b941974f919f221bba8d4cfe122e9469e10081c4a34b0af418e82d6a347135c356518f8d6e1ae4512518da31a463a8d0ca4106d6261a8cfc6e30dc22c528cec687065d466e0658d888657052c176832aa3330334604519782960bfa8c4c06f23114656037806d0655464e0a28328a32346344e4918f86b626928c6c37106ae2a128c5ca410d762bb2816d02d0a55427e35a909ea31301b41944ef3885e3bca8c3c35506d20dac47f5185804a3c3a8bfc63d0de9453610d917f2299460e0a68120a303086c1a6517f8d320d3a8bec2cb069d45ee06e80b0a2f3050c097517781ae030a8bac6670c5145ce0418160a2e302240b0516f81aa02c28b6c17b181d45ae360837f05861c0430b834ea2d31aec8b3c31d057a043416c516586a20b2c098474d8b261d328b1c3b70442193c34f8350a0cb0dec3599064a2c318dc891515f8ea61d7a8aec2bf06aa0cc28adc39914c9456603682b6a2af08841a85155888a11828a9c10d09c13b3e767913aa2a3040c26b802502c1453e0ac897ea29b19241c08700a28b0e848a2514b8c761bd2899c3732265452607d812ca28f0e747f44317863a0af418b514590f621b47f7870f0bf219f4377514382ba0e4c42bc35b10ad450636386aca26f207439e887110f644da89fc6670dba103c2ec513d887e17da89dc3b3105d44e63058336876b0ed43875137875a3fbc38786050d0e0cda89ac3b50cc23fba899c6b30de544c63608700a25f0ea41088844a25b085c14b512b842e18a2894c159224f13142a351258cda0edc397512387ce16a2890c1c105fd3bde1b68ef6a23f111c331848aa23b0cfc356511b8c7a2712886c2c1074a4432306c73f0c1941a63629068a05f40bc1a750ab896a112433390aaa2331b142dd51178daa2c82841c6b52105445632f8f00a2271b5c57f5111824a1014284510f828204aa886c81d0e7a21c443d88450c0a3c02885c1c10b7944260e78276a20f164c36a88549f7b3ef438751058bbe176a881c0b3052d3ba63618ee8a20306448798546a1ff02d43318278a1fb1acc57350fb85820d9287cc62704c543de1608330a1eb051c09750f38ef62072878c643038943be0fd81dea1db13d427990eb8d860fea874c60b0a99439e26684f4a1cb3d442a450e3829e0ca2870c3730de9437e0ab8330a1bb0b0c17d50db867a058a854c5632151436612b8628a1af050c09550d58eba1d0a869c1c121a319142e150cf8c860ff2866c37f0e0d432e15f8334a1930d5c863c20f066543163378628a1870cf41dd50c184360d2285fc2c30d5942f639e887b0e1d42ee43a88650ddd42e631a86b10ddd42de04580c4a16b086c79f50b3844a42c611382b4a15f06d412f45fd898a17f2856c86d0ee205da855c40f094142a61d08feaa14f0f641fc50a58db219943934edb8c7a0dc437845fd8d6617f476d854510ea42923eac7d50ff14296301870aa147177c20185d89e9f3d3c37850a18346070a84fc10d06f21384378880310d942760e684030bb9426e1ea8410a1331bc4821cfa7066120260ab90428e9b20243a650978cca1b642199095887e1762849c6650db217742ec909183fa17da847c6351f75423626684f0a1170fec278508983fa0762843c86d0ddd42167db8544a1070de4378508187d21f2402d507f8c821af437f507d8c860fcc2dd507b811202fa83cc0fb20ef05140954f679ece00a4209507585d60c8a41bc2090be91fd622384c7106220dc7db87f510121534245817b0a1141ce33682930532088c0605071852e0a6410f81dca0df08841a4506d81120312835cf4102353d7e31b8f5ea0d3070417c50679ea21bc2832c63d0de1418e1f38e948bfb3edc43285fca0c3049c3b2c7650e6d417e25a84491faf190c7eb505d81121c4282dc0890181416625a84490941415e3368ffaa0ab19b439650538b46414626f904f900620aa826c63b0ddd412e32186c307ee16ea824cf510de5410e1089042a08f190418850459ea21bba821c3670de23e9c199504181b6030a81fc66b1ff540f632386fea073131c2228544a06f19ac2b48726a04307fc0e5501b888e15127fec0fb02553f460ac8f97888a15227b3c5290a4e13540954f5f87ce168a7acc2070be93d1e33587269e27036406144a38c3a128a779c3d508293bb62228ed29dc7011481c44fb8dca13ea76fc4431ebd21ce36f85fa90cf011c81b485f8b2a408242ec01d1eb117f636f85fc90b705247a34859806e3c4a42bc6df1dbd1e762c9879c90a31b4c80d484d8aca3e5a11cc63f0471212e2ab8ef2908b1b9477648438dca3b8a409c6df102520ee32b8f66905f1b847e843338dca0cca2d1c5910b45043e018810e8b93164c2e441b1806606c21f4c03507d10fae01a83ea814700bc051409f805e))) (q (q (ReplayFast.packedGroup 6 0x98c12f858b23d149c603e809e8a4b192434a85250e0d47a617d81c6a32f16542cb8aff23d22bea0a0c14101e604723aec323232e0ca2005c7470e861d443ae800aa4df036414382b6a4db007402e80aaa4d708141945269970619d45b745258d2a19245af85250afe1bfa933c4f524c705240cb45258d2a192429286fe8b1f050c0cb452596be0e041c186a70d2a1924398858f09ea00e40a48525032d163e2cb85950bde0d4c2c78b8a8e930524090458f8b1e165c46c925d24c6463c3a48a7f14722c9458582bf02b604341ca919f866205d43b887c48e93467c2f08b0d14762a0459484c5057e0e5436688550e91498e8cf858f0b2a165c53e8b17146a2c1c58f82bf02b61aec26283950d9a3bfc198525d8b2a165c573905395be1784571404f89fe013a816c0f5023d14de0a08536a00b3bec3d24f95804202aa3ecc7d90ecd318e2ca85970bdd307e19a8b3b8c16152a59cc63707ce414a572c43707f523b6518831d14bd162e01c858a91b316542cb88a192ea25fc2f0897c91372ba42f08ae490bf21d43df83308fbb077414947d582a601e4102820104c11e1e3c387368e9321dc7ec45eb8d72168416b45d784120c822c5c0f501063e7a292c06f01c6037442f451d903a21c4198440b8d7a1c1a203c38f1fbe0c9e7ca83ca80a71b1481640078082001c5fe40518e9214d2027c42908fe101c3ea84b0800f0c9c2ce8043184e2ce459d8045189e14742eb8007240a174c63185c500a601442f587dd101e013c205812c864f14940218c27064e30e459c8b3b008a313c28e85d7000e48141808c1f11424974169811b17dd001e0228c4f0086309c28e85d318c6149400386c3064e0c0461c858b183d147e32285ba8a3b010c6138045189e2cec59c889b03ba009c0d288d90a3a147c09648d9808a313c0218c2711363c3460f8525000e1b0c1938c390b16318c21a85f28b171b0c2c58c49114213bc1698bee9137010c6138f0d183e010c61381fb187201cc29288a105a62fbc29bc0f3023514960228c4f16722cec00386c724c63062205c1431831013e00384d9008a313c027805309fa145429b8c5885eb051c28a9264800f14940228c4f11b2145462c840b05ea2fbc0038c4907aa14843629268800f0bd45f78045189e236428a8c5909fa010c61384dd000e226c933859d0602307c16983271871001e26e84fd000e013c02982cd02261d8e3b188110a690bd62058045189e14940218c271de20bd43628c1f0a4231242c58c6303fa40122c5c5a111d914861ea83fc8817011462788d90a2a316429084fd0086309c03b840b086a10c42178f0d03ba318c6248c1f004e168493384dd17de47d42c552678012013c029853507d61f6440748d9808a313c9338c5924d601d4217812d189203cc46c8beea4d7499c62c81310a4a00a40798bef24d21b141fe8c4911b3137446c52698a4a010c61383271872236445084dd05a6312460f85b907f9499e0228c4f028e49962198542a4c7050c097812b01fa1472292cc190286010c6138045189e2cec59c85250bae481409545258086309c0228c4f16762ce486b8029004e03f40ee851d00ee105228ec51d0a4a1ab228fc07500e6147a930c1fb03b9497e0798141025949760a0814517de0b4c61c525b833e070a92cc6bf2079495e06f8f0ea4ab071c18082030bb542262ee90890bb1494e2e182030b7549463258264a49f035c83d524d898e15322d1c3e70b45492e3688f7ea493165c36e9140a48f0dfc8985141899a4502922c4c7248121462c98850a487050c0964f8788063e1a920c6ef1ea2406a843c73d0c5e421a91fc40f227e48ec29885dd1eb607f401381d8a47b36246d783c31b2d3dce7b98508a477103c36e8526a0031b3c80052398c8a098a795c5971e5548de1ad9098a46b057466a523382ba358a918c87110fa3dfa773c6c31dcd48be2f086511f4948b60ff82aea4570b1c7a082fea4533dfc302832ea44f0a9411a4fa58c663e92912cfc50f19488e2b490a4a4433e1440c45a38b46116c90fc7e91055487621d83faa437194c1ca91ac909f1fa44275219854a0f1a90bc20f065d48563988310a1631aac8fb90b1069d3f1e25a8fc69dd3192c77452138d3e0be2908c3a11dde3dfa907c2c31dea0be40a5811ca41b18bc8704825904a2122905c5e10b4548267c6870aa2170d6c37a502d8c8a442a41cc6b30ddd0c6641c87b7063104a60138021025240b2903cf4123e945d616981b09e7310542088f3922e9481607f80fd0d59480e04080d51e1e02ac8d880bf2403112433791eaa3ff009c86b51fd81ae065a8fdc0ed022547e6307861d08e911ee23d861508e547de1648225069d1f2620d83d302221f241f451f5829204728f9c6450b790c9e0a281fb064d3ca61fe83f90c863ca28f8c6170c4e11da254c6c50b85128e25184a88f47199439742a98e8a1e8c154515980e6456280ec66b203947be348869d09e947b6307861d08ed47ae325912a8f931f243b151e98bc22bf28f3cefb23cb1f2c1e451e38cea3b0a8f0c43f0be9477e0a98328a3bb03ec7ad4f918c5e3e428edc077056d476677b8fdb23af18bc35a836d0de1475630a862704bd474e32486c10e0d11b6232846d0c5147460f68033008204dc80851cf841244f28e6c13d01da141409351cb89c613a435651c9804a) (ReplayFast.packedGroup 6 0x3029b9c39914d14dc6164932106a14dbe2fa85bc8b77494c2fa85baa6db4d5c03b843b038616f29b5c633046d4da61cc8a66a6cf086c32287a30cda4494348936305263c347e593658b7a3b742e153638c8a09242de85c326c310ec7ac535f86520bf29aec1bf1e1a0a4c9adc29b26b3036415c53578b86494c0e15355906a17329a9ce2b1922137471253518d9e2b629a7c52108e9492e1cd924aa69b0e842ad870ea6970e842ad8feea10b40042638553210a21d29a4d321234d4d1e04180aea34f0b0c9a380f51dea469c17d53478586483c0e280730402047417d53458dce1924314809102c10c5618a827726871e7c3da52138d22484a857c219215d2916522839526830e3c52b4a4594e20e6c522533f84423cfa99ed06d018a022c1a7533b8cc60a7c106860ca0af159c82b53398da23b3477d8f7f0c0a3c1a99bc6d114a9169631a86b10b494b9632b92e4a66b00ec034803900ce0ca417b50e5888a439485c475d8eba0be2785c02d009a4c3a25ec4bd1e153e862ad81591f411836223860d21fd4cce10d825ea6634c848fb532f841217da994c3550c5a4ca43de91bca65b194c1b482a510814cae1b4829f041a408a7d3c35b042240347d38f06a65306bc1079226a64f0d6c37888631df60e543688f070c0a3d3a27dc55b02ba3fbc38786050c061a1427d5325886a104280bc2a3202d4c8e32e85e125c94c86011802702c14c6e33082a31dde3fba912c2a1041a489411b52178046086493d4bbd813a0dd45de4f4f9e9e3dfa2e5c5e10b95437e15f835f21bd46f615f835d242d10c621891bca353165c8d4502f8dd640ba85dc62f21754c5e3179316a52f106c94b458b8c22162a8dac59523691fd62ac87f4a06701348194edf8c623b7a918c6d124613e3e3178f8ea5cb18bc972470d86ae1c321f5c41f07d504a60338128a21f03cc88751e1841247828ddc43123751a0e3008682a31b1bb48c6530f8cca4c6a925c65324954c2609c9308822b04ec08a4ed980923b628e1c13b23851d8e0678762a52b10bc94a40a3819a028a8bac1ed22e944362ad910c8497037c1255307828e4c3a982c49120814b7621a9304a51f0dfc96e405984060162170c20105c101561018054a51310ec94748518cb621428a6c381229946ce06491b2a33703348cd519981a6466288ac5632229035606a930681030204944531f82924712003c03f000d148621785208f471b643d150d38d8a434a98ec6471d95426e217909a9e93067c7a44f45885e3d1279dc03b1e7548c61d392311da94c6e36c9088a6330db41518fed23ad42ee85d924aa5e70b1c97953179e9e492a98ac7c50e7a152a8f5d1eb08ce0982088c13d022144c61c19130a627155c2a443358c560cd22fcc5f90bfe46aa988c217211105961028164849707fc12582b8a61f145c096530d90a61ec418a530b8d861702277c6470e0d139e27384ef0d594c2628280f1024d4c1e04091b10cde02fa88cc1c32232071205bc00f016d4c162e98412a607036c248905a8faf185425343e9840a45641944009806a1f5c3a3800907d14c0606f92ce8023036483d400d801a004208ac2d302294bfe84985eea5fb0a2c31452fb8c1e187c12f52f98122023c31452f78122114a97acfcb03b94bce162802ca5e3081c2fb52ef80560712976c0e7097d015e0cf8056a5d718ec222845a9db3050c76c50bf8dd642fa974c2c5058e3f82973c44308b53e3e1528edb1f1e19ea972c2a30cf14b8e218841295834b8c560855915f14b8e2af8555158d0a6634d862885230a6430f8290a5c3195c13c52df8b2619447e2440b8c82102a96ecf3f0d824b6e30b8706a5b321f478052cda59a11c2867d0cf08ed11ce23984770c86148296bc5990b2a0ff296ac1431ff9482e316920aa5a7035c82d52d181ba4b3e0418f0ea59b192c787847a8ec304d43b052cba022203c29c52c987f24abc1eb84a0a58f104494984148f07040c3c152c581922efa961c5ef1dcf190c77352c1848a18a295fc07300de065a95ec19903a14aee23680aaa57310cc03c51cd8862123c20847d988aa0fe22ebc48f0181099e0a985d684bb097430b826687d713741e991cd0fb20faa95bc151250d4ab60b592aca56b054c21f8542a567037405552b181ba3c3a957c3d5085e0fe2956c07d01414aae36d856b10854aa62198410a54f020406a80aaa54b080c78e52a381e604b2396c66b0e594a860418858a53f005c00f8078a53b005400e8078a5373d0408e529987ae0fea94bc04507a64202170c2e1038d4a561ea8ef308224a4e33385daa523040c0b34085810a021c314528f8b6a0fea8e0c43b2381496e0fb925aa4eb00c493a40a380f61164051528d8d7e1c0a945c14722914a2606a8f0ea50f00dc06e8078891b12342498628908719ac397439186aa0e44421470d872a083c386503f8ad640fa420c6d107360c744208f7ea3a70e0c8e9449d892e1274314446581c2119404380aca38703bc169810e8ec708b4051423b80e601d48e14233846617fc11d405588760152288c1470a2204b2088c76302214a1624d8410a507008c05f528180da01c42a1527f806a1094808527d8d821af40e3527b84be099406f80aaa4f319d45ae527785a204ec0875275a0221d7c088527381aa020405f51e9807600dc132458b8c461aa42ca859b0d2a)) (q (ReplayFast.packedGroup 6 0xf2c3e687bf21ee299a3fac4050fea2142421c5691085374e6e98c17031233928f5c6150c4e0992541c7311509277e22493b0934f085c8f59348880f1cc404889df134e4f3459389c914ce0a9420349a78e620e244d38a8312720dbc1528e1a93bf02444ef8731150a2614533815706b20e4c33686e921ee1f1458987710e7a1364262939b2766151c2a58177155a2b4c2a78441012a192c8f584b5269e12828f5c64b042e165486981c123d54d262ca864521a64d249e552fd88924bf49d853d1854a0f2a8f3d1e721ed4f3e01d803704b9277e04889df0e6228124efc73113be2a144c2903504220d640ab93cf276d4c56262815d088a4c54768445788ae19ea9e7c7cd0f7e0cca9e6c35906ae24429e2c02527894f2e869805308760fe29e4c4b5278f112423b53c5805205a29e0c78302d1277e1c9839d13bd44863629120a77b391c22c8bca8ed71dac3e653bba32a3c829dcc0b50ab230da9dbc39d079508de04e863f046d4ed605a855903254da66c68d2302fe335a78dd0ff27663edc3cd42398c7e209a048d36904721cc404893bb076e40d26cdcc0d19b606246d447a782e2369a1ebc3d708a50bce35d810d06d61e9a048c73105e602441db90b5277132466098ce1031237325dbcd9b19b206246054ba39a4a366c0bf8cd881234eec38e871f05e61cc426c93c102aa0cf41a293bd19220fa48ac8011238a390417b82fb0496093434a8f31088202440b080fb130a2c4c262854b103a1f4c1e58ba302e23194641818917cd2e8e5db8b9103122e8a648c345067a1c7439884d9276e0c6c4c293c51922050498f91c5276a3c6a9e2ce1b020e0bdc17d869502e2362c5e1857f01ba09648df8e2b1e6213742338e24a76f38548c4907b1e423c6c07d93b6a787052c8e253bd8e620c8c58793bd22b239046cc53c185e61cc49df93bd277e456472084d902422c3c1918985147e043463c53bf84360b0c1be834ea77b1cc41918b0f1c294eee17990b50e624ee61918b0f1c7142d61be90b4a76f41dc8c4907b1e354ed6036907aa76713142ac93af888e15327fbc6551fed4d762ac8eec9e373c6c66b818918112c3e51f831d14cd0bce39882f326ba265c1db8b0ea6bb0bcc398935d076e4ebc4c253b1896a129a9d7c2b11c360dbc4e4538f9e4201bc871535d85e64d74587cb0f1ea54d761588e20a3430edc110834c96df1e8c16182b11d8a19b489291c50d22468248bc1cf1bd90bce1798341067a1cc41c582c3122e19b49ae829d052e0a4c0448b6f0f4644943488f0d264205840ee80f503f60bf25b7cb6f05e54d7648b866d05e60d0419e873107160b0c26c8b6f0f4644943488e211d8a47148d0d26b05fa4d749c14b6f867a2c3e2bc8db0922f0bcc19e87310562265c71042f38e620e2c1619157132e0ac41798981271e2c3a179c73107160b0c8ab899705620bca3e7cc911a7e05ac5e142f38e620e2c161915706a61bac26c91a116de34fc710833b0e3e1c6438e8e2d1b1615fc1e58e2b0f9e1e7c48b82f316de13740b58e2517864ea6233846f0c5146861c582c322ae0d4c3758b6f1a7e388438f87191c5a362c1e587cf0f3e245c8bd8bc302d60bce64882f3240d245e4888917030608349705157876e455a11cc23923421cca68ac4051a294dde35b83e726ee4e6e26293aca68b456472051a1a3422ca281dcf850fce40ea8d0c5250c920e0410d91a1058642d4360834f09de055493d81a9038206ec9d7939b268a03d417d832900da46fc13182891e622c7c220862d162a2abc262854b07ce4dda9a2c5250c9205849a280830512098a9cdc21b05860d3c93d81bb09b24ea48e2939aa75f1adc58f53ad888a152a9d4c06d22b246fc13151a187024e2c19191a11c694e9e1c0821b0c920d3c34c8706a74702140554931a34a24c293dd27b0106099211cc2390e654dde91085a8a6930f5c314520f81be02c258dc60f0c3a11c211cd377241e08e49d38b1b0d824d229cdc32905f54d2626c93489637272c7628b1aa41f4ddc11c93a70562272c1108ec5069e0b0c58dcf7527164e6c71a49798c8e3f1a11cd3a3274e13649d486c1234e13bc015802707fe483c0d489cb12f2260c58d8aab06de08e24bcc2a51c360dbc4bc894b07ce38929d4c4d9205a272c9cd8e1b054a28f44c183232716043464b539ba7524e6a9d5c2a51b014e8e9d393a305861b0496dd2db069d4ea61b7836b133d4e9e1bf93a327163b147ba9388a7472ca49d189caa74b195c33c53a3854a0c8c9c58e14a6ef4ddc9d0c40b0e654e7e9ab936d07f13eb60128faca73b0f5c1fc539b86d224929ccc643272f152c2208628a6ef4ddc1bf8732a72b016c3fd84b0a6ef4da49bb539380e24e4603a8196a71f056469f5377a71e0cf49bb47a785b20f243d387cca6ef4e2c191937713064e44588537786464e2c9c4832327164ddc48989bf272305646a3538f86464e2c71c538d9936351c0b58bcaa717290418e8a68a71339346cc538780ee150a84ac54324ca42527c1c1cd1f054e1607092cea7073cec149829b270307fc9ac48219042211a9bfc293052219bc82d537d828e04b2726cec51c83038c0cb4cfd9c9a33f42838e40a6f702440418476a6f31e0c0b053739c96326c26e8e3ca6d34dcc9b440e781ce0ae29bbc2a51c29489604e9224a6e71cc49b95375804a) (ReplayFast.packedGroup 6 0x14bc13c45f18a96182c13b81cd039e40542ed89c285bb0a6416e89e52802218c4368ff50ee217c452f84c511b22dd41b6892f021a05d40aa8c9e9e5b05640ba45f193ca500443787d30be12dd62a785690a8e40240ac89528be30a8c2f849e5a16a086c31786b3063a28c40f084c50dde218c4378ff50fa624844f289cf154a153c2b4900914412a9633686e91fe244940aa869b272d279615183cc85bb0a6431786b30e3e1c6438e83b705ba276415186ef10de1f4c2f8c3cd125d0b761db831b0c5e1acc18e82dd13f2273c26282c3277e0df483486ef02aa27f44318ff52736152c9d989e508823cb47c489ff0bde24542f0837316e90b761c6862f107221ac40f92e50bbe21bc3e988631fea20d43cf82a3079a25b449082dd02aa4efa1e6c373276d0b7632b84c50a964ecc305844104f209dc7bb80b3039a073c16e89df0bb62b2a16ec4c52736151c9d98aa10aaa2a2c2e58a97227e2a9214cc6b305320b744de85f10732297a16eca5f0d660f3485a8a3106da475c15e88690f520b721e6c62f0d660e341db89f9054625b41b98fed0ddd0b7616c810d12d90a6631786b3098a1bbc43588630f26207c7fa8299079a0b747b1871b1fea1e8c23a8a638dd2268453189d9245e19b411091251fe2298434d8155273111d631782a30cae19ec25687a30dbe26845318371245e08342c98a611f8a4dac3218441088e025452884750cd64aac77984a09ec70e342f889a085bb1acc31786ef10c63fd436f82dd281e1e8c5258a63273619440aa8545193f3fc44ec45459342292c531820d088a4f9a1e6c6b30c5e1bbc4318ff5079a15142a7856920123f6c4d645458d6618bc37788690f52131436f87a30a8a0db415e910705b204344be45458d661e8c2a28c9f0c5e1bbc4318ff510d620d426286e909b23d8c3368221224a3fc4365869b0db605542a3854b0882180c223862903c2190c5b78293039a427c2aa8afca13f3e8c2e68ac9080650127b1c6b30c5e1bbc43787d3132a0dc49ff43cd8c5e1bbc43787d3071a0edc2f8899505460f3264fc6b30c5e1bbc4318ff510d2131436f82dd281e1e8c64f8545057a441c55289ff273605547f84c9f85ba1acc31786ef10de1f4c4318ff50dbe1e8c2a29409122f1e8c7fa84c50586245c8928ff10db605549cd854716e3155454b49179fea27944ff844527364b7c0aa820b06a1151613482a3072e0ac42f88e11138643bc48b42dd8d6618bc377886f0fa6218c7fa838d076e17c44ca89ab05464e6c8c58eec85331acc31786ef10de1f4c4318ff510d6207c262829916e2151416e871b8a9e15a48048a5085bb23643d1836d216a1acc31786ef10d21ea426284d906461c6c4ec8f531fe224bc9b3902d021a427c53085ef05ba168464f471b86da21bc3e9871a91b342d45054545871a0edc2a288d896e31acc31786ef10de1f4c4318ff51ec6282c1b6940f14964e6c0aa8ff113b21c6e15183ce8a8b4c644ec429984361acc31786ef10c63fd426286e92816192c14c854f0e3e1c6c2a290b508820c8c5b8862885331acc31786ef10d21ea426286df05320db415e910705b20434a06838d076e4c6448a4299a816192c10d86b30c5e1bbc43787d310c63fd4435881f10d2131437486df11b242d43d18a39220e0aec1a881550a964ecc2208a210cd60a6442148d9871a0edc46c93fd1229236638e838d05464b941e3837312424efc0aa88d90a9611047c4540b8d6618bc37788631fea502ca07c54f0ad23bb48048a8aa8171acc31786ef1ec621bc3e988631fea21a43d484c50dbe50241b682bd220e0b64086940b281b1e8c4be540b871a4762a04ca1b27363bb40aa8ff1139e0a8c8c54f6390c63fd485a93bf076e05549cd8f6313c9501e1b893d0a80b12d42504fdb873217c676d8fdb0be1500e32285bea80318bc41c53ff854a0f3a9fec37307914fee1cc83c8a7f33aac2c08dcca7ef0f0c6d853ef873a38822d2c0ef021d067636f85910b4a1d2c0ce81b0a43300c401a84e0a31706141e64f63854621bc3e98f62a00b156480d4f63873a0f32507c675079d1c961ce93188be30dc490c4407895e283a048c40701222a1c26c85f1231629044c3810d0e4a29041aa82bf271629a416c900527d11c960ad8b148be3101c58a840716524fbc59591d313960a940488a87041e191c2f88987098a056c39286330f861f143c9881f0e7a4dac2a580951ec54fd60368f94a7e7153c77653f182ba4e6c315915ca7df02442038a87155e261c1ac8b1502b64f7440e887127d229a29f6c4af25cd4fae36b8854a09f413c2d4467187ce1adc2c884450c623e143f388271ebe19c422d53e9871e43da9f3c5931f89487e90f9154a7cb3fd49cd53e380560fb49ab53e18a96182c19953df8106059a9eec15b27354f6e8bd8d8a983f3fd477d8c1e895312a417e83e1020e13829ecc3c51b554f5e03a80730bed0cd619a939a9ec711043018f6308ed1f063e0854b0c0e21529eacec524d54f4e6a3902d193544160b584e09077195c3cf881f107644147d253b18f3e207c13b8679220b07348825361a1a6014c9b089a6a69f199436c85da950719ac4ef44078122101c3988a85147e0afc1c98a3f161e0bcc4c248518dca205c40e885510e2182419b47cd9c9e060c61a4407880e0a74398809115060e4c4c2835902ae)))) (q (q (q (ReplayFast.packedGroup 6 0x21460ac8d628f83055c84c433785821b8c0ae88510f820cda9ccc0fd02611bde37b832ea72f008c98753178aaa181a972c653262d4196832815925c91bbe31786ee88f300f401b8478a6ab083c91850a3888619dc8518486a17748140984807a6aa201a59dc653217521167868292866f2cec19b42398dca083c22182388c0f0e9416086e5098a0574428854d0c16181c77f884490a30e94160815d10a14dbe7d79000a6db4be40b352b381064aca8d5c3ab0cc208448d5536782ae0eb442f8f7ea6c320640cec44703394c5630f8262a08b411480452e59ea2449a96fc62d104d4b2e0e1936d26dd48a606b80c0a3b706dc13051d78e1a1e32172c2e50d594426106829f2211463620786dd0cce42228c5c3231ca5459e5f0912ba2f63742891c351220f1a7c39751059fea05649cd481b8b2619740e7881aa20705549cd4fb19f623bb287fc3bb1cf943be1c993f0a13f08148715015880240466628eb909ba3a52802cfaf0aae40227f9cee527d1182637086089fdb0d641c7815723cd17f62a985fc8d1f194c3178f4e8d070dcc37946098c121a3c42a887110ee48a2304c6090d053fa631e83711e9d14c634b853089a714ac29484d308250abe0fc82ae9fb71ba43368ff29f471f4c9db4f8380e2476a7b1d04506093c1e87993b48e371c6c1a84ef7898617ea769c393066537b60aa91269b4710dc2004cf182ba4e6a64fd2f902c123661bf88d897634be49e04b7582e22ea25b7c38121812a9633285d894ff1924292912a94c70a8c9d249e5887210024d3c20f06ae0e4c98a4917807a00ec2e148d9876e4cfa459c6db0a4d21ce5d88da508b2368a41cc29d04c520d6106829f046d1eee4318ff52736131443487ff10d61f9c88291548f733d4485c45fb86b61b7c1c782c10dae17ea3c4c42d25951c6e10d838a8ddb13140ad854a8d171824345832e8be305740ab8970863f46941e381a9053a09820c7ce670af2369a0bac16b1769024604886ed0e6602440c7817506b61acc37988631df629949f4815712fd09e60bd8c5a833b198c41341758122063c1c986b306b618bc37888631df63fd443481750a9e159c0ce8f6f14bd06761ad86b30dbe0b0478386090c163b4c57a84c327d505d6359835b0c5e1bc4431886f0fa609e438d854502ea297c1ad86b30c5e1bc4431854510d217c426189f90cda1cbc36d8af482eb0d6c359862f0de2218c4358efb10de1f4c9e8827910da1dc47c286e909b21c743ba88b3115e27644d0815721be4ff41988a0b079605d40f8813b0d1a1a1c14e82a7063e269c3dc87bb14c21df480885e703391dd60ab93e88e371acc1ad862f0de2218c7b7896c8be31e8c36f82c1220e21cc4ff86cb0cda1cba13cc35b04f1151677d8ff5098a056c9f0452f809601342ee44a98c4e098223ac1d1060f1e243b3427985460f2a0c7c09104f22a045328475161a1acc4e28edb10c63fd40c7854f0ad212a20c7c399138a1acc76d886f0fa625fc29787a30dbe13145908869220e1acc76d886f0fa614bc43187751fea0dc49fe8159060a3fa41e58307159e280414e818f0cd60884881452f871a0edc80a8a0089534024567447594ca1acc4bf83730de621a43d48475216a459c51d44758d660dcc379886f0fa621b43b8886b1f0a086c1c683b714024ff49db8ef706360a7451d82c3277e0df48348155163205dc31a809504c6097432581a922462aa21e6c6db0ace4492182c55920110c0e4dd829f13ed09e604882790c5e1acc26c8a77098a1bbc4318ff506060f345248305134a4634359862f0dde0a9443787d307320f2a1e6c6d90f46210c2a7900914d90c1631786ef10d620d443486e90dbe29fc32886d5220e0af450a830513ba19b410b936114fa17847d18f831f210c1640f883525ca172c2ef805314f90c0e13c838d0d6618bc377886f0fa60c0c4d2918d27a10c0e359862f14ee1bbc436877110c63fd449b837302b205dc9cd93b3012a29ac53682dd8c964f2214cc6c5217d09e614c862f05ba09e441c886b10c6207c7fa8303060a297c262871b0f4627647f8815514c64e6c5254305860609a415182b1060a15e46c5430d873a43fa182ca5f0c5e20e4431886b103e1e4c3d186570c5e1b7c23a8544860718bc41c886f0fa6218c7fa831d079a0c0c2a78569060a26f41cc9406860b1314804854713d228840aa82c322ad0c0e1e6831d0c5e20e4435881f106a218c43484d9060627e451889bd073208847f882a516de3882181c7a3063a3fd431786b30dbe13142978305061a0c0c883885513fe181c7f881550a950c162628ff5063618bc35986df0dda1364182866d04423fc47a98aa5224a055419f838b0d221b2c2a5891716de181c321874b27060c1c17e814119e10c1626287a3063a1ffc18d862f0d661b7c1588995139e27fc1618917245e441c4fe83050d8a190c25480571bd914be26287a31fea0a7415289951336270c33682211fe22a9414989170ca21b540aa86150c8607349d9909e879b09a415883970546388213cc38d0e3e1c6438e83b704f226847f489d884f30e34317831d107221bc3e98279280e265213cc62f107221bc3e982a304f20f344b642798cae0a8c31786b3098a1bbc7c8886b10c621bc2ef879f103e3fd43e9867b095a17c40aa83cb200a0d4c1b8899b135a0b0c1a7820b0c4e) (ReplayFast.packedGroup 6 0x151636785fc8917002c36386af15ce29541d4c39b16750c360058b1d0d821b1c186800b163a1b041d48ad30aae401400586c11fd60e6c53343a98c6a3eec85c8acf10c63b349258a50861b2bac8478ab4833b194c7f7400b963a1b1c34885450c0e18d40ce800b156a2b3c5628091217221ac431881f1fea3dbc536864f13d20e7432b90171596199441d90a5135a153c6f693be80170c3400585450cd6181c58e86c70d2a1a4481b85691086277c059809115ce42e443588630f3e3fd477d83a91eca29ba1d4c38d0cd63f3c1db89af13da083415092e0861b15143638691206e024456e419d963a181c31a86c70d5e06745738f63161906760ce8b1d0c0e1b1c357830d14de18d47b18a76861b181c3f283a9016a11f458e86350dbe1644363839d061a2b742ac933b135e4efc1be906d12be0dcc0c78c3e861b151430387e507520a8c1ce80b5163a0244186854f0ab2429452f8b0b0bc21e72186c5450c0e1f941d48b1d0c6a1abc82282a3016a195458e86af21723e4443585df0bc21e7c3f9830d0c16122c2018aa516151f960ce8b1d0c0e18d42a286c70d5e1a443f28a6f224a0f342a78add248a2b623f2cb1d0c0e18d42a286af0d2202443278f230a9e159c53a8a77098649021d4cb1d0c6a1b1c35789ed1ec627e20cecb1d0c0e18d435783a91ec60ea40ce86070a8a1abc4fc8a5f0122415c77b8af48753181c3638a55074a0b0456e8b1d0c6a1abc0ae9236833b2c7430386350dbe16443638211075229541608add033a1f0c89743a984222c7430386350dbe16443f28607163a18d41d486af101225b23f2d3610609183636987f48c0f1b0458986c10d8e2bac0488b1d164e18b42a285910d221b8c3038a05206a195c1ce903715a64cec30689c904222a149df81551e0e4eca303c6c10d8e2bac35786910cda193c3938a8514ce153c30386d70ace2c0a005c545163a1b04363869100162bac5938aad0c5a0f9c3dc8ad316264d747aa93ec8f73024481b400b8d8e002c5488add0d8e2b9c58e86af0f722ad42ac8655095e3e3c87289af02aa05749df8a6e8f73111436386af209a21ac431881f1fea1e1456c85450cd61b1c5738b1d0d5e1a5c348856910860e343dc854b0d1a410c53783b713da48fc97247b982b2257a3c2c5552071002e04885450d2240dc3c2800b163a18d45628a9d0caa12bc22183e725ce1f943f087db0f5e0b842ef85e116164294552854f27491e16586800b963a18d42a282cd0d5e1a44262878511e223cc55483e70f72206440b873d1f0a1f9c3ff886d22c20b84975915509c2137c378842d03de034409e81710462002a3dcc3051dda2b3c2a780911e8d1e1658e87b90f0a44a43c28eed128d1e1658e8691217221ac7c283050a9e0244592422b90d21ffc43587e71f0a131431a86df07ce19c48b082e122aa138426f819b0bd2179c115813d03621e1429c4b259e8e42945928acb0bc20b82592d0371515151636086c715da2cac58a8545155e4c8ca244545963a1b1c57686c1165615145438b1516521b1434a8733217221ac431881f1fea0c1456a898720ca0dcc59285ef0bc248bc738837d1395419622490ab0cce2c147c4855520ca272a991c159130d15163608b2b06b62c74806886314d20e3c4c386c715da151458a52e5a6462b8a58ec6c514c21b1458e92e506e625d2972c6c70d8a2b7c34892e5289e218c7fa8709012240dc5648305160d4b963628b1d0d5e2c7c1cd92e51631513e58e86af0de5513621a82030bed512e333923ea8934e6c7a88f5ea88f187c3975445a48217fc13e4b1d8d821b1458e54438cbe155c38553b5873a4ed2a20c3b3149150fe3848090a87b178458e543b84561182910ceed24424582a1cc66b094150de329934aa86b194c2b086cf0e1550ce250943188661052a17c2a31fed1d868af8760a85b194c152836f242112f636183f708f6494c25e542b82b2357aa14c16310a142162229084a84f0a947fb531b873e4c6aa12c3e71969508e398903ca8431fcc245541f874224eaa0ec24f2601506e124925aa8330e04765541782923c929edc17f19fd044e3af8112a41f483c9ed54158042504e036811aa18b0884862501b898e154480d53e982ba4fa2a08c4f3099e0fea93ac0ed24e917ee26385fa89f70eb427d483586de20d29f1c64327c54dc61129370a79b0d6c9e6412980be04a29d6c56527590a662ca8298a2c31adc8b04f5f8d66413253fc6e714fd0b8635b8f5e8347068c1704f1d9e3a01e402384a2a81f01bc2fb4ecb8c923b2a7fdc5671ff50cde2628336954b1b64552540d8ace1b6c791540b895a11da791c7271e461caaa02c07528095026360903c922f190448b540580da12fa19bc3a5066d3fde3188ff6a0870d6c82186f2923f0d641aa891ea80308640ec53ff86b20d5449153fd87aa0fea89cc7bf1f6e44e27e1c6c30a3d0fd636184f909ea0fd47e141198d8e13c427a83f102314fc627a84f90a7e0fea89cd1390a99204636087028f0b20443c253eb8dca083c3198826a7cf10e427c53c188a2129a08cc11900f144c61f084f8902b192489844fb902a3b9427d53b78a561b747a253ad899a14ec91d51e582b64eb23ded33923c908de3de8236847b08f41268628a74b100c24350ab8aca42aa1f6c6431f660fb40165239843648e21f6c3ed08e1)) (q (ReplayFast.packedGroup 6 0x3a942408c608eef199436c852e887b10cc21e84a08eb70de47a7473f80764a92341c645036e485a302d10f0a55180e25a847a8b9b192c7e3450989fe141468f4479809a4ae2201c6270c2e11e21dac6490e0d09f61b2934304f90ece1b190c6863305148a4427b9cb2328c26e8e62844b0dac0868f2c832b12d42c1419394ca06440c98acf222a21d47db8b0d229e3a620c9c191161a156c0ca8aff1ed2064c540910d044a2c8432c8f0110ea1efc7b7897e844b2c3485593ad155233c4573419383220ecc586855b0632065457f8b0d0322156c0c98b2121564eb45548eed15cd064e0c8865903220ecc0ca8aff0aca3da4112866f161a156c780887b0ef22c340c8855b032602cc4ef8f97155108960ca8aff03221b44586855b0e12280433083b510ea21f47db83bf044a1cfc0e78b20832b2c348a78125161a131c0c883b30ab609ec0ca89d50ef6180c96c427b961a131c0c883b30ab602cc13d854d06331cf443d87b6816f016c3a387df0eb602dc204427b8b9a28043378125161a131c0c886d10ab6110430184451e022aa443b84b5100a3dca0c8cb29161a0644540831915fe15545329113024a09ec1cc8a01076e100c2b48ff11e9a3442201cb0d0aaa29940928605076e088456784030d3e1c5c774835088072c342aa8a65024a18143988b27076e19b42638cf7102e20142848403080a2c842ee81cd163118161db8b0d098e401c8b186130ad205545908acf088e101441e854c84f70c643418a6484eb09ec30282748d072bfc2e6c125073a2c342aa84c71ed217320dac1b514c517368808b0c863306445408b290db6159c1e68a01073a1ddc567866b206e27243988a6515ce2c9c266853b1f824eb445981231642445c2018319039e19742e6868110622194341897e8eef1ddc0c88a8116520f34500839d0ace1b6c58686e30ab202d433187f715ce02444e490a50c1e2c8453285930daa073c4e28a3b248e2c9c359830510321e7ca2249c5857a1aec18e930c8fef0f3450080b5161a1564223839d0ace1b6c7e08123229e27523bbc19115022ca41e68a01073a159c36d8b0d09821a1434684c515ce14ec7e0812306322b3c2ac8776863322cc201923b164229940e7865d063217323bbc4c11652159c58684c515ce14ec45984030db63f04091819115020f34500839d016a447c3fb877b229e06520c8ca6507262c340ae8b2903222c9c1ad90f710e221bc4e2419185820e4c586815d065a1cc4a068aff098e155409291390eee0642112cb0d275a46348558ae7044a440c5544f6f85820e9c1ac83309dd32b3c36d871915fe29947a6855f22b63f524e2c6f5138a1bca58cc73d10da205c3d98b1915023ba434082bb057a41bc51d8353216a446c3784ee9902e1ecc1cc836496330e9487d49c58d6a28ec3588b1921fa18f431d89c51dd22aa23dbc82f14c91cfe1cb873f0f6e3f2451d90b51f1627127b4d14f161933de1e68221224a2bfc7b4815506a2299416582c3073204940988a3b06460c7467b4f698a9e159c4218aff161a2b3c26393ae8def0afc35a86f68e271b3c2b087128e731b4c39c47c782b61f1c8ae4f6586be056c86545498ab215227b1c59125bd17ce2cb85950be53d561c990de9e9f18bc3784f3b8c6e1ac437846c58e7a21ec40e8871072a1b122edc5dd0bb60f6c9924f238016015c0ec81fb05f10896164822506a13c1e85683769dff002c17f82fb0402438a40dc20d053e206a77bc3ef09f13b567fa8ecd0a92151c30186850e251ce632d87389d33111c9894e718d76043416d4dff823e40b48be4df585463e8c4374ded8732476261fc3af1be92ce61cb931896570df49df82c3224241a477493c2964b020c0164b1da17a1522197c357065d2b4e005803b00720bf2556c00b00d200ec01c806726bd298e0dc8a059e761774a2685da93f3131c0ae854c93ab27542a649d98d1a15324eac81d0ef606523e0c3670f810abe3138470850b036414282ae9393159c048872691e702640bb48f187663fa241dc39b073e2752404d0910bb9201e403857b0afa3752403ceb10afe371a3facfaf28851f961ad89368f77386c61e826f1bfd1e760b191bf0436098a387c9d9074e2772363c60b28751b167f7870f0c0a4672360d06720111a1e36b93168bfb13141f384e08bb3155c7f5454587ce487c8b04533900e1422245c6e105823bfc76a422b86ce055c7a786872131002e1158b0d0916002c35785331676297a299c39b14bd122e11586c116250c363678af48457002c58e86c10d8e1a54348830d04562bac59384c50c5a194c2458b030d9e154c8008fb110f221dc556879f103e20142998b230cce15145029035073e298c41d85df1392176c7e781cd1ed22a122a2c6c10a662c8c33386950d261a4490089c91f4a177c2ec8f8714cd14ce58e862d0d821a543499017245e281490089c889172c74360822b164e002c3638aeb0e121ccc18686c50aca122c2998aad215617bc2ad8ec28a67131458e86c50d8e1abc34b869107ce2ce4299923b0a4e17bc2908e988917177c2f0913f164508ae0058b1d059a1abc31a848b2172218c76685450bfa1e74115924b14951e7655483e70f7625fa2fec5fd061a002c855879d0cb2194c590479d80162c7485c88630c0f3b349a545fd8016122c2a28b1d2172218c766943715fd) (ReplayFast.packedGroup 6 0x2cec0c9459b8d66235a2a8c193002a22541bb88971ebe218c766924b11210dde01c8037007a166c1bb88cd09e61544300847b095a15bc40346018b36230a1bbc00b0d5e166c0c980370076314c3008f4f06a6230c44f840306ee49444474551806e00f445e86030aa118064318ecd0326194c470900111cd166e0c9859b0c021abc37746018326194c45188cd11c1166e45888631d9a00547f188988abb005444c451d807600f432185c289b70434650448b8ca619e216ccecd0f49019e020859a802b0054245855d11ae1acc28e888f1db621bc3e988690f520dc431e86e100ce01a445883290da24c9c1cd88bb1fd222d4300889f002e0af416c83c710aa0a7426d88d08a3b122c2ae88d70d6600dc01d8217032618bc28e8f5f0de2230c1a992508a3b064c00a88631d9a492c458448b8aba005401b803b1152122c47b86e711ae230c447821724a2149445f88e706a60e0c90088831176131444f88cb02b60e5415f85570a39122e47b88cf091606bc2ae80390076235c441810d1915122e2c8855d002a235c44f86b7266a0dfc1a988bb041e239c26288b10da2122a467c91711d522a647b891711d6005401b803b116222a4447821703262df432482610706194c1a9829d1082227a454c8cf07ce08a40328037007a01a40c982b9054a22a45e048d1806e00ec01e8ddf178e08b470948cf8aba235a14bc4dd1d210a4614b8f4b0521233601c803d099a14ec27b455d98a623842ae80150326194c451d08511cd157600a8039006e00ec01e806900d6230c77388eb09e611ec629857b0ade12d42fb855111463b0a2a8c7090aa21572464c04120c122d61618aac9153027444140198af611ea00ac019002a23ea439c5911ead15ae1cc8eea8a230e2499a44538c5e1bd219bc18302f6338a0b4cc1502fe2fc200dcd6b05aa364a00bc89f063a22c200ac06900ce006c1948511002e22a4336872f0e4e00e401e84f3116a00dc00a853b0e6215ec2bf847b08a60a1c0b48337070e4f3c9e68037007a21cc4614453807a00e4279866d1152006c393857f0e6214ec03480670652144445a8017002a057c22983368a2300e401e800b15a6142e35584f888a7019c00b812b070e23dc1ad8d9a803700e401e84f3116a19b401b8017002a006c2b9851109f21aac28581690ad215c42b7847b066e2ab422988c9251a29fc1c24511802e00e401e84f30a2215cc45a801500161afc2b58169066e23261c38da7116f0d6c9ff456b80ca005c00a856b02d2030480c48b5807200f427988a90c9e15c489248a9807200f443fc6910d3a13e219bc01700ce04b401c8037116e22a419b887e915734a48b68cdc8d0f35bc6e485a11b71147628e8546866f04948184175990205d4698401991f6006419b8017002a059a19bc01911920cdc45a88ab00ce005c82b812d119e049491a88d0866f22ec458905711c21b5c34388f70d660cdc4734687922e23ac47386b70d0d232604888d68033235c47d80190122458a00cc22111f60edc0488018917f0e045be40198cda019c032806900d6184c00c829b002e45c245ec8bd0aa622fa462c5911f8a1e34811455d91be15744644551918a154c2a888cc918b238c2ab88c499ef0f9c7704c53807200f429d84f2922f1af448b4b7d842e19248f44b7ba5ba0a0c2e9802b03b510be21793fc96d745d48db91c296cf3d2c89681d893c30e841c989e096a73d1c8528416968b460c005929a966f139427686ac8b4718dc2d14a6381b22d4a406c4290962203429a41198a0a0142079cb7b16be04640798b36823304648fe49c5829203940cb459b826a49d21ffc0dd02a2065a079cb5f0b362dec4e280b3007a298c03183ff205603cc5a6817b1689298e30886210b2a16641fd861908ed046601e86a70b2a166403a807300be01b40a892d702320fea4e2c59b138a2dec2b98b66823304645314b6781ba2d9c9c892d696cf0374353869524cd298e353869507e213d40a4929f023527165c381831699166e2cd89c516be2d9c5318b8703122d125b3cb7b0c421a9c2ca86110b321a541ff92d707f613d42be8476964b050c8a44a63809203ec59249c596be15e45c648c78bde27122cdcb7b0b36231c5af86210b2a18442cc814914c60fec788847694c705240388196918f2e1c2bb857516cd166e5bd8b5f0b3618662c08b8c8b37153c31080b30c32165c2538f4516fa298c353854f0d36165c7a2852701ea00f42ca86110b3616645c28b7f09fe2af44638f9f26f60fec03b843b1716171c0ee8b6a96fb120c2428b7c96d31d3c9384b258b36166401b8b2496cb19d40c94b5580fa033c04f4b53850e41ea594c0dd1e412c9e06b8f20964303443a149c781da271a0e8c1e7061e074258cceef1fb12c362f0819295ff07e40ee4ae781ae498a567c33d070d2b365ad8b530b8e2d92554c2ed06452a0607a917093ab16542cd89d48a93111c2a44a6389d6280251dc6510caa2b32500c43925ad27560ff81c4939349a45c549c596ca49e45aa47ab857e1ae410781af20461eac16b497f96d216845bd43ff8c421a9c2ca86110b321a5421b843908ee13d41ff48b3899a14ec3d0483d8ace1caa3cdcde71c6608b45f1478f8f1e1e6a38dc71b06951f5e30787d6906310ec9644805899a1e823fbceab18b6120475147b798a6121474f479f9d62))) (q (q (ReplayFast.packedGroup 6 0x164c2028ede8667083c9f587c306651fae152829f13c51f6e2ad85468f8f19f434288cc8f2f07fc17c47958d1a0cc23c8c20f0ca60a948eb936a8f1b25e429080d48cb31cc490a86358c1e1c9a2e8c5d11e19169e77984a488c3046c01381c28467190c37586291f12089c9f1802c82f305e44728881046623041b9846111aa169c31a88e88b4f00d432186c307ee288c72c44618d6628343ff8869226508ce31d8373005e00d423088e482f323bc47a817911aa23940c986bf005e00cc01a8659111a0a94319888106de08cc3c887950fb61fa42d3915511d223043208a2308151966324941923a6485444088b9113a23e41ca87c682f323bc47a88e50cb222340c991d3113a1aec01a8179141a102c40088e91f0a2b820bcc353070205e232cc8e5005e00cc01a86590122064c15286330f1a23042a2915511d21fac781879715a51e360178033006a3e6483f835311d208cc7e68ae082f322040bc88b88cb3064c32c88e5005e00cc152882511d21af445788c109de0d4c3c6823311721e4444487ff113a1aec50648af8c6600bc01a91550fc23b3492588ae8f1b00cc10781930e1a1e3444c4179805e00c40ad8a4514fe05e2412c5a7104a48ba2d3c62d0b4d2b8635b920a95a70d4c11945a7806600d42f085a6955b00cc01a86b90b5129fe3b684c50ffe4862522c6810cfe00bc018815b02f2307c3b44a23805e00d401883f71dce2f44658825505e24d5c011802728263c52506c4c524311bd637a8f5120351e1e322821b06fa4efc0e08b2b24f518d631a900d1ee200cc01a86b10b51118622286f51f3a1182136c03300861e1c136447986da0d6c5064015802a11e225ec01509790fd600a83f4922f005478e43ed802a0fb2485c0151e15242600a8ed89207005497448fb802a4bca0b2c01502c91f5600a87d491ef005485948f1802a42c2475c0152351239e00a902e91c700547d548e1802a3be246fc0151fc1235e00a8fb2856b005415a48d3802a3c9a468c0151e5d00b600a802c80f3005403c470f8dd6058a08cc139023118365e18e2908b238921d8c9031216183448443ab8e1e0ec41d58a48919f1a9c89880f2919b41242a348cb8d4e1a7435186972175076e336866503b51c0693e8700918b30640c38ce6918704e4282848110190de61bc8f068def05345a2436186c21bda363c5ff0d8d22fe35990448d831acc36048a98c5a22a23d5c6eb21890d761ae87aa8bb718742ed475b8d6a1d6a2fec6b70bf9183632d860c8a8b18dc2a248558c6e4dda004c135001103be07788548baf036c2eb419185860642049c451012520f636d883c917b002c86e48bb801642fa17cc00b05f10bfe00582fe85f7002c17d46c980161b2245ac0411a3501660058058916319bc97e48ad8016469a454c651202d228e96b8f28913f1b74a2548998c66489a338c6e30ce1225e0ac93b4912b4fdc6c5410f87364ce2050c035252d00de005922a801f0bc4a0d400981da043a002c45900121d440508005001e00da392c3730e49224e1b3877491230e04205488f88b22ed2445cd1d02f6317a444c37f0815035625a9059094603548f6488383322daa24cc49f093218a242ec2570486127242ac16d24ed20ce00a804d08223f8401e433f87120e2c19f82fd80160bf20a2c145025604bc2919204900f08bc0b78b548fe7053459b8b448e4b0db41b888fc8ddf168426e8a2284db07ac13692bc8c7300bc06487368c071bac16192488c0301c403785f48b93172441984868b371acc56e45118d6a3fe2201c42308563a0a1c1c655103e1fcc25790a286ef022442e427184e209bc7004311985a308c1368c40856713440b041a186ba0cb457081af03421e9477d8a452379068657086b9234a295a0c8c00b06fa0be205ecdb70786367a049c223017a024a035c64904ba098c0d081c680d33fd477d8b80807b104496384150b9e129a01bc03508b2108c84040178c1e187c1324015802a226400b806b1175005e01b803d002e434c47580691f4e22c201bc06b002e00dc288406b916a005a034c03711ed01960c38cd6802f00dc00b88f680770b4c6b440178326005444c889f002e1c9201cc6ff0c920e1201bc91711d6005444c8377110616442cd8039007a0644316831111ae01ac1c1889f021a00dca1288c2806f192400a8065006e00ec03484030c0101ae1bb819100d201ac48b85f7002a019401d803d0566223c1508e2f1c4a16846ed43118cae239c37188830b364964188928d118619241a98445244a223a2cdc3770e6223ea2aec639118915461ab935486ef15741bb8fe311610dde1bb891711d600540328069056e157401d88790f26154445d8fa9111e4cac44f837f266915460c9855d06ee21f43e988750f7e0e7c1c8889f07064cd4447835327a10dde1bb88f68a3b002c77a43a7857e46aa1c1c01500ca01a41c182b7279d0dde30183770aa214740c980150b36224c44883a71675180e1bb85510a3a180c3778855100e222a28ec6af0d661ac428e88d290ab064c37782a1041a15443178653006e00f4403839f1db60dc47c78fe91fba21ac25686cb115a47e49d8480783260ec459d46ef8326154430183770ca6005444b889111121acc36888f08cf31acc59d4603802a019401b803b00d2192c10d8601856e09822a8c5510b370e7c45883770b36) (ReplayFast.packedGroup 6 0x11e66e38c11090a36fa203c47906b6101a591d43d1645220e6cb82d31add01164418c7e80870114021803f184136e62bd8d9d9dfa371266cc1ff26b60ac2632c43f201d2fc677e8eea973f00c401a802f173d178e36185bb036e13e43bb82b483d304540f444038bc6100c74e841b1d1508b6022822c97672fc4632813718f10a9e08a8f35054e1e02155c1e303be35a206cc0d917020aac05f80c3004a0234388c41528710a161428711034e237c2504b9199b23202118c25d1dfa08c46e448c78b2e231a002c4230009045677080d3019e2eca006cb17001a19d408a8d9680cf2e446408cd91b92365c0fa8066973700c4019802f173500366b98d9d1b1e3214169800c99af360c6c6818b19ad08c66d28db9176608c46b74eb3894610cc7744d898112129a60bccd9182d36166da86751b5d2c5e79e87811b123acc5d645e79c26376c6c24403883a100a2f1c5e70bc62c5a6bbc695119d0c4e18583131bf135d618583131aed142e34c850a982f305c6084cad806200d465642af8c2e0aba2f2c5ef1aea17946ce4f0b82fa349a783c8df0c513c0666b867519c93bf66c58ef98cea373a77ac06f0c0217dc36c86650bba1b0c6f34eed9bce434497f4bf380822fca441cd791b2e34b44418d6e836719d49ec81b2854f0a9c0334eeb9b12365c1e28da49dd319ac768c4a70946113c20a4ce9808233a271fc4851c7d314e3d1866d20e122ae4558c5317fe061c66547818f0231fa709ce131da107a66ed81e89db30f84079825504b6091c2de92990c5137ae374871906721ab26edcddb1b7e337c63f8deb1b91376e33a8dda9c27034c7094ddf840e37ea6c2cc771b0a335c6ef8d8e9bb7376c20e8dc29d6712b40688ed89bbb07b40fa8ddc8f0331dc33a8c84854f12b46ed86751db106ce6bf86751b3904566c48f3d19be31fc6e48d6f05a604543af82a7054a1e040d991d08eb32a941edc3db082118e631c87592365019e79a806719bd3a9e21783d51e7133a6022804319d12fce021803f17e535d60f681f51ae500165da80051b75012e02581f900f135b62568f350856107494a8dc28037006c16882d31ad933662568b9119c2373c7748d98918b23146db421f8c2e087c10b911883d331dc6ba8d8f03d23b625f8c13b026a33622f4c15303f60ca22f2c5e90bca2c5a3b0cc7f17662fc43b08cde9703011c5c041d1818e2e440238078833306640e84e9f9d4e3acc2108e9e9d4f10ac20e8ea6985703240688c2a9dd310ac0fa80669dcb07fc10282f69dc32eb40688d889dbf237c77e4b919dbe03440668b909dbf2ecc0648c109db734dc60c817b19cd3b666c48d8f19ae10ac0334c1799be06246e34bf18062302c6088bf1182e04ec020800903ea10ac86a4ed1a33646646154ecf83fe081417e4ea39812335c0c48d8c93270a9415189929d070a8c4ca4e2f8016235478b85f4931b0a8c4c64cfb817603a264ccc99179230cc3b08cfa98db04dc6364e259b5a0f146cf48098d3a1ddc0da82b488771a7c21d852f11f60f541f788089c3316b43264a038446280c14a4e13819630426fdc5f50eee01e25fbc6e9025a1c6490249c38bc2270a116c03f17ed00365dc80cf1ae633945dc81eb045a00340334df1834e0ad26f5c42100cd379e84d841107bb0f7427c4119808204626f1cce51b56305c5dc80cb045e1d8603d87608223140c0884ddf884e019a0d9c5e70365376e642806719c9364e01a90809ad335a46c981f303ca37ea6c9cd691bd607a470b4d6983ce07d40f88df09acf37f40f28e189a87146c4654d118dba14b2658c87502b23edc3ed4ca1a30e24641ab88fc973305b40b78b9899173ffc63d4c53915606040be8bf0866f0a2c85b416998a60cdc0b44c5397fe332c0c48d328ec31d8404f4c4f9d5a2f8422c8e9498471e7c241847f189d307e161893684fb073c2af840504f91cb62b4872c97a305747fa8efb21d23b424c7c2a5131d1aee35d91528fbf235c7c447b587023e622a3c4c70aaa151a331c5950c8a18a2172c00b05c90d9607a917284fb02d4331836504fa1ed430594208eaf1a6435584f0893b08fc128849c881316d4977928887a7035c942849b26e9028e20d83d30902028c20487df0ead241e00590cc87630ec44834bc7a1be3b94389473b8d9e158439d4bc189861b5c8884bbd982235e41378d889703036403c4b7d97ba357c0b58cc096d7112433384a496ab3b940ce4b45809607f403c4b3786922cae1658160946f12e425b807893471adc35d8a36929f156c2b1894e846308c42d089c091ff268c0ac88fe95c3350c6ac8ad38cea359a0d0ca27136206845384a7fa5060762523ca11057a291a522c28b204e18a251ac00b05860dfc96d4a23818a030c011806f03b128367f9924a93c71ab427883e101e5214e2ad83a1044a056476a87688f630e6415e86e3098e049442987b1062d23e607a816091eb06a418d82f891df32941698de291d30f9c82891608bf33f2c0ec445786ea11541148d6d22f62ef21cdc653041e0a941ca83570e1a1e448d6884708ad043e1cd86d106b60b0408785f911cb218c88548d58406082417e463f8c7e3df2466d3e709e923068c78a350d762b7a45cc217280122be102820104b9227607182492459223617c82c503b1220604292ba8ecb0104984841f0ec920961cd8ece9003)) (q (ReplayFast.packedGroup 6 0x1bc05b82c7231214fc03785f7018e15048a487310afe15ec26c8433048a22846c785e51bb509163e48b22816f020c6bb824504b2071c314800b016d2c8e03785f71b9d1f2659183731b0219d46d240618106187c38e8b3702c500f600b80830e6215fc29f85411aee00ec26c86e9053a037c125824104a6012c6ef91bf07b611547738433007a452431493a90a1621fc17f81a7182e3dd40308bb3056a235c35680eb0d5e2d744508c851b861f246de4b5d9b9e1cbc1c68b2306e63f947a7403d81be46fc041857b0dd2187438a92cd09d24de200bc53f0af635dc01d801704ba1f9461d8bb90db21e8c5ae83451ea63ddc02b90931f5a4cf401e4bb98af600ec00b8c3b0a821f948a4857f04ba31945dc8f7702c52ee661d8d6f047a22845dc4c3b8c2a43e25dcc25d26422ee47d68089008e0ad49f8800b038e01bc82d4bb9847a13645dc4c17a00601e25dcc7811bc6363a3f2c60f2629005e29f85411aee00ec37480170db21ddc33282c70d8619143c192f90f4e12f434147a7856a30ea163d0931f5a104200bc03b0a7e3d6400b80530d8619142de81ff058d1d8611e8c811722369464c82d10ec10b1e2bd857f0a7e15045c08f751eb2136411e928b182e3202126c7e5130908f664087a71769005e2bd85410076005c12681ff047a4dec5dc832902cf0bec45e82c702cd2ee60ff9321038d08f600b81ff049a35dc3748bb9047a1ba497c902902c12ee638e8163264242d40e340178a7e3d64398857f0af6150401d801723d635bc8a48bb91ae61364285887f05fe1cbc7ba8a6300cd35ce7d683fa977320fc6d58c8502e22ee241fc83f1645339684b83da84db35a47098db51ae6363c6be8ce504d900ee2b8803a99cb36d46ba8ce49a0f32145dc816b1a692fde02a85e2886710cc20b4b5d8dd24f1420890930d8619145d84243848643625add1cb08f52cce0a38bf6965b05348354acd850e05a201dc7310075231e06088aa908b1e8c336884485bf0c7452842579ad23bf4021403b8a8215ec2bf803b09da13942758257049e095486882df022e0b9c1be8acd118e1ba43568719260e46c44554acd822e4f7a16fc11b1e4a0e1c07b871b118e37aa12bc03b09d61394276857f0af6095c17682e705e2434c16f8acd0c22188c1304acd9e2e1ba43568719191d1d6610b90b685bf00ec12b82df09da1394173857b0a7e045c2bf854116be3c5c37486ad0e324c1c68342df86fa058a051c0f3159a2ccc5ae8b5b01462cb212bc4e509da15fc2a0811b1e4a0e1c07b871b16be37aa01dc53f04ae095401d832300160b7c2ea8eed09c638ba2eac24f16f50fbe8e584708077095c12a825b1aee15fc29f85410dd200ec2ea800b05fa379c77682c725fe46c40968ee707de49b447d808501061d622eac03b04ae0954123825b1aee14fc37483870baa1b6433287a30c520ce42ed91cb03fa3bb436185f68bab35dc2bf853f0a8217bc30085f50d863b9c92980ab237e4a9c27180211bd604b4455403b84ae09546bb857f0a7e1504374803b00160bf428582c7238e46c42ea812d0eb31c74455403b8a7e095c12d824707b600ea2eac24727523b621edc6e9269e2a941ed85d48077095c8d88255049e15fc29f857b082e00ec77c8dc48077361c6c68c090076121451042579aee14fc37482570eb2099c8f0932f05be1b648e590d28eb31d645bd4d6f8c9611da5bdc57f1b711d6612b854124d5095e6bb853f0dd235bc38e87190eb22dec6cb82570016379c84981c10c8a434c17e8261043a10ea12bc2571ade1c743ac8b7b0a7e15041c3821b076e04bc6e4820300ae3bd46fd4dc98dd211e433185f700de030c6bc4d978bde31942fa86c30c8a434423c806104c20fbc8e58f31043a23ec1c34b7b9aee14fc2a086e91bbe0924128823f25e2081c7ac8ef5055a18a43618ee721a22dec9cb83d69af315fc0b447598af615fc6ce8d6f0e3a35dc29f86e904a208fc31487590a7e095c2bf857b0a82036409781689adf095c29f87a3082e35bc97f8c650bea3d64361864521a201846bc826107de0e1c10e88fb05f935be6b782490afe15ec63f4d6f84ae35bc6bc838705fa1a7c397860f1f3535e610d91230c1e09826b7c7a304ae15fc29f857b0a8235e417e82c71add35e63d182570afe14fc2bd8541070e1c6c1658d6f825a341e06c88aa98eb092463f42578afe14fc2bd8c7504ae1914128864b1a0e2b3c19e82fd278a0fec2854d078f46323e2f78c7e98eb35dc29f8c750a1621fc68387a3191e31946b74d078dd22b3c38e833d05fa0b9497c9290991f15ec2bf853f0a821e8c63f928b191d31d66bb853f0dd2138c84d8d0700aa4bfc63a8d6f159e1c7471792f9087623ec0308edc9adf1e8c7ac82610682058a683c4e909c635dc3748d070e3a1c646f58bb09a0f426c552857f0a7e15ec2a0914918fe323e06c8c9098ff3bf491e4c799b1a0f0c6d940b7a5ee0f5c05b4c77854a3a0a51dc653147531d63618ef698771b0c77b802c98431b0c8f94c11a34207625dec66d0529262e6ec8e0f05a6323a3eec02301161f722e3c2a50546262a254c259258111e630a84a88843341c7308189187502de26784f88087010c3c08dc9177a365c6df8c1108f2384c6bc8031027610842e380b68037006c63a8c79059e31ea441c88318fd00ee63b803b1afd) (ReplayFast.packedGroup 6 0x1ba42bf857b0376075c10b81db0c5209446ce41db8ae215fc566847883af15c41dc872e837b054c9c391de83771ba41218731000a0e1c1ef82e4834b15c43978b330afe00143749125034a10fc2a1807300da44f4322886702d106960028b7b033f3e0c8ac854280771ba401d872e8323067c0ed40d985060a1c9a78eb281733cc45d8404b99162e645ba8c6e802f1a1c6df88831b8e337c2838a2a800b1ba400b866b0af614fc2b8800509da1394275804b0b9a49b49538ee9094e165c36c8f1712062cb2025c00509d61394276853f0a821ba405c80d90b2e1b6478b819102ca2cb417190d100964bc49a740a38bde028a06cc005002e15ec29f85710a823ba427684eb00b617bc2bf80d91b7102e62a08571000a139427584ed002e1cc429f857b0afe1ba40228ee900b60454006871901b202e2006c00d0fe504562cc86210e2102e6335872f0d3e06941768c8e80b719142dd40458dd2165c36c8f17001b0b9c5964005802e15c43748d77000a00349018a82801b00146bb80170ae214fc2bd857f0cd649b49538ee90946129c36c87a3081a185422880ab01be00348ea87c92526067c46f82b500b61b0c599804480b7495400593f0808b35dc37486c30f0605a2006c005002e15ec3358571254e129c22880ab01be01bc3138615094614fc77487a31aee15fc12a8db90ba617dc5de86c3107d001600b82dd0ae214fc2bd8541002e15fc0eb8005001a50e402286d91de621fa022c5410a7e0034a1c805b21ea011202dc05b04ba513402a873f0c8a02e42f1405b840e2e02022c00d2872011c33584d90dd20114217850b00b6002c17f81bb09f240cc03c80b91011016e0069439085e08f402d8b8103f24d3c06c405b84ba0c04963802b038e078c15340458d8619147e186830cc64a5410b85f8801b125c3118c3a800b43d400b85710a7e15ec2a0857f000a1a4438c86d910fe3bcca1c929926c611e463281bd03820c8463f400583ae35dc39885710a7e15ec2a080170afe19ac374800d055a179ca1c8243093a174c2068005070e011490e91cf0a160bf2022c66321a6087421d91ca800b0454374866b1aee090c5cd88430a7e11f426c822906fa0cf419c8f7704ce472c2fb8bb303c6016c5d98045000a36ea02dc115206236ec6e280410846016c3fd888f0961179e30a8451092e424c2f68b8117ee11e2156cf591b2d003600b81d71aee1cc429f85410afe1ba41568aa5081a4a4c24e885d001a0e1c005805327e21aac17e918911a500362bd884309b20df419e800c855b005c42181d71aee1cc42b8853f0af615fc33584d90dd20ab4a1c8243093a3bcc285903300162b3c006c3230bce0032156c1d70ae214fc2bd85410afe0ab406c8478855b15ec1248d9c83af005c2b8853f0af615043358ee90946129c36c87770c2a11440eb8c3b23d607fc3e4807925260ab402b41d78ae215ec29f80171dd21cc42a0857f21ea19ac25384510c2a128c3d18d7703ae1f2423c92f11bbe1b0c156883f8b86138c6f583b88f9301542f1944c83af19ac25384510f461ddc36c92930f92002c1be89031e2e0ad40eb83b88f931e8c56781688ec34f0405547599b4e2ed40b78d308c4750e425191eb03fe2e022f3cd8b1a0e19d46e245e599c236c40be8d3084e309c418842e99e7e071a163c1b3162d091605280a72599019e17e8066832309740c8816483a3020c159404b83f2012c156888c834b3c94033c71b070d00ee3c1833d26d9005e2b886e9002e13b4275803b0b2a19147e192530b8610fc2fa86d902c900ee033803b002e13b4272814d09d61ba42bd853f0afe06942cb86d921263c5c0b28f41082209748ea811b004a0b8c122806f0bee2fc20d2c57f00ce17bc6dc41918c22188c1314165829a3d0417487f280cf005c27284ed0a7e4bc403387a31e2e4d3c0d28f4280cf019c8d88017029a15fc0338365254605a2033c53f0af6005c0a680d900cd028e41f8dce80cf10cc29f92f10af615fc00b84e5029a4a8c0338169029a14fc79280f502c2007494e816502c607fc0c84067a54601bc156816904523c94033871902c622ec0ef80a280cf42d40b1401780761ba42a0853f00ce1b0c3228de703a2005c36c87770cca2a942f685dd1bf60b1c131825d043a2fda163c6451aee021405386830f4e40a445c8662802f074429f80670d86191401d85bb07ee005c953875904c5005e00b90f51af1074629f80670d86379c322857f0af6150401d812f03a21b643bb86650f462a942f685dd00f2037c25e86831e850746361864509b208a47ac80530b7a3dd412581ff170207443b04245a59a02aa033c067002e15fc2a0812f016f46c40b440678afe14fc2bd85410076136411e80b70db219948498de721361044005802900564954096825d25e23dd49a781f91702019a05bc57f0bde00ec11e80619142373a01ec87f0e5d005e29f85411aee00ec3748017010600f403086c31bce02dc36c8777154a17b43c180790f4e029c34140b78c8a1b0c041857f0a7e15ec6bb86e90b760fdc93691bf254e1a0c3d3806f231218043c1871916ce095a030c541007615fc00b8061229200f4398853f0af635dc26c80b7014e09148ea846710fe46c460b81e303ee176c21985ef0bce09662f787c91b9d09167c48162816f00ec00b8061007a14fc37491bf2642))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec13391e11b39099e05180050e620e2416185710af615fc17e8c6504ce21fc89282b11b39099e05180050e620e2416182fd18ca002c6bb857b0afe1ba427191cb1bd61c547868c7f0562088466c416593aa0592129c4eb0b2a0594985414185ee0bec02a850a81471ba40a0814d023603dc2bf8b5f0fe61c640a0857f09ca13b40a6811b01ee3c5c01085371e4a028c30088c681470014398838b0282053408d80f71e4a0d2c275857f09ca13b478b81b30716053408d80210a6e3c9405185c108c201bc463424ba4b6176a122c0c30fba0302120d09b07ee424a0a0c1410afe0014398838b047a15c412082b1050e3d4c65090f51b3509062bf80050e620e2c11e8571048232846c082a5121d09061c58f53122a0a8c0ddc0d91b01050619187310afe00141c5823d0ae205041588f53036732846d341418afe15ec0028731071615c429f85410f4608f40d98ca118fe31943008b4520e605020d9c23d1ea6245415193ee833f0a8447e41538c221884238414185ee006c2e38d8081b31c9448883691245018e4678b5a80770cf41c4401784e637ba002c709000a005c2bf803b029a460c2a1800b087e425c83e819e807700142b880d9002e1ba401d866b13be17345009202807700142b8857b00ee005c06c80a500760a9c031843f03ae44f42f986d902a602e42d885b323aa091205cc6e926f1018e00281bd00760364002801700ee15c415381410e3a054c38c873100c606cc36480b882a73d847a981628173192c374858b0f06054c8ea80b88367005c325857b03760a9c0a0871d01b21ba42ca81b3049609049d4940283772a94672909b055d06ce00280170ae21ba406c82a702821c7413386af00ee018c01d858b0af61cc42bf864b0e1210cc0d98f31012206ea0d9d1b123aa06dc0ee82568283001400b80d900ee018c01d81bd0ae21e8c2bf86e90e1205047b0866d0e5e1a44133819e828315c43d1857f0af61ba4384858b04a61a4438a8267028206ca129c0a50dd21cbc30f861d25f6091412985b9036e1e0c1f642a78ae215fc06c91b104db43d40b442678a3e119c8da41538c9612a40a990af11ad094e122843907fa00ac17493c484a305b4698423f91f60bea0a9c1c70eaa00ac01391a2802f03642bd80050ae2005c0a6926502a64a9c25141bb95b229bc5758add0bf629520a9c005002e03648d8814d238a15c42bf925f02d1005e00280d90af6005c2b8928104a1005e0028077250203643748017087e075c89e85f30cca08fa00bc709000a15fc0dd82530e3a1c6400b8153212a067a00bc0052502036400b8aa523924aa200bc0050ae203648d88731037627942bf857b00ee00ec2198d9d04963d8417b8f5321ea2edc6cd80170036101c58742538376094c00281bc84a71c2400285710f4605042bf857b00ee036401d81b31ec219b406c803b0af600142bf87090ae21e8c0a081b304a64a04374872f0d364e8a0d9d23d0366363a0ddc1bb000a036494085950dd2191438e93a28377001403b8053203e15c42bf857b01b206ec3368f6118fd0946953866b0ec108fe32293a283771ba439786910376147a116d1d5094d07e64c582d505a2375a0ddc9e5037646d206cc0050e1203640a68543212e05342a1843f0afe460c029819f8282373a06cc03b000a15fc384823d00cf02444af40439b16369c1e28d9880770014384803b0b2e16540eb8141171500ee00285710e62019c06c825b00761e8c94581d7008500ee38e8719159e002c01d4043800a06f42b887a300ce0014940819f01b246fc22a824704aa093c03b857f0af61ba43848bb324062a0c629843303be010c348871523e64ea40a0840304d9010e6748d6917661e040218e13006235b43a3826d0ff219d42588d8d08fe361a0cfc14d23890366002806300ce4a042b8857f0af607e432591f11ade4f2423d84390faa08b40cf80d903ae1b643d182830bb503662b880050af615fc940806700c607e423d843923e2192c3ea822d049235bc22583fd23da1cc402980d923e508b623d8d6f08960ff432591f10dd2098402a85b9036e235c3c1871918fd085e04881e883f3001403b80670e6215c40fc843f03ae44f43d1833d042e434c5674217a78a0fe2103c041045907e600280670dd22dec1248251047e067c3368629037616fc2b8857f0e12058c6e7833d0f4605020ddc439273901de03b81ba80c7018c02f8542828f0b1417e40d9959e1a4439740b79f5a0fe2033c0050ae215fc3748067048e096c06c843f03ae150c0a381f91e5602da0fcc0d9000a075c03386e904b619940429281015503662ea80678e6215c400280670d22002c364864501b216cc1c3821b224a067c13040d98e620014033857100161a442bf857b01b1076e6b48ce90e8d03661c39125033e3672033c00501b21b6403381d7887e17d40ddc0730a85019e00280d9037a15c438c87310afe15ec03341418122414a033c69f00ce05046d88dcd03163382033cc7500cd03662b8857b000a036432591ed1ade4f2423d872f08722ccc2a1806d204a06962b88d7881b300142bf857b01b2183c30f866d0e3a19940cf826118ca41d463f40d9800a1ba439885710e5e0694599838701b210fc2a18073227a17d49e590d3269200ac957931081b315c439780050afe15ec0dd8d9d01b2067a0ddc5710e5e) (ReplayFast.packedGroup 6 0x3eb4398853f0afe1e8c39794310d22416425093f10c2a189c97a8349071638bc2de8cd905d631fa051c217002a15fc9458c9080c71ba43568f170229013633586e91aee1e0c00dd3212006058446f8d88802b15ec87a80150e62085c00c866b000a1ba42bf80770036013421f81d70be617dc3d1806313be028c32188b124e5018e384816922de0e240258066809b001400a928100ee0ae4139401b800a00549408077057215fc3988217003219ac3748ff123be013421f81d70be6094c2fb86d90036277c93980a280373fc433586e902d245bc05f8867004a00842d585af09ae37ac14c801a809b477c0318ff10cd6013405f8719004a008c04681d9087a4b1c25040639d661e8c9a7806323ee304200ac73100290136397869b0dd23fc41259122802b085c00c8005002a15ec76282b1025e15fc08b8093159a3b14158812f0cd61e8c3978eb30d221a7c34e804727020a0408284f91de60a1200ad0f5000a005400c82170af6045c2a0853f0afe01340a0838900960ee467d8917041203a20a0c57f000a006410b857b022e00541c4804b0a7e1e8c41b80e9828206ca026c57f000a006410b857b022e00541c4854102ca01341dc91df0646075410082ff03d23bcc285404d8032085c2bf857b002a001408b8389009613641638eea802b001400c82170af6045c6bb857f0cd63fc400a84491fae416423d91f11de613a427191230db2281445d8deb0646006e025891526d2006c0cf4015842e3fc400c8d770af614fc2bf800516f6094c00a86970d32002c3618105071617bc97f91f7069e1034113890a802b1c64335857b022e35dc29f86e9002a011c074838b0672013446a91de81d335dc8fb88f109f21ab470c834305963c1a026c7190cd61ba41c583391bd60cec46a82fd09a217d42fb81b50b5e23aa00acd770a8214fc33586e901d2128c2538eb3002a2d1439f804d0c2a189c22784510bda3a9c9f8850b1be1094e7f8866b0dd21e8c8918eb30c02092e30b8866848b19ac37491890bd24d3c7598867017e1854012943284830e2c1a742178ad200620d2cce1030e304a0b2c1651b5e337c0be8d2c82cb3c040b286751b0a05f469a41659b0605f46914117810219ac253901d08a202ba051c47b23e2112421c88a307aa128201ec4490c8e11da00cc571003215fc940803d029a471492f811d004203040b4403da1ea028c01e8116815b0e2419f8221108900f6002801925024b3c03b82b90e6215fc2bd85710e1210fc95a81d70bee17cc3d186d9007608f4056847b007a16c405c4117800a0064940807705722dea056c0911dd62534257893c8147001400c928100ee0ae42bf80a30e2a1b6438c82451155028e0028019250201dc15c87310afe15ec2b88709034a46c406180c11fe219b40128389037a1cbc954804b051a17740eb8d69042d018e1c5838905860edc02b82fc808b020c056403d88f6009422690ce8033006401e8365022d00f62bd80050a7e00f4051804500c61b64141816521263eb495440638ae2011400c803d0afe0014967806f2602028c040857b086609040b191891ea6077c12b4045814600f429f80190af6001403186d9050601140b2913d212601bc8c292a882cb3b9c1258fd6808b15c4031857f000a00640408aa5255200a40224063814600f4398857f0ae2001400c80810af609040b2806324ad090663292c282cb412c12c88a107620a946c7403d9aee1cc42b880190af60014374838907160b0c051811700760d040b293a900790596374860f0c3a1c541f74117800a15fc2b88019010209b2051c0050afe15c400c8081268e02bc031c021008b4df40b440198af601148f8801900c61c64002869f0d3a028c00588cd1c5e1b6438a857f022e4f546ce411785fa3c3466c8c7e803313ac00c4063808a15fc051800b000a018c11e857b0a7e11ec1208de707ee4bfc030406380161ba42bd873100c60b0c1c44045808a099c051811709d613942bf800b000a1ba4398816505de0b8c78b91e10b8219345af87f30e2a1c6412981630eb20182129cc9f0695059613380450e62028c272857f001600140b285970db23c5c45d8163043f1d6460f93cd1b4d0756552934f03aa0a34074801482cb099c02287310ae214fc275857f0146001415082b11eb219b40b2871924263c340ff821f19b10596158866d0a7e3d6492f811700161ba40b282530e5e0be432682870d52327c0b442a184ce011439880a309ca15fc0028b7b0bbe31942f7921305f20a640b18759183e0ec49e693aa84e715fc6ce404584ce1394051800b008a13ac92f857b0afe00142b8853f0e620e2413987150e320a841588ff120ba3242150cd9d0bea17bc0fe92530c2e0a4c63b8cd684e7001439883890a7e15c413384e50146002c02284330af61ba4006912505320ac497f89c884cf09cc13380a30507199436c90970016379c55285dd02824624468427384ce199436c90970146002c00285710f46379c13985dd05060ac2139c267014615c43d186650db2425c2bd857f001600146f38aa5212617742f685410e6237ec1c480e9076e288a133c57b0afe028c00284330a8215c439890f504ce09cc93581e9a3c208f426c91df03c607ec0f44273847a136417d82f70282307c78693cd04e63b949ac8b91084109ce6b481e884cf1504133926b0afe)) (q (ReplayFast.packedGroup 6 0xcf46d84315839e0e5c15e831d062918d63fa8e988c471b4452c4349888a0d2230ec09d17c117ee06893948b7f0e147cc436386c64d522abc65f02b6111c2ab85be8883486c33d80950882502a2e4cc870b9236b22fccbe11cd605c466245f3896a16222dfc3590d8a27642df446186e6118223cc37308f117b672e8e5b0a0634122eac3970ba917a60ad85e78f2a4f822f1c31d1671176e39e886d2295117ea13884f08bd175641a878f22110f7e92582d907bd0e0e31883828b9b131c8f245b18d3616c2238c08708e117260b88bba876b0e041da45bf872a217c7f740dfa83a037c98e91be884323bc71b4061821a01821d5c6ab0b7d0c0601f863883d70eac1808de103d6385a08ec11d1c45018e030842100c50f76a188ef307b9171e693817f19b5162e2c58db28b5716ac694818b1995170660681831a4d10d60f381f11be508ee21a823b16890c060f983008b7f23dc1a845bda8221e822ddc031005e2e722d8c6950d521a9c4f1449d893a3104687817b1a9d127624e8c0302fa2fe2239c473181503be7198be3198e39bc72a80ef22be201a204c3fd0812429a1a1cd5f1a3605f41a145af827204f409f8c668b5b175c01291cc8b5705fc0c28cdc8b4f34dc60c81811b6d11ce69281811b29113e2278a46850711cc141458b9a6605f467145318d3a13c228fc6cf0a171b4449544f981c246fa276c071281d0a5630b829489d3194c9b7854c89cb2414494891d265a2572271cce11b8214146e54219843200b226bc73d0a9912a66548d4f02d62f3a252c8951b3109e668d82791abd12760c0818719a1125e6c580cf1769121646f84a688f33ee437988631fea3b344254477863a2092230cf5d2275113e16082bf1411113686d8eda889718bc5b642898db61caa13fc27f051218a221ec183181d10ee0c5818d17f910ce219843b02fa06045fe443b980e061c66a44339886344c0bd8d5087830cec1e0442182d62b82180c1ef03ea35a41808dd6881b2d8c5a3818516b1102632193c6880f03ec8b942dd85ba11ea201ce7d1a3a061c62f400d8fe61a6400643ef8e121ee21cdc63107350f7e1b59168876304d48fd426d81ba09b21d7c56915050eae0f88ddc8407080c204419183ee06421d1c657276108ae1d6822a8697196c2e44349872e206a1a1cd0f1a9e05fc73c40659b0601946044311875a0c4208ec11d1ced0cc631786c085df0bbc0b141b3810a06ca190c393283d0c465aa8330861332dc6aa816b17a50bfe00c848305090bde3488530817b02f46c842ef8dd64472176c30b061233aa174cd6924b63772172c3c31cf906ce0d98f0e85c73ac48f18e32834f189c0d388de801b1a94354800c85bb41fc21c81bd13c90b3e7558bdd08b23a42163c3ab13c22a1c1d18a68858b3e047c6848a85732f5433a8bde855f0a8c152899084a332041288da6855b387473686751cc10a0e5b58282854f4c0411e42a1a41219ea14cc62d0c662702142cbeb172e05ac6014283889247b42d3847a850330141378d3c84fb34c4670817f1b9909ce69b8ce702fe3752138c0db20f5085e0a6821684db3e548fa42678e061c14348863484c715f46e84259a0fe17bc02241f983f23a6a12bcc230f6e1e7a129c389070e095417e424b8c924852122c02507f908c66738dd503123062113d00302d1087e4e189c0809b16b42f74005800a01346e84217a502065a104c0cf185501362be8151000a013485281971c821804022420180721afc1c3403980720e1a0fcc48518a107a66b18cc502d62f820cfc19f1315075e2179299094906de6bb86c30f0630840db87a681a7034406980cd172507561d7827c837b11ec323907f08ee112c1fe41b38c96091c31441a5826a04ec681419f83f232341678c8882cb192c13141419a4233d433a8d16823b19d47404115a30e0dbc4cc4101985a33cc0bd8d3e81d3222c6b140ad850e3c4a051ce251b2101de69b8ce702fa36da031cbc517ca19d45eb4061992a332433a8cba809b15cc0028dd0808b3ab471886751d8100ee1468a7e802f09c418880171c41006665c8bd502d6355a00ac1a51b6100162bd803b002a05348e28019042e19ac01d8015029a4a0492f80050dd215fc090811d001600a407c80f71e2e075ca1884a10c421bdc38c80770572059201dc57b003200542bf84e509da0014374803b0ad214fc39880450e32018c3548b2d001a045c10f4045802a00ec398853f003215a427684eb029a19ac00287a30e5e045402282530bde20dc63283890b76484c30a811b094200a4a1840458032005401d85690f463acc2758005022e1cc42bf925f008a0e243ac816527024c2c03040458032005401d85690a7e1e8c08a80050afe3fc4158824518fd00ee00c84e509da053433580f51e4a058c80193211f5a058416188df01123c5ca1884a4802b15ec00a8163000a00ec9408217002a01dc15c8731037a011483d83b7015a3d4a022c019042e001401d9281002a01dc15c87310afe4a2c80e8eb3008a1e8c36c804d067a0edc005823d264224540ec87bb0e4a265c751404d8cd6449483d84a70c42114405c403b802a085c00c80050dd215fc08b87311aee058c99080a30112058408080e90e3200ec1db8a63009a472c83d86c300de071489e823081d3005400c8005042e028c044816102020acc33581632642) (ReplayFast.packedGroup 6 0x15c429d8dcd0ac22bd201ec7310afe15c429d81591b9a1e442ad8555007a34c40b19419025a26e48058a98807b1b9c29d84b5007a4964458857120be12d422480d5094e1f5c799861b0c3e235c58d46938d261a8c27a421d93fa2c344ff4219843a08624cccc131b9a060c698499399062f9c0c18c6e932311a42318628931f14142818e44931b15642ad8ad4931717c449d815914f525fe002819292ef07ec9bf4903920609ca33ec67d0ab6158457949698f060582177d15105dd1e46560879112c7156c560475d80161d724a6c5550ab2293a2d8c5910d7216c249ec3ad288124ce2aa855915611a163428b1c8607264c181492b811a18a23f5c193121e24bc99689208caf1fac4c6865692530a8c4c7491d8aaa15aa3cecfad26424e7a38ac159273620743b98ec70e291cee15f810d233d1c061c087008bdb0dfc99885ec8e034cc4324821b229a49ec38081ff80de07fc3ce45ed9e0617b238ac225133d17b6456916a84db1cec13689bd102a28c2283c5ed0a0e1c5248bcad1054627aa485c5551ac9240e83d82308f23158c3c848fda08223be14788d291d709c4118428b9baa0a2c67348e981b6416a145c18b1b6d03ce079828a8a3703cc28d40e181e6038242ec0f310b91e7e079879e8d9303cc36448e781e641aa006c0f3001909fe079827e836703cc0d942ef81e60bba472c0f32745235e0798ea6817303cc05c424381e6090a3efc0f30fbd23560798a0291a703cc522423381e608ca0a2c0f30289234607993a8893303cc24c47ab81e61eaa3f9c0f30fe5233e0798fce919b03cc97c48c781e63f6a462c0f32401139e07984e6917703cc45d408581e60212246c0f309191e0e0798782918703cc8a048b981e6481201bc0f3006d22c60799202914703cc903446d81e611b2433c0f310cd225e0798f4090b703cc42d451981e61462314c0f30c511ab607986ac912b05642a4488f8ab222fa446c3731bea4832445d20d03251ec60ac87b091071cf48a247db82b21f6a3e3c7c71f791186230844b82b2112a389c35b0e25206e368892e8d03417405e44858cd6121233ecb110aaa2c02115c367045619f434093668a671a34299412da68e04b2087c937021e24ba3d8c54921e6225a096d2a7015e02c40b4802100da04b23c8c56115751d967a688c48e2701a4472444b8ab6112a36bc1630dae29ec2f88d588daf2a7c2578ac68d530564843854888c329942ad84608d431a844b4855512e11a862ad856112c516ae32789148a173e04389850a8b1716ac2c5469b81222baa21ec43d0d3606140c68bfe8d3710f46998181182910f66d9843d1a511a0e6cd8ea3078a2eda310d2a702d204bc9fa81308c330eec45545538d5228b2274c55309d118461aa8682834b0c6c0d242e983e20ba208ac11519410c4e1ab8790810f021c18945b18dae1ec22ccc1390ec914ce36985328b2f03344614119883e046225ec64309790ba618d82e8854f0a9c12841bda4b206f22cac55f178109b61d68bc682a71adc47440f396be03cc1f086210c22165c2cc8c631716165413681531f8e15dc40d869a8b2b2d7c2bf8b8c84db03cc5af826d165e220c30c86a10b622d7c98f8b4d0e9203cc1f08595128e05bc5b982f112fe2a82441cb850d4216c45af80f3167a1374548861988b218645c1426d8d4216c45af826d11051a9e4a383e712e91a6e5c385970b2a17bc5c58b850d361a9c2938b7f09fe465a441c5970b2a17bc35085b101e62e145c58b3d09ba4972440cecf26b11c1e4bb835b1265174e2e9870690ff443c17e414780ae051c0ec4523825a3b6a28dc5230a3622ea42fca69071e2a1a42ec4e725350ad615a84f48d2b2f6434a8d5a886b10d46b3484f8fca097461d8f77038d212e99081dc907f36847858cda904b496441248359bf209bc61a46ef85a61bba412c6bf20fe422a27bc2b509ed206e79984128d8b35dc362480980e64b2a145c28b0931082610482508feb191c9e4465b94622b7432d89bc834b069463647dd867a0e123eac031006a32d23e4ce5719920b4c6f444f787ee1b0c27b4467883e109474243d78a5a10bc278431388ce0f5a176c31305da33fa3dcccc102e22f72070c0e111011ede29587810d56239a3d3c5290a561b74209479f848e096c314478f98ee064a082c4d5059604123c0c6910d2e14aa37bcbcd0dee35323bbce35193605b46a3429799820a5c75a46c199863adc26e8e928c6b1b04512460191da4e2c31a82de8ba71924323934683f3174c0fc42df85be28822e9c47f0906312a213c7810eee3aa42138e86847708ec2e98600896312c43c0c4290f0108b697d822c823f3f0408f4781884610ac7464777884a10b47454761806200d465947478d6a2cea39fc72513391a966348ccd02d62e92292c5250e7d04a61b586a480a310a4028411f8242047c8c181288a7310a429c411586b2045239fc21b0c921f9461d86288e2b39942828d0c8def05ac65146d58f9e4e341e184a88d93052483546c5a75213ca360c31d14a91aa618e8a5a8d4b0d641b98a16862b1b5418a469582d632f218ac65d06291a1e100928c8d070e3c18e91e68ceb00e4133465f8e9207a2283c4ff0a0e3422274c4c709d1196e5838f051539082605794150161034e10480d31791195e3f589a88c9b0a7c4da463986d60dbc4cd439782ea))) (q (q (ReplayFast.packedGroup 6 0xa8632982a08a133aec2848ea48a5f34640bd8c568a5b38340f3c13703cd149e38f8eda8a33017c02e8196887f47bc87384f30a4e1b0c21741f983f21fda0fec731214901e689f843f1fa607f436e86670a5e4eb482c853d227a28dc03c84a1094620c430a80bb113e015c34b85c2849b09341b983591509144e18e81e089f7204c4c2429f853e243226bc64d13e1116615189148883002c47d86ac8833172c41088a8882b4e4c20a43f7916e0fdc094893887ef04a41b6835b1231078611a8a3f0792285403181e11242055c37f86bf144a28c426283f70f8a1cf489387db083229021fbc06303c208d451f870506a624841e48a150eea282a11aca31079228541ad83f71482057420c823510c63c248a1441980c615642aa8a21207e28b21ebc5db0f090f261e489cf12420e7451f888d03250f261ce892100c60f245209163200e193c82b83b71f5a282c2b486d9145a10641cc8a211472101473943c9947e0dcc518855b1eba0f221cec92100c607848098a410a46266c1ce89cf0c9e1a4437f439d946205640f09215144a018c1ce820d053e3c6c5109223206e28e43488a0b0cba175481e8a1a80c728c40318a1507ae266c22089210ab605643a088751f6e3e847cb8a3f14360e0498e9127144911065208731147e29040318a151462064c490888b02b2223443189cf1fea0f342a38a2c87af0f5c0c943f788c224821ebc3d707ee1cc451f881310c63fd42209147139d11060318a1514620f348d08a2d02aa151a1fbca4114161b44a16892087af08a41a98a3107161cc452083c9054a0f5a1f8c569096a16121ebc3a11ddd018e1eb8063147e1cc452084fb14610f5e1ac892080c728c40318192875b111c1d643c98ab61d02189c6530c660a94107870d06ae0c4c4238440875b0d6c0ae82350726218c42b8f4f0f8a19fc26b431188b217ea173c5290f0213349db908c843f144c00641738db61962096c6bf0aca159c096821f09de064c0b9823b86a62c5456283a1215221d443e87bf0fa60f2c15289bd0702474c53b8f55146105ce0c986bf043e40f42bc8575007a42341f883f709de115437388b3025a443c1f0856509b213f40ac8ccb1a5a34bc0208139047605cc5d4802f00a2078c2fb832b1a6a07d4692417382b2443c665813909fa08ec4068447085214d44078353020e153c04a91b102e622ac5ff876f0eda1da43b8838d0b2e3e143d48ff5046a1f44695854d07920f2c28c867f0d1a474433982e706720b6c2d48a12847703340688bff23622ea210fc21f208e15e435f803d0dce22cc88785670aca13341d686dd1a221ab444b840b05ce046c887831100da01cc20582e70c821b9c88793a706723b148508f7b0476173c46a88aa875b087c8238579116604b488786bf007a42342b38565099a3d1429686cb062228d41918d9911da056430043118776179210fc8b3025a443c35f803d0ace15941eb869f0d961b7410f81930a9e0eb458a8a7714be055c160835906210eb60ac83bb1a9e0a6649e885e843f1afc51a93a725b60d4c0c983230bde0a6451d86772716484410f83ac8cef36642bc8e52875b153c3858879103e19dc24584ad053a3b042bc8d9c825b04b49d38a350ace06763f58986825b1afc2b385650a9e0eb4277893706a604b44a9896d033a261a1d6c1930ace15942a78987126e0eb45458a9d033b111c0ce43ad92da11140cec15d075a194c27d9137033a0d4c2a688791d961a249f5890e8127021404948d5818a235406043d7899a0f5a45cc2b11c6122b60b4910f1325150686b91790db622e228bc5410a2e43d20d2c395034914c6348853083cf079c18788c88e8b10a409f87448f7b253c4b8855912ad1e6e51485611465044e07691d105a6044a23fc47f186e39242408e4488ff1e6c618847f18651e6e2418e3e8f2b263c67e4729807a1cc42b490370b0e160c34e91ef029212dc08d802910491c961b783690e4a248a389c66d0e5117c62f88a7a843f0a9410f47018ace161a36bcc27061e2ff2351cad7207e2aca30ec0851e1d150645c8f5a8a7f40fc2b480050b0d148e3da8700878f22e4098426d911222b451a42359df605741c9879517a107ae1aa8395063a1ef20d2c35727a1031685b892b018902be43787d310d61e4c11a88f5078d018e3178712807b1a8c35f803d0e0602bc1bf86ff0c924964823853f0a8214ec2918dd10afa15cc720819704da01bc063919501ae13b462781cb000e07ac27583fb085e394c5cd80291f5a095c74f92431d5a018c0d28e1e8a471924895426d8d7e00f438180af06fe1bfc3249259208e150429d8dd10ae639040cb806f01ae13b40e587d704da1e440028a9b0ab22a22136c2e30f3626a2057c53b0d7e00f437f864924b21b9c2a0816304da22c4057917b0042148a136c6a30a76058c35f803d0dfe192492c90470a8209b447f8dd10afa15cc720819701ae13b43eb86d70c3a242a36bc00505c6258c36b490b952a2a6c0ac890a91ff23fc4dd8005137d23fe0b18d6302b623fa136c6a30a76058c01e81930ca6214453b826d15e9235e0ad8d628d4714ec4bf86bf007a1bfc324870324b2261c4a38193121e0e6c49b837f0fd504b6096896a807b14ec2b8857f0e6200f43508dcc8c370a941d083ca825b260c27d893481ab3f7c497403d807a1cc458a803d0afe) (ReplayFast.packedGroup 6 0x3fd4678896081372abc2ce8379034206c40cd83cf1e0a054c443809a82a707cc0fa835d1275026e67b882b10061ae41e384c5035e054c2a2809b005e48842aa8788879f0de42ce81a10e2a244a1bcc19b0d720de44b0894b122606bc67b882d0f5a0da4498437983362abc38a89b100c60274577815906f10b862aa89f883df153c2ac815d1572152c2608079247506c65768aaf03360b84415880307ce131435d898683372874513819b05c2208c7fa81b083372874513819b103206c69cd81591249066e2ce8a27134618dc1f38445114a229c7c287e722c2116c8aa81ef01a210ac0d8807f0d8e066c3be877f0e861d441e3809f220a1ff20d8c1b1144d0f1e26283e70bfa04f426f41b18ce228f20cdc19b0d8e06c21d5c3cf078d06ce01e83ab146a1afc37386c90d3e06ca1d5cfb503671afc96d9419146a139411081b3076e07840c98e4d06a60eac15289bd139626842ad847687570c8c1a983ab099a232c26d8b0514d24e2c0928cee875719fc29b8149032e035c08041b38d7e1b9c1d58351036619fa272c6bf28320d4c0c98a350dce0ac43c784e5077e0eac274867f0ca61b24365921089d30c8c534938b07323842272d4190f1e0ac435f8a350dce1ca42a091770201136e1d0865324220f2c36787cb0c0e2bd21e7d0f5221e47ba1cec29d17450b1626882cb0d590a76289892e83671a7c364406383260a742ce8063073a06cc3248381274e07fe10d927b266207fc0e3429d80c60e042058ade8367474c031c1b30bda0a740d980630e6241fc4ad429d8c6a018c56e82c513820564152829d06250b16162839d88aa0c4a162c6410d7a06cc3ce82c50e62458a14ec36f053906ce0d98aec853b0f3c3b58ec683670e740318adf15ba0c8c31a938909b61af414e903d03662a4214ec39d00c62b7c27283230c6a13a432086bd0dce0a746cc8749271a4ac406e8023010a065c3348808853b018c1ce8adf0c821af414e879c89b70e740318adf09ca190435e8e31053a136a274c2b1125220ec1df8e1089b71e749078d8b0e921f3a1cec06311122b7a031c06315da167439885ed058a0edc30983230c6a17bc8298e50858b1cc41ce42a188921eaa031c06315b906ce2228653054a24142ad83a1036605643424063935e018c26d837f0ab6111415286530c5a164437182a113da083476b913485430b0c222862d0b3a088499f834f071a4cdc0aa82c5054213a42ef9053095e2b6489f8ab489b7186451243f38f72399a1efc55b0f350ef675e8d210a063b0a098d25f21ea04c409788cb09ea13cc014807521d50e9e266853b0db6159c1cfc605087d0b1e0ac8546848f0e5c609818d1b9906ce658934a814f115405391d303660e043da931d01220c4a0d9c0a706464e2c22a81b3048e49641898a410e92136a123c0a706464e2c1dd86e70af22c542f881631a9235141638399118a0e4c2ac8a42836717c40b18d24814f091c1cf931d014e058c096816303650e7e8e98455062609660f083df10a6297a123c6e7074e1a645b7800b077e23141c0931d043637fc191845503c2018c086836b192e329c16f856318f615e4652423b848e47c210ec03d2305047e29b811e836708ec0ac898d1abd04b6096856c815334a40b68c7c814f1b9c46283810fea192422480a70366199c05280a904aa12d44bc82590df208741f993651ef620dc03981970ced08763fa8381014a02a432486e70892029c0d98667118a0ef42f782c71cf60874151839f1c4117c60ac85f08cff00f43d04677877a1292339c6b7209e137a32cc5ef1d46374c326c2a3043917662f085a287232da44054265812a0992189c06315220c4c1c843a7870213ba1c8c95f15da18d4191873128461a441c887b50c9e0e7649488b887232b740b181591a950c4e031831315210c9e1bf84ee862750243988aec85b3055c7698393064d018e3298a9100c650240f083910f6a26bc4af82a505b1018e548829d0722191c0318a6f23a60c4c4d743919522191c1d08a6f06260d544d7839d13da0e9c1c886cd26a221c457190ab10fa2ad42ec8adc873b1b9c4628ab515ba155c4af429d853a191c483865300c6257c16cc36b074248441e58b1926a21f2c57190ab1d9a42a455a429d873a191c483829d054a018c4d788c11f52257c0d4836b14aa492c16c91a4873b191c4838891135e0e7430cd32d14a9185ea02858c8bdb1cc42f64601860622e22fdc269077d179e73e85db8786394a1d4c9850d66064c1d4892e80f3159403c45d58a76257a03cc40f00f1173e30f861701b6219a2e5c8cd017111061518e30803b00742204219803a0862242c01d090913de00e84f6856b007415a45c3803a1eda1d5c01d0755069e00e81a6836f00740db423f803a08fa2bac01d1dbd153600e87de8a7b007451b4233803a08ca293c01d256d12f600e84bc87eb00741fa43ed803a0fb228cc01d11f5089e00e928682bf007447b405f803a23c202ec01d11c5012600e88e0808f007446f402d803a00b200fc15b0c5e43844318ff51df6179a00ec01f003a011c0248519044e057c29e8519110a017c02e801f003a400c293415f82be186229ec2270e661464023804920063b6a293d3a7146a3c3c08d8174844f146400e801f02c2011c02482270a4e22aa113c519008e012411342fb8fe60bea140c2811a81)) (q (ReplayFast.packedGroup 6 0x107c6b08fe71aae0c248dd90270b02123c21885d71e8a148495780392082008c0108669046506a60ba8c7102863344076804102a21a540a7938d026601cc5d581710dee00ec017800b035234e408387cf019e07c40d88b7d0a0623243c48429083e10946b08d5706123f9c2da848f086214820d8c1d502e906a60ba814319a2054434a814f18e22eac01d81a905fa1a7c3558fb503d6153c281852b14a629644a6855b07de2972083c24926b1032606b858e80770254083803b050a03240d8403b820e02540b5817501ae4afc0cb8f2102864e34668830f061634ec01d84a8836305ac5a78107012a05d414281f30d2a15f42b98b7d03120bfc66881b122f2145428b938d0946002c16f41f3820e02540b5828500f600fc0ba81f3035a07be0f78cd0835b041c04a8175257e4e4c09e816b0062050c0d8812b121239049c6802900321f3c0f88789035a01446b0874f09b213747f383f9238211543b18d3883e713f4092917919a107be04a810702d60a140ba818903d7357c0eac57903d107368ca8196838322c42e441b1a32601bc79041ad827a00c42148b208357115410141a18db63f020cdc4cd087d054e005851680ff1ba400585cb277d00de4a9807f006e26144c38fbf12d900de03f8985006e153c4a9819b035624542b3896703421fbc7db8152834319b42a784430caa121c202897d0db206820d5c1ab0ace259a0d5c6df0a9e110c32a8631035625f44008405090e1fc43d78f6b108e1ce4135867a8357153c36c866503430e0c40c8153a07225b2085c1d5024a157c2028532806f01fc4c2819b12a601fc085803709b211540a989670db61754266839e82a7171422186550abe1b4c202834b090e177c450892f0fe21ebc1cc81250f66211c18b863f046a014c4874037806e25f436c86650f4644941c68915016a110c32a82a3285e211c3cc87af04ea427424440378886115449b8037122a19b44be86d9074e259c2af838310320b844b6403792fa1ba436c86650f460e3415182110dca110c32a86311fee0e8c42488470f861f8c19287990b221a2c13b870706a622dc8c881cd0c8a434c0e085dd07c20f5401b845d04320992085c07f130a254c4af8f5f10c63fd49ae896c80ff042c03f89530886066c318873112da3c0c946897512be1adc1f385d925ce25f40d087e0821701fc4a9819b130e042c4af8ecb0349042e20589750b22261c37084430caa18c41f3810b08ba02540a98109121e21e4324881f104e19ec1058838834b054c487410b82161f8203fc0d50d7e1af435789530886066c318807f12ea257c4b683e725ce168c3f088a103433fd49f981fc80ff035437e86bf0d7a002c357835312a6110c32a819b0c6207844ba895f130e0f9c37081530212243c43c887710fa0e043f38f630f521f4c49b845d125e082c04a807e81ab0d4c4a984430caa06844c3809f0dfe41fc4b6864912ea1b8c4878591054a035449b837f07921574497820d105216ac36c88a081ab08e43e180d48343054c48791d3076a07840cec93703d624ba0cdc4af12a5054e0a986530742066c3e58ecd0a15066e0ce819b130906761d0940683370e8432981530a3e3dfc0d2893712ce158443d87790e12186c1b483c90586066c13483bf251d066e1a9891504420d3c49781550ad5054e0cd81530bbe06744a9913f12f90676084887d0fa621d4432815304521c242e281a5126e22840ce888909f5066e15282290ca61c248548879103e1fb47fb84ad033606744a3800b064e0a9411487090e660ea471885d51c9a16320cdc653126e154449741538c660a94245884702173b34084d24b125d027e3988986813719ac4674099a662071a04bc323271629045768987021a05649e9407f871e0c7418f401380fe2a440098a710362066c52b82bd00c62bbc31b844506da0c7479d886b10d221bc3f387a90fa617ac22d8a0f15d101fe04b83e7098a004c0cd807f12761aec4c593e50ff901fe04b83e7088a131404d819b0d72086c04f8819102e1cf47c287ff10da458403f84e105aa3cec04c8988813f025c991939a81330e04324903a812f06c42ef819b1296056404c83050a8e2a3c54c913f012d026640e87730449025e55385e11555004e0d8819b0212168408587fd00262a4c4a5807f898a1aea009c10b0ffa1f840d881090b42066c0d681ab0b3e00cc15f809b04521ae42ce8445002613148aa86bb0bfa0f1c26f845b01a20b5421688870e861d3c938809f00fe0cd2009c44511b625840ad91550132116c04b842b1eaa1f1439e91e50b9a3e5c2a484c909962b6c00981ef0ff6414c259410b82a6042c0cd41538336054c7fa93dd130d054e77d8ff51526252c7b2860b0dd904260a9860b02123fd40d08a930dda252a0d0c10902a6182c2ff819b057e026c11486b902163fd42c886e3098a0f9c42a91610a8a48849ee874b0ce620ac28087e91006116c1e380d1072214e2085cefb1fea25841af93410bd104260a98213042a17fc0cd82bf03621ae441187690f4a06842d48aad22c20f941f1896111b6056c1af82db05ae042c08481f50e6a23cc39b4153833606c40a984c5098e2a4456d844512c2056c7b287c50e7a3e5c0f7889a82a7054c0cd8823034245844b091e50c563d920d0c7a5057e2a4c4a5835f1ce1054e0cd8efb1eca252c0cd8efb1eca) (ReplayFast.packedGroup 6 0xf14729425d915e438c05188af03521ccc8ef858681471f9491c828f02ca1c6436c80a304ba22bc871425d9ea6064c2f78e6b1c620f143268e568147086c0b287e5051e1a7c1a786db1e9a1c647a980a32312240a0d1d07b20da09c4038871082cb1f94147821b04ba48e40d1834f02ca443c83c8ffd117a01cc998884e82cb1f9439381a9051e086c12e9239187605940d1834f1f5a3d4c02b829f0afe16049279393257e129c2fb83fb21c64d3c20984d30546245413a80371282249c20c8942854705e46b48bf303f2084c1b98a8d122e1832109c2130a0e38d473181991cd10a7e3f2828f0436097491c81a3069e3d4c375829f05461fcc2c282710d050a8e7a988bd2662071c92a806f20f619640c9429f8fca0a3c10d825d2472068c1a78f53231241ec64841a3868a0b2c1618755034601cc09592bf0236012c1ce428fa20e4302146c28d21b6342a146c149051a33fc95f8328851b052472083c519e50a16627847b1236250448081af257e072c6f24283a2f64ac4323847084f741fc6d1846b02c607a2009c013154502de8bd939307161cfc37b80b704f509fe2b08a96816302c4237861c8457496483f878c841719f41418af90d4208ac57b8a590da2492ca16887d04fe1f4c8e993fb063a082a141c22b15ee1a8457c836b0416474c1b7827e84571a841b98af90c462be433e86a104560e84347422b95f2194c317822b14e61ad4358820b15e21e1ca16827f84fe156c2b089b284ff26fc2aa89b884ef0b0c27388bc84eb24b44a8896512e6424c97f812512f62c3468a426b8e6240fa132c949006e2602127c27f056108de031942915b9044e06a907f0dce115411b86490e0a1bfc35f826504d622c4127825504ea374495980dd27264eec1ff81970802050c56e8159180634fc69c8d5318e2351c6ad8cd10196109408942759ba208dc324826b04ca1bfc35f845520fe4e4c1ff901484d708dc32487050702058c0f48265846e192437f86bf01aa1d246e842438d7e035437388e7046a10dc2984237846e02546e8824301aa197c06a928d03660802121cdd1046e058c04e8455048641fc9c984011382418c0314249a5a6100a121c0d5282e41fc11cd393007a16f211bc45522cd08d606a811b024200a426888248467058c46b40d581aa20441bf81630182358a112c0c114ee0e4c10782370765087e10782d881ab50244a3819323a6002c10f881101aa08cc82b8005044908ce0c991d3034a261a112c19323a6002c10f907f0a7e415c91185690362259c2f788a10779087e1588e310433245422c829e842b119c747841b1d41084e10980cb2589084e61480cf1729082e38483de840715641d6401f86ce007a0fac2af09ad044e09b81128247048c3ca40a9815236820f9c397047907ae01982848127233404941d384521c920d8c6e90a8106a63758524834318942e7416d8dd60b1209ec13d02da16920ccc13f0f11053e2248282824f00cc17f41078d261b12079c6d7187103c666282d11ca50346176814e818305640ab8a76815b192c37483af11624f2203ac567034100ce000803311622d3c5bb8075015a15e45c740ad830a2e2203ac00116c222c201cc3a1131500ce0008f191161003e29d82e6800300e45738d31007201d43ac8aa9000100361ec8408800301d46cc8b610eb2041c01c80f3221e003c0568d8b000237140ea8033001a0304287827c81831e442b68dcc80672d840ea81f1015a125c8878ce10082372c2c686fb018235c401987450f1606641df40c18c2a183c17882430715000603a8107015a362c0f884970072443c670813701e2036c82080c104d20a340128d7b061e03446e580011b8216b497184fd0b8a049c18381d280031664984800108e9034603a8039221e15bc13e400f80ea00e45b080f3221e18543078759001e06a42b28585043e1282007c03900ea03cc88781eb0eb207cc007849b0b121bec399400f80ea03cc6cc8039221e33840f98dc503d611f430a860f094237042a7800f0a0a06c46e5400f883a01d401c910f19c204dc078875906a6041c0ac8bb515f2237406881e71af60a3400789ef26363b8a0f9c03900ea443c248827c83d701d42b4827c8353123c4268dd0833309a414681991af503ce079807516c21d64083803911fa06a40eac1d50e3e1c8c006858c83ab16142c48719001906a603a8039221e09f403a8b61020e06a44779304835301d46cc80f3020e00e48878dc50352372c2148ce101e202b424b833716c20efc146828f1af62354314807103d6079c0ea84fd092907ae0178bb483ab03c427181e6835301d40d840f380ea2d843ac8107007206a40ea800d03d603cc03a803903db443c13e41eb8ad21c642c441d5835216342c2871f01e703cc1e08498836315c46e841a98926234c2e7848c801f07b40f88d71001e362a0a7c14f1c01041e01c8ae7020d053e1768d0f061e38e2083c039221e179203acae7007305d401c81d516f900e60ba8039019205fc01dcc6b02d62e9a01cc17501ae065c0ba8c71175601d40a7938d02e21bdc01d8107007101d60ba81510d2a050c668807509fa140c2828d5f07a60c22083c07303e207b469f81071a7100ee0688d570b02358a01cc13302ea050c6688c71175600ec07681270ece06a402081510d2a01cc0b886f7005e23243c4927f0852)))) (q (q (q (ReplayFast.packedGroup 6 0x13c04c81d880af0edc10d86e9067a00d405192a709f2020c3eb822d26620d9405c81ff00ae01640db804e818b0edc191918907d20df49df91bf02c901fe48a86e904ca255432580c500fe25bc19193b8839b08742c185870292090c3a441cb94d6292c1b189aa826b24fc01b896a812719bc0494079881e01e48c6852923fe1612020c135008107160e2875c835b07ec0fb82f882e308143cb413f871239aa020c0410062271a09dc417214a1e42094c649274e0e0444881fe824f443c87340a58aca1e32030cbe100c205fc2bc8bdc80c3050c5d3400f9c824e4c95f8197044e003c05280f701ca4e4c0de907f022608e42768061152103de052800f27264afc11381cd1c82394c0f48e310bf22b3c17240a5801e505c0cb80d7014903ce0c1817f17f9029629b80e8801f15e407b819701ae4e4c95f8227001e0294a0b853704f102962bc80d718b62df41f990c31cf2061c96a8d1a801f065c06b9393257e089c0e68e41001e029409392d501e5049e72081cd27264afc113819701ae003c05292d5031a062c5fc40f39a1e062462040a58daa14dc24e406b825e351c61a817b19fd003e2bc857f01ee065c07280d7018e4e4c95f8227039a3904035800f02524e343e7812b03e20b7c00c857f0d2a15e49c984a30fae4f1c079803f07aa049c052403f885207ac01f8b9f1fce0c440c18baa81e71a5421481eb007e13f40cd92af173e3f9c028831101e504a607b8121024f0eec0d98732820f0b9c3c8400f88fa049c29b8121001e1e42035c5790afe039406b92bf2726505c7d690c300d611f40fc841108fa1ccc205880502760eec162937300c501ae0358c9b179605c471a406b9f5a04ac399840b00d613b40e582e9046a04ec094810682770ff498e83fa8253109c2fd830081ef065c07280d7018e4e4c95f8227039a390407b857f0af21cc409f94171f5a07bc095813b159e04a41f98e1b179a397c61e8e630b7606b40f8803f090610a418893950fb2396209dc5790e6207bc10a813a848311f420981f8827704ec7164215a7264afc2bc873103de1e8c2fa8214846b2f0c15c8192842b0854628818d1ce9085610a818d078630b210ace7b16ca38820f7ce4f186a076c567818d1c71076e0948e34835b505c9c981ad02064c8424282c4835b3eb487683af058904fe07b85790afe065c06b80c727264afc11381cd00f614dc09f814f9c9e4f6c6a3413f8a6e04be476827902b203e6601818919a101ee5be869503d600ec01f818322f231c45d584fd00f606b207bd393032e039495f8227029e03dc0de8573046a41fc2de84010226404454840f7829e159c2a7819701ae4e4c95f8227039a390407b812101f205540b193211ca62c3c47686350a22449c39e886d0de60d4c427873e81ef053c2b485670ae6065c07280d727264afc1138e4101ee13cc8f7909b01f2058c990864f261e04fa08cccff1c86046472540f9825e00ea07bc19701ca4e4c95f8e41023603dc07c8193008a17d427686c31e2d071e852903f1dd1043608681e083332b742aa85590d45053e9c9819701ca390495f90a5027f17d4022819282531cfc051812882770f0c73c412b827e04ec65e410789e631545f58c45183a1bbc62e40f389ba2e82065d1f11ade0902055c60f052900ee0f580ab02f600ea055cbab03de31c2052c14f07f1026e0378976813301bc03980ab004204ac648404f9bfe013c12884071921013e49089150f763244203834f115a0b2c16890771afe20d448a40358436000c1a786ab0d3e0b2c86b80a301ba065c0a8852b27264afc37588b11e421a649df885b23ee3ed402781c7266621643258025080203a42c0822d082207e401a82df1c9d013e10d8003069e1a6405186eb277e1a7c42d80dd032e05447da93a70d560b2c86b852b272622c415191f70c8a097c027858101d1013e32288b1071a160c02780ab11ca009438e8f4907f220cc1df857503f21e4414b827e809f02941f6400381460374001821b25422ca41b288bd01e64e8404c40038546028c0798fad0b0203740cb815102662ca41b288bd27264acc22a858f04364a8437588b1010608a43848f5301361c7438c873100ae234408380b917e602642d987810b3a4b1c01a804f000638b2027cbed17f6315c6238c25186e313418783ea806b0b149b982d48007032c0cc8031006a000c3b08cad195e013c65541998196109c6b481db0ff2066413782d90552024416a82ac8333066425884810906380a0ccce05058a37da079c0a301ba0a8c0cb815116520d9445e93930b1e086c95086eb11624acc04187b5055e0a3c0c88f53013619943908bf309a62d4c21a8e6b1c620584990809901d61e0c27b85b90b661f5410a80f301960b5c16c8e0719da382c6fe850303310b66137891506d60dcc4e842d7877a34842968e5685ab24cc56e42c585be1564476428f8dd6086c05192b301ba065c0a882af25423d2414742af88da160a147c0a301ba4acc1518b290b1e192c1df82a10dd622c478f819702a24e4c7358e311f5a104c2948791051d0a8e05191812182020c5954061832601840f0429f85c6064a079cc49187231640798bef09ba0b445034099a57e026213fca1f149a2acc55b87471571097627984cf15c906a613f8b71153d028e05181a904ba1ccc71882751cd50a3e1e28e5484eb) (ReplayFast.packedGroup 6 0x6419140478606265c1eb81f4807f360c6c6818d1811009e57f829a8033000401f87a3004e006416180470112013c02ac8f905f9013e85a93d5231241ec110866d05264c8404d81dc808f009c00c82c30002005483c887e807f009c00c8001216a002c39886e90e2e159c3c1803f1e7e45c400a910f06320cfa01fc5670ad2000485a8221068242dc158851d24be011a013c0190586000485a800b0dd2009c3d186650db206d478b8a050ae2159c3c1805d237200fa023c78f00c900fe0058f3f0c520bbc17885b709e5009e00080190036009c38b803f00161ba43c191b8804f42d401f861f06821cbc36d8f4d011e189c7d691b9034603d40b39189259e08f4013403f9e7e0bac6cc402380da3ff200dc001216a08843369383037206fc01187a30035008e00090b5044219b49c181b9267e0bc41e6800b0ae21c5c45d82ef00ba13cc2db88c6803719b442281dd19b1006600082c306a2455c00586e90032068485b85692556161487a858a803310f4455814508e500460bf818317f100361588e15060607d42aa8d49186e05ec68040018e321c7438f8731000200341a2833d076e0e34374801b003249cc008907b04e2028c8c4858504320bec0dd4019867a0d1c1db86e9008e00fc83c91dd1ffa22f42c29159053a00640518022807f0cf41db86e9004e013c19180c500161e0c01f404f976e22f414e4047868a0cf41a383b70dd21fcc88780f50b0a0064013803f018a028c5db8f8322b24bb414e81710a7900fe990854c804f0ac410c8ea28037006c648910f01f645cc0f9401ba4e609c40f987f30b09006623684f8801b000438f800d1a6237340c1803318250036384806700021c7c26c800d00320fc413e910f00b1003638f84d900020edc38c871d0e621ba400680198baa25fa006c585208205a4887805909e611a44c884630676086c0af824f0432243c45d81d31c3500061db87190e3a1c7c1c687310dd215fc95f90e3000245dc00693450032006c0138e15007e2454490821900fe011c9dc896c808f4c644a8403f801e01b40a484f3271a1ddc05880870f3d009e14e82c5285623b200dc3b7268a45dc95f90e327260cf47d692d5282e00d403a92d108224c8410381c321122e6c2fa82ab00361cfc109401b924208640cf4019876e4d14006800122ee4afc871871f0e621d2400c833d006a4b4400d402384320364707401b803607bc02b401b853a0b141f94019801a0edc0009177257e438c2bf87190e3e006c011800f028614ac384812f0032393a011c29d0f9a351a00dc00d076e00048bb871f0d2e06c495f90e300d6013a006c3b7000245dc95f90e30e321c74374800b058606c400688a3117a0bf41be833d113a006c01d804680374ac48bd802321e2021200cc09105a9003600581b10e3222ec16183b7000245dc95f90e3272615fc2c0871d0e3e1ba426c88c3099e1044006833d2642074477f82771e4642240a492630bea05e472080c71ad20cf4103828d042604641e28c2d1c4e38ac714860d0b2d003600581b1076e45dc9df82b10f1e0402000d2bf21c64e4c2bf8581076e1c6438e871f0dd2009c00582c3117606c400088c302da133c00d93bf0562045c00689df1da212140da82fd029221740808657060607d42aa82ce801b1ba446190e301ae02fc931808d05fa051c279943900aa4b1a000c00b036222ec161847d257e438c9c983b70dd2228c45e82fd06fa0cf444e8117001a11ec02d81970266006400082190c1a4d4c5484019808e1f3c9c6869516fa00640f8803e80b7035c02387cf271a1a545be801903e204ac01f404784320402013d2bf21c60edc398802701ee390414e804700af086470a402780ae0edc01392bf21c615fc2c0871d0e3e1cc4374806d22b2016c4ef87d711ca011c1c5933103b2017c0ed80b70c69017e1c5891501b21eea02dc3b722b201b401392bf21c61cc4059927320f6011c0f5821901b20e2c14e8e0e80af0edc01392bf272615fc2c0871d0e3e1cc43748fb509e6016c036915900ae49cc05f907b10ce0234045834f2872032c1c58645085d015e27989df0fae129c0eb88e50c4e11441fa86c3056a0acc02b91f680b70edc013857f09e64afc9c985810e321c7438f8731032e390411380d713be128c3eb84a703ae0f5431384510d8643b415a80b900be015e8ed838a804f4afc9c985810e321c7438f86e9023e05243a488e70236065c361802701ae13b40ec934f1da1011e38f87190e6202b40628099008e0524a0b80f7009f0a740a740478e3e1c6405680c5009e026426c857f0b02011c14e8c9b1c96391c7278cff01da10a4088404fa57e4e4c2bf85810e3e1c64056871d0e92013c04c805b0a56135400d404f8e924e4c056871f0e3a1604964857f0e3203148bc8047053a392c727937319fe140c4ac40478afe160438f8719015a03141db871d001e456402b8047006604bc02780d300f5016e96480c5076e01e42e187810bea013c02d80e1006604bc9c640e191421b044af40998afe1cc4384910f0286016407b806680b3066c098404f86720edc10d86e9254e1e7c12a825b01c22394251807100de01b406e858503aa013c29d8620809f150c17a8079020a077c0d340478e3e1c7438c80ad00ae0edc10d86e9006a028c8fb834f254e0b2c02384850cc612ac2bd842f0eae)) (q (ReplayFast.packedGroup 6 0x64c0d283a1032601fc152804306a6194ca1686d107961f2c766934b14bd01fe03f80430df60d4c03a81930ca626941bf81e1121e02144d680870f1e21044d04087854226ac4de934b0ab63ebc7e840858ac611dc4d0407f872a010c1a981930ca6021c03f808500ea26f2043c075010a064c15289bc810b010c1a98075032602141528087134102160c9804306a601d404289a106a6021e506815b034902161ca865300ff083c8d783ca8087064c03a8043034901ae2b0855b0415010e03a81930dce010c0f0800b09de02144de8a9d00fe0a941b7806b04490216329934b0ab6021c43a836f1f6e3f444d5407f937a2a74152836f285a089436586cf0586230c57a40438086102c03a8193059a0dac03f8085010e2c1c4de8a9d009e06bc99881c908ad021e2ad818e810b115498e831280ff0b3403a819309b2214c32d89bd014a0c34a1640438326010c22a84ef263a0c4c00582588087064c03a807f081600040429331010e078431c81c9011a010c04582a71d8a3c92046c08d22f60822046c7590dee06cc3a440438646010c045c3230af2505c21082c51c69021e2058907146a4a3c16181c5077e01bc0b881ad20b602aa042c9a514da117c535407f8ca60cb40e5839b135a155c4de407986b20a9410f4075a3a607840c9800100f2102c765807b014e04a403a407b8dc224bc084881b12da25d44af82bd10ee13144394079a3a607840008381033a01d649e83bb0182058c6a7406b86fe4cc41364069a5620914141406785420ac2027c04f14ed017e1c08e4d1ba10176353895e80b700043994059a0da00ca02bd393257e17d202ac0d500ae016483f805480b3272c2918a8680af07841c9815d22ba1f1439e854880ab078402b805920ae015429189a1136e16c44e04059932a148c4ee405780ae148c3d8893680af1ec44874055949229f42d88a74809f0e4c994403f83fa013c01f839302ba0154135822b15fa2a5c2c98651088a015c4db83570665015e40a824b03c243bc56c405582ba0e4c55f905702e627a455a821100aa26b440a81e112a60d5439d405582ba0e4c1ab90c9134e1f0c5458793207a502444c86bd03c206bc564404f83fa148c803878f009e26b455f8acb14a227a40b9820d062a17b40f0404fa00e148c0fe86e304d608ac52d8afd136e27cc54b8633069100fe536826b14e900ee3a68594803f00fc000801f000224840ac8a1902c60d6403480331a621da400781770292050c04a803a807f28244908a2f000228cc92588750f7e00fc508891f0ee900fe0008a2f003f248439980a70251006e8c8813e803300041444017a5aa47742c3401583ea38c2000c1930e62000400c801b007e18bc1ad80150d5e002c7a781e110c60afc77d801f002e24bc1c987c0802f006c2898016803f0d6c9f4804e802f297c7f6896c802b000400c800d02c61ba400a83ab0e62006c01f801714be25b457a812502ae334200bc04f071e005c00f8966809f24bc1c9801e802f0e3c0ae8016807f0034533824d130a055c7f68775161e1f140058779002a2c0c48e8b128037006400087310dd2064c5428a49001a0e6449b8ded03c2002c00a83ab14ea29dc0608017824a005a00cc1930e621c2434d8001012229bc52a839900ce007c56e40178aaa058c667871f19a500560938074801b14ec00240018002005c00c85e5002e006400d8731001a153c2b48567007e1c5c374800b0f0645c40008014807f05540c98b0f05be23b42238553249a1cf443681e10eb60a7200dc019002e0034398801b007e0b7c0c98b0f0c5e23b416288bf0c6a01d4002858511d2324201fc00d0036064c00087a3002e19ac9558843000a161425b943f06ee013c31a401b8002005c006831b216a015c01f808900b2006c3c78d8a80370b0c006831b0036015202cc089058642d447c8880807f19ac3d1803f0442016201fd0b5007d015e00087a300ae41b482e905b044219b4149806f1095015e00087a300ae088433680598536016c9908afe80af005c00090b5001a0c6c01fc2b10949006600b800d0636000488780191ffa01647a6807300da416c1e68567056e015c85a88bd259e091c10c803e80af0b1463c401980021cc400c87170ace350c9cc88bb0e350066887800d00021cc4374801922460d441a6866b0d321aac16183530a2e13d40c98b0f05be23b416283310c6900667f8801700021ba430f872f0d22145c2c281a10879005e000857900f60004006831b0af216043d180191f5a4e4c02b90b51c9a017402f92bf18a6077c120801701a2274a02ec2c3001a0c6c9278a8100360bf202bc0010af215fc2c0800d282e015c969884323de50fc31a40578f46017c12082de803301e424e400d800200642bc806b00160b0c0d8805700f20d4495f861f21c6003202bc01900d6002c0d88001216a15fc2c085790e624afc726805721c6314c99f801b15020cfa02bd24f0f463eb49c992bf00be104c87181df0a5211fc02e805713cd01ae00c8579000201ac03dd0d722f24b5407e86db288e0d42035c019064600042bc806a801b3fc439791230db6086c00640799fe2035c06180bf0cd6022c891406b99fe38e40c58e4e80bf1e8c9558ee880bb104c294805708fe2af461f8a4e80b719b47bc4059a5563d3202bc12319fa340427f8cf8809f23e48f740199b32) (ReplayFast.packedGroup 6 0x1b47b390d680bb4e4c2c784d280b7016c000853b1ff6187c82b856707720d4c81f805d263e0d1477f832301e2078202ec353069e0b0c1918e53058a3afa02dc001207e415c8bb85671cd6016c19e8d631d7e060c62f405b8002415c1dc40558de2218c76694352496296a028c0012445013e009838a8057004c02d802a808705643e3403da08245dc2c64031a6064b4c2c6402b8aca00ac6e885770ae600f40188407221e17e2018c03d1cd6374496980072642058c38784fd1a3a3ae42018c5f1d5a04e41a380cd0852010c04192d106ca4acc594816101e233143258e5301d600c40f38e091e6e013c8088f4b11a1013e09c853510c20ec2021c4fd0bf22f8498f9417029200bc26c86031c82014471881e303ca0774704403d9ba24b5401e403f80262c3a01ed0db049100ae0158037806603a2015cdd10ace004c0a180f70a360a6487f40238002006a00fc01300b5006e009801a8033357465f816b17b500561588014802700f4009801f20fe03540f0808b0032191c81e8f9924b21a443a490370046159c2bb93bb27264afc0de8069047609542fb83db00c9008e0118013003e006404580d524b21d2401e907f03fa160c25d85ef114200dc01583fd0d82023201bc08b0026007c01e80d5003240f40fe92bf277641fc45085ef24b21d240f0927d0f91008e00f8019207a1a4492c8013011641fc2be857302a20b7439380dd1636163c290843905ee150a00cc013011600dc2b981fd003e41fc01189e50afa035401e801904d63acc191829d000a4a9c04089448033007c83f803d0026022c01b857303fa22842f78267004627940a8857d01aa04d49c983ff1c82065c2a180d720ae00647fd891521b6183c30f82850a46098449b819102ba0a0201bc08b003e0354011874920fe00f49dd9393080200dc03a8062806f022c0099393003e035401e80230e9241fc01f8569080200da01fc08b00264e4c00f80d50b0619d40728691206e12fa011c08b003e035483f8022806f40444ae8037152100f60c9803d0026007c021803f15ba013c40a86490dfe1a4402e80550e25017600f804f20fe004c40a805d0ace001402f858d001e4d149eb804480bf15dc6e8405d803e41fc0098043009e205401e803f15ba07f40e685ef1ba2003c9a28151008a09ec8084055889e23b4518838d05e5013e021801f01aa013a01fc01f007d010e01e8013003e148c30083cd200e193c00285690d22010c46c91ef207a411c02f802300fe090a021c013003e00f429185ed11da462a01ec01f2852007c06a907f032600f42918dd1001e393475f93d70aee011201ec013003e153c01e903d1f321a4439590db10a100f600f80d50a9e010c0b1801f039a00f40ac810d18e5013e1c281151cd5010e2a780430026007c29190070bda0734158801f20fe044c32b8d8b27261004033403d8a9e010c031803c8087007c8238086807b007c01e803f81aa1a1a01ec03d0026007c0cc403d803e03542a7803f010e29bc03c803c807f007c7818385045200f62a780130e12007c02a8555007d004e009803d010a013c021807300ba248403d819280e7004c046405d90a6078201ec04f010a025c009c013010a010c02f4013810a013c01e86bf012e01cc01e86bf0026010c00f808f1b46017474a408f803e1ed40d2819280e7013c01e86bf0026018c429808503c1004e027801f002650a449b4013803e00f435f8073003e013c042803d0026192438283530d7e025c357823312420afc262839510361822009c085003e010c027803d0d7e16fc6d18013011e3a52009c0130325023e04883e7032627041528e311f26394c2898a608027004c04a8a6a807b007c01e8085011e40b4778903d039a04843a4940509223b6a047c01f04c6023a04ac3951542078499489aa81232a44576819314de0e6c4d7408f8086007c81e803d1b46007c808808d803e01ce11b895e807b007c81e8043007a01cc12e84f480e700f400f86ff0c921c0c81e8085039a14dc121857700e650140a580e70922113405e4085803e0352027c01f01aa013a02fc01f007a4964011858c809f021402181e1137a2c1c4b68375003e064c02782a51cd6017c7184023803e4a3410080230365021600f85230109022e00f8dd0810f007c06a81cd007a496411c8586810b007c06a8193010a25b40898a9c810b007c7cc8385014e25b2040d3bd1c7901fe0a6861680eb0a749b9406781aa08dc00781512021019645087c88087007c83f4023a82e08e200fc1930002010c0488aed0d7e007c1da89cb054a00f4373809f00fe01d437d80850102483c043808b00ce1f7406f92cf00460192033c6bf076a362c033812c811702042c2938508ca362c127843c810f010c000809115da1afc00f83b5010a4b440d940858002010c0488aed0d7e007c1da809f032601fc4e582a5007a021455787f5010e15e4726800f0286041c7164087832600044e582a51b16078400089cb01222bb47628f75097a2c7c81081af271635aa042c1930002272c152809d010a2eb47628f7527162eba042ce4d178501d64e5836f03260a9498e8aaf241e01d203fc6bf076a272c1b78193054a0dfc51a931d0ba62abc03ac09d1d9239345df401f8086000458a804300022a1c0c9815d00ea272c8e9801f0c2229a203ac193008601e404f404380ea))) (q (q (ReplayFast.packedGroup 6 0x1a48fe8c0080d30254013817f001e050c0a48bf5168222c4352406583060624666405d9cfe0604630405b80be15e402ac0951cd5013601385c70b8214dc458804a807f019c02a40018002006e01f938b053a1184476400180060004038400585920172001c003000a016c1db819300ca006c034873d10da0132034c06d122a000c0c98895058e279c000806a803701b40c98001003618044eb837d1bda2732032c06d010201b403289150006064c00080690ab222540ac881d0ef615ac03f806b80560094035406d803e064c1348441268a3742035c06b00da09cc836823080db1bac286851711761abc1918d9f11da0b7c01f86a9053901ae012870080cf18e404c404d809a114a02dc001206d016605d84b90fad014e1698c1a80a3201c8af813c8087298c051403d8002014a01dce7f18c2061c68f402580b60012011c04d00e5006e0268e6a801b003448740159a3a3afc0bf8d62801b00344de8159009a00040028e6b00360cf46b1400d809a00344e583a1002a2b744d08679137500562ad8042801b00344d0804d13961b444de855b1eba4d32009c03d1176013a006c015004600ec0068001009a0ac40098e30801b0004006903f089215a40289037096a01642f994390d22001c1ee400d801a064a00ac0050002159c29d8066801b0014000800d004a0052033c05b0b0d005631789bd009a005437a89ac80b315a40ca4055809e39aa029c003206d0136026837306e2243a026c37300a60db4026892100aa01642ad898680b30dcc4b6405592da1e1c02a8863217225d202ad0b5071a4efc0aa8ed5130d014e1b6804d06e624841ad8c1f06a6000c01d8001206e4cf49988f23122a317c7048dd104de4d14718404d86e6009a008c279002203e201ec01f0035009e03d8027021e261a013c0270002415c4b3892f024a013449b803d03260154028853f22f2015c6908053114101560c98953040625b2013c027130e24dc1ad8915126e08443309231125d01360118321121e021449b863d041e0d6c8bf836110c6248477d8fdf065e0aec05782a5125900f6490801f00be01b473540278772016200ac967007a2afc00a8067160900560c9806b00f200140008e6b004e00ec19e89f3002a296c9df80b0807b064c0268075160a00f4000856900aa3d1a03ac07908962bd2035c37300f1019e03c847915e9015600183b8809b009c026854f00aa000c892405580d62c12026c02700762c1403c804d071a296c1b9882f1eba2bd2026c02700762c143378079009a26dc1bd863d00aa2a5c57a88831fa1015603c82a10326190c02a86b115f5013603c88cf216a2a5c0f0863b2106218c7fa8fd115e900ee1db8004804f01e453a8a5b112621c4437888a800b064c00080590e261a4482a883d0156184c01386e907561a74336800509e247bc050803100ee15dc0a480d7245240941118629009a390408e8ae102fa0502013c00100b21c4c01386cb20aa184c41e80ab0142064c00280310076024403a815d1aa20e94033403b810e022c56e8af50b362b142618a7714be2c2c160803a811718bc9198a6f111e29b202cc059007a0004309883d0156022c5324059807a0004309883d015602b404f805912a1027e05a809f014a25ea056c91500b3056402c84031ac62c946e8409f816a027c4b280a580b2317a04fc09f14c900f6000883d000a02ac01e80a5014f3d3420140a1800220f4052802702c5022e57989f71586027c584402580b61c02001c001004e1c8c0018587004a1b6c87a83b711d609ca012c02700021c8c2c48003804e0edc012833d0e46000473593451c62000c04583730431009601386db22f20edc391800101421b640c98005014e049452f85551aca14240bd8c6101ae02fc0128414814f335468f81830aaa2ff430080d7277e3c844768d02804f02ac000869f014e455c05680b326e2009a059d2d30d01009e110866d0db2009c7bc40ad814e1a7c8ab82210cda02ac36c918920b64dc4930829a814f1b6c000869f0156029c05687650b4d02b69a28001015a179c71840ada3123c840008dd0814b169c8bc843281431b6c052800101420edc4db8a5b216a0e6405640a18db627cc36d86d9014a01e452d8193014202c62f181e0815b0c8c2a98e3a8157000439640a7812e41b41a840a584521b6c00a869f22ae0edc00f90550db63d3400f856908064b4c6e84015803e0052050c9b715fa27cc0c9878708322bea04fc1cf0cba042a038c09500be39aa037c01f0b0d001e2bf926300e215cc10b84eb01ae038c06e80e5018e01bc04f8c4f0656497c275847b09b238c40038e5303e20284052813b04ae2a2a052c1c7035102865f18d1f1d2e3ac401781370846364c050939507a23a9423e92a8813f498c071806f1cd638c41e291df1ca502766b28d1f02f6318204dccd50312301a045c08b1171025e11090b680db025c1b6806c8027004c32b40478b8e36a2009c013008d026600980d8812f004c45b409580260fda048c0131625023e0098252811b004c19f408b8026265a043c01314f1021600983888103004c4fd407f802627d203dc013130901e60098b0280eb004c542407380262442036c013127101a600989da80cf004c5334065802627aa031c0cf1ed9017e009838680bb0b2c016405b80b600042b390a5207e1b6c9c9805d09a6) (ReplayFast.packedGroup 5 0x436c1be938126fe174400a401b803637442bb800d138a002496a85f91d7e347419e818b1cf9006e6e88577001a002400092d08033000c0b14015809a064a008c1930022009c00081a48023009c0018986801f00ec21d8c430312344a006c1630013007c01e92bf2726006c004817f030600e400780f31212160c0a9800c801f007c0198008801b012c95f93bb0002013c0338bf523ee30bc887800f03862fa40298920801300f40048143221e4e4c95f822716fa00f400481431c8238b40088193054a000400680728023009c01e8009221e4e4c0a192bf044e2df2004c3430032006c01c803d257e00241a980111162035c5738b2724de065c030816f002a38b4117805100460b34051804a802b32741e28c928013004401e803911622b9c5be803d007222c400d80d7032e018495f926f164e2b9c00c8e67002a16bc45a8581029e38b468d81f11982033c03e802f001208a4031842927f10026042804f06720b3417e800900821d7c216842508521d4c7578e8903564ab200cc03d003a009402a917912fe006c01c803d0042346400c817b15ce315a00ec01d1d69008695f9393044e22c40a1852e803b00f40a8819701ae4e4c95f80490afe4e3c293801b0072017404e83bb221e054c000804f01dd006e6af803d003e017c00d802522f2026a00dc01f007a4afc9c9803921c601940a1890922f2435c7208029004203fc6a580470036007436e805680cb03e402fc01f006700f457380391162017c01981e900a9017e01e80d7032e05442c18ae7019200e445880250a52123c0f487bc806700cc35040558006009a023cd5900ca38c201ccf190dd61ba40238b7900722d42023c03d008e06140c1817f1686032459a4047807a2d2c0c5818d167e0324598403d807a1bac37483bb081900f64cc81ed116200f40ba8026807b09f401e806f0002054c0348515009e01541a7403d84fa00f487a8584807b01ac02588b10b5a015402f804b0b5a015403693990672011c01e82870146019a01ec0db018600f41df406da2ca162a035c06f0016145c13e40698d32145a02fc34f00b7000402740558c3e189c04b822103421282000c01f00aa0c8c0008e5280870cf437588b10085015600f837d1ba2015484f8e41029222f202ac37d1ba21e1c01a857703264afc9c985f7008901360a0829f031604740c9404b82c6017c02d809516ae016c04a804d00960152032cad30325012e02d8095004e019441f8537009602a46938b57030222c4606406580b602546d4871f0775016e04a805b00be399c04a802700d20194007c143001d01a604a802700d22d2460088b100d6052437b406b812a)) (q (ReplayFast.packedGroup 3 0x1c3c00d81630062493c06b88b10112127c11092631e4217e40b0833d02060004726808d008a004c2e88292800b000c6e8802b22f200da001c00b000a006c00680090dd6000c7d6932101ea00b40448231001e4c7c1df92632726005400b80070b05005e29d84cd0f4d005602c80928017443c002c00d0dd60014004801700160cf40e082308017002400b828b000b00247d6800b002a493c0448005004241bc021803e8043002c02d401580124b5400a90db001d00560058015003b00047264015806a00fa005c00925aa0b0c005800f067a3bfa005c2c30016002496a86eb0036493c06b8b270112088445e82fd12d2) (ReplayFast.packedGroup 2 0x22064c00f8dd1000a00640008149032e390471880050006430c735918904e9000e00180070056029c0024001800a002406e92d11e420004041804b278a1464047823e801300140b1801d000a17e419e8e7d1c62176c718800506820cf495f800727760df499082910f1d001e0018573000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28739 : (runProg 6 (evenMask 217) (s28739,get4 s28739 0) p28739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h60 h64 h78 h91 h96 h109 h110 h112 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28739 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1764,Z6922,Z1764,Z1764⟩,⟨(R u53 Z2726 53),(R (R Z7601 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1158,Z1158⟩,⟨Z1984,(R (R (R Z7078 u16 16) u46 46) u110 110),Z1984,Z1984⟩,⟨(R u57 Z2918 57),(R Z7796 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4756 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R Z5813 u120 120),Z1340,Z1340⟩,⟨Z2195,Z7245,Z2195,Z2195⟩,Z3206⟩,⟨⟨(R u15 Z719 15),(R (R Z4899 u78 78) u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1535,(R Z6650 u64 64),Z1535,Z1535⟩,⟨(R u112 Z2500 112),(R Z7424 u16 16),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R Z5370 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),Z6964,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R (R Z7656 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z250,(R (R Z4303 u60 60) u124 124),Z250,Z250⟩,⟨Z1186,(R (R Z5695 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2024,(R Z7127 u64 64),Z2024,Z2024⟩,⟨(R u121 Z2939 121),(R Z7826 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4796 u60 60) u78 78) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5863 u60 60) u120 120) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2233,(R Z7292 u64 64),Z2233,Z2233⟩,Z3255⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5099 u60 60) u91 91) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z6744 u46 46) u110 110),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2576,(R Z7444 u16 16),Z2576,Z2576⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,(R (R Z5416 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1871,(R (R Z7005 u46 46) u110 110),Z1871,Z1871⟩,⟨(R u117 Z2784 117),Z7713,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4501 u60 60) u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1248 57),Z5724,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R (R Z7167 u46 46) u110 110),Z2083,Z2083⟩,⟨(R u121 Z2979 121),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4843 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,Z6196,Z1481,Z1481⟩,⟨(R u112 Z2281 112),Z7341,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3341⟩,⟨⟨Z908,(R (R Z5180 u60 60) u124 124),Z908,Z908⟩,⟨(R (R Z1605 u79 79) u91 91),Z6821,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2610,(R (R (R Z7470 u16 16) u46 46) u110 110),Z2610,Z2610⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1125,Z1125⟩,⟨(R Z1949 u46 46),(R Z7035 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),Z7756,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4610 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,Z5778,Z1316,Z1316⟩,⟨(R Z2161 u46 46),(R (R (R Z7198 u16 16) u46 46) u110 110),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4867 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1507,(R (R (R Z6336 u16 16) u46 46) u110 110),Z1507,Z1507⟩,⟨(R u15 Z2420 15),(R (R Z7393 u46 46) u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3418⟩,⟨⟨(R Z969 u91 91),Z5234,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1712,(R (R (R Z6880 u46 46) u64 64) u110 110),Z1712,Z1712⟩,⟨Z2667,Z7520,Z2667,Z2667⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R (R Z5319 u91 91) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,(R Z6934 u16 16),Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4122,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,(R Z5659 u120 120),Z1164,Z1164⟩,⟨Z2000,Z7083,Z2000,Z2000⟩,⟨(R u57 Z2926 57),Z7805,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z446,(R (R Z4760 u78 78) u109 109),Z446,Z446⟩,⟨Z1346,(R (R Z5828 u109 109) u120 120),Z1346,Z1346⟩,⟨Z2215,Z7252,Z2215,Z2215⟩,Z3211⟩,⟨⟨(R u15 Z723 15),(R Z4903 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6692 u46 46) u110 110),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z7428 u16 16),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5382 u109 109),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z6972,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R (R Z7674 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4314 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1205,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1205,Z1205⟩,⟨Z2028,(R (R Z7141 u46 46) u110 110),Z2028,Z2028⟩,⟨(R u121 Z2943 121),Z7835,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z523,(R (R Z4803 u78 78) u91 91),Z523,Z523⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5870 u60 60) u120 120) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2237,(R Z7298 u16 16),Z2237,Z2237⟩,Z3259⟩,⟨⟨Z864,(R Z5134 u120 120),Z864,Z864⟩,⟨(R u15 Z1567 15),(R Z6764 u16 16),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2585,(R Z7450 u16 16),Z2585,Z2585⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1113,Z1113⟩,⟨(R u117 Z1900 117),(R Z7015 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2788 117),Z7720,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4522 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R Z5740 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),(R Z7172 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u68 Z583 68),(R Z4847 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1495,Z6256,Z1495,Z1495⟩,⟨(R Z2319 u46 46),Z7350,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3355⟩,⟨⟨Z915,(R (R Z5190 u60 60) u124 124),Z915,Z915⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z6833,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2634,(R Z7477 u16 16),Z2634,Z2634⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1129,Z1129⟩,⟨Z1962,Z7043,Z1962,Z1962⟩,⟨(R u117 Z2845 117),(R (R Z7764 u46 46) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z384,(R (R Z4681 u60 60) u124 124),Z384,Z384⟩,⟨Z1322,(R Z5785 u120 120),Z1322,Z1322⟩,⟨Z2176,Z7220,Z2176,Z2176⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4875 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1511 32),(R (R Z6386 u46 46) u110 110),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2435 112),(R Z7399 u16 16),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3451⟩,⟨⟨(R u4 Z980 4),(R (R Z5265 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,Z6891,Z1734,Z1734⟩,⟨Z2679,(R Z7566 u64 64),Z2679,Z2679⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R Z5332 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1813,(R Z6940 u16 16),Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z7634,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4194 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1176,(R (R Z5669 u60 60) u124 124),Z1176,Z1176⟩,⟨Z2012,(R (R Z7114 u46 46) u110 110),Z2012,Z2012⟩,⟨(R u121 Z2930 121),(R (R Z7812 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z462,(R Z4766 u78 78),Z462,Z462⟩,⟨Z1351,(R (R Z5834 u109 109) u120 120),Z1351,Z1351⟩,⟨Z2222,Z7262,Z2222,Z2222⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z5064,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u32 Z1555 32),(R Z6716 u16 16),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7433 u16 16) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1093,Z1093⟩,⟨(R u68 Z1851 68),Z6985,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4358 u60 60) u91 91) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5708,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2052 u48 48),(R (R Z7148 u46 46) u110 110),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2951 57),(R Z7841 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4812 u78 78) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1470,Z6040,Z1470,Z1470⟩,⟨Z2241,(R (R (R Z7303 u16 16) u46 46) u110 110),Z2241,Z2241⟩,(R u112 Z3293 112)⟩,⟨⟨Z885,Z5156,Z885,Z885⟩,⟨Z1571,(R Z6783 u16 16),Z1571,Z1571⟩,⟨Z2600,(R (R (R Z7457 u16 16) u46 46) u110 110),Z2600,Z2600⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3833,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1117,(R (R (R Z5461 u60 60) u91 91) u124 124),Z1117,Z1117⟩,⟨(R u117 Z1913 117),(R (R Z7023 u46 46) u110 110),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),(R (R Z7728 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4558 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,(R Z5748 u120 120),Z1300,Z1300⟩,⟨(R u121 Z2119 121),(R (R Z7184 u46 46) u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z4855 u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,Z6284,Z1499,Z1499⟩,⟨Z2412,(R Z7369 u64 64),Z2412,Z2412⟩,Z3375⟩,⟨⟨Z938,Z5206,Z938,Z938⟩,⟨Z1659,(R (R Z6859 u46 46) u110 110),Z1659,Z1659⟩,⟨Z2648,(R (R (R (R Z7485 u16 16) u46 46) u64 64) u110 110),Z2648,Z2648⟩,Z3618⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,Z5550,Z1137,Z1137⟩,⟨(R Z1971 u110 110),(R (R Z7064 u46 46) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2865,(R Z7768 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4709 u60 60) u120 120) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R Z5790 u109 109),Z1331,Z1331⟩,⟨(R Z2183 u110 110),Z7229,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3180 u64 64)⟩,⟨⟨Z669,(R (R Z4882 u78 78) u109 109),Z669,Z669⟩,⟨(R u32 Z1515 32),(R (R Z6518 u46 46) u110 110),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2486 112),(R (R (R Z7407 u16 16) u46 46) u110 110),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3456⟩,⟨⟨(R u4 Z987 4),(R Z5281 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1749,(R Z6902 u16 16),Z1749,Z1749⟩,⟨(R (R Z2714 u120 120) u124 124),Z7576,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z5339,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,(R (R Z6945 u16 16) u64 64),Z1817,Z1817⟩,⟨(R u117 Z2742 117),(R Z7642 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z243,(R (R Z4242 u60 60) u124 124),Z243,Z243⟩,⟨Z1180,Z5679,Z1180,Z1180⟩,⟨Z2018,Z7122,Z2018,Z2018⟩,⟨(R u121 Z2934 121),(R Z7817 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z482,(R Z4785 u78 78),Z482,Z482⟩,⟨Z1367,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1367,Z1367⟩,⟨Z2226,Z7284,Z2226,Z2226⟩,Z3244⟩,⟨⟨(R u1 Z814 1),Z5074,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z6733 u16 16),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7440 u16 16) u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3792,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,(R (R Z5409 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u68 Z1859 68),(R Z6991 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R (R Z7701 u46 46) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z311,(R (R Z4409 u60 60) u124 124),Z311,Z311⟩,⟨(R (R Z1234 u96 96) u120 120),Z5716,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u112 Z2065 112),(R (R Z7159 u46 46) u110 110),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2955 57),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4824 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1474,(R Z6098 u64 64),Z1474,Z1474⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z7316 u46 46) u110 110),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3331⟩,⟨⟨Z899,Z5164,Z899,Z899⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z6791 u16 16),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2606,(R Z7462 u16 16),Z2606,Z2606⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3841,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,(R (R Z5473 u91 91) u109 109),Z1121,Z1121⟩,⟨Z1937,(R Z7030 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2817 53),(R (R Z7744 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4579 u60 60) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,(R (R Z5758 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2136,(R Z7191 u16 16),Z2136,Z2136⟩,(R u121 Z3036 121)⟩,⟨⟨(R u15 Z603 15),(R Z4859 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u32 Z1503 32),(R Z6316 u16 16),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u15 Z2416 15),(R Z7387 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3382⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5219 u60 60) u91 91) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1694 65),(R (R Z6874 u46 46) u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z7502,Z2660,Z2660⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3884,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R Z5564 u109 109),Z1153,Z1153⟩,⟨(R Z1975 u110 110),(R Z7071 u16 16),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2881 u64 64),(R (R Z7791 u46 46) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4725 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R Z5795 u109 109),Z1336,Z1336⟩,⟨(R Z2187 u110 110),Z7241,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3197⟩,⟨⟨(R Z677 u46 46),(R Z4893 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1519,Z6592,Z1519,Z1519⟩,⟨(R u112 Z2490 112),(R Z7417 u16 16),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3465⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5289 u60 60) u109 109) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1760,(R (R Z6913 u46 46) u110 110),Z1760,Z1760⟩,⟨(R u53 Z2721 53),(R (R Z7584 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R Z5308 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,(R (R Z6928 u46 46) u110 110),Z1765,Z1765⟩,⟨(R u53 Z2728 53),Z7615,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,(R Z5582 u120 120),Z1160,Z1160⟩,⟨Z1986,(R Z7079 u16 16),Z1986,Z1986⟩,⟨(R u57 Z2920 57),Z7801,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4757 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1342,(R (R Z5814 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2196,(R Z7247 u64 64),Z2196,Z2196⟩,(R Z3207 u110 110)⟩,⟨⟨(R u15 Z720 15),(R (R Z4900 u78 78) u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1544,(R (R Z6658 u46 46) u110 110),Z1544,Z1544⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z7425 u16 16),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),Z5376,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),(R (R Z6967 u46 46) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),(R Z7659 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,(R (R Z4304 u60 60) u124 124),Z251,Z251⟩,⟨(R u32 Z1191 32),Z5697,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2025,(R (R Z7133 u46 46) u110 110),Z2025,Z2025⟩,⟨(R u121 Z2940 121),(R (R Z7827 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,(R Z4797 u78 78),Z493,Z493⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5866 u60 60) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2234,(R Z7295 u16 16),Z2234,Z2234⟩,Z3256⟩,⟨⟨(R u65 Z845 65),(R Z5107 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1564,(R Z6749 u16 16),Z1564,Z1564⟩,⟨Z2581,(R Z7445 u16 16),Z2581,Z2581⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3809,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1107,(R Z5420 u91 91),Z1107,Z1107⟩,⟨(R u53 Z1874 53),(R Z7008 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),(R (R Z7714 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4502 u60 60) u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z5728 u109 109) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),(R (R Z7168 u46 46) u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2980 121),(R Z7852 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4844 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1484,Z6200,Z1484,Z1484⟩,⟨(R Z2292 u124 124),(R Z7342 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3351⟩,⟨⟨Z911,(R (R Z5184 u60 60) u124 124),Z911,Z911⟩,⟨(R u32 Z1611 32),(R (R Z6825 u46 46) u110 110),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2611,(R Z7472 u16 16),Z2611,Z2611⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1126,Z1126⟩,⟨Z1951,(R Z7036 u64 64),Z1951,Z1951⟩,⟨(R u53 Z2822 53),(R (R Z7759 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4618,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R (R Z5780 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2164,(R Z7199 u16 16),Z2164,Z2164⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4868 u78 78) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1508,(R Z6340 u16 16),Z1508,Z1508⟩,⟨(R u15 Z2421 15),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3420⟩,⟨⟨Z970,(R Z5254 u120 120),Z970,Z970⟩,⟨Z1718,(R Z6882 u64 64),Z1718,Z1718⟩,⟨Z2672,Z7528,Z2672,Z2672⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1023,Z1023⟩,⟨Z1799,(R Z6935 u16 16),Z1799,Z1799⟩,⟨(R u53 Z2735 53),(R Z7631 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4130 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1169,(R (R Z5660 u60 60) u124 124),Z1169,Z1169⟩,⟨Z2003,(R (R Z7091 u46 46) u110 110),Z2003,Z2003⟩,⟨(R u57 Z2927 57),Z7806,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z452,(R Z4763 u78 78),Z452,Z452⟩,⟨Z1347,(R (R (R Z5829 u60 60) u109 109) u124 124),Z1347,Z1347⟩,⟨Z2216,(R (R Z7253 u46 46) u110 110),Z2216,Z2216⟩,(R Z3232 u64 64)⟩,⟨⟨(R u15 Z724 15),Z5057,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6694 u46 46) u110 110),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2505 112),(R (R (R Z7430 u16 16) u46 46) u110 110),(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5384,Z1082,Z1082⟩,⟨(R u4 Z1837 4),Z6976,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R (R Z7678 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R Z276 u78 78),(R Z4330 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1209,(R Z5704 u120 120),Z1209,Z1209⟩,⟨Z2029,Z7145,Z2029,Z2029⟩,⟨(R u121 Z2944 121),(R (R Z7837 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4804 u78 78) u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5872 u60 60) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2238,(R Z7300 u16 16),Z2238,Z2238⟩,Z3260⟩,⟨⟨Z873,(R (R Z5135 u60 60) u124 124),Z873,Z873⟩,⟨Z1568,(R (R Z6775 u46 46) u110 110),Z1568,Z1568⟩,⟨Z2597,(R Z7451 u16 16),Z2597,Z2597⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R (R Z7018 u46 46) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),(R (R Z7723 u46 46) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4542 u60 60) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R Z5744 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z7173 u16 16),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2999⟩,⟨⟨(R u68 Z586 68),(R Z4848 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1496,Z6260,Z1496,Z1496⟩,⟨(R Z2320 u46 46),(R Z7352 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3357⟩,⟨⟨Z916,(R (R Z5191 u60 60) u124 124),Z916,Z916⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z6835 u46 46) u110 110),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2635,(R (R (R Z7479 u16 16) u46 46) u110 110),Z2635,Z2635⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1130,(R (R Z5529 u60 60) u124 124),Z1130,Z1130⟩,⟨Z1963,(R (R Z7049 u46 46) u110 110),Z1963,Z1963⟩,⟨(R u117 Z2846 117),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z387,(R (R Z4682 u60 60) u124 124),Z387,Z387⟩,⟨Z1325,(R (R Z5786 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2177,(R (R Z7223 u46 46) u110 110),Z2177,Z2177⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z657,(R (R (R Z4879 u78 78) u109 109) u120 120),Z657,Z657⟩,⟨(R u32 Z1512 32),(R (R Z6434 u46 46) u110 110),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2444,(R Z7400 u16 16),Z2444,Z2444⟩,Z3452⟩,⟨⟨(R u4 Z982 4),Z5266,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1736,(R (R Z6897 u46 46) u110 110),Z1736,Z1736⟩,⟨(R Z2690 u60 60),Z7567,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1041 53),Z5334,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1814,(R (R (R Z6942 u16 16) u46 46) u110 110),Z1814,Z1814⟩,⟨(R u117 Z2739 117),Z7635,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z225,Z4198,Z225,Z225⟩,⟨Z1177,Z5671,Z1177,Z1177⟩,⟨Z2013,Z7115,Z2013,Z2013⟩,⟨(R u121 Z2931 121),(R (R Z7813 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z464,(R Z4767 u78 78),Z464,Z464⟩,⟨Z1358,(R (R (R Z5835 u60 60) u109 109) u124 124),Z1358,Z1358⟩,⟨Z2223,(R Z7264 u64 64),Z2223,Z2223⟩,Z3237⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z5065 u109 109),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6719,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7434 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1097,(R Z5396 u109 109),Z1097,Z1097⟩,⟨(R u68 Z1853 68),Z6986,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R Z7686 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,(R (R (R Z4359 u60 60) u91 91) u124 124),Z281,Z281⟩,⟨(R Z1231 u120 120),(R Z5713 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2055 u48 48),Z7149,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2952 57),(R Z7842 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z546,(R Z4820 u78 78),Z546,Z546⟩,⟨Z1471,(R Z6042 u16 16),Z1471,Z1471⟩,⟨Z2242,(R Z7304 u16 16),Z2242,Z2242⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z890,(R Z5157 u109 109),Z890,Z890⟩,⟨(R u15 Z1572 15),(R Z6787 u16 16),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2601,(R Z7458 u16 16),Z2601,Z2601⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3835,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1118,(R Z5464 u91 91),Z1118,Z1118⟩,⟨(R Z1919 u109 109),(R Z7026 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2808 53),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4566,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z5750 u60 60) u124 124),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z7185,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R Z6298 u16 16),Z1500,Z1500⟩,⟨Z2413,(R (R Z7373 u46 46) u110 110),Z2413,Z2413⟩,Z3376⟩,⟨⟨Z942,(R Z5211 u91 91),Z942,Z942⟩,⟨(R u1 Z1663 1),(R (R Z6865 u46 46) u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R Z7486 u16 16),Z2649,Z2649⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3881,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R Z5551 u109 109),Z1146,Z1146⟩,⟨(R Z1972 u110 110),(R Z7067 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2875,(R (R Z7778 u46 46) u110 110),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4711 u60 60) u120 120) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1333,(R (R Z5792 u109 109) u120 120),Z1333,Z1333⟩,⟨(R Z2184 u110 110),(R (R Z7234 u46 46) u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z673 u16 16),(R (R Z4890 u78 78) u120 120),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨(R u32 Z1516 32),(R (R Z6554 u46 46) u110 110),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u112 Z2487 112),(R Z7409 u16 16),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3458⟩,⟨⟨(R u4 Z989 4),(R (R Z5282 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1750,Z6904,Z1750,Z1750⟩,⟨(R Z2716 u124 124),(R Z7577 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R (R Z5360 u60 60) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),Z6949,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),(R (R Z7648 u46 46) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z244,Z4275,Z244,Z244⟩,⟨Z1181,(R (R Z5683 u109 109) u120 120),Z1181,Z1181⟩,⟨Z2021,(R (R Z7124 u46 46) u110 110),Z2021,Z2021⟩,⟨(R u121 Z2936 121),(R (R Z7819 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4787 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,(R Z5859 u120 120),Z1394,Z1394⟩,⟨Z2228,(R (R Z7287 u46 46) u110 110),Z2228,Z2228⟩,Z3245⟩,⟨⟨(R u1 Z817 1),(R (R Z5085 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1560 32),Z6734,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7441 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3797,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1102,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1102,Z1102⟩,⟨(R u68 Z1860 68),Z6995,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R Z7704 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z317,(R (R Z4410 u60 60) u124 124),Z317,Z317⟩,⟨Z1235,(R Z5717 u109 109),Z1235,Z1235⟩,⟨(R u112 Z2067 112),(R Z7162 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2956 57),(R Z7847 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4825 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1475,(R Z6100 u64 64),Z1475,Z1475⟩,⟨(R u112 Z2269 112),(R (R Z7328 u46 46) u110 110),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333⟩,⟨⟨Z901,(R (R Z5168 u109 109) u120 120),Z901,Z901⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z6792 u16 16) u64 64),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2607,(R (R (R Z7464 u16 16) u46 46) u110 110),Z2607,Z2607⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,(R (R (R Z5478 u60 60) u91 91) u124 124),Z1122,Z1122⟩,⟨(R Z1945 u46 46),(R (R Z7031 u46 46) u110 110),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),Z7749,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4587,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,Z5760,Z1313,Z1313⟩,⟨Z2145,(R Z7192 u16 16),Z2145,Z2145⟩,(R u121 Z3037 121)⟩,⟨⟨Z609,(R Z4862 u78 78),Z609,Z609⟩,⟨(R u32 Z1504 32),(R Z6322 u16 16),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u15 Z2417 15),(R (R Z7388 u46 46) u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3385⟩,⟨⟨Z966,(R Z5220 u91 91),Z966,Z966⟩,⟨(R u65 Z1698 65),Z6875,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R (R Z7508 u46 46) u110 110),Z2661,Z2661⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3885,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1154,(R Z5565 u109 109),Z1154,Z1154⟩,⟨(R Z1976 u110 110),(R Z7072 u16 16),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2883 u64 64),(R (R Z7792 u46 46) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4726 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R (R Z5804 u60 60) u124 124),Z1337,Z1337⟩,⟨(R Z2188 u110 110),Z7242,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3199⟩,⟨⟨(R u15 Z716 15),(R (R Z4894 u78 78) u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1520,(R (R Z6614 u46 46) u110 110),Z1520,Z1520⟩,⟨(R u112 Z2497 112),(R (R (R Z7419 u16 16) u46 46) u110 110),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3467⟩,⟨⟨(R u68 Z1004 68),(R Z5290 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1761,Z6914,Z1761,Z1761⟩,⟨(R u53 Z2722 53),Z7586,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),(R (R Z5310 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,Z6930,Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z7620,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R (R Z5584 u60 60) u124 124),Z1161,Z1161⟩,⟨Z1995,(R Z7080 u16 16),Z1995,Z1995⟩,⟨(R u57 Z2921 57),(R Z7802 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z436,(R Z4758 u78 78),Z436,Z436⟩,⟨Z1343,(R (R Z5815 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2198,Z7250,Z2198,Z2198⟩,(R Z3208 u110 110)⟩,⟨⟨(R u15 Z721 15),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6674 u46 46) u110 110),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z7426 u16 16),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z5379 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),Z6968,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R (R Z7663 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z264,Z4309,Z264,Z264⟩,⟨(R u32 Z1197 32),(R (R Z5699 u60 60) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2026,Z7134,Z2026,Z2026⟩,⟨(R u121 Z2941 121),(R Z7831 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4798 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5867 u60 60) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2235,(R Z7296 u16 16),Z2235,Z2235⟩,Z3257⟩,⟨⟨(R u65 Z851 65),(R (R Z5112 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1565 15),Z6754,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2582,(R Z7447 u16 16),Z2582,Z2582⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R Z5421 u91 91),Z1108,Z1108⟩,⟨(R u53 Z1879 53),(R (R Z7012 u46 46) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2786 117),Z7715,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4518,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),(R (R (R Z5729 u60 60) u109 109) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z4845 u78 78) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,(R (R Z6218 u46 46) u110 110),Z1485,Z1485⟩,⟨(R Z2316 u46 46),Z7344,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3352⟩,⟨⟨Z913,(R (R (R Z5187 u60 60) u120 120) u124 124),Z913,Z913⟩,⟨(R u32 Z1617 32),(R Z6828 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2613,(R (R (R Z7475 u16 16) u46 46) u110 110),Z2613,Z2613⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R (R (R Z5503 u60 60) u91 91) u120 120) u124 124),Z1127,Z1127⟩,⟨Z1954,(R Z7038 u16 16),Z1954,Z1954⟩,⟨(R u117 Z2843 117),Z7760,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4637 u60 60) u109 109) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1319,Z5782,Z1319,Z1319⟩,⟨Z2166,(R Z7200 u16 16),Z2166,Z2166⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4872 u78 78) u120 120),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1509,(R Z6342 u16 16),Z1509,Z1509⟩,⟨(R u112 Z2432 112),(R Z7396 u64 64),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3422⟩,⟨⟨(R u4 Z976 4),(R (R Z5255 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1724,(R Z6883 u64 64),Z1724,Z1724⟩,⟨Z2673,(R (R (R Z7563 u46 46) u64 64) u110 110),Z2673,Z2673⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),Z5328,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1803,(R Z6936 u16 16),Z1803,Z1803⟩,⟨(R u53 Z2736 53),(R Z7632 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4177 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,Z5661,Z1172,Z1172⟩,⟨Z2007,Z7107,Z2007,Z2007⟩,⟨(R u57 Z2928 57),Z7810,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z459,(R (R Z4764 u78 78) u120 120),Z459,Z459⟩,⟨Z1348,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z1348,Z1348⟩,⟨Z2219,Z7254,Z2219,Z2219⟩,(R Z3233 u64 64)⟩,⟨⟨(R u15 Z725 15),Z5061,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1553,(R (R (R Z6698 u46 46) u64 64) u110 110),Z1553,Z1553⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z7431 u16 16),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z5387 u60 60) u124 124),Z1088,Z1088⟩,⟨(R u4 Z1838 4),(R (R Z6978 u46 46) u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R (R Z7682 u46 46) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z277,(R Z4350 u91 91),Z277,Z277⟩,⟨Z1211,(R (R Z5705 u60 60) u124 124),Z1211,Z1211⟩,⟨Z2030,Z7146,Z2030,Z2030⟩,⟨(R u121 Z2945 121),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4809 u78 78) u91 91) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1447,(R Z5970 u16 16),Z1447,Z1447⟩,⟨Z2239,(R Z7301 u16 16),Z2239,Z2239⟩,Z3261⟩,⟨⟨Z879,(R (R Z5145 u60 60) u124 124),Z879,Z879⟩,⟨(R u15 Z1569 15),(R Z6781 u16 16),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2598,(R (R Z7452 u16 16) u64 64),Z2598,Z2598⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,(R Z5454 u91 91),Z1115,Z1115⟩,⟨(R u117 Z1907 117),Z7019,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2805 u120 120),Z7724,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4550,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,Z5746,Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z7178,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z587 68),(R Z4849 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1497,(R (R Z6278 u46 46) u110 110),Z1497,Z1497⟩,⟨Z2321,(R (R Z7358 u46 46) u110 110),Z2321,Z2321⟩,Z3359⟩,⟨⟨Z917,(R Z5200 u109 109),Z917,Z917⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z6844 u46 46) u110 110),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2639,(R (R (R Z7483 u16 16) u46 46) u110 110),Z2639,Z2639⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R (R Z5539 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1966,(R Z7052 u64 64),Z1966,Z1966⟩,⟨(R u117 Z2847 117),Z7766,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4683 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,(R (R Z5787 u60 60) u124 124),Z1326,Z1326⟩,⟨Z2178,(R Z7226 u64 64),Z2178,Z2178⟩,Z3158⟩,⟨⟨Z658,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z658,Z658⟩,⟨(R u32 Z1513 32),Z6442,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z7401 u16 16),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3454⟩,⟨⟨(R u4 Z984 4),(R (R Z5274 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1744,Z6898,Z1744,Z1744⟩,⟨Z2696,Z7569,Z2696,Z2696⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1043 53),(R (R Z5337 u60 60) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1815,(R Z6943 u16 16),Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R (R Z7639 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z4206,Z228,Z228⟩,⟨Z1178,(R Z5676 u120 120),Z1178,Z1178⟩,⟨Z2014,(R Z7117 u64 64),Z2014,Z2014⟩,⟨(R u121 Z2932 121),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z466,(R (R (R Z4781 u60 60) u78 78) u124 124),Z466,Z466⟩,⟨Z1363,(R (R (R Z5836 u60 60) u109 109) u124 124),Z1363,Z1363⟩,⟨Z2224,Z7276,Z2224,Z2224⟩,Z3242⟩,⟨⟨(R u15 Z731 15),(R (R Z5070 u60 60) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1557 32),Z6721,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7435 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3533⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R (R Z5405 u60 60) u124 124),Z1098,Z1098⟩,⟨(R u68 Z1854 68),(R (R Z6988 u46 46) u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R (R Z7693 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4382,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5714 u60 60) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u112 Z2058 112),(R Z7151 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2953 57),(R (R Z7843 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4822 u78 78) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,Z6068,Z1472,Z1472⟩,⟨(R Z2264 u48 48),(R Z7305 u16 16),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3317⟩,⟨⟨Z895,(R Z5161 u120 120),Z895,Z895⟩,⟨(R u15 Z1573 15),(R (R (R Z6789 u16 16) u46 46) u110 110),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2602,(R Z7459 u16 16),Z2602,Z2602⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,(R (R (R Z5470 u60 60) u91 91) u124 124),Z1119,Z1119⟩,⟨Z1924,(R (R Z7027 u46 46) u110 110),Z1924,Z1924⟩,⟨(R u53 Z2809 53),(R Z7731 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4577 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R (R Z5751 u60 60) u124 124),Z1305,Z1305⟩,⟨(R u121 Z2125 121),(R Z7187 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3014 57)⟩,⟨⟨Z599,(R Z4857 u78 78),Z599,Z599⟩,⟨(R u32 Z1501 32),(R Z6302 u16 16),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u15 Z2414 15),(R (R Z7379 u46 46) u110 110),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3378⟩,⟨⟨Z950,(R Z5212 u91 91),Z950,Z950⟩,⟨(R u65 Z1689 65),(R (R Z6870 u46 46) u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R (R Z7487 u16 16) u64 64),Z2658,Z2658⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3882,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1150,(R (R Z5556 u60 60) u124 124),Z1150,Z1150⟩,⟨Z1973,(R Z7068 u16 16),Z1973,Z1973⟩,⟨Z2878,(R (R Z7783 u46 46) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4721 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1334,(R (R (R Z5793 u60 60) u109 109) u124 124),Z1334,Z1334⟩,⟨(R Z2185 u110 110),(R Z7237 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R (R Z4891 u60 60) u78 78) u124 124),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1517,Z6562,Z1517,Z1517⟩,⟨(R u112 Z2488 112),(R Z7411 u16 16),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3460⟩,⟨⟨(R u4 Z990 4),Z5283,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1752,Z6907,Z1752,Z1752⟩,⟨(R (R Z2717 u120 120) u124 124),Z7579,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z5362,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),(R (R Z6955 u46 46) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z7649,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z248,(R (R Z4301 u60 60) u124 124),Z248,Z248⟩,⟨Z1182,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1182,Z1182⟩,⟨Z2022,Z7125,Z2022,Z2022⟩,⟨(R u121 Z2937 121),Z7821,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4789 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1395 32),(R (R Z5860 u60 60) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2230,(R (R (R Z7289 u46 46) u64 64) u110 110),Z2230,Z2230⟩,Z3246⟩,⟨⟨(R u1 Z819 1),Z5086,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6738,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2560,(R Z7442 u16 16),Z2560,Z2560⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R Z5414 u120 120),Z1103,Z1103⟩,⟨(R u68 Z1862 68),(R (R Z6997 u46 46) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R (R Z7708 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z323,Z4478,Z323,Z323⟩,⟨(R u57 Z1239 57),Z5720,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2071 112),(R (R Z7163 u46 46) u110 110),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2977 121),(R Z7848 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4839 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R (R Z6154 u46 46) u110 110),Z1476,Z1476⟩,⟨(R u112 Z2275 112),Z7330,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3337⟩,⟨⟨Z903,(R (R (R Z5169 u60 60) u109 109) u124 124),Z903,Z903⟩,⟨(R (R Z1603 u79 79) u96 96),Z6796,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2608,(R Z7466 u16 16),Z2608,Z2608⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R Z5480 u91 91),Z1123,Z1123⟩,⟨Z1947,(R (R Z7032 u46 46) u110 110),Z1947,Z1947⟩,⟨(R u53 Z2819 53),Z7751,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4589 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1314,(R (R (R Z5765 u60 60) u109 109) u124 124),Z1314,Z1314⟩,⟨Z2151,(R Z7193 u16 16),Z2151,Z2151⟩,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z615 15),(R (R Z4864 u78 78) u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1505,(R Z6326 u16 16),Z1505,Z1505⟩,⟨Z2418,Z7389,Z2418,Z2418⟩,Z3413⟩,⟨⟨(R Z967 u91 91),(R (R Z5232 u60 60) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1700 65),(R (R Z6878 u46 46) u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z7510,Z2665,Z2665⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3886,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1155,(R (R Z5574 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1977,(R Z7073 u16 16),Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4752 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R (R Z5808 u60 60) u124 124),Z1338,Z1338⟩,⟨Z2189,Z7243,Z2189,Z2189⟩,Z3202⟩,⟨⟨(R u15 Z717 15),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1531,Z6630,Z1531,Z1531⟩,⟨(R u112 Z2498 112),(R Z7421 u16 16),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3489⟩,⟨⟨(R u68 Z1006 68),(R (R Z5300 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1762,(R Z6916 u64 64),Z1762,Z1762⟩,⟨(R u53 Z2724 53),(R Z7587 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),(R Z5317 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R Z6931 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R Z7626 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4047 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,(R (R Z5585 u60 60) u124 124),Z1163,Z1163⟩,⟨Z1998,(R (R Z7081 u16 16) u64 64),Z1998,Z1998⟩,⟨(R u57 Z2922 57),Z7803,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R Z4759 u78 78),Z440,Z440⟩,⟨Z1344,(R (R (R Z5825 u60 60) u109 109) u124 124),Z1344,Z1344⟩,⟨Z2207,Z7251,Z2207,Z2207⟩,(R Z3209 u110 110)⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6690 u46 46) u110 110),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z7427 u16 16),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),Z5381,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R Z6970 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R (R Z7669 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z270,Z4311,Z270,Z270⟩,⟨(R u32 Z1202 32),Z5701,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2027,(R Z7136 u64 64),Z2027,Z2027⟩,⟨(R u121 Z2942 121),(R Z7832 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z517,(R (R Z4801 u78 78) u91 91),Z517,Z517⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5869 u60 60) u120 120) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2236,(R Z7297 u16 16),Z2236,Z2236⟩,Z3258⟩,⟨⟨Z859,Z5113,Z859,Z859⟩,⟨Z1566,(R (R Z6760 u46 46) u110 110),Z1566,Z1566⟩,⟨Z2583,(R (R (R Z7449 u16 16) u46 46) u110 110),Z2583,Z2583⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R (R Z5423 u91 91) u109 109),Z1110,Z1110⟩,⟨(R u53 Z1885 53),Z7013,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),(R (R Z7719 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,Z4520,Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5731 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z7171 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1487,(R Z6236 u16 16),Z1487,Z1487⟩,⟨(R Z2318 u46 46),(R (R Z7349 u46 46) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3353⟩,⟨⟨Z914,(R Z5188 u120 120),Z914,Z914⟩,⟨(R (R u32 Z1628 32) u64 64),Z6831,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2623,(R Z7476 u16 16),Z2623,Z2623⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1128,Z1128⟩,⟨Z1957,Z7042,Z1957,Z1957⟩,⟨(R u117 Z2844 117),(R (R Z7763 u46 46) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4638 u60 60) u109 109) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1320,(R (R (R Z5783 u60 60) u120 120) u124 124),Z1320,Z1320⟩,⟨Z2171,(R (R Z7201 u16 16) u64 64),Z2171,Z2171⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4873 u60 60) u78 78) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1510,(R (R Z6346 u16 16) u64 64),Z1510,Z1510⟩,⟨(R u112 Z2433 112),(R Z7397 u64 64),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3427⟩,⟨⟨(R u4 Z978 4),Z5259,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R Z6886 u16 16),Z1729,Z1729⟩,⟨Z2678,(R Z7565 u64 64),Z2678,Z2678⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),Z5329,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1808,(R Z6937 u16 16),Z1808,Z1808⟩,⟨(R u117 Z2737 117),Z7633,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4178 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1175,Z5662,Z1175,Z1175⟩,⟨Z2010,Z7108,Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R Z7811 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z461,(R (R (R Z4765 u60 60) u78 78) u124 124),Z461,Z461⟩,⟨Z1349,(R (R Z5833 u109 109) u120 120),Z1349,Z1349⟩,⟨Z2221,(R (R Z7261 u46 46) u110 110),Z2221,Z2221⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z5063,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨(R u32 Z1554 32),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2507,(R Z7432 u16 16),Z2507,Z2507⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R (R Z5393 u109 109) u120 120),Z1090,Z1090⟩,⟨(R u68 Z1848 68),Z6982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R (R Z7683 u46 46) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4357 u60 60) u91 91) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1229 u96 96),(R (R Z5706 u60 60) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2033,Z7147,Z2033,Z2033⟩,⟨Z2946,Z7840,Z2946,Z2946⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1469,(R (R Z6014 u46 46) u110 110),Z1469,Z1469⟩,⟨Z2240,(R Z7302 u16 16),Z2240,Z2240⟩,Z3263⟩,⟨⟨Z882,(R (R Z5154 u60 60) u124 124),Z882,Z882⟩,⟨(R u15 Z1570 15),(R Z6782 u16 16),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2599,(R Z7455 u16 16),Z2599,Z2599⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3831,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1116,(R Z5455 u91 91),Z1116,Z1116⟩,⟨(R u117 Z1909 117),(R Z7021 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,(R (R Z7727 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z4554,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1299,Z1299⟩,⟨(R u121 Z2117 121),Z7179,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z4851 u78 78) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,(R (R Z6280 u46 46) u110 110),Z1498,Z1498⟩,⟨Z2401,(R (R Z7366 u46 46) u110 110),Z2401,Z2401⟩,Z3373⟩,⟨⟨Z935,(R (R Z5205 u60 60) u124 124),Z935,Z935⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z6852 u46 46) u110 110),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2645,(R (R (R Z7484 u16 16) u46 46) u110 110),Z2645,Z2645⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3879,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R (R Z5548 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1969,(R Z7053 u16 16),Z1969,Z1969⟩,⟨(R u117 Z2848 117),(R Z7767 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4697 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z5788,Z1328,Z1328⟩,⟨Z2182,Z7227,Z2182,Z2182⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z660,(R (R Z4881 u78 78) u109 109),Z660,Z660⟩,⟨(R u32 Z1514 32),(R (R Z6478 u46 46) u110 110),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u112 Z2485 112),(R Z7405 u16 16),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3455⟩,⟨⟨(R u4 Z986 4),(R Z5277 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1746,(R Z6900 u64 64),Z1746,Z1746⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7574 u46 46) u110 110),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),Z5338,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,(R Z6944 u16 16),Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z7641,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z237,Z4214,Z237,Z237⟩,⟨Z1179,(R (R Z5677 u60 60) u124 124),Z1179,Z1179⟩,⟨Z2016,Z7118,Z2016,Z2016⟩,⟨(R u121 Z2933 121),(R Z7816 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z476,(R Z4782 u78 78),Z476,Z476⟩,⟨Z1364,(R (R Z5854 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2225,(R Z7282 u64 64),Z2225,Z2225⟩,Z3243⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5071,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1558 32),(R (R Z6727 u46 46) u110 110),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7438 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3791,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,Z5407,Z1100,Z1100⟩,⟨(R u68 Z1857 68),Z6989,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z7694,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z304,Z4386,Z304,Z304⟩,⟨(R (R Z1233 u96 96) u120 120),Z5715,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u112 Z2061 112),(R (R Z7154 u46 46) u110 110),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2954 57),(R (R Z7844 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,(R (R Z6086 u46 46) u110 110),Z1473,Z1473⟩,⟨(R Z2266 u60 60),(R (R Z7306 u16 16) u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3327⟩,⟨⟨Z897,(R (R Z5162 u60 60) u124 124),Z897,Z897⟩,⟨Z1594,(R Z6790 u16 16),Z1594,Z1594⟩,⟨Z2605,(R (R Z7460 u16 16) u64 64),Z2605,Z2605⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3840,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1120,(R Z5472 u91 91),Z1120,Z1120⟩,⟨Z1928,Z7028,Z1928,Z1928⟩,⟨(R u53 Z2810 53),(R Z7732 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4578 u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,(R Z5757 u120 120),Z1310,Z1310⟩,⟨(R Z2131 u109 109),(R Z7190 u16 16),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u15 Z602 15),(R Z4858 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u32 Z1502 32),(R Z6312 u16 16),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2415,(R (R Z7384 u46 46) u110 110),Z2415,Z2415⟩,Z3380⟩,⟨⟨Z956,(R (R Z5214 u91 91) u109 109),Z956,Z956⟩,⟨(R u65 Z1692 65),(R Z6873 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z7501,Z2659,Z2659⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R (R (R Z5563 u60 60) u109 109) u124 124),Z1151,Z1151⟩,⟨(R Z1974 u110 110),(R Z7070 u16 16),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2880 u64 64),(R Z7786 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4722 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R Z5794 u109 109),Z1335,Z1335⟩,⟨Z2186,Z7239,Z2186,Z2186⟩,(R Z3183 u46 46)⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4892 u78 78),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1518,(R (R Z6588 u46 46) u110 110),Z1518,Z1518⟩,⟨(R u112 Z2489 112),(R Z7412 u16 16),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3462⟩,⟨⟨(R u68 Z999 68),(R (R Z5288 u109 109) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1755,Z6910,Z1755,Z1755⟩,⟨(R (R Z2718 u120 120) u124 124),Z7582,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),Z5363,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R Z6958 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z7651 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z249,(R (R Z4302 u60 60) u124 124),Z249,Z249⟩,⟨(R u32 Z1184 32),(R Z5686 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2023,Z7126,Z2023,Z2023⟩,⟨(R u121 Z2938 121),(R Z7822 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4791 u78 78) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1418 u60 60),(R (R Z5861 u60 60) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2232,(R Z7291 u64 64),Z2232,Z2232⟩,Z3247⟩,⟨⟨(R u65 Z840 65),Z5087,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1562 32),Z6740,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2573,(R (R Z7443 u16 16) u64 64),Z2573,Z2573⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1104,(R (R Z5415 u60 60) u124 124),Z1104,Z1104⟩,⟨(R u68 Z1864 68),(R Z7000 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),Z7712,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4482 u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z5722 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),Z7164,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2978 121),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4841 u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,Z6172,Z1479,Z1479⟩,⟨(R u112 Z2279 112),(R (R Z7339 u46 46) u110 110),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3339⟩,⟨⟨Z905,(R Z5171 u109 109),Z905,Z905⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6819,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2609,(R Z7468 u16 16),Z2609,Z2609⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),Z1124,Z1124⟩,⟨(R Z1948 u46 46),(R (R (R Z7033 u46 46) u64 64) u110 110),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),(R (R Z7755 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4590 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,(R (R Z5776 u60 60) u124 124),Z1315,Z1315⟩,⟨(R Z2157 u46 46),(R Z7196 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4865 u60 60) u78 78) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1506,(R (R (R Z6334 u16 16) u46 46) u110 110),Z1506,Z1506⟩,⟨(R u15 Z2419 15),(R (R Z7392 u46 46) u110 110),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3417⟩,⟨⟨(R Z968 u91 91),Z5233,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u65 Z1703 65),(R (R Z6879 u46 46) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,Z7514,Z2666,Z2666⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z3994 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1157,(R (R Z5578 u60 60) u124 124),Z1157,Z1157⟩,⟨Z1982,(R Z7076 u16 16),Z1982,Z1982⟩,⟨(R u57 Z2917 57),(R Z7795 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4754 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1339,Z1339⟩,⟨Z2194,(R (R Z7244 u46 46) u110 110),Z2194,Z2194⟩,(R Z3205 u110 110)⟩,⟨⟨(R u15 Z718 15),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1533,(R (R Z6638 u46 46) u110 110),Z1533,Z1533⟩,⟨(R u112 Z2499 112),(R Z7423 u16 16),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3491⟩,⟨⟨(R u68 Z1008 68),(R (R Z5304 u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1763,(R Z6917 u16 16),Z1763,Z1763⟩,⟨(R u53 Z2725 53),(R (R Z7593 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28739 ok28739)
