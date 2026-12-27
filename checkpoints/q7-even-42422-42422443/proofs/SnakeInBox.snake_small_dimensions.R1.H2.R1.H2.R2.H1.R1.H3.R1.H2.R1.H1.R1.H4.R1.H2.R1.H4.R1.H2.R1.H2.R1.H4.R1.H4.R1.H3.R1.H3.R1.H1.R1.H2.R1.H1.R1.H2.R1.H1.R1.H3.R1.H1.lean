import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s23370 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 123157382692916) (lf 3825541157) (lf 3825541157)) (node (lf 5302214727) (lf 1144046259230605370) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 14765457464) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 17046945797) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 138549069316140) (lf 3691421747) (lf 3691421747)) (node (lf 5839151127) (lf 1022420479572934678) (lf 5839151127) (lf 5839151127)) (lf 2039929)) (node (node (lf 3422773267) (lf 126452763508790) (lf 3422773267) (lf 3422773267)) (node (lf 9224218816401005428890) (lf 1117024659587399792) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709823778976) (lf 7231790286609372577804) (lf 123709823778976) (lf 123709823778976)) (lf 3195157)) (node (node (lf 10805829787) (lf 1117018059967332359) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489772093574) (lf 8412553066105004310580) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803273) (lf 7305658333195195957270) (lf 136905372803273) (lf 136905372803273)) (lf 3227975))) (node (node (node (lf 1335435) (lf 1294471) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 17047175226) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412361) (lf 139652338729044) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 14765719640) (lf 811059) (lf 811059))) (node (node (lf 9887652990688889487364) (lf 136348368306220) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 10603888694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 16845668388) (lf 1777753) (lf 1777753)) (lf 1121531563521802424)) (node (node (lf 83572884127876) (lf 1035930177802911802) (lf 83572884127876) (lf 83572884127876)) (node (lf 2089119) (lf 102258474139692) (lf 2089119) (lf 2089119)) (node (lf 130307766132901) (lf 114358605185036) (lf 130307766132901) (lf 130307766132901)) (lf 3244321)) (node (node (lf 10805829785) (lf 139654620708869) (lf 10805829785) (lf 10805829785)) (node (lf 14027399365) (lf 8486529193584326639668) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 91270202834976) (lf 1941731) (lf 1941731)) (lf 3490133))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 131955757547606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353741) (lf 139654083772506) (lf 132506252353741) (lf 132506252353741)) (lf 1859763)) (node (node (lf 6420178585566483398790) (lf 95666572050478) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 1080977170870698062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930329) (lf 1022420481854636088) (lf 136904298930329) (lf 136904298930329)) (lf 14020088513050675347516)) (node (node (lf 1677910037) (lf 1026933973664432206) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 1135032458745249836) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 96766553096206) (lf 135805189808295) (lf 135805189808295)) (lf 3457327)) (node (node (lf 11476983971) (lf 15033679968) (lf 11476983971) (lf 11476983971)) (node (lf 13893197963) (lf 17046339638) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 96768029491236) (lf 8389533805) (lf 8389533805)) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 102265185058821) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781442908838841073806) (lf 138553901154406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1144050660901060720) (lf 14430134419) (lf 14430134419)) (lf 16980549861)) (node (node (lf 10805715087) (lf 1026919680013271092) (lf 10805715087) (lf 10805715087)) (node (lf 66524279119913) (lf 131951999451226) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510272591) (lf 15235416144) (lf 6510272591) (lf 6510272591)) (lf 3383707)) (node (node (lf 14563877013) (lf 1117010363385823239) (lf 14563877013) (lf 14563877013)) (node (lf 918844288368394372) (lf 8412553062806469427246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738601) (lf 6936723450620822208532) (lf 66527500738601) (lf 66527500738601)) (lf 3277113)) (node (node (lf 56628540203047) (lf 15435874348) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960662733) (lf 1144026468021010490) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 103365233573926) (lf 7584211047) (lf 7584211047)) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 138550545711156) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967751) (lf 1144039663368699980) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510795824) (lf 118759872987196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5033287691) (lf 98964972404780) (lf 5033287691) (lf 5033287691)) (node (lf 3691405331) (lf 95668115505198) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748119) (lf 16845553686) (lf 119311441748119) (lf 119311441748119)) (lf 13872496543863466164280)) (node (node (lf 14161191059) (lf 17046093829) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860077) (lf 139654621020280) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 6493974566855176880140) (lf 843875) (lf 843875)) (lf 3326229)) (node (node (lf 87421577519247) (lf 139653278638180) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973286983) (lf 918833285667848244) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 8560117995003019984918) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440973))) (node (node (node (lf 1597603) (lf 12080021509) (lf 1597603) (lf 1597603)) (node (lf 837765199679471754) (lf 125358016593996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843418185) (lf 139653412601940) (lf 62127843418185) (lf 62127843418185)) (lf 2056437)) (node (node (lf 79174300680324) (lf 810743593928343557) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740197) (lf 136350046027830) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 1022435873809694758) (lf 53332287332425) (lf 53332287332425)) (lf 2056315)) (node (node (lf 1237015) (lf 1135009369605242938) (lf 1237015) (lf 1237015)) (node (lf 1548473) (lf 102260621656108) (lf 1548473) (lf 1548473)) (node (lf 9003074085041039229124) (lf 7305586271203111387150) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173)) (node (node (lf 15100813471) (lf 139654889250940) (lf 15100813471) (lf 15100813471)) (node (lf 15638077641) (lf 8855473082258443518004) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 990893083829141536) (lf 1958115) (lf 1958115)) (lf 3227993))) (node (node (node (lf 1368199) (lf 16644087928) (lf 1368199) (lf 1368199)) (node (lf 11142328842871013457958) (lf 15435874394) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132506252353681) (lf 1144052858850607200) (lf 132506252353681) (lf 132506252353681)) (lf 8121131109)) (node (node (lf 1187857) (lf 1116988374160179246) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 123155906297940) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117012018962432152) (lf 15235219512) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1139548161054703804)) (node (node (lf 2214797333) (lf 117653516222469) (lf 2214797333) (lf 2214797333)) (node (lf 14161600707) (lf 139654620708908) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 108861181181966) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873)) (node (node (lf 55528894308389) (lf 16644292728) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 139652338729014) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 7674728330355460833316) (lf 7315693645) (lf 7315693645)) (lf 3457381))) (node (node (node (lf 1646727) (lf 113260301500421) (lf 1646727) (lf 1646727)) (node (lf 62125695688745) (lf 17047617648) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 1130494775464869902) (lf 46734814781461) (lf 46734814781461)) (lf 8121147495)) (node (node (lf 11879456909) (lf 1116991672560844852) (lf 11879456909) (lf 11879456909)) (node (lf 11511308765289616048152) (lf 1026943870946803808) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 15235481688) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 7969822190145161576596) (lf 125351037190149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1026932878649892996) (lf 8486430111093989425198) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751488355205353373736) (lf 101165002326036) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440955)) (node (node (lf 127005338443943) (lf 98967723868206) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629901) (lf 139650459664442) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 101166881374256) (lf 7449927727) (lf 7449927727)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 2080822) (lf 15637749927) (lf 15637749927)) (node (lf 936862535504150670) (lf 139651801841742) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1085498367919587536) (lf 108864805060676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476770955) (lf 113254932512773) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 1135002774213197870) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 15235022880) (lf 118211661586583) (lf 118211661586583)) (lf 136905775456473)) (node (node (lf 12013756563) (lf 918836583665713157) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021045) (lf 918829986595848236) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 6936723446222775697420) (lf 1892579) (lf 1892579)) (lf 3277079)) (node (node (lf 720663361889681550) (lf 1117019160485757030) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7047028805) (lf 1144027567130001460) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 14765178902) (lf 893027) (lf 893027)) (lf 3211601))) (node (node (node (lf 303109) (lf 12482723845) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 737364) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298454544) (lf 139652338761814) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2056439)) (node (node (lf 9961448974183116652550) (lf 95666571755566) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447589) (lf 1026922980225876026) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048137830297584074776) (lf 1022420481317765168) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2072827)) (node (node (lf 10256777044238889312262) (lf 112155823800325) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1515681) (lf 1035940071326973996) (lf 1515681) (lf 1515681)) (node (lf 9003074083391570215076) (lf 7674566188674247294990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375405)) (node (node (lf 1335331) (lf 12080889908) (lf 1335331) (lf 1335331)) (node (lf 6107537483) (lf 102260219002934) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 107762877497376) (lf 1859787) (lf 1859787)) (lf 3440987))) (node (node (node (lf 204807) (lf 2080903) (lf 204807) (lf 204807)) (node (lf 97318524510351) (lf 131956428636256) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609906933904) (lf 1144046262049177700) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8389566549)) (node (node (lf 5435957263) (lf 139649654775854) (lf 5435957263) (lf 5435957263)) (node (lf 11437512781245968695318) (lf 136350046027860) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103322218701) (lf 12617277500) (lf 139103322218701) (lf 139103322218701)) (lf 140204511772910)) (node (node (lf 5972959257) (lf 125351037140999) (lf 5972959257) (lf 5972959257)) (node (lf 55531042054213) (lf 1144013273075974190) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 127552879132686) (lf 57731273498697) (lf 57731273498697)) (lf 3473717)) (node (node (lf 810740302977712260) (lf 12080021548) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12249124497688531386380) (lf 1080989262411497526) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315497005) (lf 14765293604) (lf 7315497005) (lf 7315497005)) (lf 3408231))) (node (node (node (lf 1646725) (lf 126454441500774) (lf 1646725) (lf 1646725)) (node (lf 11879702697) (lf 98966650126380) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486623764) (lf 16845488142) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7986798647)) (node (node (lf 14027202705) (lf 139650057412660) (lf 14027202705) (lf 14027202705)) (node (lf 16711622825) (lf 139653010407520) (lf 16711622825) (lf 16711622825)) (node (lf 53332287299617) (lf 2056412) (lf 53332287299617) (lf 53332287299617)) (lf 3244301)) (node (node (lf 1270046982567772170) (lf 17046388741) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 98531217785703672605851654) (lf 1144040760867078190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 108861583835156) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)) (node (node (lf 1035920284480454790) (lf 125356003328046) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132620) (lf 1144031965579231290) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194319) (lf 108863462883376) (lf 16175194319) (lf 16175194319)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 9060057093) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 123157785346106) (lf 12416589993) (lf 12416589993)) (node (lf 1071970524325265550) (lf 1144039663502917710) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367650955440) (lf 127556637229126) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13624270987) (lf 126452763508780) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 1026919681690992692) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068054) (lf 1022420480512458788) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 136905641107641)) (node (node (lf 10182981044251920580612) (lf 963872580610506759) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1532063) (lf 927840484519739436) (lf 1532063) (lf 1532063)) (node (lf 57731139018789) (lf 103363488743436) (lf 57731139018789) (lf 57731139018789)) (lf 3195163)) (node (node (lf 158336117121048) (lf 139653412601863) (lf 158336117121048) (lf 158336117121048)) (node (lf 13490512069) (lf 9298122882434240004148) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 103364428267546) (lf 811051) (lf 811051)) (lf 3375445))) (node (node (node (lf 1351813) (lf 1089620) (lf 1351813) (lf 1351813)) (node (lf 90671650296583557193433100) (lf 16643981396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132506252353743) (lf 1144052858179518550) (lf 132506252353743) (lf 132506252353743)) (lf 2056419)) (node (node (lf 113810124972175) (lf 95663149137925) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025301) (lf 1135009371282964538) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 11811971120) (lf 123709622509721) (lf 123709622509721)) (lf 1711436586065756268)) (node (node (lf 711652314142883974) (lf 139651667558405) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416589985) (lf 126450682986540) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798886) (lf 7305658328797149446158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522861)) (node (node (lf 87650737709102135901454371) (lf 13825720398) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13893214411) (lf 139651667558454) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 14765260832) (lf 1663147) (lf 1663147)) (lf 3162463))) (node (node (node (lf 204817) (lf 98966650126341) (lf 204817) (lf 204817)) (node (lf 11879702671) (lf 136354743648356) (lf 11879702671) (lf 11879702671)) (node (lf 5704933443) (lf 9298240003512342544486) (lf 5704933443) (lf 5704933443)) (lf 7852433461)) (node (node (lf 3288604689) (lf 927840484519739397) (lf 3288604689) (lf 3288604689)) (node (lf 31339772813337) (lf 1080981568917209174) (lf 31339772813337) (lf 31339772813337)) (node (lf 16913244364) (lf 16845930564) (lf 16913244364) (lf 16913244364)) (lf 3416479)) (node (node (lf 12416393367) (lf 136347495596039) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115941660810297348) (lf 1135002771930923054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 6789122476433113088020) (lf 66527500754985) (lf 66527500754985)) (lf 3424567)) (node (node (lf 1026919682362613892) (lf 688172) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724082829) (lf 1135039055815114806) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 6936804525309719674918) (lf 16980484325) (lf 16980484325)) (lf 3228009))) (node (node (node (lf 1384601) (lf 136350046150776) (lf 1384601) (lf 1384601)) (node (lf 16174686377) (lf 123155906297900) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 16845537300) (lf 1761367) (lf 1761367)) (lf 16712130775)) (node (node (lf 1812111379) (lf 113254932594693) (lf 1812111379) (lf 1812111379)) (node (lf 11585104750433446281258) (lf 139653278842980) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709890896033) (lf 6493893502061884063756) (lf 123709890896033) (lf 123709890896033)) (lf 3244303)) (node (node (lf 102265185853578) (lf 1035953267547095140) (lf 102265185853578) (lf 102265185853578)) (node (lf 127008023109831) (lf 837768490630168628) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388489) (lf 84672461881366) (lf 132506789388489) (lf 132506789388489)) (lf 3260741)) (node (node (lf 3288670247) (lf 102266661453876) (lf 3288670247) (lf 3288670247)) (node (lf 5436465223) (lf 9298185936127558189114) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 14765391920) (lf 16040911023) (lf 16040911023)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 125356405981236) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 1144050657277182010) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129454063665) (lf 107764756545596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1006739467) (lf 17046945925) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 17046945836) (lf 3959857203) (lf 3959857203)) (node (lf 5839052823) (lf 1130512368188047382) (lf 5839052823) (lf 5839052823)) (lf 66528440295513)) (node (node (lf 10134659219) (lf 131950321729590) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1135039058096914544) (lf 1548349) (lf 1548349)) (node (lf 123709555343520) (lf 81373255860236) (lf 123709555343520) (lf 123709555343520)) (lf 3227925)) (node (node (lf 88521357582479) (lf 1135032459349426276) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 9297996781644673400884) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 6789194535126662774806) (lf 136905372803241) (lf 136905372803241)) (lf 3260743))) (node (node (node (lf 1597579) (lf 360453) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 113263388508236) (lf 3959791659) (lf 3959791659)) (node (lf 62127843434569) (lf 17046388820) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 15571058792) (lf 679987) (lf 679987))) (node (node (lf 9887797105876965343236) (lf 138547391594540) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025198314593337364) (lf 117658348077110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 1022420480646676518) (lf 53332287348821) (lf 53332287348821)) (lf 9187586568371679461560)) (node (node (lf 810731505810817156) (lf 1080966174076698682) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550791327) (lf 112155286749228) (lf 12550791327) (lf 12550791327)) (node (lf 134705812644037) (lf 14765096972) (lf 134705812644037) (lf 134705812644037)) (lf 3277089)) (node (node (lf 123705863954585) (lf 139654620815480) (lf 123705863954585) (lf 123705863954585)) (node (lf 14564270277) (lf 8855464075059188760628) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 7674638256163890004000) (lf 2056429) (lf 2056429)) (lf 3539285))) (node (node (node (lf 581639) (lf 15301640197) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 17047404630) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 139654889177178) (lf 123709085556881) (lf 123709085556881)) (lf 9224480056518695862450)) (node (node (lf 7600770206283894702214) (lf 1026916381478387758) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002839869819446395028) (lf 1117005967889727566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 1130512370469748792) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104664395965)) (node (node (lf 2214797335) (lf 139651801792517) (lf 2214797335) (lf 2214797335)) (node (lf 13624713411) (lf 139653278367788) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 101164599672846) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522863)) (node (node (lf 12013854883) (lf 15302115428) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 117653784674358) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 6936804524210208047140) (lf 7584194637) (lf 7584194637)) (lf 3375461))) (node (node (node (lf 1106053) (lf 102265185673274) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 17047535718) (lf 1450033) (lf 1450033)) (node (lf 117661905731730) (lf 1144052859924349040) (lf 117661905731730) (lf 117661905731730)) (lf 16980549813)) (node (node (lf 11879456911) (lf 1026919677798285319) (lf 11879456911) (lf 11879456911)) (node (lf 11511025036863824265240) (lf 136350046027866) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107619407) (lf 16846028880) (lf 6107619407) (lf 6107619407)) (lf 3178761)) (node (node (lf 12416458905) (lf 139652338728965) (lf 12416458905) (lf 12416458905)) (node (lf 8412634141899923931268) (lf 8855274920576303972398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 7305658332095684329492) (lf 66528037642313) (lf 66528037642313)) (lf 3309881)) (node (node (lf 88858040197222780681601030) (lf 16107044908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301325) (lf 7896134307331279798330) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 114360350015526) (lf 7584211023) (lf 7584211023)) (lf 3506539)))) (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 17047126068) (lf 11342766245) (lf 11342766245)) (node (lf 114912858267791) (lf 9298194953222417596492) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074417) (lf 14765490236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2885902347) (lf 8925921324) (lf 2885902347) (lf 2885902347)) (node (lf 92484965266054652776169490) (lf 1008901984646594606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804250415303) (lf 1022420479841370138) (lf 135804250415303) (lf 135804250415303)) (lf 13872496543863466033208)) (node (node (lf 10403111059) (lf 17046741046) (lf 10403111059) (lf 10403111059)) (node (lf 68723570810925) (lf 139654889455740) (lf 68723570810925) (lf 68723570810925)) (node (lf 811075) (lf 7674566187574735667212) (lf 811075) (lf 811075)) (lf 3162391)) (node (node (lf 10671579287) (lf 139653278654564) (lf 10671579287) (lf 10671579287)) (node (lf 7047028807) (lf 918833286070501428) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 101165136543766) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 12080685108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 131955086458956) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 139654083772500) (lf 62128917192781) (lf 62128917192781)) (lf 2007267)) (node (node (lf 918813498284261508) (lf 810743599364210734) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 138549069316150) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769429) (lf 11140882470) (lf 66526963769429) (lf 66526963769429)) (lf 1024123)) (node (node (lf 10256632912558071889926) (lf 139650459451397) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548465) (lf 1026922976333217836) (lf 1548465) (lf 1548465)) (node (lf 9003074085041039229092) (lf 82472901722126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309861)) (node (node (lf 15100813465) (lf 139654889267324) (lf 15100813465) (lf 15100813465)) (node (lf 15638143177) (lf 1144040761269731380) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 101165807632416) (lf 2056431) (lf 2056431)) (lf 3277145))) (node (node (node (lf 1630343) (lf 2080773) (lf 1630343) (lf 1630343)) (node (lf 11142328842320922066958) (lf 16107044954) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8855446076609906966728) (lf 9298194966416557129828) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8121131093)) (node (node (lf 1140973581) (lf 1135002772535476270) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796951) (lf 125354929586260) (lf 31339772796951) (lf 31339772796951)) (node (lf 9150593986187843141784) (lf 16845832248) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1139548161054572732)) (node (node (lf 3825410069) (lf 117653516222471) (lf 3825410069) (lf 3825410069)) (node (lf 1613893) (lf 139654889177132) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 114358739402766) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 55528894341157) (lf 16912728188) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162573) (lf 17046388790) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 990899681167441956) (lf 7315693613) (lf 7315693613)) (lf 3506533))) (node (node (node (lf 1187973) (lf 117658348077061) (lf 1187973) (lf 1187973)) (node (lf 11215841098488869093392) (lf 17047683192) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 1022420479036063758) (lf 48933972254741) (lf 48933972254741)) (lf 8121147479)) (node (node (lf 14026940557) (lf 1116991671687872519) (lf 14026940557) (lf 14026940557)) (node (lf 12416622761) (lf 1035951070201561184) (lf 12416622761) (lf 12416622761)) (node (lf 6510288977) (lf 16846094424) (lf 6510288977) (lf 6510288977)) (lf 3293449)) (node (node (lf 1269787) (lf 126452897726554) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 139649654358062) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 103364025614356) (lf 132506789404901) (lf 132506789404901)) (lf 3473723)) (node (node (lf 127005338427555) (lf 102266258800686) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 963872580879171642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 103365904662576) (lf 7449731119) (lf 7449731119)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 113262180548666) (lf 11879653541) (lf 11879653541)) (node (lf 8781587041621250719886) (lf 1144031966921408590) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1085498367919587504) (lf 114362363281476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13624254603) (lf 6040158213) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 837768497341087796) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 16845635616) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369)) (node (node (lf 14161240211) (lf 927843783054671877) (lf 14161240211) (lf 14161240211)) (node (lf 16980091061) (lf 95663149137964) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 7231916387398939181068) (lf 1859779) (lf 1859779)) (lf 3293463)) (node (node (lf 1318945) (lf 1135033558861054054) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 8412679166894570913844) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 127553416003606) (lf 892971) (lf 892971)) (lf 3244369))) (node (node (node (lf 565253) (lf 12483338298) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 15033172052) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461164236816) (lf 1144037465016500310) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023651)) (node (node (lf 9961593089371192508422) (lf 837765192095219717) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447573) (lf 1035930179480633402) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048137830297449857048) (lf 1130512369932877872) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2089211)) (node (node (lf 118207768879251) (lf 112156226453509) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450145) (lf 139651667558444) (lf 1450145) (lf 1450145)) (node (lf 1892455) (lf 990879888481452046) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 2617548835) (lf 1294390) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 102260621656118) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 990900780410650656) (lf 1859755) (lf 1859755)) (lf 3473755))) (node (node (node (lf 335879) (lf 10604306476) (lf 335879) (lf 335879)) (node (lf 11879702695) (lf 17047486560) (lf 11879702695) (lf 11879702695)) (node (lf 8855446076609772716176) (lf 9298276031209849946212) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389566517)) (node (node (lf 2214731789) (lf 98964972421172) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 138549069316180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 138553499295948) (lf 15235252284) (lf 138553499295948) (lf 138553499295948)) (lf 3162371)) (node (node (lf 5973155865) (lf 126452897726548) (lf 5973155865) (lf 5973155865)) (node (lf 55531042086981) (lf 927837185984872494) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 5903633724897170210836) (lf 66528037642343) (lf 66528037642343)) (lf 3506485)) (node (node (lf 1026913085091496068) (lf 442412) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124496039062568972) (lf 1135032458745249846) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177957) (lf 6789194543922755797030) (lf 16175177957) (lf 16175177957)) (lf 3424615))) (node (node (node (lf 1253521) (lf 131951999451141) (lf 1253521) (lf 1253521)) (node (lf 11879702673) (lf 102265185058860) (lf 11879702673) (lf 11879702673)) (node (lf 102762974708232082422267924) (lf 1022407285298987028) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986667575)) (node (node (lf 7674638256168252850316) (lf 102258474139653) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 1035953269224816740) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401054597152) (lf 15571116136) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260685)) (node (node (lf 1270064574753816586) (lf 17046388743) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 98531217821732469624815622) (lf 1144046258425298990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 114359142055956) (lf 136904835915977) (lf 136904835915977)) (lf 3178821)) (node (node (lf 1035923583082487942) (lf 138550143057966) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854107422429315212) (lf 139650459713594) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 990906279042613296) (lf 16175194287) (lf 16175194287)) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 8926167047) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 125356808634426) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 1144040763014561870) (lf 1712209) (lf 1712209)) (node (lf 1085497268139327664) (lf 118761215164496) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476885643) (lf 131948911886341) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 1135006072748081204) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 1130506871569350692) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136904835801273)) (node (node (lf 83418980840614172431630340) (lf 102260621656069) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2089147) (lf 98961684070444) (lf 2089147) (lf 2089147)) (node (lf 107598678076773038304280644) (lf 7674728317161321299980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244315)) (node (node (lf 158336117121040) (lf 139653412872294) (lf 158336117121040) (lf 158336117121040)) (node (lf 14027399367) (lf 1135006070466101300) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 114359544709146) (lf 614443) (lf 614443)) (lf 3391829))) (node (node (node (lf 1613957) (lf 14362402902) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 2080852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573265) (lf 139653009899610) (lf 123709085573265) (lf 123709085573265)) (lf 2056403)) (node (node (lf 113811198713999) (lf 95666572001326) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322458773) (lf 139650460270650) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043081) (lf 15235153968) (lf 136903762043081) (lf 136903762043081)) (lf 14020088513050675347516)) (node (node (lf 7895918115861830975622) (lf 139651668025420) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366442483872) (lf 17046339628) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563297027211302) (lf 91268994875406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359023)) (node (node (lf 11208532131) (lf 1294420) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 1026933971449659446) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 127554087092256) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3318163))) (node (node (node (lf 335889) (lf 98966650806324) (lf 335889) (lf 335889)) (node (lf 131403519221903) (lf 138553766936676) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 1144046262183395430) (lf 5704933395) (lf 5704933395)) (lf 16980582645)) (node (node (lf 5436088337) (lf 927840488210939956) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136309) (lf 1117010365936238678) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553499295948) (lf 15235334214) (lf 138553499295948) (lf 138553499295948)) (lf 3482023)) (node (node (lf 14563877015) (lf 17046339589) (lf 14563877015) (lf 14563877015)) (node (lf 97926681115943860034904068) (lf 139649654112302) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 990879888884105236) (lf 66528037642341) (lf 66528037642341)) (lf 3473719)) (node (node (lf 1368103) (lf 14362001452) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 139654083772470) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 8560118003799113007142) (lf 15906676941) (lf 15906676941)) (lf 3309929))) (node (node (node (lf 1646745) (lf 138549069316101) (lf 1646745) (lf 1646745)) (node (lf 16174686353) (lf 125354929586220) (lf 16174686353) (lf 16174686353)) (node (lf 5973401671) (lf 1022408384944848918) (lf 5973401671) (lf 5973401671)) (lf 17114783975)) (node (node (lf 3422724115) (lf 5637586949) (lf 3422724115) (lf 3422724115)) (node (lf 11585104749883086422042) (lf 1117019162029260902) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622460577) (lf 78074720927756) (lf 123709622460577) (lf 123709622460577)) (lf 3260687)) (node (node (lf 102264984453258) (lf 1080989263820882020) (lf 102264984453258) (lf 102264984453258)) (node (lf 7896134315035445444742) (lf 918833285130797108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388457) (lf 6789122477532624715798) (lf 132506789388457) (lf 132506789388457)) (lf 3293509)) (node (node (lf 3825541159) (lf 113261777895476) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 1144039662160740410) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 127555160834096) (lf 17114718415) (lf 17114718415)) (lf 3375481))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 3825606697) (lf 126455917625396) (lf 3825606697) (lf 3825606697)) (node (lf 5302181903) (lf 1144052856300470330) (lf 5302181903) (lf 5302181903)) (node (lf 13577312605488510992464) (lf 108864268189756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812045835) (lf 95660598984709) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 95668115259438) (lf 3959873587) (lf 3959873587)) (node (lf 7986667543) (lf 138003474464790) (lf 7986667543) (lf 7986667543)) (lf 66527500640313)) (node (node (lf 10403094675) (lf 136348368306230) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504365) (lf 139654084149360) (lf 33539064504365) (lf 33539064504365)) (node (lf 1013430876934635680) (lf 82472767504396) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277077)) (node (node (lf 10805829783) (lf 1135032459483644004) (lf 10805829783) (lf 10805829783)) (node (lf 4899528773) (lf 1144016572013559860) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 96767089967126) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342663))) (node (node (node (lf 1335443) (lf 1089580) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 117661435084876) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192783) (lf 139653009899604) (lf 62128917192783) (lf 62128917192783)) (lf 111830139851395718072385586)) (node (node (lf 81000834017446539126980612) (lf 17046011909) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568007182266614972436) (lf 10603937846) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882133) (lf 1022425978204897318) (lf 66526426882133) (lf 66526426882133)) (lf 1121531562716496056)) (node (node (lf 98966046916740) (lf 1116994970222804997) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114194079) (lf 17046093868) (lf 17114194079) (lf 17114194079)) (node (lf 128108474179749) (lf 127552744914956) (lf 128108474179749) (lf 128108474179749)) (lf 3326241)) (node (node (lf 10805829777) (lf 139654620708871) (lf 10805829777) (lf 10805829777)) (node (lf 15638012101) (lf 9298185932829023305780) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 990888685782564896) (lf 1941707) (lf 1941707)) (lf 3424599))) (node (node (node (lf 1171591) (lf 15435874309) (lf 1171591) (lf 1171591)) (node (lf 26941189349415) (lf 15033172058) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178579089) (lf 1144039664710877280) (lf 132505178579089) (lf 132505178579089)) (lf 2007157)) (node (node (lf 7600842263877932630150) (lf 1035923580733145134) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 1135020366399242318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 138003474743352) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139104127525053)) (node (node (lf 3825410071) (lf 139651801792519) (lf 3825410071) (lf 3825410071)) (node (lf 14161584323) (lf 139653412601900) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 103363622961166) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178801)) (node (node (lf 8338730055520019054755) (lf 15436333158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 1080981565829988406) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 7231970443788607258660) (lf 7584194605) (lf 7584194605)) (lf 3391845))) (node (node (node (lf 1253511) (lf 102265185058823) (lf 1253511) (lf 1253511)) (node (lf 26941189365777) (lf 136355548954736) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972369477) (lf 16845471756) (lf 48933972369477) (lf 48933972369477)) (lf 16443547829)) (node (node (lf 14026940559) (lf 1035926879268028468) (lf 14026940559) (lf 14026940559)) (node (lf 94300641405253634983526424) (lf 138549069316186) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 192420978049102) (lf 120960775381080) (lf 192420978049102) (lf 192420978049102)) (lf 3211529)) (node (node (lf 14563942553) (lf 139652338728967) (lf 14563942553) (lf 14563942553)) (node (lf 1026930679425286276) (lf 9297996778346138517550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642281) (lf 96766955749396) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 88859811084653856798556166) (lf 16912449580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1144027567532654650) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 14765309990) (lf 7584210991) (lf 7584210991)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 737334) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967695) (lf 1144040762880344140) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057856689) (lf 127555966140476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9597722763) (lf 102258474057733) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 1080959578684653614) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1022420480244023328) (lf 119311441649815) (lf 119311441649815)) (lf 113643491687329514818043960)) (node (node (lf 12013723795) (lf 17046093831) (lf 12013723795) (lf 12013723795)) (node (lf 12685107381) (lf 810743593928343596) (lf 12685107381) (lf 12685107381)) (node (lf 811043) (lf 87970325725196) (lf 811043) (lf 811043)) (lf 3211543)) (node (node (lf 10671579279) (lf 1080990363332509798) (lf 10671579279) (lf 10671579279)) (node (lf 5436416069) (lf 8486421107193269551156) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579047833768) (lf 103364159832086) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490125))) (node (node (node (lf 106501) (lf 12080701492) (lf 106501) (lf 106501)) (node (lf 24741897609229) (lf 17047322700) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 139654889177172) (lf 62128917192777) (lf 62128917192777)) (lf 2007251)) (node (node (lf 112159850864772) (lf 95661135872005) (lf 112159850864772) (lf 112159850864772)) (node (lf 103915996995749) (lf 102265185321018) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426865689) (lf 15235072038) (lf 66526426865689) (lf 66526426865689)) (lf 1007707)) (node (node (lf 10256777027746147745798) (lf 139650460065850) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548449) (lf 1135009369000722476) (lf 1548449) (lf 1548449)) (node (lf 8707908163813707907236) (lf 84671925010446) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227943)) (node (node (lf 15100813457) (lf 1294380) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1144046258827952180) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 103364830920736) (lf 1958091) (lf 1958091)) (lf 3342681))) (node (node (node (lf 57349) (lf 2080901) (lf 57349) (lf 57349)) (node (lf 97318524510375) (lf 2080858) (lf 97318524510375) (lf 97318524510375)) (node (lf 8265082710607389065360) (lf 1144040764490956900) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121131061)) (node (node (lf 2214731791) (lf 139649654046725) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 126454441230420) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454455960) (lf 1022425979681292348) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1139548160517701820)) (node (node (lf 5972893717) (lf 6040485893) (lf 5972893717) (lf 5972893717)) (node (lf 55531042021443) (lf 6862999539014284247086) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243941) (lf 118756785979406) (lf 62129454243941) (lf 62129454243941)) (lf 3375413)) (node (node (lf 88253503491431971867082756) (lf 2080926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531386436) (lf 139653009899574) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501005) (lf 114360215797796) (lf 8389501005) (lf 8389501005)) (lf 3539301))) (node (node (node (lf 1253509) (lf 125354929586181) (lf 1253509) (lf 1253509)) (node (lf 11216124826914795094032) (lf 17047715964) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486623812) (lf 1130512367651176462) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121147447)) (node (node (lf 11879587985) (lf 1135006071070359604) (lf 11879587985) (lf 11879587985)) (node (lf 12416622745) (lf 1080987066475348064) (lf 12416622745) (lf 12416622745)) (node (lf 6510288929) (lf 1802339) (lf 6510288929) (lf 6510288929)) (lf 3326217)) (node (node (lf 50031738707987) (lf 131948912263173) (lf 50031738707987) (lf 50031738707987)) (node (lf 56630687948871) (lf 139649654407214) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 7305793440084505690132) (lf 136904835916005) (lf 136904835916005)) (lf 3522875)) (node (node (lf 783718705347707014) (lf 11677630510) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8117504253868195217548) (lf 8855401027962940342330) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194343) (lf 107763951239216) (lf 16175194343) (lf 16175194343)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 117660227125306) (lf 12416524453) (lf 12416524453)) (node (lf 1071971074416656526) (lf 139651801890894) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8892402629997261095088) (lf 127556503011396) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403045515) (lf 125351036813317) (lf 10403045515) (lf 10403045515)) (node (lf 837768498751226002) (lf 918833290633904180) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068102) (lf 1022408385884373028) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 136905641238745)) (node (node (lf 1220629) (lf 102263507550266) (lf 1220629) (lf 1220629)) (node (lf 138551150198964) (lf 139649654046764) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859747) (lf 7674638245168773726220) (lf 1859747) (lf 1859747)) (lf 3326231)) (node (node (lf 158331889188880) (lf 139653412601861) (lf 158331889188880) (lf 158331889188880)) (node (lf 7047094345) (lf 8486466143189543338036) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 87971265249306) (lf 909411) (lf 909411)) (lf 3260753))) (node (node (node (lf 1155205) (lf 13690830853) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 15301640276) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573325) (lf 1144040763551432790) (lf 123709085573325) (lf 123709085573325)) (lf 2023635)) (node (node (lf 81605370723237347941498886) (lf 837765197128482862) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973625493) (lf 1080966175754420282) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 124809335144496) (lf 123709622509769) (lf 123709622509769)) (lf 2056379)) (node (node (lf 118208171548823) (lf 1026932871938015237) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685090993) (lf 113255335444524) (lf 12685090993) (lf 12685090993)) (node (lf 57731273252903) (lf 87970459942926) (lf 57731273252903) (lf 57731273252903)) (lf 3440941)) (node (node (lf 2885984291) (lf 12483543098) (lf 2885984291) (lf 2885984291)) (node (lf 5302214667) (lf 1026922976333217846) (lf 5302214667) (lf 5302214667)) (node (lf 2056395) (lf 114359947362336) (lf 2056395) (lf 2056395)) (lf 3490139))) (node (node (node (lf 598023) (lf 95668115906606) (lf 598023) (lf 598023)) (node (lf 97318524477583) (lf 126459138850916) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1144050660095754340) (lf 5839167571) (lf 5839167571)) (lf 7852564565)) (node (node (lf 3288473613) (lf 837768495663366196) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 17046945876) (lf 1515577) (lf 1515577)) (node (lf 15034196172) (lf 12617474108) (lf 15034196172) (lf 15034196172)) (lf 3195139)) (node (node (lf 10268893333) (lf 136347495596037) (lf 10268893333) (lf 10268893333)) (node (lf 97926090784102505085681668) (lf 95663551856686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 6789077440436839301140) (lf 62129454243881) (lf 62129454243881)) (lf 3522869)) (node (node (lf 8412526037914533249156) (lf 12482723884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688531337228) (lf 139653278367798) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980517101) (lf 8560081975002093977638) (lf 16980517101) (lf 16980517101)) (lf 3457383))) (node (node (node (lf 1384593) (lf 131951999623280) (lf 1384593) (lf 1384593)) (node (lf 16174686383) (lf 112160789856300) (lf 16174686383) (lf 16174686383)) (node (lf 12544308434414017740820) (lf 1022418280415428628) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114800375)) (node (node (lf 1204243) (lf 102263507337270) (lf 1204243) (lf 1204243)) (node (lf 1116994424494424216) (lf 1117018062517633124) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709890961617) (lf 16846225512) (lf 123709890961617) (lf 123709890961617)) (lf 3162383)) (node (node (lf 86871821664394) (lf 1026943867054456839) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217821735768226848774) (lf 1144050656471875630) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915945) (lf 14765162516) (lf 136904835915945) (lf 136904835915945)) (lf 3195205)) (node (node (lf 1035923583015338118) (lf 17047076910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 1144037463137452090) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 114361021104176) (lf 17114718439) (lf 17114718439)) (lf 3473779)))) (node (node (node (node (lf 1597575) (lf 17046757381) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 131953878499386) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 1144046260572782670) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 14765654096) (lf 958547) (lf 958547))) (node (node (lf 13624369291) (lf 131950321729580) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 139650057617460) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270018969750) (lf 972867686110003236) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1121531563521933528)) (node (node (lf 10182981059645284720644) (lf 1026922978548154426) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1433759) (lf 1026919677798285356) (lf 1433759) (lf 1433759)) (node (lf 107598678076773038304280612) (lf 8560172032700990390284) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178785)) (node (node (lf 1297089471455625232) (lf 139654083772421) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270279) (lf 139650057060404) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 14765211674) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424597))) (node (node (node (lf 122887) (lf 737285) (lf 122887) (lf 122887)) (node (lf 90673421184014633310388236) (lf 125358687682646) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132505178595473) (lf 139653278367834) (lf 132505178595473) (lf 132505178595473)) (lf 2056371)) (node (node (lf 113810124955787) (lf 963865983540641797) (lf 113810124955787) (lf 113810124955787)) (node (lf 6936804533563976614036) (lf 139651668230220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043033) (lf 11812167728) (lf 136903762043033) (lf 136903762043033)) (lf 1711436586065756220)) (node (node (lf 963853893275631750) (lf 113255335444485) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1597507) (lf 17046388780) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 7674638246268285353998) (lf 128108608413863) (lf 128108608413863)) (lf 3408175)) (node (node (lf 11476967587) (lf 14362591318) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 1035941170838618166) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 6936723459416915230756) (lf 1941613) (lf 1941613)) (lf 3342687))) (node (node (node (lf 598033) (lf 10603642885) (lf 598033) (lf 598033)) (node (lf 11745452175) (lf 17047519332) (lf 11745452175) (lf 11745452175)) (node (lf 6107619411) (lf 1144050660229972070) (lf 6107619411) (lf 6107619411)) (lf 16712114405)) (node (node (lf 5436219409) (lf 98961684070407) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136297) (lf 1135024764445753430) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510305367) (lf 16845946950) (lf 6510305367) (lf 6510305367)) (lf 3514795)) (node (node (lf 10805780629) (lf 17046741076) (lf 10805780629) (lf 10805780629)) (node (lf 125907840311491) (lf 837765193840148526) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227497) (lf 87970862596116) (lf 62129454227497) (lf 62129454227497)) (lf 3522871)) (node (node (lf 56628003282983) (lf 737324) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301381) (lf 139654620708918) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 101166210285606) (lf 16980484301) (lf 16980484301)) (lf 3359083))) (node (node (node (lf 1646761) (lf 138549069389948) (lf 1646761) (lf 1646761)) (node (lf 1080961229026295952) (lf 131951999451180) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973401623) (lf 1130494776001740822) (lf 5973401623) (lf 5973401623)) (lf 17114783959)) (node (node (lf 5570207763) (lf 9060433974) (lf 5570207763) (lf 5570207763)) (node (lf 12685107379) (lf 1135033560538775654) (lf 12685107379) (lf 12685107379)) (node (lf 123709823844560) (lf 5682263784414951669772) (lf 123709823844560) (lf 123709823844560)) (lf 3326223)) (node (node (lf 88521357615255) (lf 1117018059967332357) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486430125394151096454) (lf 139650056765492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 87970996813846) (lf 136904835899593) (lf 136904835899593)) (lf 3342661)) (node (node (lf 7046766631) (lf 12080283700) (lf 7046766631) (lf 7046766631)) (node (lf 7449747535) (lf 1144040761672384570) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 103366441533496) (lf 17114718383) (lf 17114718383)) (lf 3408249))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 7046832169) (lf 131953475846196) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300559) (lf 139651667624012) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 114361826410556) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812062219) (lf 95666437472300) (lf 1812062219) (lf 1812062219)) (node (lf 3691405347) (lf 837765198806204462) (lf 3691405347) (lf 3691405347)) (node (lf 103367511405016791359471638) (lf 10067140630) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 13872496543863466164312)) (node (node (lf 12013707411) (lf 138547391594550) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 1135043456143425656) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 6493947545257412608012) (lf 827491) (lf 827491)) (lf 3293461)) (node (node (lf 10805829775) (lf 139653278367749) (lf 10805829775) (lf 10805829775)) (node (lf 5436416071) (lf 7600977391653600460852) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063144) (lf 7674674279463350894614) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375437))) (node (node (node (lf 1597587) (lf 1105964) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 123158993305676) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434513) (lf 1135032458745249876) (lf 62127843434513) (lf 62127843434513)) (lf 2023669)) (node (node (lf 9887797121270329483268) (lf 17046741036) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025196665124454420) (lf 131951999451190) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769431) (lf 1130512369261789222) (lf 66526963769431) (lf 66526963769431)) (lf 1121530463204868280)) (node (node (lf 98966248267908) (lf 1116994971095728186) (lf 98966248267908) (lf 98966248267908)) (node (lf 139650460401822) (lf 102260219002924) (lf 139650460401822) (lf 139650460401822)) (node (lf 134705543946405) (lf 81373390077966) (lf 134705543946405) (lf 134705543946405)) (lf 3522851)) (node (node (lf 123705863954577) (lf 139654889177093) (lf 123705863954577) (lf 123705863954577)) (node (lf 14564335817) (lf 1144039661758087220) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 96767761055776) (lf 1941675) (lf 1941675)) (lf 3178841))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 15301640282) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 1144046261780742240) (lf 132506252353737) (lf 132506252353737)) (lf 8389599349)) (node (node (lf 7600842271574581174406) (lf 1116988374025961518) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424645268) (lf 139651802447950) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570648) (lf 12348842040) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1139548161054703836)) (node (node (lf 5972893719) (lf 139651802259534) (lf 5972893719) (lf 5972893719)) (node (lf 13624729795) (lf 139654083772460) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 107761669537806) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211569)) (node (node (lf 1351717) (lf 16107421808) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1135024762163740726) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 103365099356196) (lf 8389501029) (lf 8389501029)) (lf 3424613))) (node (node (node (lf 1384583) (lf 102265185689658) (lf 1384583) (lf 1384583)) (node (lf 62125695688749) (lf 138554572243056) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369429) (lf 1130485979371716622) (lf 48933972369429) (lf 48933972369429)) (lf 2023543)) (node (node (lf 10805715085) (lf 1116991671687872517) (lf 10805715085) (lf 10805715085)) (node (lf 11511308765289750265880) (lf 17046945882) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 192420978016334) (lf 14496325720) (lf 192420978016334) (lf 192420978016334)) (lf 3227913)) (node (node (lf 14564139161) (lf 139652339130454) (lf 14564139161) (lf 14564139161)) (node (lf 1026932878448541828) (lf 1144016571610906670) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751456828358694338600) (lf 990893083023835156) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391803)) (node (node (lf 88859811120682653817520134) (lf 2080812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793800333) (lf 1026922976333430842) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 8560118009296671146032) (lf 7449927759) (lf 7449927759)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 15301640246) (lf 12416524455) (lf 12416524455)) (node (lf 1071971074416656582) (lf 1144046260438564940) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132506789224625) (lf 8560181070686570725444) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403029131) (lf 102263507337260) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 1116988375703683118) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 10738229280) (lf 135804250415255) (lf 135804250415255)) (lf 13872496542763149099064)) (node (node (lf 14161207443) (lf 17046757430) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 837765192095219756) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 90169349013516) (lf 1876195) (lf 1876195)) (lf 3227927)) (node (node (lf 10671546511) (lf 1117019160351539302) (lf 10671546511) (lf 10671546511)) (node (lf 5973286981) (lf 1144026467618357300) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052578913616040) (lf 114359276273686) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178833))) (node (node (node (lf 172037) (lf 1089590) (lf 172037) (lf 172037)) (node (lf 33538124898317) (lf 17047339086) (lf 33538124898317) (lf 33538124898317)) (node (lf 101553310987325458780586000) (lf 1135024762163773526) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007219)) (node (node (lf 1171471) (lf 95666437537838) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 1008908581716361274) (lf 99517816152213) (lf 99517816152213)) (node (lf 103971162662587912732344344) (lf 16845684774) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1007675)) (node (node (lf 84023517546404981246148614) (lf 139650459451399) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515697) (lf 139650459451436) (lf 1515697) (lf 1515697)) (node (lf 9003056068993060733092) (lf 6493974567954688507918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309863)) (node (node (lf 1008894837821472912) (lf 11678236718) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302231115) (lf 1144052855897817140) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 990899680899006496) (lf 1958059) (lf 1958059)) (lf 3359067))) (node (node (node (lf 139271) (lf 2080775) (lf 139271) (lf 139271)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 9298240002412830916708) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8389566565)) (node (node (lf 3288473615) (lf 139649654759470) (lf 3288473615) (lf 3288473615)) (node (lf 11437512781245968695334) (lf 131951999451220) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696388194831515674) (lf 1044959920737026108) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 9335178535360133824700)) (node (node (lf 3825475609) (lf 123151745449991) (lf 3825475609) (lf 3825475609)) (node (lf 46734412161093) (lf 8486313017503677579310) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 14765113358) (lf 66527500755045) (lf 66527500755045)) (lf 3424565)) (node (node (lf 88255274414891845003001860) (lf 11677319212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827885064449117683724) (lf 1035953265466703926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389500973) (lf 118758262374436) (lf 8389500973) (lf 8389500973)) (lf 3359079))) (node (node (node (lf 1384581) (lf 125354929872996) (lf 1384581) (lf 1384581)) (node (lf 11216124826914660876304) (lf 95668115193900) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544182333624451366932) (lf 15234875406) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 7986798679)) (node (node (lf 14027071633) (lf 139650056749061) (lf 14027071633) (lf 14027071633)) (node (lf 16711622837) (lf 1135030262003892320) (lf 16711622837) (lf 16711622837)) (node (lf 6510223393) (lf 1859804) (lf 6510223393) (lf 6510223393)) (lf 3195149)) (node (node (lf 50031738707979) (lf 136347495645189) (lf 50031738707979) (lf 50031738707979)) (node (lf 98530627489893313900199942) (lf 1144039661355434030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 107762072190996) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 8486285992611741450374) (lf 11677679662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 9298122885732774887482) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734831) (lf 8560181059691454447664) (lf 17114734831) (lf 17114734831)) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 12482986042) (lf 15637749925) (lf 15637749925)) (node (lf 1071971074416623758) (lf 1144037464479629390) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367919390896) (lf 114362497499206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476787339) (lf 125353251864620) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 1008905283181477940) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 1022418281489170468) (lf 972895731106496662) (lf 972895731106496662)) (lf 136905641238713)) (node (node (lf 10182836929063844724740) (lf 963872580610506757) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1532079) (lf 918833285130780716) (lf 1532079) (lf 1532079)) (node (lf 1876069) (lf 96766418878476) (lf 1876069) (lf 1876069)) (lf 3162395)) (node (node (lf 1297089471455625232) (lf 139653412855910) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047159881) (lf 8855401024664405458996) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 96767358402586) (lf 811083) (lf 811083)) (lf 3342673))) (node (node (node (lf 1220741) (lf 688133) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 16107044948) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595533) (lf 1144046261109653590) (lf 132505178595533) (lf 132505178595533)) (lf 2023603)) (node (node (lf 96217938927759) (lf 927837189810274350) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 1116994972773449786) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930391) (lf 138003474677808) (lf 136904298930391) (lf 136904298930391)) (lf 2072701)) (node (node (lf 118208171532435) (lf 1117004865827602437) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685090977) (lf 139651801792556) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563847118798918) (lf 90169483231246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457325)) (node (node (lf 3422855203) (lf 13691502668) (lf 3422855203) (lf 3422855203)) (node (lf 6107521091) (lf 139650459451446) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 118757993938976) (lf 2056363) (lf 2056363)) (lf 3539291))) (node (node (node (lf 139269) (lf 95668115922990) (lf 139269) (lf 139269)) (node (lf 131403519221927) (lf 131956697071716) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 1144052859119042660) (lf 6107603027) (lf 6107603027)) (lf 7852564533)) (node (node (lf 5435957261) (lf 918833285130780677) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813353) (lf 117658348109910) (lf 31339772813353) (lf 31339772813353)) (node (lf 16913268957) (lf 16845865020) (lf 16913268957) (lf 16913268957)) (lf 3260675)) (node (node (lf 10805780631) (lf 136348368306260) (lf 10805780631) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 1026916379263418414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 82473304375316) (lf 66527500755017) (lf 66527500755017)) (lf 3408183)) (node (node (lf 1026919682161262724) (lf 13690830892) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082885) (lf 139653412601910) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 96768163708966) (lf 16175177933) (lf 16175177933)) (lf 3539303))) (node (node (node (lf 1646737) (lf 136350046027781) (lf 1646737) (lf 1646737)) (node (lf 132503030849681) (lf 10603888684) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308436063486509076) (lf 1022420479438716948) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16712130791)) (node (node (lf 1543675923) (lf 112159112134710) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 1135032461027147876) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890961569) (lf 5903597691702104670220) (lf 123709890961569) (lf 123709890961569)) (lf 3211535)) (node (node (lf 102265185853586) (lf 1117015860944044039) (lf 102265185853586) (lf 102265185853586)) (node (lf 127008023060679) (lf 1144052855495163950) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 127553281785876) (lf 136905372803301) (lf 136905372803301)) (lf 3227973)) (node (node (lf 1384489) (lf 12080037940) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 8855464078357723643962) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 118759067680816) (lf 16040911055) (lf 16040911055)) (lf 3506547)))) (node (node (node (node (lf 1204363) (lf 1294469) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1144052857642647630) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 127557308317776) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 136347495268357) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 102265185058870) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 15235055652) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1121531563521933496)) (node (node (lf 810731505810817156) (lf 1026922978682372154) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2089135) (lf 139650056749100) (lf 2089135) (lf 2089135)) (node (lf 107598678076771388835266596) (lf 108861046964236) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211553)) (node (node (lf 1297089471455625232) (lf 1135043454465704056) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638012103) (lf 1144037462734798900) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 127553684439066) (lf 1958125) (lf 1958125)) (lf 3473749))) (node (node (node (lf 188423) (lf 15033171973) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 126458199326806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085556937) (lf 139653412601946) (lf 123709085556937) (lf 123709085556937)) (lf 1859795)) (node (node (lf 113811198828687) (lf 963865986829303854) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 1035941174596911182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930377) (lf 16845766704) (lf 136904298930377) (lf 136904298930377)) (lf 1711436586065690684)) (node (node (lf 963857191877664902) (lf 963883579015348302) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4765294659) (lf 139653009899564) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 990888684574605326) (lf 131407143297191) (lf 131407143297191)) (lf 3440943)) (node (node (lf 12013838499) (lf 1294426) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 139651801792566) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 91270471270436) (lf 7584194661) (lf 7584194661)) (lf 3490145))) (node (node (node (lf 598057) (lf 10604306486) (lf 598057) (lf 598057)) (node (lf 11745419407) (lf 136354877866086) (lf 11745419407) (lf 11745419407)) (node (lf 14430134467) (lf 1144052859253260390) (lf 14430134467) (lf 14430134467)) (lf 16712114357)) (node (node (lf 9731956877) (lf 963869282075574277) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136281) (lf 139652339318870) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510305359) (lf 13959454800) (lf 6510305359) (lf 6510305359)) (lf 3547567)) (node (node (lf 12416393365) (lf 1026938369496236039) (lf 12416393365) (lf 12416393365)) (node (lf 125907840344261) (lf 837765194242801710) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 7305649324896429572116) (lf 66527500738633) (lf 66527500738633)) (lf 3227961)) (node (node (lf 30239724199971) (lf 15301640236) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724033677) (lf 139654889177142) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7231970444888118886438) (lf 1957999) (lf 1957999)) (lf 3391851))) (node (node (node (lf 7379454317793767374980) (lf 138549069406332) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 136350046027820) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1130500273559961622) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 1812127763) (lf 125353251864630) (lf 1812127763) (lf 1812127763)) (node (lf 12685107355) (lf 139653413060710) (lf 12685107355) (lf 12685107355)) (node (lf 123709823844512) (lf 5903624713299868942348) (lf 123709823844512) (lf 123709823844512)) (lf 3178773)) (node (node (lf 88521357615247) (lf 1117018060839911524) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486466154191170060422) (lf 837768492375031860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 6936714444521079078934) (lf 136904835899561) (lf 136904835899561)) (lf 3162439)) (node (node (lf 3288670245) (lf 117659824472116) (lf 3288670245) (lf 3288670245)) (node (lf 5436465167) (lf 9298239979323086733370) (lf 5436465167) (lf 5436465167)) (node (lf 16040714415) (lf 114361557975096) (lf 16040714415) (lf 16040714415)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p23370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c42db85ab008e0114024804b191231c4657826119ba126c123847f117d1c06403870093172c7c1838b2e833f1c840cf48b1916222de2248445131522c634d860f0b0616dc2d58ba5098210e425b8eaf1cb6011c022804904c2305c4588c7f18ce320c1238405116d22c602288b1186631b2458cc17116230ce2418c32916301242d585b7008a098465988b1198530ce3598966982f0124022804718d231f46538483080a24fa5d2c98b086e2e942d580450b6e01241308047199632fc6448c71195e22c616682471161304e07b812c974b01fc25e89ab8d6626ac5c1cb8309ba137c6094b83982e138c61949ab8d6630ec35984e19862138460a443d963a15bc2c189890b562e9430b8b830c6218a435085ab0b6e1acc4d5863b0b6a3a7418e8c3904c207c40148025087a0df47598eb582b604e261cc6310c521a847578c389d3b18c431486a10d6626ac7578b771d6a30e6072807f097a3a7461c4e6b832a1bbe73586ee9d6b1acc4d581f3195e31c41238cbe9d67127c61c443d887a01fc25e8eb186fe1062757c4c11937112403f4b83963a160c48f82ef0a2e07643598eaf1696326c5c14eaf8d662eba64dc30503960ca464d4b838d6a2e0c0e58ca08eb320043ac4ead8cae1fce40087f30c493aae3fc87a89d531c7437ac8050de93a960cb87a918931fe43904c398d66310c60f84e318712e964c48ba50c6218a462486a099eb39e43b54c498d6626ac1798e98974b2c7430785830d662e9462486b3188616d42d584df09ba307c61c840f082a12f40718e5a974b262458e85830d6626ac621860f0b6a16ac26084b700fe30e4071841509c6307a5c0c8070ddd2d060b280ed81da01fa58ec91f131216ac3098611163a00e401d8cf51942146466c4b2b86120c1c4444b1d81e218a4318869f04323aa435986390b5601fc3a3804b0a8a266c67a8caf0a6a337248fc9890c7218c42d586291d56247c2bb86130c2214a434f852b043203c401d807f0036086417781d0931318c42d586290b0218441d3869c923f247c4c486b51682335c1778b1d16562e0258ec30716392d063598c56930b03bc03f491f9d56262431886290d3e160c2c08cd7123e261418283071681247e2d586b5123e24747528ead00fd261631e85ab0c522c741608037174a261403f8e991d5b185c077833a974b0c244ef4b1d963a2e92755c9890c7a18c435a86291d5215dc66b82f30d42332c0b082c118f20a6c5d28b81163b0c2458e4ea98c6218a434e81670d3d2cae1858b2a9d471bbc403870c9d3b10dc4c5c4d319e1262631886291d461a844c484c109ae33c24c4c6b31d3a18a43188ea30d3e160c2c08e9f187a262c4c486a10b563aa474c8c450c2e10f426f8c189d531acc4c589890b56130474f8e990892185a753c79908e13a9648f891d1d313a8e17786b506293a863d487f90f253a7e4c4898b00fd3a7631885ab0c5215dc30983350d3d3a6e072807e82f3059c03f417782f2007c0bb4e9984f609e403f47a590021e9274bc167043203c403f476d8ee21db23adc75b1cf31fb43ea459d8b3a39e43b54e958d5e0a1417c4e93889e202266dc36d19b539ee2848e7a9d230db429b46c98baa1b22747c43708253a361d2807e8e2f201438b4e8b8e461ba637480609d131c843afc7f90ebd1d8e3dd87629d0f14f42c54e858be6185a3f0c7e10b39202e2f786d08f7f19f436846d98db2202a3d7c0bf08291b7640b87ae898f01dc03d81ae89871b743df449d898601ec2634497893a18d424b4e8387820efc015453b8a1214ea740c5110bee0de433f85488fbb0844105852a8dc31b843ee859c8fbf167412487df101a1cf23dac6dd0f6939fe289851500551e2e3f6878a8d9b13442ee86cc8ecf193c35d47438c0e202c40687e88e77171473e86070e76205c3f346db8bb616ea201c5090ece1dac36c86db0e7a1f443f0824b0a76100c2ce46df8dbe1d0a3e9c8010fa539f6110826704913896712859c9cf70db429d4e798fda1f8273bc7af102e202273ac7ed0e8139ce0f685f903e11d8617380610ec21ba63f286e89ce30d041be42c78072082c0dd81d4857b0af431782c69cdf052407c8117033239b63808e6b900e1c7a084c0d30329041e08481070c8539a601b865f024d397629e839f1cb9399e288853f0b7539960dd81d303a219941604e638376074a730c5f71cbf0ee42dd4e5d809239723a3c049041e01fa08fc105023d09ae3a3826a9cbb07c4014837e9cb7012c1cf807e9cb336ec3018db49caf0cbc6d340a9806a02a23a3c7470e53201c3944e55841601240dd81f09ca7094c001c049041a07ca000c00b00060004030836f0dc61dfe402877e9ca310fc03f46c18dc220243604e4f8d62176433086c89c9b0bc4179807e9c970ea403f4e499c921b0440486e10eca1fbc17c85990c4939262c885930c4a0be4723c7f310021da2722c1030249390e03984c48fc71e342ce86dd0fc539062ff8418889f205c3b2444b889601dc2274e3f883a0ebc1e84e278a0e195c2e58e269c7b177426a4e3b851a0b1271cc50f0a5138de38787f90df138d617782c09c670e8c34e4e318cb61b2e35886ca9c5f194c2e7830b0d7538b640687669c570a0c17c4e298d621b22713c1cb0a3d1e3e37a88050f1d389640687de8b0f0d041cc865d06c916162c2807d0b0d) (ReplayFast.packedGroup 6 0xbe635782f885f71abc17d46b98d561ae235fc6ab0d7d133e35684ce8a3b141c28e451f8a0e147a1a3c04b068d38be0238eb48c77197c31d46e78a221b9a3b3c4370ecd1d962eb876480071ac400146c98d621b22405c6b310151efe35987be9c5701247394dbf81d202a23eec50f0fb935fe0258e708d9b1ac43664d0f8416398a675c2111cb9047e01b811e99c7023c05441ed809207b20f7c04903dd07c602481f083eb01240fa437f80960dfa1bec04b06f90dee025837a8703012c1c046d18d661b420f9c04903e5074e01c81d2838b14540e24125806e0492090c0370241031602280c48a9314442a446b5806e391209dc047027504f6023813c827f011c09f40c7808a031a060c0450181030e02280c2815700d405540ad806a02b2091c037024504e60238138824f00dc093452b8a1e14aa297c50f0a5d151e28885468a8b14442a245438a22150a0e8c03903a1076601c81d883ab00e40ea41d78072075a1b1c03b06c50d8601d836086cf00ec1b3436580760d921b4c03b06d10c0635a830098931aac717452d8a1e14b2298c50f0a611b3e35886ce8d8f1ac43634989808a31222dbc6ab1311161e2e985b6846b00ec2c34231846a08c468746d38da6003a66ec0c1012e02642dd4ccb80c2045c38086e4998737ec6fb86851bd10d261bf85130692190a653c45f08c200aa632cdad1c0e13c47044c4981ca101c6244347868e0df2624c099018530e6022804904c1305e32e85770d3908ee2e581cb047526263568c428d4f1a9c4a0c04b092d14a632e8e330a51248633c84990c5a1a82472c02307823ac2353c679092e12641a4837c8d4b1a9431386a6916f12fc45b47d582b6056435047678be20ee420a47658be210dc30b474185de0af2031c0630d830c7c42646a98d5630e2031c6a9007616dc01b8063002a00e403788830e82197c177863b057a09fc31b81ed06061a7c63f854b0d5622ac2e786c104460be43b2876b102e1fb440487d511ca1d9c46148e591ca23fc4bc88db8a12236a472c6ab0ecd236e2f4867119c51b062e786ab123a22d447a89210a0e193c0f085e90ce214e436087ce915722644458887111e14242f4867103c208944c447418d52220c66e86ab007616dc031801500de332c0f68c7f128222ac47088d511ca141c2e38225050a0be40f086710bd21dac20187ed0e82236a4a0c06300de0054354888319ba332c0f68c7f0d5600ec2db8cc30b9e305c461891d12f20884641850903c219c42f4876b08061fb44a087418e821f542f88249194e14e260bc6a9110633746658cc30b9e0a0432986ab182e22d41118c48982f1aa44418cdd1996330c00a85cf0ca6018c03781ed0d5631940e58c7f0072305c4904cc39106330a671c1e10a71337659588d50616223a665c8831995330e32986ab007616dc443888f1986225a66cc62d09121a82665c8d30d5600ec2db865311ea23fc4578cc39906171c61c4cb38a0e1f0c3a6851d0542152c16a869e995f193c2e386bb8d561aea441c31b0632220a63fc51118fd329e2a582630c2532866e18d7f059a36f239bc7ed0e6d324e6e38d6b053a37f2644c5e90ce2078420146bd8d561af2641c2251c5531fe2b786770dcd31f6131824898f3072c6e34c6d8be210e430b4c698ade319e2f6861298cb08941418c4985f230e636087648c7700dc01c863a927f1abc11282f88d531aa418f89a88f930a843e487ed0ea11aa649f806f00c61aa42b7801503de232c4c98039120e305e0f08dbe963b1f1c4008734927f1aa42b78993119617a42a5803b0b6e260c283803700722c74476865f05de0af4161890706060c3413f867103c2228c494853904421abc49f4b1d807616dc4c181cb1145262629c893f99ea0be249dc5af0c2d247e73a876a917f391c31248b1839632623d4c5f108721842354c6a90c4e000c40589a88e4b072c6de46e78bda1512354c9a90cea17bc34f832f0c2518f633c84b70d3918c62f982750c2516de287865d0aee14a2001c003163a18c42db463b85de0b0a318c60f0d66229c01a80390c6118e63f687c88c6332fc650823318c916de001803500761acc2da83ef127600d401d8ce319b20f2463244b38ff21b9c030443d8f2e065c3b78724800724fc314863113122c742c185ab1162185c48f843d0c7622fc2b7854b0a2e1aa431e86390b6e18043408ce31926036c259869b04f601fc25e815b02c231e40178c1719ba0e1c61c827503b21ea400181c49873193c2e3850705860b040e383030a3a1aec619c7c71002203a60bcc79005e036c1bf8029068233641c682750f53322401f8ccb029e07bc65782cd03f61d82259cce30c5218c445f8c9301b61a043508ceb0726054427884310f261fe43d484b3096211e460b837f004e0d0466c846b18f2057c0904c1788f633724d5c15900fd24fe1fb8b1d116218ec2d58617131218c4314827b1d32393435084bd098226aa45fcb4101da1a823d3c7a70e17201438548b7898201fa076c16301d918ee2d585b5008a012c20988b70d3622fc49f863a8fe320343f88624927f338c66e83fb18e118ee31d8047009618c424d893f19d611fc66e48bf808e322245bc0470d66243c64488b7059a332a45bc049195d22c658e8989116e18c431488b10d42183c45f8e4c974b065c58fcc490e1d22fe6758cbf0c76)) (q (ReplayFast.packedGroup 6 0x3eb619486a08f6718e43d94fab8a360f347d4c78d0f9538ce1b483a51c6527ce10b81d893db0a0437549e993d227c432a89ec93d33ea44f985d913d227b27d4c65113d93e9e21586049f4b088c17c49cf8446273a4f4c6591e1a27a27d1c637057d3e862e086be9f3f0a3471d82bf02be04827cec55b0a353e6e2e086b89f33194c18386ba8ebb194435c42d391b607843eb875d05a53e5e2c1806300fd3e56225845301ca10627c9c4510ade0e02797c10d021e1a5434886428267009400f81331e5d3e460ac86990d2604f47c7c10f021a190a7c6c08d01be02a27c5c36f1f131e1437e413b82b6123409d443d81ee046a1fac59f0b5a0fba1f6c3f50b4a0fb2149c0db087a10ba113c293044e0c02383c11705c61d8c3834f8782ba04820f2c53503c93e160ac820f05e9397e1b283610bb6397a7c1c02d01ae1b5a7c0c5a70b720fc27bfc025004205ea7bec74b06b6145c0ec4f7b8cca14c220bc7850e29104620884169ef3163403c84ca9eef01cc2654f7587c6114a7b9c0eb08a13dc6095800d03c53dbe2cf85ad07e13db62a683569ed7042c7174f699e5a0484266865f020d1d0e2e087429ecf13bc6fa4f65871612ca367c6630d9d3d8e1ec83e50b753d8600e807e9ebf39e437641118222190a7aec0f702313d6e27a84c49eb3082c0f64f57891a04f27aac47909893d4e08281209ea3023c0554f4f810602cc0518b810ded3d3608b8f23025902d604180b49e9703fc0b9812d0e1e1c6a7a4c08d01be030a3a1c7430d713d1e10a81d29e8b050c79a80ff0df21c3c0964e8d80763a327a1c52506d13d0623186429e7f22fc3f04f3d8dd61fea79dcc330a353ce607f812a9e6f033c0668da29e6b021c0594f3381b6034469747758dca1dd42b44f319d7a1af2797cca7093120061cc88009e5b05840934f2b82ca131403b81ae9e53039c0564f2782ae04fa792c1171e471c043864f2181be02b278fc74f05450c463318311051a38a42d383009e3b080c3744f1b8ca23ac2785c5c91e153c661d883d29e2f042c09d4f158bee19fc1bc85429e27072c32b851c9e230c1c3f04f0f8cd21fca786c663062638a2785c3530a3d3c2625b8efe9db310d41dc85f71db13c1e2ed8f058cca38e2781c5cf0d713c0633b8efa9dff19e477d4efd8cea3bee32f82ef0d413be60aa81388eb719c40f088db0eb60b3a77bc5090ce21fca402c5eb10093bd637588089d173a2c0ca4ef380fa01e42664e358cbe38d2778c15b027d3bbe10781f29ddb01d403c81ae9dd701cc2294ee9851a0b02773c2ff02ed3b960ab81389dc701cc2664ee188aa11b276fc6d90d713b762e3864f0d713b6e04880a89db30de42074ed78c863b561a283609da719ec2fa86d09d9b19643f947dd8ee21e4a2fcc5430a8e167c2fc87dd1d9a07b2768c1bf03a13b3e3d088129d9b06ec2954e7d89a239f2765c21103d93b263288e488efb0d543be80609d8f176433086c69d8b1f943438ec38f821fea294c57d0a510d7e2ed835f1c713a462ec8e909d8302540604ebf8cb633641d586a09d7b1b643fe4ebb8216056409c4eb98876140a75bc1ad1c993ad610e85889d6719242a786888e931b943a4826c902f172440b4eb18b9e1aea757c12f1d3b1c2c36b4e918cc238e273ec5dd0d8d39ce04a80c29ce313dc3524e65886a0ee420742738cea1b42138c27304e201fa731c4a10d49397628d8e5788da1e843e54e498b9a1ae2723c30f1c9d39162ee8e289c4b17ec3df4cdd81de06ba66cc65b0d3d32ce10d85889907009c09c4c13821604e2472c64b09561a1a137c6e50e9209ba230c497092a118409c481786a6146a406c675100f17ec368480584421f1a208c5ad082120061a0837e8fff38943e847f9894a1a1a3fbc6571965100e2f584028feb1aac72447ef808a33723f6c01711c91cee133873a8fd700e473245298a1e14a23f2c66f1d2118d631a8cd88fc31abc64147db807e304a076c21901d91f662f28e7c8f9f0cc472b451b8a0e146a08bc02f022d14de2848536839f00c40e741cd806207321abc03306ad0d56019835486b300cc1ac40a5805a0292050c02d0141028e01680a2814f00b4053412f807e04ba096c03f025904c601f8130825700fc095411b805e046a058c03d016102d601e80b4816700f405941e5808207920f3c04103cd078e02081e2823b00bc08e435b80660d6a08cc02f02310dc6021837086e7010c1b9436f80860dba1bac04306e914e628485388e672034399479b901a1e6a3e2c80d0f891bae40b86ea8f83205c3e7400f8fca003a3bcc7e50ef11bce3f286f28df71f9437d47958fca1e523c1c7e50f051e063fc87d88eef1fe43bb472d8ff21cb2387c7f90e1d1c0e3fc87028ee31fe43c041b98ee206e23aec7710eb91d563b887548e731dc439c47a18f821e823c6c7c10f191f1e3f687e08f7b1fb43f547bb90021ffa3a7c8010e9d1e76400879c8f7320043e3476f8ede1ef23bec76f0ef91eb63b787ac8f2f1dbc3cb47858ede1e123bac7bb0fb51d263dd87488e5f1eec397472b8f761caa36ac8070da91d2e40387748e33201c38c428b900a0a2a369c8050da51c9e40287b88c4b1fdc31246ed8fea1892375c7ef0c490a2e3a5828a83731c9c0dc40618dda0182372c6eb00c11b8e37280608daf1b8c030400f8dae003a36ac6d5001d) (q (ReplayFast.packedGroup 6 0x28a7fac7930f221dc45c08ff5201b0e1c1b7500b82862e9409650098ec61c4a803c0cb07920ffc7a74f1782fa3c5a802c083019602ca801c5772003174c3094e89832a3a241734fdf821604f20c4c1891fbd3ffe241836e9ffb040c0294ffb9c6e3cd27fcc38d085d3fde1d384fb09953fd600580a29ecb041472e401780863d92008c011002e01fa734ce6902410ade083812085530adc15486429fe70e1c1fc842e9fe300fc7454fef8fe21f4429d4fed8012028a734ce69020d1df633c867706fd10ee021833f0ef90ae615481d48557048c15582b90c85024e21d88b68123024404985ba9fd70ffc0594fe184163f827f4c72103293f9e1fd80b2848f091c0584fe3867e14d41b84ec1831a3b027efc15b1e2d3e1601a80e700fd101e203840d0b753dd632386ba84b7174c3d4425184a2096c2dd459388fe04b2120c0f9053a045a11cc2390b2609027abc0410dca1d8c1714e878062051c01f83971e3939be0a180ff174a04aa72ec1610241390e03b8e429c97087410a852a9a9b03640cf4d43832e39b408c4d3b81e2392a69bc033071e1ba2696c3a107ba0d8264bc087016131d60668f44853f269464b8cc1053e31d2053c3c901ae029a63bc29b0296045a639c14101ee04aa638c0df011a0302637c0d314cb02140504a5f82c2133252cc155020604824d2c9a518ee0a6463949a585360a7464c4055867e01524c0c0e5011a25de1f180aa92eb0234062496182ce0e74266495f8e2204b24acc60f1d6925460ae8126929f04b43d384ae80ab11ec02a494b8aa6156c52a48eb81961ba2471c6f5016123763778196905b1c74385812a8577143c28a82ba9057007c055481b828604b2400c6330c7e12623eec50f0a2a085c0ea47ab8b920d4c72e47799702028234bc82b105a01fa2a0cce919c213c4648453f87420d8a293ca5914ca153452f452382be049a249c3a101d60f7c22944918a1e144403480670b110d660758f7486ab03ac22642bb842a075211ac6570a320a820acc50f0a2201ec03c8588823703c42284007807e001c6954055872613ac1fc836f0fba10ba029c15b1ead0146013813c809f056c246804d873a1322003c04f00863524026848d1a9a056415d8d27000e351c11a83410386199429184911aa1001e15d8d2702b2010c6a4804d091a353423c804f008234ec235881b000e237402880530a2e0b1c69b8519053a35446a186971f09014602384ed09d634d46a5815701de01fc3a3820b1a860a7469b400788d611e4003800500a2015414b866302361c1438487790f5a0d5425783c309d2136c6a742bb82b2010c6a4804d091a353402780411a761ad415d82b90cbe199469b8d430386351c1ac8d5104223a1a1acc6850a3226020e1c34106c905660218d49009a12346a68479009e010469d807d06ee0e7c1cd83991caa07c46a88d4b1a8e34dc01284eb0a32014c2358d270d6a3e1c332850312e9014e003805100aa12bc1ac87790f55013602780411a76010c6a4804d19d635440298d4d02b201ec03e8399027e04f46a380250216040c0f88d2d1a4e070c235895912961a142538d43129e3e140d482971cde34d20acc0531a9a010c6a480411a7633ac6a88493027a055c0aa81591a4e350c352868512b2258423584a31a8e353c4bb834106c20f742814493809e010c6a48027004a040c1bf8d270386124433283651a8e11ac4ac89510d0a14646a182b71a6d124602780411a763e146a1868512b223ac235829d1a8e34dc29383648387010c6a480411a7614fc313865f046a19747ef8d471a6e11ac28c895080a7010c6a480411a7633ac6a8804f02b60e7409e84c90206197c11a86990cba349c6a38d43058e34dc14e851911c5013e0208d3b008635246388c6f009e056c246839d027a009c7c7854106fd013e6378c71008635240278d3502ae061409f8139021a12442498642809f010469d80431a9231c463780530922124c3218f8f0386013c0f881f500f20c7409c404f808635246378c71092612443218d4d09da010469d8005009e014429e8fe31da635444d286851a863e1414b82ab1a4e159e0ce871f0e02045a029cd4d008234ec0218d49100214cc29e85411fc635446378c711f1e13b40208d3b00863524027805100aa014c4af8d430d0a256409e807b02aa349c0ce846b0e42351c3c083410ace145c1b2495f82b23e1409e8291021e190a400cd4d008234ec0218d491002351c7f38e5519d634dc2978d510a3225444af84a513013f9e6758fe702b21a927f3c13d19d60094352820f841e07c27f2c10302aa04f27f1c53d0a821a727f0c1bb03a13f7e0ea82c7042e1512765c5491d96150a7eec531042e38e27cec6491f393f6e07480f107dd3f660708ec09faf3f0c35d4fd58c320ce43524fd39c9a01fc2c186a49fa3127c0ad84cc9f9f1fec345461b9d32186630d859f0c313f362eb84410c211f9628487e49f97196c3644ebd8d723af43434fc9850219cc3754fc786f23c547df849f0a9238bc1088fc5804a07b2762c5e30a12154c7624fc38f8220227e0c8110f7a18127dfc3790cfe12520cfc4b3033d3ef62ad86869cc30c6c4fa44678a223982151c74f0f761fcc15184670d153eee08984629f7315ac2f686109f6f27d419089ae9f6b068c25c85029f6717bc3df4fb18f8e1bb27d7c1a71d71) (ReplayFast.packedGroup 6 0x3a9a880c44f0f8543fe2b58612a1fb17ac1d786e0a1a30ecc86850fb84123a2a857c509215d43e61848f1aa0ff088c83f50f78742103a162c039006e0b1287ac44f1f4943ce1bc867f0bee3b2a3efc5090bd207843ef50f18ad63c522ccc6af1c5a1662877ce091c0611ac6b550ed8106032c05250eb8746133222fc499092e117c1be45998b321fc2874c67b0dcd439e21b83b907dd3c9607b81411e4942a604d90a88b1f41d41d5858e93db19b44f650e58cd63cf43fc50e387460da23f1c7e3209d42de85b812ca14f115c85350e1807600e429847b788aa1eda787c5091e1d437e25290d98ff21fd686c846c8d071e7432886ab0a0e205c1a987f30d0611b2310c2850ca21fd22ccc5990c420be23fac4550fe9437632e8e3aa1b70e5425950d98a960d2c71c47af886a1eba86bcb430a9a2d1286ac6770a85434e0a58470a1a317ac3e347f58ce61fd2867c68708ca3cda866c0490096152284cc5e12131432e03e81ee854719b414082a2a19317842a986690a710f56019802d07a9431e754819691bb021406988dca18b176c71c50c381f2045a792cf250255159e07c81490acd4306017803308e942fe2a986690d1142f62f18606a14b142485250bb8f421d4a85cc41f209d03ce73c87e4816f02dc07950b7801e1c4285acfa91e313e7e2838f9ea16711b43d08624a16314242f387c68fd71fac15e50af8bce1b821aec02906ba38ea3fcc64b0ff142263259088a147192c85150ad8f1a1d4a855c3531e6d1fe633587f8a15304440bd458f80f2163a853c2fb212d429633787f2a14714243348f4698b317d433d85448f6f129423847b18bf6316217dc6af0f621edc3f9876d0b320bea151c64b054542861d18360a13f115c1d984ce98b30ee462c509d87720fc284dc5d10f8d42662a9860698b310d420a4c4f989e153c62c451f8caa0d4c28f909788ae0ec42675095812202aa3d9c6eb0f85147e3d9851e8f5f0ee43d7509381d202b21b3c59f0b5a0faa1a1c34306cd42461d18364a11f19dc2a243a59c760e941b0508d86860d823cbc0610f2e10ba845ca6b1486422633584a50d15421e0b08122a0f3153462f47e78f821f9a7eec553189914ae22b84ce874b38ec03e83a503a214aa7cfc7fd1e8f1ab422b87f09d8b192c7624e3b8a623f740e847678bae17c41dc8767081e3e340e183ee8f5f17fc3d743118cc60c4418c9079051a3e7c0828e3b1e8e0b027cfc28d1f3e074c03c821502420b027d1c6271f4542162a58606a107098c30c50818b8e193c28e4e518886394283fc6bb1d263a5283ec30913b1089e83c8226a0f7153c46d5079804200940ba4f998c4e202a64dc44719353c467cc8e931e2140ae2a688da9f4b0a0c1828fa49fdf14247f74f978b023e5a7b0c03b1ec13e4e1d38f929feb05248154d438292350a21dc0d71fe90aae1c2843a82bf057c155470782961c1a7c8c5111f210d2602583488d0b054c342506587264192770c6511dc13d1607f8f44a01703fc8054247810e091a819c143032d04ce03681329df3040c77c4f7987563de2169c67105a51cee2f2873a8fd7082c3f5411d829604724c2c047130909060a58240a04b03448194fe781a23f9a7f5c0d11fd53f8e1c88fe28b27051c2c94f4f81963d3a0f2c1fd03c93ace3348eb2837314340dc4ff7874613227dcc1651fed0ae610a82b89f3b08448124f378b7e3e723f2c5e70fc93cce2e98fb8816b032c05a48e381a23cda3edc0dd1e651d160a087da84db033c13688e30e8927ae73089ea9aff05747a94007807a001a0e1c399038525d606f89748007168c0014d0f873235fa148c0391a1d00ae148802aa0ef19d4405435f8af20d7a83ac3ab099905e610c8178a07b0d8481e8364a0e70e4c06e86d6a0e303ac056506f874e1322342c68505cd41b601f8147096541ae32e852aa0d312dc24b50678bfe104a7a1c3a51e853d8622084491ec20d82832c4eb07fe10ba831c1530965409e81381208f1f1e3c21745af8b5e16e420c50618dde042208ec29d02393e4e03984bd1f2534ee07583e31ea1027610d8d3a8137027404d85baa0bf03c410d860f04f94176077845280570a3c0154f5983763d6282dc3411a594166072844ca0af17c41dc90558bae16ea829c5cd07620f324c2c1571309414607187eea09f0ebc1e646358cb639f224ac4970cf218d424a504d87360df256fcadf158e138c573504b8d6617f436886330b7540a679a80ff2051002637a870b016600240954f7780ee3dda5b4c5fb0bfa17d45b450498ade1a92823c8110c72147a822c5130a1e0d92739c0e11ce5410e0738ce29d8b19bc2528ec49fff0e3419f83f91ffd3d760a08f5c9feb3fcc1fc8ff4a083036c0cf41138ba614aa088c113022140fe04180cb014540f62ed852aa0770cfc806503987f2403281bc033071a1ba27a2c087019a050c7a28f4b09be402a46ec8dd014540d61ce807ea067021c7f34ff1805a036c0a18ff0a0631c8c0cb497781d625da817c4f7205b0594266502b810601745c0870101460d3c08c50299c6e04aa7c2c1651f09409e00f80a8a04b14f40f85023874a0d92810c39f06fd407e073901d87ce02aa80dc1670d360eac264482d905a065280cc0e7015539b608b8e6d0329405e1a0839906c140561ef844ca0270e8c262501181ae0f24051500f810a)))) (q (q (ReplayFast.packedGroup 6 0x1e743dd846d0d0e0d2c2a58a5d0ba638e43328a0a8feb392451645f994da166400781df0d0217e4283850919ce33b424e84f514ba3ccc53145f9801e175478681df0c9619b414286af1811165e2cb828521f2279a2cbc7f50b2e17e489084dd1885317e28885ed0c2a30f60488dbe8bf3003c2fc8c428feb166400785d703be192c3368681050a1abc78687f5093a339c60447f5801e175c78681df0c9619b414286af09a2317a2ccc1df094a290a007c1df0ff6003a0b7c5dd0b31003e325866d050a1abc00787f30fea203c0b7400f801e4484255868103be127467347f58fea29b217dc66505f51fd60079121095619b435782850b2e43943fa90bf14ba19842ec82fa8feb0a1432586af0cda1bac3cc87f10ffa165c00791210bba1fd433090de8feb12ac325866d050a1abc3fa8f3d09ba30f23fac4dd1881165e0ef8a4285f712ac32587f10fe9066633085d921b105be35c85c114d105b6021803f090d003e00781991499003e7208a6d149a077c3fd84e90c9619b414289cd03523b0c2cb850b0a1a323c00782fb099d003e0b7816d109e212c0074ec38c961abc3f886eb0ffa1e645348a431d8619842ec90de9d871abc85b4e4194da077c3fd864b0cda0a1435784d10bba166462fcced18131fc43fe908a8ff7115c22a8c308fc71764870456b8ad614b23abc07308991b3e03b8ee2817f02fc720459986261b3a167c3af0fc5077e16781df064226fa167c1df1f660b3a2cac4df13710b3e22b81df0c9619b414286af063e0c8476989af138e317c4e241df83be2932151c5e3084a18120efc64b0cda0a14357845703be3bd452e89cd0332174c167912105461994798850914c643c4295c4df145d0b3e325884d10a2115c3578ef514ba1adc0d4911b21fe298c8518f0f0ffa203c35e8303060e0cec1678a0a83330a14336864b08ae2734425884f0d5e1adc53485c10d72203c40487f30dba0a1c2cb850b0a5605bc0b686d50e3e066426b8cec833313a40d4819883bf16540ef91210ff617541428f0d054712ac325866d14160b6c34587fd1e8e428c26f850714c628bc8788a5c83bf165423c85f9139a29b40d485d51e1a0c74336864b08ae0a14357884f109627d45058a2d05b60ec4853816f02da302452e8e4f06063c142cc87690eae1ff40ef82a29813141c2e487f30f1244522fcd12b14da115c325866d050a1abc26886cd19da0c0c3f987691e0a27d22cac66d050a1abc2fc9121181213542ca8ec714d930262fc912109563b0c26b8ced18113b0e890910714d2177435889f51d86298c33f84df1f3e28ba883c31d139928f62ec8f0c8bf3115c325866d050a1abc5368a69220e42dc33085d91c9e3c341818a0b0b320b6c3fe8a3d0d12298c2a585f8a20f177426886cd1e1a0ca48838a0aa25f3b747e1907a9d8719b42a991091d862392892cf8f02713ed657e855316053cc625584570c963d1c3fa4c5f8aa63d7a60fc66d05b60c1c798868a98333ed430c47fb8ff6141c2848c5718be43c426f8c1e8ff719b4325845709560a143578f470dd61ff43fd88e518be153c62b85d318314456859835309423e9e1e6841b0a053e7e1bc85f708ce43cc0e085488ff719b43fd88e50a96137c78a8c1e981319b41428c090bb63062782c285127d306622b864b0cda0a143578f470dd61ff43cc86870d1611b42a582db06963c145d74c098c96318c62b8f9f1f791fd637587fd0f321fd447245958c96306447288030ffa1ef47a385070b2216546288fa71811306622b84ab0a9642fc628855309be313478a8c18a17f192c2ad90b3181d3cf62838f3d1f793d3607b8f4c947b192c85f4a25944a445451e50b794ba4454516494f8cfe44ba1b1c34106c50bb62e685c714510b460a3894e83bf142c0ef41998332323a167c2d505d60bb489241df8cda0b3c168868b03be051c85b4fbd8c923ef289ac4390a0144ae220912aa26716e413051318e16206a897c379093d44b6894816709fd44ae2eb8e84a25313fc8378500a24b449434450738c0e18148398686a24f110430c4f5f8a123d7c46d511b9f6a446c22084b909b213fa892c54b1936186288dc27919363ed67da8503096a3a62617c4410a012e6e617911b173542ce283835321650a1e28682870dd5422e325868114160b6c84545478a8e0dac24351238cca437e32590dea22b192c2839114a19f1eec3258507219d1cee2a981e10e7538f618986631e1a38f4365512194a60c844e0511f844a1aa2867d0cf0fe544761108267047917e633f85f8a2370b6c84446a98d520be283fc30920fd43fe2f690fe9f63141c7d851198cca43623dbc64b0f6d445e039827c9deb141c77a8edc9e3f3c7c40750d9894a192c86c50bfa1461ff485f45f99c72405c2fc51158f6642aa3acc1e10ed21d64167419b8efe4032007c00f0e4606660cc8059033544462849110a22704d483a51118aa64392887ccf511b53f3e4f68fce9dbf3b7c3fe50ff8ba643fa886c22521f9433e325855b219d43e6111830921f23a4e74982f8a1370ebc84d510b842207ca884c1e12191441e16d8e008137026c0bd4767886e1d9a872c64b08aa4392882c5110b0a33ca58ec5bf04ce3c4c58e823aa1bf115486f5103811e406286cc6eb0f321fec86c479b8f361f42841c41b21053a1613a8e849d4f192c22a84a50dd6) (q (ReplayFast.packedGroup 6 0x301c4a783b71dba203c3dd87f90a96288418686ab08aa253c33584a5076e0a5c32286271dba3bd4407879d0f4a1eec3db87f92112045407d856105aa0af438382cb1eb2151a603c3b7129e003c5e5866b094a3b7440787bb0ff23ef42a58bdb09ba2eec8904abd9da6301c4a78abd17c2003c5dc4abd86360c6455e4bfd894a0d4c7648ecf1dc110060d4840097f342ac6198ec88803100489a4bf78be2103a5e9c561040242025d0cba10ff912ae255912097a3172c4024bbb8bda3f325d4c80f1db92e8636c8edc929f197c4a78a6a96af19943b34b07844a43424a7cf99129d2b8e22b835308e92b6e3168627093d2b461a990b50fe92aa62a68afa929f2ea4583894f16ae197c5808ac317422b8c32f8ad108ae2a3c2fd83b70b8e1aac28386450c5a189c3ae8811101e39e418d8ab715520a1481587f315f619cc7e38ada97532d5c32f8ae316ae197c583894f17520c7c5474ba98cbe0edc2e38b97044229fa5d0c31f129d2c1e5ab865f0cc62c1a5ccc75918661aea251c4a31bed2e5e355850721a2204476e4b578642253a52dc0f9146b0524736494f8cbe29aa200c76709b10ede32f83b70cca31541908af4876f0edc3328a34876f100476983b68d7317043ae45df9e2a3efc889894e876f19945ab8b96848b425c73b8ec883bb18342dd419b8bd219a428484570d5617042a98b9b17461ae43a18a5b008207742568811101e091473c87bd21a21f1c3ce87bb0a6e18141db90c1033641ca200c6650802177c5abc31915f1177e3328b970803189c36886650bde177c313880716ae2e64322831b17422ea42e086b9102239e435585090cd2154c5cd874303c209145dd87c7080214da5e7ca5905792d5e3328bcf16de19945ab800f06362d825e7c665062e0c7c5cb4ba9979e003c5594ba38cd217042a98ebc97432fdc0078bd0973717048648fc30d712e66332866318ae198c3328b9906362fe25ccc6630cca309c32f8c53001e2f4a5cbcbd5001e2fea5cac65d0bde19d42944b938bf6103a5c8c40f15bb0e741bf45298ba615dc8018c170a52184474b869e9567298455947f1850219643f84ad7874e104254cc6d90d7d29861908bfc8a8b17dc31386290a8a119c10681c1049a07b252dc64b0b823b7c3fc472d8e1e1cb47b84a3f810602c2512c13f027219e47c749df8cb61b1a235cdf71aca11ac6f649db9b6236dc2358d5c8473098c11c49cf894211ac7d348e589be2e420ccc5d70331205e287910486bb176c1ae47fb81a24192342c2090d09091e06782468267019409947f58caa3c2a3e4c5d721cd1d6632a88168d93172c78946bd8baa3c3215cc1bf057117e60188f568b33152c2a7854318b5165e2e58f1303961f222c8c54f18a114361a98e850c62106c2a5904f1f52205a285cf0519ea44221ddc2850eb23c1217dc32b0c2d0b7e11289ce83bf11041f883ed1ede0eec8118fcc8333110430b416d8b9e41fa007c1df001e05b422a845706422b5a0b6c16d0332003c32582850d5e0b7c4078ef70b2e129460f8ed314090b7e35e8f0303e70c1c4e8416d8c9619b4357828503323bd435b800f03be1a0414b816d2242127425581f30a121644285850d19ca1ae426d880f07861e743dd846d11ca1a2c1a583910a960b741ab877b0e56073c64e8f070ff629520f9c64b0d5e3bd43f9880f1e061ae42de82fb13bd05b60cc800f03be192c336828509d207cc28485910d72203c3ce87a50f7643046768597094a05b484487f919ce11b416f82dd09ee13d41c88c8f2082337a2cbc597001d07ce32586af1dea1fcc3f886eb101e1ff43cc8f030d7216f44ed90e50a96448c2e082ed1742295a0ccc1990a12003c0f98ed314c107ce0cc800f0a12141c0ef86810b321294673831f1da629542fc807902ce056c0f98cc7190e0b3465545f99fee13241d58e908b33066400785090b2f077c7698a3e8333003c0ef864b0cda1a0414286af0fe21bac3fe87990d92448424e84ab11ca1a2c23682db0fea165c0cc84dd1735066632587f10ffa23942a586eb0f3212ac23681991da616642f785d50c2609e40ec8dcf0a320c8454c45998bf216622cbc34b0a9619b414286af172e3a445c985970a9e14645ca8ba31b9d1fd60ef86c9224212ac340849d1c7a135c71046c9850a192c357866d0fe21ff400786c921120b6c3fa8a2506422a6a512c6af050a19b4007864b0fe243943fe908905b628940cc8a02944b152c252864b0a2e42cc2a78ed30b322e845c647f5850a192c357866d0d921fc43fe908905aa3a9c08a90e5001e289456e87f51732296a3fac6af050a19b4007864b0fe21b2487286eb0f321294236854b1d4e04543fe908905aa0d2c51287f50cca14bc3fd83211f691fd6252866d050a1abc76987f495bb152c252864b0a2e42cc2a78ed318162e843fa4a258cc60c4c78682c10b3e18dc36849ff84260cea364c00f03be28940ef86af050a192c33687f30d921da44ff8fa513b528961908adc8d9319b414286af0cc60c4c73e8e4f0d9228945204ba3858e43a25d0c5ef1f992e662e99118972f19b414286af17320b6c34587fd19ce1fc23fdc5f50cf6151418f8f588feb192c62791111e7a312a2fcc5530a9e2e8a2cccba11e7a2ea22cbcb971e7a2e4a007c1df0ff6003c325866d050a1abc2cb85990bf23bd460f87f5101e) (ReplayFast.packedGroup 6 0xa2a151caad001e2a92115c22b178d09ae5ec800f17fd06d60da82450116253c331831f16b2003c18d8b648457003c5f741b5836a0914045894f063e2d54007831b16bd06d632283b70b7e253c2ad8edd102218e428e87bd0d56141c14b82a30bc60ecc3a186050f8e08ac0ff842704d606d2151c08b0c4e253c1228807076e3b7440784570c8a1b443dd86ab0bfa2da45a98f0f17360b24759428b8116189c4058a8c84ef0d442af851a84973e64045424581160c844dd422d8636022a114c43909f9022e045822916d60c7456a422981162f041db8663185a171c3228ad506322fa4142822520fa1aa210fc39f06f907a62838bd0838f1abc88641b583fe08ac0da81cc837312b4869868e836f181406e803120e61b94369872b076a073411586e0820306f411440b78b8e3cec76e408b939a0edc05b81e90b8e253c045875d0c8a12ac40787bb0d0e19b4508408b9422253c00783b70cc6022c3fe86d906323b74602408b929e19b404580b70cc6191434384a1035213fc281844109b1022e4a7808b17b6003c18c8c00811707a41db8ba1076e07a45d483b703d23b7432283b7016e07a42e387b90a3a071c4a78f37069a00cc3e981b9043e2fe435585070c5a189c40888090f7a1b741168687219e1a2425084ad036e0b545e984990202003c14482c9219209145308be1125e3b645f28bf30bc60ecc84f90730f8e022c3694245861a2f3a080c21f03720edc4a781e917f2171c35580b70a0e0a5c322890d17722f2c0808bbf1db21ebc5eb819b16b5040634384ad0f7a178c1d9909f20e61f1c08082f7051508b640887bd0d5619a43368bd717723b645df8bcb0bc60ecc30387c704562c9210fc1b9076e07a42e380b7129e197c322862d224212ac3ae8811101e2e8c3de87bb05463ef43368bd70bbe2efa0dcc94f03720c645f841e9929e198c18c8c08837302dc4a783b70cc61fe440187fd0f7a1b640dc85bf03d22f7c0078c05043e0c5c5bb421f8bca181c1338b4a83d30edc4a780b717421fe20dccedd18c502de4a783b70ab602dc32282970f6e06e4607854f18b630ac1168c40816f191414b83b7129e1edc10f81b905962af4116895d0762189c2f6854b0a86433437385c70d56141c76e8811048a138c610837715aa092c04f84df184a09dc25c8b5703d2326c03f81a7016d092e10f81b90c8a0edc4a787b705962af41d885c71dba20443c583d108360a5c11682451c7e30942a584e3184209dc30c4245876e06e4322894f0f6e087c1658abd052e08b42a586650cc6304478a8c2109ba30942008ad4845b171c35585610abe152c283845706a63b245fe82451022203c31c878b0f3a1fd434190531e322b8c23690c10202035c042814d0496045c4b287051e2a1bcc4a280a107fa08b484d42cb8ac2153c2af8297181a26644ca8c2904970d4c22b85c71d920914408880f0c721e2c3ce868320a63c64571846d0202035c0a68cca843f253c611821f17e6003c5e5421f86322b9a0dcc3b70f6e171c4a7854f0a9606e4125821f184630fc2f684590eb9087e12585d7076e253c2a7854b0cca189c22d8c290bda150c0e1821f088218542388c1107720b2a238c24b0bae152c1db894f0a9e116c61485ed043e110430a87b71dba20442718c2104ee2b5222dc24b076e1edc4a7854f08b617c42f685f318362dc42e38b9704422d1222dc7b7049606e41db894f0a963b7422cc8130986116a10fc24b043e2eec22c445b8bae3f3430891210956106c2794459876e253c2a78bd685973f6c60c424b876e253c2ad8c2b183e0edc4a7855b0f6e31041258c1d160a3b7440883b30b8e1aac2838323168e20145b9424b929e0edc2ad86270a9e316c2fb859906d6152c78a8c370cd630ac25287b71882115c35586451dba3bd440787a50f76121c84482cb17b506e61db894f0a9e156c2a58aff0372316c6208c4709be307478a84dd186d06e64a78c070cda2bfc1db87b70b8e1aac2b0854f0abe152c28386450c4e087c4b98c2312e230fc255800f0dce1d745f981db1022203c40a830d062e39d43ce87bb16da3d64345854705aa053c61882bd1e2a045460a847108ee17ac311845908b6146459e880504420ed40dc86d30dae0334125421f876e253c2a7854b043e30a461284dd18423c5426f8c10843f253c33683b70f6e171c2a7854b0c8a18bc31391210956115c007875d1022203c39b879d0f7611b4238868b09be0d2c28c811505aa087c60d8be50dce0c343f5421f8bae18ac31485f1086e415c3e48615043e027c1318545047a2d12603c3b7129e153c5eb8aff17962eee33286270a9617b42a181c30c52448426f8c07177d2bfe2a58aff1776253c1db855b168e253c1db855b15fe30ac61a8b730442253c1db855b0a9630ac61a8b7318821edc2e38547172e302c61b4c35862e307a613cded0a32370260cc62b0c520fbc04880a884ef2574313854b0dce08342f690cd0a860edc3db85c70d56141c78a837718220ecc25c807f04ee2d5a25cc62d0c4e12e409a849896af2cec4028b6a95ff064c1db894f0a9e156c2a58c5b187e265c4cd844116ae306c2718c3518322bfa5abc3b7129e153c2ad8b5718b5307e5ed800f1801302e78a8c1c97e32fc40078bc8981330140078bde980f175c21b8c5f0f911ede3318a6c8e0f05fc73945478486))) (q (ReplayFast.packedGroup 6 0x143c55d8af915060a142e3864f04d905561598155063a2c2a159c2b313e909b611186a882ab047c189815502b233220aac11f061e0acc0aa82db090e0c74136448782b218cc2878b6f16ce2c545ba86290a963362136c32704da152c5418a210a1e18a457c42bb8a22145410881f084db0564319850f0b4218ac34f8631180631545a484870c510556159826c823f0acc25284ad02b2330415d86410c560554640811f03360b0477c8103030a063c73f8c8d18d602040a780cd01631384058411f823e09b65a8831d1539055608f81591982190428785110a2a18ac01f82cd028a328c0f881f504be394c72a81f7042231ac65882bf199e033c4778ba70a8a15443a4411f82b233042888515052e0b5c0aa8ca303e207d412f8e531caa01e41088c6b19620a7c667826d023e322a136c50f010e09b42a6831d15f105560ac8cc105b60b6414b850f0a2a0b34640851d09e601e40aa81d51349147614b8159198218cc28785110a2a144c3158103134a1f740ea8ccf00fa14d4666837f0b1604dc3518b0889e704e40c58185031e322c6468c6b019a325c270c6f50e3a065215dc04700920aea256c2b3095a288418b89f4895b12b431585a11c5229b2256c30913cd12962888a62857732041668ca28567144415981e114c50ace2888515048607d4656420f8cbe279a0acc15919e6083c0ac85a90a1e168428882b3095a0cbc309848718b62f6c17781e10576129464a44ad865e0acc31585a1065238a40ac85a90a1e145430984870a462dcc17882ef062e07545d68c01060e129464c42b38652180425682ef09c213cc18b862b0b4238a428e82b289c312b417785450c5616841948e2905660cbc270451d8bda334a270c4e10a3a0c2c65845238566318a28ec26709c113ce287851116e22dcc2a68b6e89230fdc6874487895a143c28882690b22316a209c5c70c9e411c76e420f8a22145410742b38a1e14442af42618566148a10fc6550bbd056628881590b0a1a6c287821f1d6a0ea413083370a0505662c282ef0fba143c288821f1d6a0ea424884f3043a056474682610d3616843158e290826121c66944a598a212945d644878a1e151a209c62b0b4238a42d885b30c820c04198850519c6147210fc5850d361684315821f0a82104c179827b0bfa198a209c6330b5216c431f8511008e0114025899b0826126c4a38cdb12cd087e2c282610d36144428a821d03e21684636821f090e19942888047121e266c468880103c2259c6548c7b08fe3292332c5850b0209842d485a10c2e11244268e4c890f09842d485a10b0a185c22485b30c5630e417983290cc509862878261188a121c2c2854b05de0c5c5cf8bf50c522cfa2a0c50f0a221502130c261090d15061d4895884c3161434d85110a2a08740f885a90b66143c2d0862b05e60cbc194833118720984714854101ca0ea47cb8eb48cc738a47cb44878b0a0bbc3ee84870b0a0bbc3ee85110a2a08740f8850f0cca32b464f81e10cc62dba332c50f17aa161417787dd16fa327c0e58b24890f143c2888c4d1756121c5a245478a8e327a331cb5103962c522c2c5110a1e161410e822b0b52168419786168cbf28841848a6c8c8b1ce411f46298d9244047d2461581d2004600880a88bfb16a42d083350c2d151e2f68547175d17b64c5830b06122e122efc5c7173116fe10881ee8b3316a42d086128b171444289848d06fd158618588b08abf41e462b454798ae072c5a545458a1e14445d3854d175514761f784d889e7143c288807700ea162210fc5110a26087a256c51109591386287851121ad130e1d19044895b12b42ad854d18b912b628785111fba3152252c1cb168d121e0e58c9e88e3153c40b445b8d420eac65944598d9e109e1d384508803088458e422b875208aa1feca6314d6154c53443d181a60eee0a48194876f0e9c74d43b58e661cf21bdcdb909de38721bbc30b0d2d0d461c88e9c869b3c7c35d42f78b02160c03f42cb8c8e2e8a164c5fb07721062161c5f1009601141dc8e8e854717d433d90cc85170e741d3840e85130e74029848d004e0dea143c04b206909ae32a90b284d309a458041b98bd206e2134c32118c106d633781b4849719c41dd424988ae3b3205ec3c1017a1062122c76905f108b63b688150d7d08ae288850f0b1506e678281e1123e09220dbc21703a506d62f38e7a8337022c01c8037058502de5c184e08117189c1db808b129e02dc122819b0cd6129411581b51dba203c3dd8fbd09c6202c4038ac0836b066c3318aab129e09140cd8663001e08b455c419b8642022a05bc0b7036a0914045894f0cc63ecc18d83211da6066c1358aab001e2acc39d8b2c8337022c05b8ed30c4e0c84403831b1f6606d4122894f076e19142e381b70372003c112822b03362e5c5de422b848a253c045831b06420a8a0dcc3b7129e09140da80b701163ecc18d83211da606dc3228ab3033644bc5d941b7954e003c8978ab2816f092c122894f045a02dc1648bc4816f253c12283b7045606d404582970c8a189c4038321016e2fac0078bc2816f17942ad84571dba02dc3a18811101e20241a8834d04d218e43de879d0f7642040dc8aa30ab61d0c2e386ab0a0e19b40078ef5050e24645f18289036d08ae331894f048a08b411541b5836a0a2a164c00f17d90a2e045831f0642) (q (ReplayFast.packedGroup 6 0x38b436c8f050d76191c482451980261b0401c803b11863dec2de88870cbe0fbc18486c1115e0a1474983ef06121afa267c3ef002600e401d85bd1ef61582134c0390076004c045852f0a963dec2e983ef0c3e191c49f82690ed615b473c890311b62632234c73710221afa1f7c55113520c842a8887c80c715440314013909a0c8436088550cc611a4140884d06360c84009855110fa198c2e088630ca60fba234c84d0636004c33185510d82241c457837711e9004e009884d064221d21f7c307223d0f1e2dc83ee86ef170478842f588ba133a0b6cfa50396113c3fb4013909a0c6c00940358d82233c2a5854f18b22312009c0130aa20c52009c5510076004c2c3803511e223b444488e10636193c469816d11a900d62a8803505ea26a4451831b060a24a217ac6410616223c18d88a6806b154403185d70076161c360801500de07b463f8035120e22bc44588ff11ee240435582210bd20f1a01ac06f0d8200540f68c7f0076161c01c8551006a232c4518983132607843924035850201bc360801503da31fc01d8587007218043558035114e221c2ef8897063607844558dbd0a32377a01ac06f0d8200540f6803b0b0e01b40358035007201c417a8e9f0c7e230c18d81e1123a34446de823303710bd601c8c78802700e42a886c100da004c00a806f06ee268c47488a1133e0c2c32481ed05ea2414140846912fe072c3348ca088d315444cf86ab0d82231c01b80390076174c2b5852d12ae263c2a5867103c23d7c6ef84691ac10dde036806f0cca0bd446988890aa223b4478806d00d601bc038837700de1b0400a81ed00da004c6fe8de1059a3634334c321027119963328321103d1996453855113520c2c36088cf00da01ac00a803900de01c40f6890b05ea0b6c6e18dd90396078474f856b132d198e036806b00de01c434b42379bd6345c11b8dc0837308940dc45918cc6164232fc6c1044a088c44345518aa221320dac1e10369154632f9077109a197c2a8806f00e23b4c2c4867519b2196c368859f065238a232fc8491072197c42646638ab6153c4c6465f86360c84431800f105d184e2ea85ef0c25192e01c803b21c214bc2de9084878f0c2c2e685070396192c7138c4910221cdc1e387c68c971ee44078c48878f0f1c11f46498c8e194c474456b8ba615aa320c03700720c0c3a08b2a8ad700e401d856a8c7f00ec2c38c7f12f117e61a985f88c5710ac70945fd8baa277a2fccc491866389a2f6ca990fd1177e44e8c7f113116ce1a981cb1b95166601f8eae846b08d471345918aa625e22c2c58507e5162e2838eac8b0b0ee422845618b8e173c44b423b844608ea2afc6550f55154633087e286fb0cfc03087851eaa0dba1b1c39906c5026606280230042025c04c8e6721960df22a3c02d007a23aa2a2c0d1206d1506796808b056d148e0a1882c8a3b2c7c0ca451589be284a289c6711ebd14465108321136913ce50c84dd142d12be241812c893705740d7405980b2017424d44ad886a3c8224dc49b0259129619f836e89371c443c1836e890f0e1c374447187161ba20f1c0e303c5116e3718b81201d0aee1c9842f1d4212ba159c0ff05a10a7e0a08f4c84ef0e2483140f38c6616a436880f284df115423a426d82ae3c5a12cc165035d08ae07381ae843701ec09041cf82fa06ba0e6c0470096126a08ec5a10c561b1a07ec0eb07c602b207dc3e309a9003625784ab09610016390875f0e3e1ca4380814b005e080414e811d022e0ba41718005001a03f407d866d0c9612cc0e681cf0dd6172c3e1827683c70964760415981f2052408b415583f60b340f1411f8a961a7a079c50f023e2f540ac86330c56055410d869f0a9608ac0798313061e2c945be8629176d03ce08f8155043608ac18181590c6618ac350869f0a222f5c2878bd50b5216845ef85c70c9e03cc30b826f17723f5c136426f8c6618ac0ac869f0a1e2f545ef864f0b8e152c5cc8bc084db152c4878437088a2efc7cb87e5097a2f22079c50f023e2f5432785c702aa086c11583030c6618ac0ac869f0d420eac2a586810a222f5c484890d0b5216c42898bdb0b1207dc136826f053e2f3425b8bc920421aec207881101e62efa14fccbb1992324467080d9029e10b43b0426f8a222f5c2f0850f17aa171c2a5841b1f8232ba136c11f02aa086c196822b8c6618ac0ac869f0d420eac487850f17aa19042d085111c520cec5ef8165045609bc2c4422b8b52168430b80ef1f2d086e0aa850f023e2f540ac85a90c821684315821b1c522f7c13686130c2e08ac137c217057e2c942b08b7c8437144408f8bd70a1e2f545ee854f102e0cb408f8bdd02aa16a42d086010b32185c15d822b03ee085c14f83030a1e2f54324851117ae153c484890d02b232ec6648c9f195a324467480d9029e086c5ef85c7195e204431c851b071e17e40e5826e8437143c10d8bd4853f0c0c288811f17ae19a42878bd50c92153c2508c9f0d0e1ff436c8caf17be086e1898b2503962df20aac11f0656242c48781590c66190428785150c560acc34f86a102aa086c2c0827b00fe074c0b082bf053e2df2159c62b0b4238a45ef850f02b2190428a8cd304da09e459281d306160afc5be426d8a222f5c2878bd508e22f720aac6330a1e1444315845b0d3d047e159831d05660c5c0aa811f0606) (ReplayFast.packedGroup 6 0x1bac1a688f9050223621a6c02f06da35c212dc23d10da096c44042a5806200bc16a82ef11de194c15240bb850a0f4a049c81d0afe15f42a585e1006600bc25084c1096e19ac049895b12c6194422a84730cde1e7c73c85390a6e076c1b5834d119a17fc13880bb2266419a1a6c8db1211096e2be865d108a03cc406825b070219d440686b30cba152c2e0834d079e21ac1b68868879f03cc0cd8031006600bc6af85251ad90d7e46f8377122d041e0839086869b0c6c33a831f1dfa1a8416a834d10ba0d7c42c434d805e22b445488b30ca60a04183834c86bf0a043ad425b8cea2034359835e847b2114284823d0642096c436857710e50d7e25b845f0faa289212dc32110da0c8433a865d0d3a1a7c26082f110e6161c2e985ef0aa2184211ec6ab005a00c40198987103a26742bb85d304b618c41af88a51286233449c85cf04420ebc87e87310f0e08f484183ce806f197425b86790d3a1a842be857f05e600dc025867b02e900de33c84b720d211847d7803686bf19742bb912706be199426086968cf719ec75c425b8aee096a137c65104dd1a8e43b8321134109be019802f04dd19160b786450cc3269c190887a8c8b00c4019841287a70c5c495416f805a00c401986a307a625f4330893709a205bc36688e706060c3c44f8e27124a172c3e682230c891986351896f07a625f401680310c3e25521e9c661147a39f4473893712aa0f4c4b746a3907a1b0435d86a3105228f442146a3906e0f4e1d8802d00661964351879f0f160f4c2e888228d7718d4018802f126624d47278a3d06060c3c46b893112220a0c35d46c18d8200b4018883d0c3e20da360c63510691aee22b8659218242ec15346a388ae4302311c79d0e9e430431182a68d2f0bcc352468f805a00c488e446988d208fa1dbc2cd1e49004e00983b685ef004c17b428780260a1a346c0131729186e009861a8d17004c72846898026326a343c013130900ae009802a82f3004c0bc40938026024a04ec01301391a0e0098fd284e3004c138467b80263ada335c013116d19a60098b4081db004c076466580263a62326c0131d05192e009874682eb004c72d407f802601fa082c08b065a0cc43268181020a05d4198832d0302192a331c38506f9192e01086631eca192c3524663857e0a340bb465f9eb23782326ce35057a18dc147869f0c9715dc0db42339a3208cc6e34649896e13f2188ca3d0621121e021848684931ab412445298a523d62232c16508c919060a781088a4703fc2914277808609da05bc4e9016d18fe3568b068a8b00f42a241cf82ae073a31dc65515c5187e2e48ad08c3b191c5cd451f8b92147a08bc141022d181e07c8c76858b039416244a5870a129201ac39d006917b60668c968bbf032c51f45c381163ba215fc08b057d0b0604582c08b2f05fc7ec450d8caa1432188c3130621077e2eb81de8b23411472f45718cae165a2b5c64d13d915862608f928aa3111c7b042ab80660aaa2a7c5c3217115267f584ef218d045e07b8116890f036c2434541879209fa297c14101ee120c1f7895e8a53004c2f98e550cee3f84148808b0a51146e0b08a5f0a3619e4262451b82c23da228ccea50019133e2b88c66893f023480c40c38026393204bc989018e030c228844d012e17cc82a447795e2137c573446f8906402a232c4c70995116e016845a87df1bec3c180b300160dba173c02d01961b5a162c40b018507ae1e1833d06c102f600985ff0cfe0de42a480bf017a07ac7418ca7026e127a13fc0d3201d09a61c683951c1d08b6017802d19fd066e0b08540826307ec16682e7201204c208fc023004e05ea037c18b1d7501ae0188f1c80c7051c096403b88ee187423740398ba615dc83540378026011c4d54035891a014c013837e802b022c19782bd0582084c0df81d28027004c00a827f0336022c19482c4802b0fbc01d864f0b8e1b0401c8015115e0894354801500720fbc184888a802b00e41f78825061200e401d83ef195e20242278063101e1eec01b82d500de1b0400a81ed0c9e3c1433680350d11018e03186c1118e3c14482403980720fbc76e803a8073220c47a8063124e19b436088b5125a00dc16a806f002a07b41f7803b0c9e171c28386ab1022203c31c8e790f761fcc83d8ab318b2152c28d868d08ca245201bc01300c60fbc01d864f0b8e220c360803700720af4181806b125a22d447a89270d76204473c907b00db3b4c559406b802600e401b82bd06060fbc01d865f00d5018e031865f00d901c646d8cf51e0901b601c8013006e0bbc15e83030c7609fc03183ef007601ae32785c70d51018e03786c1002a004c0f683ef0076193c2e38883011600dc01c892d116a23d433a82ef0d3e0af42a5830300c6248c63f8ab31fae236a031c883125a00ec28b806f00e2180476985888077220c419851907de004c01c803b099e01ac7bd8897061223fc782876b0eda1ef440a806d12fe018c4bd85e504ce047a036cf7507dd01ae41284cf0a320fbc184806b00da179413385ed023f004c31d863705de022c08f860680db0fbc184851900da08b4782406b87de0c2428c86c1002a01bc0f6852f0fd201ac0368f050eda205435d864704d225fa036c8ff0ba6240a035c013011601b4035806f00e218042f282670c0e192c2a58e9f12fe31642c8452f87de))))) (q (q (q (ReplayFast.packedGroup 6 0x92c7e5831706060be41428b7a88eb27ec50283af0b96088c35790af0f861d644fe41c7816e152c2ea86bd04ca092c17d8507062e2c5c58c85c916361d6428687c3038e2c3216fc47505be1dac31c80b70a96099418b862904960c7c5998759167511d616f876b08ea1f4411f831704ca092c17d80b70a9618a42898b311622236c59145138c721abc2e48759166a2c4c59c83af044a42c216fc3170506092c2fe8fcb0606175416f82f888eb02dc2a58265062e18a41258fcb0606175471687c50fc211d45888759162511d63148e85063a106c53a847514ed0b7e26a84f51d0a0b7a05bc0b706563f2a231c2091fe102de7e585fd0652336433c846305f6186427a8b83016d11d632b82830b921d641a987c31f56113c2cd82f888e7092c26a85fc85f717f417d84f50496135217dc5d51f9617c417d424b84ca145c3b3824a87ab009c01482948497092c2a5863504ca0c5c35e823f20ee11cc18e847507aa2cdc26f8b3e88eb18a41ea88e5173d11ce54186291539092e31a8fcb08c6092c1948cd90cf22e0a19ac07d00f21312125c4630baa18c432d8635062e3f2c181823f016e19e466c82d505e20cd430c844504961a7417983a700fd092e46088fd049625aa1eac6af167a2db45ce8c3f1796305411185cb19123e9205bc0b7187509961ea857708c6279c2ea83d50aee18c47e5831705be0c0c35e826505f23e9416cc28513ed09961ea857708c6175431883170d023f2c11f803b06061af4300876b1cf22844531884f13ea282c33885e903c2092c0dc826511b614ec16b82d907161dd21eac3170d7a08fc1888a5d14aa280c18f84631f4a283c4f8854b221d0c5e7e5830f07aa15dc18b8ab106422fea18bcfcb061e1af418b907717090c5e7e5830f062e2edc1908a9e862f0f542a583171f960c3c11f8ab308e62ca436487c30f82288446d831f13d511ce14086710caa142435684570dd6144c3e186c9161e0c7c59743d59f960c3c2318a20862f0c5c2bb846307a90c5e7e5830f062e2fa4231cfcb0656184a209cbb705022e1218bc3171f960c3c35e841305022dfa209cfcb061e2ec218bc54b1f960c3c11f8ab306061af432d83170826118c35082d508e611d43ad8b790ae22ed223acb4d0ae22d82239cb210eb62c3a231cfcb061e19d45f4425d84ba26242dd4317862e104e18f83d59f960c3c5f443179f960c3c348854b047e2acc18186bd0cb62dfc5d88b2717ce2d7446d85cb03961f043fb431186222d0a0d6c28f03a506ae0d681ab062e0bdc25f84fb0c350c5e0d681ab0d060bdc2238fd486230c8453d42eb81e6190a16dc029004a118a11cc54d0d9108be0e982eb13fd075e18881d706360c6454e41d7861e393c18d8a4d08ea0b6c18782390cb638a42d385bd1c8a3f2c18d831706320a5c11381d71506104c0b583010c6e38cc51681cb0d5a141c1d883530fea187c6e28a691cc21f0c11785e50dc108e618d8a4d04720b6e18d8a5c84730f5432b850708e61ab423a84570472147c25582db0cda3f3a1e6c45707620d4c3fa84690f9613ac3c683cc8a3f0c6c5354239863608e453581cb0a0e15ac3e187f5145911d618d8a3a88e70c6c508446986a6395c3fa44138396147c51643d58636279a1e9c07b1dd50d161a28364857f0afc14781ec879f03dc63b43b5805a0354374436d828e12c43d3806286bf143c32e8642869b058480942a78196431c2ef42a58cee15b432e869e84df0e6c2059058847f3f2c2ea823e84b70c4c503423f8cee15bc634833519b108f67e584d684730c3c36641a39c6e40120b7c3a908a5048e0d281a100fd041e091802503a102ee1668522807700dc01d830301760c34083831b134d041e41188291892194c4078107106d02ee422803b0606198405d888d10321424018803308262254452831f0cea1a34442889b0b821afc4038811112218fc44940bb8176088c11088b3063e24aa05dc5cf005a00c4234403b86060c4c187803b106e20c40168031105219640838735106a208c2e88223047d00ee414803b02de00b40188893123625344b685c50446196411f81070e6900ee41f803b107a02ec26e8948817700b40188033005e115c32c8475020e1e8c39a875509be0a9c1418913111a08e43b2403b8cf205bc0188033005e224c48d894d0506196415387510ea618e43d08e27007602ec4b4416f906e00cc018802f08ae196423a87a30eaa0a9c141828111e5041e018802f0c4502ee2508c168127068c0d3807e806f05bc33086a30c8a2114019823d017606a41908987103a1974083857f0126258c25b86791e121a8447780370a060bcc4a189090d160a0449c82a5215a153a049c3210cba041c04985c112b60c840d4825b128609bc281879f083610d43c583d51271096e27189708127152c019802f0942024c4ad89430ca211543f2879b08e5041e1908509121219c431e896312b60d341428319125502ee11e884504b6041c4c3865d017618f44b140bb8b82242405d86710a12256c1a6c455069902ee05d88cd03c2229434783b50fb10d3632886ab006600bc375874d0f320a947318472820f211407986b3101a0c7c33a886d0cba1a7434f84a1097e12dc1778eef0702041c1a688bd06360d7a1a6c02f069a24f445c88fb06da07846b1434d8cde1aac2848033005e194422a84730f32) (q (ReplayFast.packedGroup 6 0xb9228ac5151c3e0e2c70b4515872a0e1c70c45138426086415e441f8dfe1c1437a86f3200a107c81f450f9a8240946f8450d8a1a034c06d8d148a1b342406b8da2895712ac69780cb1a11141e0a781431aa913ce02280df00fd138647187db1a7912ae06980cd19f111d62c2845288e7033c698439980960e6403f4471807a34a2234c0cf01aa33da22ec0f7025d107619280c4882713840594401808611c21fdc0eb08a50f561e1900e879b00fc01786d707631c2c26284790e890e963a28f231eb90de61ce848d02b6132a1b5c03f01ba3aba1b4c3fb204a3e24252435d81ae1b5c25986f50de2401420e80a286a7061477c42af81160abc3214345868a0d4c10381f91bb50d4e1a28dd303fa379a1a2c1fb041208146ea43179bba07e46f442fb82b60a1a178c20921b50b6e23f8593082e0dd212ac255041a07b2113c319044d0b56202852e84b7101412d42379a820fec6f8423387fe0fe46a44231846e08c411942bf83c2187215cc4dd149905a609a816885670e842294291896e140a009c0450025096e065852e848b0e8c349869905720d14321422f867e1dc43bb8f6d06e106f60de81d0843703fc1c982b309560db200bc209005e052c00b421187be41c20f4c0eb074240520edc5250521071e07b881a837f0594262416d9eb2084415f40bd80f2445a05bc2d5045e0a942ec824504360c840b681e90cb619d435084a1063e02f41898303016e1ac40e3835d135a06fc1a5825b05b6292c5248a0d03b627ba16dc45708da1e642278fa51361096e181865913d2096c50281db13ed06fe287853121ba00940df8f40838f071c16ac21b064205b4117867519b20c7c18980b705a90b6622b855e85ab0c0c2a58fb7135a271c4d884011385091610d8273045e086c33a832102da07a466c854b063e0c0c2fa8a8915423c143b58e7911b62b320f4c21b02da0c4c18781e906422a4a0f4c22f043619d466c854b02da0c7c1878303016e07a405e816d061e071c31a84f31429071e2ec850f045e086c33a8ebf017a05b4189830f0cb61ac40e386431daa0b6c86e4239a1ea1e6210dc24502da0c3c05e82d514760b6451086590cb6279c5218a5d0b8a115411c8a630cee086a11cc50705061abc33787b30471091616c816d061e02f41178a3b14420a0c357865906060a944f38a4314c6088c22a90a504890b660b6831314150b5605b8a68838300840e04295952e2abc53c862915d10a3e1478413050a2df2147c283082507a64f58a1d13aa100450d41db84ce06e20b4c1a102d1072e29289f2817b02f44dd80bd064228ea0e0c01f052902fe6128321159102f60b68313017a072c05f8b8f06422a5205fc0bf016e05b418980bd039619e432d81c11c66076c0f48e25141507a61a984e9089618ac50341db839605b41898a02839702fc27480bd051e19e405b865b038238cc0ed81e905aa10ac178844b03960b6419089c28397072c1a98dc885e319e47198e2505b313a426a85b314b90b5633c81c103d2076c14780bf017a02dc51481cb05aa389451642d589d2112c51184251b9907a60b6831303b227cc1788cd883b7070405f80bd051e02dc32c8a2b14ae17440e583cd1495070605f84e9017a07a205fc67902da196c16a816d0626280414780bd0cf205b451386590626196c26a8a451d8e115c5278e3303960d4c2348dcb094209aa05ec0bd0c6a448205ec0b7017a271c1908a68817b05b418780bd142e28847128514817b02f471283210b2a26fa05eca4d139a115c16c8659051e14ac14186af0bba19e40b683030d62284405e8e8114c63bdc3b48fa4817b214450883b903b602fc53185f7017a119c1bc81c11d9502fe35785e11dee19c47f7876906d63c1405f89f485bf0124108807e85b305b41898a0b064226c216ac4b71f590a3e4f383211359071e1ea83a506c2071a117c32902d906de1b190f706d105b60b68e4f148e0a3c0b681b7045e072c51887f50f86113c7d281d7142d05b60eb816d0cb638a42cf8e4f04e629720b6c28f0d5a06dc32d8e290b7a0b541418fa502da1da433386750cf2162c22e8a4285ab196c714859f04e62882147c9e70cb638a42cf8272836f06dc32d8e290b3e09cc505426b83b227cc17886a4845f196c714859f1c8a09cc516421b850605b6182816c83a7391426a41b785de196c71485a11c9e1b2c05b86b104d608bc16081d31e021a940db82170b12009410d422f8c6e0a3c0db8cd883a709ac72e819b02c2009433c81d3045e01f427b84c484d70bbc7d182bd03363bea132c07700fa09f2125c47d06d909266cb8d9b0c06367a11fc4ef09da386a11ac4ef1b1d07a626a8ec6838f06fc29840b788e602dc13283171f960c0c35e85d5047e08d40e389d113b2195c14185c90a0e1abc4f089dd104e274c3388457076206ac124826b0c4a1e243d089cf0c75071e3578223038e07a43b582d905f107a60f489fd0c721d642a587a913f508d605b824b04ca141c18b86af1f960c0c35e823f13ae088c0e38b8d17122dec5c5850d0caa0a143388457117d071e14186291f4a152c3b587690d4a18e43a782d5046902de05b82650d7a152c11f82fb062e0b7c0e384750a2507a62e583af216207a45d5831f169d144e13281c70b960c5c11182fb04961abc35e823f170e2e34286876b21620ecc5c5450d8d7a) (ReplayFast.packedGroup 6 0x2c60c580b087a7068c3a240b188d236e40588df887830394213437f877606540a78d6684cf099c3a243458e8a0b9e385871d0775099e386871117021bec87682670bbd0b265298a2f09be293215cce150c6237b2145d09d1ede168c297427d840a1532139c38b05a90986309859084b7149c149424f9bea08ce1fc8df083e3033406c8d3e8223290c52684e3145d038e52982b9148500de65b8cb50335004601b85fb101a00440b084c90516169424e804d1cca0e8c1c184e920de1804769856d0ae215ac40386330c4e3f9435980e309ee04447148121212a09842f2802505ce162428681f10689044601b880d093a038c00881610bf6013473284d881c700dc406801102c213241d186011da615b440386270bf60a2c2d28e39093a44a433d85d4818f20ac7c34037806e0f02055c2ef067500de00882730b5219d4359819a8023038c0888011006e180406380ab07d20f6c12780e90ad609f201bc0c7002204441f4860101560f6c127832b006e0c84074831b04fa144c30f4111818e424c05540118caa00442e48233018e172400886010642195408890710a01044640386331da60f4c18f8110849f093c8254233846610d424e42338a021272055c655018e3b4c30080ab0d2e3e341bf83e30d0502ae32a8011018e3b4c12d82c9074e08cc2af840908161fb405587b1093908ce16483a7018e1954008825b06423b4c18f8c710d2e17ec11943c19da60c841f942c98caa004476986010a0216f2119c2c90fda02aa01bc65b1c510046199860100223b4c2b68fb90642195c2324011878209cc2d6859f0c02031c406840f01ce059419081af09ee12fc1f5803701520044011857f212100de1e08165018e039c19081af0c02203420782730b5a13dc33a83310b3e0fac7698681006e0f0c2af831f18e208ca1e0cf29018d08ce23884bf09d2132c34f85150c560f0432e823306ca07dc31d440f874e13ec7b943c18a2a352c70b8d8f1bea033c16a423384661e5c165c0d101ba350212dcf7701d61402063c0c701c70c8477840c781c619547698321063e12742b8825b018e03042fd85d91cc9096e16580e30caa127426884f506421804769856d09421ec42af825a8597038c1908655093a0b2c7698501086a0fca165c1651f72191426440e3863e0c8432a8ed30d66180434b88070bf6189c31b863306360b2c197832b0582142c0719051018216940118add0782103a285c697100e18dc165832b065e0b04769865506420c7c18d86270c020dfc1e0c6830d96187a165ced30caa0c8418f869705960c6c30083c10d060f4c896833b060627244e289af1366142c4da43c19da61954190831f0d2e201c31985fb0d660dfc2b8858482233ddc08842cb8bf63ee41bf80e10182008c1e08b9084b73b4c12d823305951a5e76983210caa0fca12ec25d0fdd0f4e1d383d285972b1456182cb157d1a3e06a80d71be91a0e1d384f507a519ee7dc818706fd096e28a8d8f1a4235cc70b825b1a9512ae05b831488d311a4255466f89ea112a058c0b11b2119b60a481431aad199e1c8838b1c2119860a4814f1ad1195e27b85b08cab20342e4c3210b91194e6f182cd1bfd19161d183ec8c8703340698cfa8c7f36ac6be82cd1b4118ee00e866a8c7327244dd89b3001e26d2318c6031c2500160028dd08c5705040a58d8a8c532a6c5388309152513862708dfa8c47135c2d8461f936226d44e58377135d11a606c84688c3b08c44d646138286053c6c545fd9b2636143018d8e89c3375c29a8df088e7138423944d389a616c22f2c31f04f917660118adc8bab14dc71145cb9a2e34943018d208997172c6b243d387a6132a2e5cd770c0635ca2e4c9b9137e138c4de45bd9ef216c2058c1431a4602c46a745b3840a3a2a2d8ce1d1bf2180c71145a199de066a2cdcc271bf516561d384528b2334840588d4a8b1726bc4da89cb1e2226c22bac57500fd162672c8da6855b0ab476841118bf61acc1bf87ef01821694011828b15ba04422c2c7ef018216940118b908a630ee4269452f87da3e041dc83a30b220d0420743458a6214bc1a2819e87e727144de89bb13723b144e443c78b4e0f1a15ec5a10b620fca0d6c2c1035a0af22bec02b058111c601f84708ad701f42b5457180ee01cc26442e7806600b4173456d875616342b5c0790991149e1c383951bdd00a601481f0822317ec7ca8b928137044417f809a8a3f180429345078a0e147a293c94b0a4d157e1ce838083830704321455394e60c1c540455182923a2a2a7c15b1fbd15360a78e888a83010c020803d1a7114ee0178033005a3402286c50d0a7511c602184708a3f147c6a981451ab114c62988143029e360c3018d8885cf0b9c689450d81b2143229dc50d01ba0354685437f88220e741bf45378a6e2bd42a98af28a6f156c55445318286053c6c34487810e104a20ec0db007e050c81b9030877f037c046841d1e91016624180ff00b10dfe2fd841508220efc1bf426981b6065c39087230966121c134452f807e14ba270c0d909c111ce23984e08a0f0524283447381ba11ca058c083021202c438f82670ef10b9e68e86031a3502d6041802d096602d43788267014102d617386f5016914be02180411b0114ae024820d00fd14968028f351a0d147e0a58149028235ea28bcd971a2e15046f642e5859a))) (q (ReplayFast.packedGroup 6 0x99c0c68d34811f14342838479011e36146fa8d1706ce0672047c50d0a0e11e40c6808f033a098201dc3c30a0e11e405c8da71a1a035401d40b98172361468b8d9701a603d205cc0d9045a02e40ca422d81b2355c6bc8d050383093c80740b98e3a1c2c3a2812d06ce03fc67e408f8e3a1c7c3858b81011e40fc1b38d2a811f340c3a28d04807735746868d95011e35f2000c2d9000a00ec1d38a5f0c020d6423c86cf08b240bc266845307ee056c1f083dd038202e4145846905fe08b426b86b10d8600042458409215102e616c803b0c02116400283a70d9e114c1ee84cd02b63c548178a5f08f2102c56d90c5017108b61168d7c8173147c05c41c18c0200ec1d3800506b20b6436784590382114c1ee83c31e2a0fdc26b8e910a6e096a0e0c3a708a610341f084d70d62097205ccdfb1b2636ec6bb80d9068902d6385871d07a100ee01d84d5000900ee05a80050076123c24482d90d9e135c189830f0d621b0c0e080a8807702d452c82d906f20f0c23c80b9030a00ea05cc0b5091e0b641bc815b21d60fd42a187bf0d9e09643008589224213bc1fe8e1e807700ec2c440b58bfa02d416c80b9065a162205cc6cf000a00fc23c81430172132c01787450e221c2c38e82b101b20ae470f819d89de0672124c4d7000902d616c80b5000a0f0c124902f07460f1c1fa8321000a188c35886c50b760ee416442498b9617f423c85890a1a09240a18f6509960d9c1e840b58bfa11e436782590b1214341248f65068a132a000c0b50002345c6f88ded06a2350205acd251c3238541a88d50800314ec3338207016a00040a48d031ade349c1a8c4a501063e240594001800e12cc00086d70df21dfc05984a51a8d02d60038d711a3e35240a480b484b734947a78d50849f2e0438f83d0807714542658149005e172c2868351007637d412784ef04b50d4670f8e1909de10ea01dc2070c0600ec70b422d845a00fc6868d5d1b76369c6d881410e8a081c06a835086f715741ab42b19bea37ec06d83950dae01ac0fe82091b82375c6f482b11fc10ae6103860308021ba470b839105720f9c80b43678e3a1c7c3858b811fda04b2194c14303290b6600282bd816e135a124c58908f209242fe80f5828603fc058c51d0259023e3a28ea3201d00de07f881a800b33bc04780f5000a0eac8164005800a3b9c23c808f01ea02c483a816102ce00da07ac5b10163023c30080b108b1023e1968329016e023c25e8679000a11e431186951b7233c470080f51c3a37e40cd91250cda08146ba8d91005e00fc3a287110e161ba438e842d033908ae23b8ac683eb03340cb41f181b6152200ac32b0029070e069900a80930124294417b828210f2063c0e7018d04c60a0845c823b057411540eb81a6116a047c08f0163389400289cc811f180422583c3016212ec7b983c1000a0b24194831b02ee0f4a002c329000a05840479075099a0e9c2d8408f857a001201bcdb91aea36742d880f50cc203e483a819502b61c748988d90800b00147c680368077010c7454005800a047401b808f0c0200ec0bd8601011e00dc00280eb00770e9c7b984cd02ca0a2a002c32d0cf212ec01b808f0c02001440383bf1ee603aa002c11d006e00ec09884bb097a13cc2db8db90b6235d47008ced01ea198410b8005032904c6047803b01d711cc6dc837f0e3a1bd40038e1d1aea38046fc8661038600bc10284231d1500ee01b8f8d0c0212ec01b8f7307ee0fec1f2849301d619e425e811d011e0644023848d00fe16bc0988467063200ea0e1cd9d1e6a353a01dc5b70d0200ec0e1869f01160c520e1c1f705be085c2a081c31ab636a46998da51b5e36cc0a580cf0cc5070e0f8837f1aea38046768004823b04743588037016e1b3c0e18165099a0e9c1d18edb01523ca41b383bd0bba16ea0e1c0b71d8e00dc30081f51e42177436386270c5a0b6418e897507720fac1d181c31fa10b661d38f7308163f420fac6011d8e02dc2c7808f03ea0a2e1f9819081eb036406d8df2817305848134037806e03d405c81610516134c83a82bd8cf233c42d0428b81720c4c796403781ea02e40b0847907da0e8c82284cd0cf200da07ac0b9011e18041d380f520ba16540728a59032104c62d585b5083103d605c83a702c211e42668679026200de340816114b23cb4090829701ea00dc0cd8c85198a0514096820520120ba2098c4c3057902e620780b90262059483a85b082630dec89040b988ca04c405c8045081e0a2c25d84bd0cf201fc2138187094216c42a5837b1466291451382d9149d04c6207846507ee11e4208848d0261119619082c8884f19742bf869e881f023c207860108f2109c0c380b9031e16541e18d911b3a36e46ba8d23038e3a8c13f4427811e103c19683f708d236746dc8d4f0cc2121a207c60101620f0422583c307a711a46ce8db91c02348c80786ef0c810f360a083cc81630e9c0778450811f0634190808f0d9e338c047860101623b1c2c786cf05fe16c41e9811f21210fce09a848d15ae13321e9c3a708a6177423a41f588b216c2058cf6508f207d41fb80b102fa04c20fac08f0c021164058817b82ca41d4311408f811e410c164808f02fa0fdc7b284790263348c6ba8d4f07a63642047c2c91eca02c4047868108f20bfc0c5831d02f6141c01290f303ea38046c881311bc9) (q (ReplayFast.packedGroup 6 0x41ec46d8ab10a96155c2e981131d16130c048864286870c74190831f06360d0a1f0c12509fd0d262f0874286872adc55a8263150e170403683f322110c7618d806d06420c7c18d8a8706420c6c55b85e903c20cbc195832106360ccc55c8e4f156241ec3eb86df060f098417e42a386420c6c433832f06560c8418f8333063a217c151830706860c24429434386920d0c464800f11750d264c8800f12a50d0e11281e10bd20bf439f87d310fe21e4727907b10dd0c1e05b887f1f6e0c1c33a8225068619c40f085e905fa1cfc3e985390a961a7c045885a86870a8c423431d86420c7c1318343063a215a1a1c32110bd0c7615181b910e10bf663e833a85a7011c4a042ad863602dc1908638851f022c33c82ef1df61a7c25e82f683e707cc156428b8be21052138c28f0c7209c418c812884e3049425b827100222732138c129043e0c6c5344129824a12dc13883210d6e083c0944271843e049425b827100220a2a138c125098212fc1698271064d0a2e35b8aa7051628745208621146d0b4e09284b705fa0c8416942fd843e049425b82fd0022271a17ec125096e0b4e0948303015607ca15fc2031b8d087e10f856f024a13d425f84c10c35087e0929077098212fc25b84f50006199430d821f0d2a1a6c348833b057e0c6417e834917ee2b7a15fc12509ea12dc25f84c10cca186c34d833b060641dc09441b588c20e6c8268c8308bd05a61a1833a824b06d41908169015202dc09241b5824a06d4147c31b139906d605b863882d3075c092c125064204942818169051e110421c8fb31da60c7c4e589c5136a26f44dc89b7136626bc35585090bce08942e683af0ffe06d2147c169024a0c7c769828f139627144d989c713920afc4d7428f9dfa272c4e389b5135e0ddc4d8416986360492094ca43147628443108a20824b29b428184d907ba10d4221843f07c227340888129088210d420d84e91096213c51d8a2f024a29a453588110b82178c3de86050c12152c1fe85650ab6158c33f8a5d1e0e431429684110972276c3458d4d042a1982094ceff0876030c0b486a508b20c74209854b02520c6450889f514c60a3c16941dd88720442079c0f303b911a60798468855f03cc157409181e60242122c0f30489025e079809689a703cc28d419b81e6066a268c0f31879132e0798a24898703cc828425181e6094215bc0f3056d0aa607982a882bf03cc0af44bb81e639a2255c0f31e5d121e0798f62824f03cc3f74125890e29a203dc125024e009c03d836089330c342e14261844a088453941f384c207cc4ea44879f3619443238a3887a718bc1e943d7959632bc569430b86161862172c14505c90c3e1eb830e86fb00cc1be435d807a0d7223bc1510a3109f606c827c85b70e2416d42e583f60b92117c391045d05e607883a702f111d60ae80e7204d000625b800088e711fc1b440198032019409041dd8c16077218bc367062d11c61cd835587c60d52234c1bd0db60762233c4eb1c0d11960fe840088bb036c81b445b9b5a13bc703445188a237d222cc4b7124111466f88d411bda0da46cb444b8b4e24ea222c53d0b7d10f63878062887719e420844378c4e18b424c442d87fe3cd21b5c39506d5109e072840b0819108e1c9842f1d42103a20cc4bd097601fa209c5730ae9104609381251e5a04ca207c393096110361cd8450880f059c26243f18882175c1f84343a0be1a9208fc11f1f7506de1a181b68507115414143fb850a193c35442838d5e0a0c32c8f3e87e71f9c84c43ed8642038a1f4c5f7211d0f4e31b86a0878f03443c78f34877f382423e8d8c877b17cc13a9002877303cc203437f8b4a16b430842c181160b0431b869e86e70af424e436783f608146eb4351842a074217fc07b00e61142124c249151d08fe1a8823f05fd0d4611f8db6862715ec2bc807e861f0e8484642f985f218a2185c4370be2400429f416f81e2183c0b742ff89d636d217cc553060a0c2c55c42d9861229e215ccea91e690ac614d8a34855b287c504830513c90a2e50e8a670612278a133c0cd0825040677d86371c6902462dd809102010986184830b13f1097603d875684b7081c374424f819a121a054c0a914d509265448a85001e2a1a10fc5a50b5a185a054ca3b1442003c508409781ca025a04dc5f10831023e1d583a70c31000605b800109ae33ba01dc93f05f2088c5374001865600ec33c880b007600041908aed0642389456084df15c100ee33c808f016e12ec04d830d14da02a401d8a3b13ce282c51685f914b900ee001865d0ba600ec72584268153023c3b282c8813719e404784bd0606026c255808b05de1a7c2b7854b147621444f38a6301520bdc78d8a2d088a20442eb8e851cf227d446d8a108153152c2bb821f14b9026e05b8a6c811f0004534403b807219742c382ad1dad001632d84cc80030cac079832d00760b6400086cf19c5000600284d500763b9c00282d900020eac52f803b0c0241d403c858d02ce163c2ed83c30cfe056c26b86b10d86026c2fb8459011d00ee01d82d90d9e02b43008001000a00ec16c858f0d9e0f9c1f482490d860c4c05480211c7500ee00284d500020b6483a81670756093c52f803a849f000416c815b20e908b604381f0832b03942ca40f5867e0e141b940b9870e3a2a047c479011e369c6ae8d0d1afa) (ReplayFast.packedGroup 6 0x1946d38cbf1eca05846cb83ff18ea11e42418df11cba066c1ce804d004e1df2005cf8d1a2e011400480651b4e036c20d814309d2065c38f8b81001640440518ded0786405c6f8850308de02267b28d96801701946fc80851b2e3d94092400980ca369c06d8df9028613a465e8cb91aca03dc0048d17032e350c38e871f0e461bd43858b810e021d2c3ca881b18e6045c22a867305021fc432c86eb0dda1fa43cc80891a82011409284a108da0e341e4841d2022029c1498433001617141bd90bc811340fc2ef900501060f141e58805014100266b280f700ca369c06d84e9197a32e40898df7001240cc2b3871d201611bc7378d430dea12042428df1050219641ce86eb0f3211b420e81f705ae37a40b384f3025100267c68065025e121424080f71b4e036c0a184e9197a32e46a083ff032e350c0f8871d0e3e022439380090e02045c14086590c4a1ed417a84e4825f01946d380db028613a408dcba50e89044e032841b0942140a032c4e9022637d40328d9701fe37e427b8df708fa051c1c982d100c60db438687110e162e0438c86fb02363594235812f1a2e407c1f3808d202e143a097c0ff1bea00fc34780851f0629940b8829f060a0b846f583371bd1046e6fc84f71bee11f40328d9701fe018c38886fb09d2044c6fa815d003211d468b868f02360384094c42d1a81046e1c98147007e11f4031870b1f0607dc388879506da046c1e48ded07323a346f88dfb07f2156416d411b83ee3fcc2198df10aca05d46fd40659bf235fc6b280651bda044c6fa84e909ee37dc23e83930236350416582d50e8a37c438890170f2a0f0c3fd411b9afe35946fa817f1f1a165c3838d170bfe0fdc347811b078606dc0bb8e4709b1046e1c9847d01ee0504017803f085e1e5c21187930e1e04bc16e80e9866237a2032c34b1afe019423584f71bf101966bf8d650282044c6fa80e909d2046c0948f8d1a2e1a3c6fc84f700ca37da094c1131bea35fc6b28141023603a41c68033007e13a4165842f0f2e1e4c3c881f70e061ddc0bd835b052e07247be8dc082370fdc38383ff1a8103a61e183c901d1044e27c8df881d3440c68b40c39e42350205ec3b10e3901be23c829f00de3612049c3911bf502461e183c91e8637b2036c1430292361477c8d6480d33e346a0406588fa0aea01cc21d02e900763078504803712dc33c801b0c7a18b40e686a5003a186422384490185007600e84b700361a9410c86790c7a18b40e682f3024a1a24036401d896e01a200dc0b70036136425b82290b02160c2b7864909fe1a1c353401b8882006c2c185810072007425b829105a6024a00ec023003a000c08885d70be213443b24039807211042818065007201a616981aa80cb11040328023003a0f6c7c6828b15bd019622084fd0073007400d85830b02008c31a80391f0a30bc1388b0a8073008c25b82c315bd007600e80390356007401182c305a6044201cc4410a05008e2f7800f0331007600d857703be1a4427b880b0c6a29b4428821e803700740d5912708820dfc00d83f100ca019c0348614803b449c220837f00360fc428284c1097e00740338614803b449c220801b0a0a12fc1bf83f10bae0fac074866b042641ac1b280231b7d006e00d84410121006e22085d70c22449c26084bf0c3609e405e801d0036006430a83f506ca00e40e8832b058102f625f84c1224e175c30882190d3218541fa861b05de007400d8351207902468938503067239c2036c6a50672141201ec08701ee1c7438f86f50e161c5c3808c970e8a05c408b8f5d0ce60a0a01dce55037638ac86a4015810600f4069802d06ba067a007c00f0642004618d8638801f003c089801505460cbc1958321063e0ccc01d8011024a0c1a008c0b70982004425f866515b229f45678b030612188201dc00f02260054151832f06560c8418f831b066601b419a8e4300761792036c0b70cea05a435086a51dfa19742a582f918ca0a5201dc0b7050a098c13d82790d1a01b417c803b0ed61db439b881507ae024457b90f9062102466578a8104762a6a007cfb31c4a044c00a82a306420c7c18d833304c602441568ed307c202f425b8249023606e41848a77001e29fa08dcafb001e2b32048c2ad012102f63578b0315022a445628ae515fa088c2e283b30fbd0246712831f04ca046c05e8113002a0cbc195832106360ccc35982631da61efc729809102520be404584cb035a0b6457741ad8c7e08d427786528253116c0944091a24213340484129951606e457540919c4a19f42fa85ef012208fa089c3211365024617f81b4802b0c8418d8015153d01b6346867502250056151832f06560c8418f831b066601b405b8091002a098417e8129060e06b455a430782d2141217ec265101a046c55782f908b5098603680b706420c6c55c41ad896e004200ac06d065e19d4045869f01220c7c05e854b06420cac18d833304c6098400a82a5156602dc0d688db16ca2d8c5ae8651069106b63e887d70db21b7c0d68b6516c61ae45ae41ad83c206b2130c6750d6612ea0d6c5e9060d044e0458efd035a1a7c0b082f6812341dc036c31b00da0d0c2f7831d0d561adc197832b06420c7c18d83330d66098c2998e53156e2a1c430886504c229cc0f085e905fa173c6f08da11bba1cfc3ef82f9029e0b743e983ad0116)))) (q (q (ReplayFast.packedGroup 6 0x1bc40514067808e36140a280cb00f201d403e80671bea0e546fd82df1bae0b341ff902880cf019c6f683dd1bf1019e089809280bb35040038d17002a0f0c020801903ee01d403e8009029e3d3c46e80eb07ee10846fa840d0bae133c1c08fb305910056020801903ee01d403e8009197e019c0038d41013e369c0a780cd002a113405683f71a2e401401680650df21bdc27684b31bf237dc269805c802b369c0a781f700ea37d405c80ad1b4e005468b409f80ce3504003816b013e3ca468b409f8032011c6c2814500ea002402081f700fa00b4065809f1bea11341fb9017200a37b437c8113012612ca04fc0cb013e00b400c80471b0a051402081f701721b5c37a83ff0a4902e61c690171bd9019e03381871b4d019e020800904de37d400c81f700f201d403384ef1e42053c004826f1a2e1a3c0168df511ba065c42083c90e42067c1788ded085237ec1b1831314a1017682d8d651bda03e47fa40419be201040618d970172369c00c80471b0a03fc09787110df6017468b8df9093e03f46a090251be901760618d97005a00646f880b91b4e011c6c280ff025e1c443c18145008201d403e800902be0174347844d07ee120c1b784a5067a0d846f6415f808607dc03a807d001210043748dfb07120e141c38df71bda37d4871857b08a504be0238d85028a12ba05ccdf1008600640fb814f02be345c01680d3025e02e46fa412f80fa019c03a807903ee00646f880410186365c0af8d1701a600b4021800908a605dc6fd8217062637040978389070a37dc8718dec825f034c016814f001232fc0cf86e909da1c146fb8241025d05de00c814f008607dc1c58e8a82bf010403a80ac8187062c0208df100ea3d4406181811b4d030e68b80d3005a361400c81f7090606346a08405200a1be43878277038e37dc7b28d6480b30f7c6f640419bf237c4021801903ee010468b802d00b2369c0238d85028a030c6fa868f070e1b5c0c086f51b2e409409f40c3803201646d380471b0a05140208d17005a37c41ee8ded0302365c07f80c3019604fe0c38d4081870e1402181f700121ba43888593025a37dc23c833480b3010468b802d078637c4021801903ee01e40a780d300b237d41ee8ded070a03ac6cb8f530aa2359202cc0d3005a37c40218387046613bc3cb4041878637c400c83e307ce37d46f680591b4e053c06d83f9008101666f8833f0032011c6c2814504660104165817f00b2365a020c043071a00cc0fb86d70efe0aac03c807d001240ec3cb837d0945006603c807500fa37a43258215043a375c6e08dfb03660cc46d3815f02d200646fa81771be201041e18df907ce37b42cd833f06ae1dec3b9872f0efe07947f1824307ee25d411b40419bea08740b482151b8201d403e80790c96375c0fb80751ea2365c09f80db0062010436b86f5204a030a0bbcde9043a057c0b482151b8200c403a807d00f2192c6eb80410662369c00c8df501b607dc745814302a205246c28df71ffa359200cc15f00fa002400c83551bf100666f4815f042201f400483311b4e00641ac8df880330fdc10a821d0b3637b40b48dc1006201d403e80790c96375c0208dfb03ee002430087651ea200647908d971a823cd437c87710f0212cc7f18569028605446f886811b0a0de46fb41699bf600241ca8391071637d46f68df103d2124c1a0830a82bf37a410e8dfb02be0e541c8838b1bea37b46f8905b1bf1057e0fb8de900ea01f403c864b1bae010410a8dc100620cc46d38d1701a63a2c6d3813f828605246c28a591ac904be2698d64822701e40048cdd008e361408980ff025306046cb4113808e361403c807d01de0b7c6eb82cd042e37040a281f702561c4c3b182e3053204461968dea81670af42664047865a011c1a9818502ae35940c987cf1bd237ac09c8027003e15f414d89b0814f123c244815e80cb033415c81f480a30ea416f4009801237e200cc0d3019a030c68b400980ca00646fb84f71b4e00246c28a591aca052427a8df501b613a40cb871d0e461dfc3ca8051096a12346f883f9207640e47f981eb1bd9014603280511379019600c8df7001236140ad8479027e014600c8df709ee13d46fa80091b0a29646b280651a8213a46d380db0292065c391879500a2023406f80a707ee0444192897480a300246c280191bee13dc27a8df514b235940328d41031213a46d380db1b2e05240cb871f1702056c68b851711ba0e8c1e1805106c1029e790901d07863fe46f640659b4e00246c2815b009a3f7c6cb404d829208b200cc0091b0a011c250812509f2006423c847b1be23f940048d8504da365c6fa839309d235940a680651a2e039c7c68d4107fe0132032c02f001236141368d971bea055c3478065034e060c0038d4107fe3cd480386f91bda12cc0fb839880cb00247938d84803300246c28047094204940ab801902fa304a00cc0091b0a011c250812509f2019400c8d971a2e02143478df5094213a46b2814d065a0cc46f58de90c0e1c1438486f30f5a2994051840f0462024466140659b2e00246c280470942049427c8df509d23e346a082cb07fe021c05986fd0ede139a026c3c7078602b2022c10b02fa3b9200cc00914b23612004c0651bf200246fa84f51bee11f4092800b85a620ea004c00b001201946fc80190249002e0058d410012) (q (ReplayFast.packedGroup 6 0x2c6fb8383074e0eac6fa84631bf50086003800b1bee005c77c8d8501fe345c036800900be01f41c183a707560e740108df51bf6206c7f8820303fa11e46e08dd70076127200bc0291a2e01340b5800b1bee001c03680171b0a014c02f83a71bea39ac28b405f801637dc0048059080d014e6f48d651a2e001c036804d005a005c6c28053005237b4735900f069e3fa401f80f90e061c3c259815905ae04aa00bcd650052002c6fb8193000e002465f815b00ba01046f48017098a000419d4017809a05ac0058df7074e0eac1ce8df51bf637c428b80170de101760058df702b6002489084cd074e3d9a020c15b0d32132a014cd171bf2002c6fb8193000e002465f83a3005236140ad90eb098a000419d861d09ae393c1224029801637dc1d1834b00a6001c03680090052297c24e8d6508f20172014c00b1bee0e8c1a5804d00a6001c036800900b20cd4203834d1bd2359402e805f0082375c735900f0786438c1b082a50051017e07f80850e1a1c2c38c871d02e613740cb405d81fe02140968f4b053e1c3422b865917021c642368c6f047205c202cc0ff000e01b423c80210259013606980cd0099014e00389ba80431c2c010404d80d2345a010c71d0211004e7c58f34801713b400489c1000f00240058da7009a35040298d85000e37dc0098d1701a600846fa8df909da11f402c826f07ba37b41c7847680b3001c0298009092e0fb2010c0071bee0e4c0058da709e2004c68b80d300a63614004847d08ed004e0048059009a350479080130e2a1eb438880071bee002c6d380531b0a050c01f80091bf20174276805f0019004e0268d4101be014c6c2800b1b4e00dc6718d96800f002c6d380671ece01346a08007002605840b38de91aca01346a0800b1b4e00240c68d971bf2008413783c307c6345c06981c0804301346a080e500a636140038cbf1be2120c3a2829f0e260a5c14e872f1b823f840ec81d1037a375c1b3802103620b340f3815509c2090c29083b90189019e0298d85009a35040038009197e01bc6fa801302c2059c6b28de900ce31cc1668dd704be01d43a284831be101d6072826f084e102c2eb809880cf01346a0800b1b4e1c2c38e807501a6019a03ac0531b0a002c8198da680df01346a0818d00a636140378d65005e002c6d380db028600fc0048d97206611bc80587211be211e41ce84071bd20bc405d8dfb19d6375a037c08902c2002c6d380531b0a050c004806f1a2e070c46e847907920d346f6406f80a636140268d410016369c00380df09e60a1c1d18df11bda120c7ff8417006d019e68b808d12ee37e2029c04d031e3502026c04d1b2e014c03c800b1b4e01346cb80671bf23d946b28149019a001c0048cbf01ee01d40b38093099a02f434d8693032e37ec2778df504e637c482d8ded07220f3410181fd1b82375c0dd81d103da0a5c154832300de047a049c383073a0b546f8407980f211e40058da7009a365c0338f651aca033404983451b09024e0338079000211e40268d970016369c7b28d65019a00240ad848d21d637c46f68405070a0fbc39183ba80f3019c6fc800906e501d66f5800b1b4e03341588de880cf002c6d38df702a2002427681f50e423aac03a839300cd01d60058da71bee054427681f50e423aac38f8b810e3a1bd40268d971bf203340048cbd197237d469d8d170106028c05082a7200a174411085eb059e0e3c033c00d00b311e41f6405383163612026c0af001605ac0c88a590016369c0668d65009a1c0438f83ba809b35940058da70292093c0058da71aca03341dd8d650016369c0a490c30016021c6b280f90e3a1c5c0b983b300a605c4112871f170217ac1fb8da7001232f465c804d080a37d46f88df908e2345c13f8c6f0ba216747d240538016014c0b580af0321014e52c800b1b4e17b437a871d019a014a020c2cd0081014e1dd8d648083050c79c400b827e002c6fb80471b0a00240208479090637c41ce81be808302bc0c0800b1bee0104025c3a707460e742284041800e048c0c080471b0a365c07f804b1be210140208711025e03a2020c6fb0f06401481284a51a2e37d41088dec801700240238d850302365c00c8df501de11f40d080ff00c61c443c184a1000e061c6a0800b07420e6c6f68df1080a1292005c00b00fd006623e84eb043500560dd8f9c800f01046b28019002a37dc0a980071b2e06040c5818d1b4e36146a0847d09da033408d4041800e365c03c8f52802b00540038128802b01e403e8009099a001c6cb80191b4e3d946b280151b0a03dc0c68d41019a010400082b11bd5010600483ec802b001c6cb80410216014a003c0150032002400380671b4e011c6c2814501fe01d41f68479025a1c543d680931bee086c0068df5071e0162049c0671b4e011c6c280ff0032051400483ed08f204b43868701008232fc04f407580ce369c0238d8501fe00640a28007002a010465f807508f204b43868701012637dc04fc48b065a37ac303819b1ac901d6003801500ea37dc049c4eb1bf20f8c6fa407580120cd2033c007002a019c1f18df880cf019c6a08019029e08b46fa40679f1a001a02ec3e307ce37d422e8dec800f00541e180191a2e001c6d3814f20c209fa003c1871a2e02140168015078600640fb80071a82032c02e8da7008e36140a280670966) (ReplayFast.packedGroup 6 0x4034701833d214102ee05680130a06123c66b819a815b004c05640b989ea382a04bc15b002636b466b814f029237f400b8d6a8057034c066802b1a3212b46a2408b8116004c04b80ad815a382a04bc01301160fdc703850307f202e2045c08b07da0042045c0131b5a022c04b8e0909da270204bc08b07ee335c2468e0507f210147038d45074e025a045c3f7002636b409a912109de13b47038e0b1c120e9c05d84cd1a8a08f41e0402b99ae036406980cd1bd634646a28f2112ea0f641f28250802700ac0098e090116381c2759120811703040098e0901de024c0618d991c1602f40c181371f0e35ac04d814d01f202fc08c8703011603ec68c40bd812602f2045c18301163512061c09301de073a060c1851e4d02f60ab8cdc813743bc18783a107ba0acc22690170135022e04386f90e36401426f81728027004c022c4f71c15004e0ab80bd0026011409b8cdc808b055c0c28138802701146cc80bd091a381423c8e07070e03040c18d4501a240941b480130dee380c19e8b811c16022c68c83d52141030605e848d1c0a381c1fc838700861224247847902ae335c7178ef9004e04346b5802f0666001c06e80c11c0612943c283311bfa02540a5806081830e8c848835f099902f60c28ef081770fdc20280b98512381204acdfd03f608141008de11bd602546e3409d9bfa080404e8dc68163382c0369120815f0f748718e4f09b502b627a806c81573e346a240a781b603347058e0713023512050c1151bfa0a5c6498243029e3f846f082cd03f61cb4390832901b203346f581e31a89027e6d68dfd029e00bc259872102b60ca46c6409d9bfa07ec1048de103b6383204ccd6b19260a7a005c1f70092085410b820b000e37f47068de107220b34005836b01aa381c1f18d18812b084c1298fc4812713e4705404984260122048c3a709f606fa047c3df1e51023633b867f0991022e1f3808a8107164c20b8082811713dc26a4089898a19e4266408388fe03d2040c0db033901fe1d38f5a80fb13dc12c4079841a0122009c405002501d607f824a80b3008c521402b83520042011c3210023273415689cb0d5626ec3288023138e00444de84551da6271435c880f214a26cc142831b136900460088e25137219f415689cb0046271c2e086ab063e3edc18d8ed3136a26cc00789c5050a089433881e106ee100c4d8893f01163bf478482ef060612f44e0833b0d3e05b42128cdd1bc5008e0118fb31379008e01589c11376115415689cb0ca226cc339801113660ab44e586ab101a0c6c18f8059004626e44da8fb713860bb44db83af0bd60a141128fb0805711e44dd82ad139613a44d9801106360c7c02c89b5001e270c31085c70606162c0558f2b1df900a6015802880e700ac1f0406f80560a3a036c02b024901ae015817880d300ac20c40678056048a02fc02b0355017601582f680b300ac346405380560272026c02b1d19012e015866a809300ac3344047805603b2020c02b0cc900f6015864c807700ac03f402d9bc20b346fe400b828a002a015c85106422082014c08b00560baa010c3e7018d005e08180a70279002e0fd82cd0b31002615a8fe0800f002c6d3811106060024003800b1b4e00a46b2811d1a2e126c0708d410106005c6fb815d19ba37d41c9802d008e36140a389c10c3a0d7401d82b51bd20c5c10481bb1bf6008437b8b81012240fa01dc00b1b4e0024003815d1dda041a014c00b1b4e002400380171bee011c6c280291bd6270401d829b01d100ee08a89b1053e040425389c88053002c1968da68043020c7f385df1be2090c22240178016369c0038009197e131c2698d650016369c196800b1b4e011c6c28165000e002426384cd035e039c68b80e11a8233746fa80171bd237ac30e829b079e0edc20f8dd70092271a00bc00b0662369a005c00b1bea001c00480208017005c6cb800b1bee001c0148f6b1b0900a601d800b1bee005c6cb8f651aca0e9c0148d1701a6001c00483bb0e3a1c7c05e870b170201cc0b38c73207e028c6f48d4101020b34060825f1bad00ee0058df7002e365c7b28d650052345c069800700da00ec6a08095058a37c401e8d8501ee120c058403d800e005c6cb800b1ed637da01dc0291a2e005c6cb800b1bee001c036808300763614085813b1be21014133403b8052345c1e1800b1bee005c6cb8f651aca034c003806d001203dc01d8479016100ee04183a7098a09741fb8266805337e400b8d97000e002469d8df5004313bc4e0401782d6002c6fb800700da002400b802102ce00a46c280ff0076127426690eb12c211e41d38ded1be2012c0968df5067e3d2438883f70f06403201dc0210052361407f803f001637dc0b38017009a001c03680090d3637ec0b4803b080e11e4096871100d6370410a84f31e8a350201dc0170042002c6fb869b1bf60e9c1d1808f073a37d46f68df1000e00244e08f8d138e350411b842b204a08bc37c4029801637dc0038cbf00820172010c00b1bee001c0148d851df201746b2802100023bc2014cde9009a002c6fb800700da00fc014838307460eac6f68dfb006643ea014c04d002e002c6fb8009197e32e42698d6500420c0c7c68d41077600f429140219bd201346f5829b14b5005e0058df7000e002468b801702c23be46c280211bd200a402c84c48053))) (q (ReplayFast.packedGroup 6 0x382c07e8d19010a00246b58141005211e4721849d1cd6028c1e184db1f961652005c01f0016380c70583dd09b5002e00f800b09b6382a005c00d08f200841d380ef02ca00ec0098d8d001235ac07b8141005e382c0058331013100860068479002636340048d6b01ee0504096870b0e3a36b401083d11a31008669d8e0a803f003423c80131b1a00246b580f70282007c32d8e311f96391469d866f032a34641fb8d45034604b200fc00d08f2393c1d380091ad6004c6c684cd1de6059c14f8c93052e07541138f7e801b1274006865b1f9639147218594803337f40098d8d001235ac07b8a350652324c050871d0e1631cc166865e801b382c00680ef030201f2006ce0b1a7634640068e0520b6380c69d8d191b5a034c1d380091ad6004c6c68cd700fe127419a84070d0237f400c8e0d002e158413e8f250a6210240038297192611a40b740199bfa00246b580131b1a00fc1c88209013d00366d680131b1a00246b580f7090602d440d4009803e00346cc80091c0e057401a801f0012024c703400d8026363407f801f0012381c00680190122004c6c6802d1c11006600c80211c11006600f80091c0e05740128d451c16061c00c40258026363407f801f0012381c043802500ae032c0678d191bd600c40478e0280630024703801f02ba014c70687130ec61c340098d8d006237840198e050736011c6fe82cd0d0900ce29a80828063007c0048e0701de05740098d8d007e335c295820d0736381419f80830daa14cc0d881ef04ae09342439070804b021c0098d8d028e1c4437d870d01fe007c0048e0701de057401f8c97048600946f580531c1a3a1c6e3821300760e841cd8e031c0a00cc19f808308ca1b542998de1036207ba012c0131b1a051c37d801f0012381c077815d007e091c6f080511c1a0e5c1038d370a8e380c1088d188013007c00480311b3203240708d45004a38240098d8d01fe0efc1ff8ffb00c5009600f800900ee335c012400980120086006801f1c1613dc1b94009802636340188d9901fe00fc7048147072600240108d191f061c2c01640218012007c7058e09002636340a380311b3203fc0108e031f1a35142a28711005b0efc03140099c16382400f815d03ee016c01d80371a320084701802d07860024706817500aa3812004c209001237f2016c01f0042380c0188d990026363424f8d4508e638141cf8e0d005a08246fe403783ee007c0ae803707860f24701807b013a013415a82bf1c1900de02d8e090726004c6c680311b3203fc01b803908660efc21e8792807313ac70440379c1213ac02d8e090726004c6c680311b3203fc00f815d077e01d403185650e223e1c7068795012a00e47f98e04806335fc00f400d803e35fc006401989f23372006c0191c0600c4704838f002636340a38479003e366407f80630e221c543ca87ad006e003470584f91c0e010406383c30ff602aa020c01f0062382423c80131b1a366407f80630e2a1eb40a380191c060e3c01b800d1c1613e470389511f0e1c345c0870b007e346404283c91f06035c04a80a5056a0ce4118403788f200c470480131b1a366407f80630e22125c00c8e03071e051c00f815d007e13a42758e0b1c0e33741cd806701fa07dc68c83b50a8e37ac6a28041084d00d60c08cdc806300c425a8e0b1e5a38f426b403199ae009400f4019803e335c00c83a3004b382c0ae84f70049006600f80131b1a382424b83410062382c6968d7f1c0e00646cc4031803e00c468c8021011e13f2018c4e9002610dc24b8e0908f2007c0ae8d8d19ae35fc80b8d99078603fc03187110f2a382c27c8e07056e0e4c06b842f0cfe1242016ce0d0013080c0fe8dc700123782014c0370e1a2e0413f83c309a9009e0e984d6803f36b466b801f09d213bc2768e071c120e9c26940258112066a00fd1210162004c6c68dad0056007c23c8f652016366200fc0b11b5a00ac0b080131b1a36b466b81211eca066c0138d99003e11bc702401f873a023456e40178026363480d8ceb0059004e00b80131b5a007c27784ed1c0e382c704815b00fd007e00b808b002636b40188e0902b6007c7218335098a0bec1d183a7075638147018e071c1a010c019854f027a025c6cc802504d2019410381fd1a8a37ac12a8de0803f00c470480131b5a00ac030804f073a056c00b80131b5a335c7f2854f027a0a2401a8d6b1b32009c00f810d021e12ac04683e90ace0d7c7c88029058e324a030c0131b5a00ac0188e0902b6005c0458e050086018470383871fca153c09e80971ad636640138197052600bc032871d0e460f0c0cf8d450efe1e5485081f70862380c19f83c906e234642aa84f307563832030c03101723822015c0db0056381a018c013094201cc8904017802636b400b8e0909da02b200bc48d1c0a1224247815b010211e40098dad0062025c05684ef1c0e382c1d384cd014e005c1c280af1c05005e021815b002636b400b8e0d0d36014c6fe85b3000d005e1d3804302b6004c6d68cd700c237f400b806b1ad6001c1038550814f034c0538d1880c30824021808b002636b403085b30f0a37ac1ba80f10a5614d46f040ad81024482018ccd7005e00c46b58dc7055e1ad2040c0131b5a02ec6b58149015a140c2468e051c0e13a423c83870116004c6d6808105261c741e1877f2076) (q (ReplayFast.packedGroup 5 0x1615680b703ae02a2001c31500090006177800300020cec082805f20ee090c003832709320a340ae830119ba112a003c00105de000c19d805f034a01bc1f64001800641dc00080070c320774121830d001200041f64009a0ee0c9a003c56f0a960c341819077144228440388a628007003c199827b04f20cbc003800301c5001e025806d003a1a92001c32f04f609e403486a500ba412413a910b0b021834307860b07a619e460b806f04d6006c0018921092a04cc09a8127000e16e420a822a800f03cc0e2803d068d00160f980048003000477f4005800a001c0538dac800f00140038d45019634640688e0701fa382a003cf8d000a346406a83331bd500160028e09000e119c005800709d2001470480131b1a00246b583bf09da36b470580ef01360e92005c0051c12001c2758e0701ca13b46d68013077e36340048d6b01ee0504017803f00c61c343888701001a1ba400590ef0231002e1d0800a801b001470480131b1a00246b580f7028212a408c400b83ee02740b1803a800f0014003800b0026125c02c4007800a38240048d6b0016003470590ef0026363480b83c307ba0f9c7038d190726005400b8d99000e1bc43c9903f085e35141fb8706800f001470480131b1a00246b58141005e1c3c755906d0262001c258401781ee403c7518062802b0014058400d8026363400483a51ad5002e0028013077d001e16e8dfd0672001a002c0131b1a00246b580f702823354668800509d2002c6d6802b001a350c0cb871d0e3e1c2c380874518e6045c23c84550cb20a0416b8fc91bfa1d3480d82a104063832003c00703f2081c0ff8de11c1a00546e3400d800a002c6d6802b09d2004c6c680091ad60504017803f033e003405c8e06801b00140058dad005613a40098d8d001235ac0a08387072a381470681970e3a1c2c3a28c7308f2005a005c045000b002c0098d8d001235ac00283a3073a381400684830e8900367018e070026363438887831ffd00160058e07002636340048d6b01ee05040028165037e133423c8681025a1c4c3888763003237f400682e51bc201e4003820505d100660098d8d001235ac0a0802f007e011c34d80071c1a03741ca825a801b0a5c0098d8d001235ac0a0802f007e37f46498049000e037410286e9206e0e5470181cb1c1900160068d990016381c6d680db1c16009c26b800502ce0062006cdad001235ac0058e0701b6004c6c680f70282003423c82e7025900366d6800b1c0e036c0098d8d080e148c0098d8d1b5a00246b58e0701b637f41668de114b60a5c7f08c928017382c1d3800b1b5a0594059400b8016029c6cc80131b1a) (ReplayFast.packedGroup 2 0x883190046284401189e7000e00240058a690006000453586471d6220242278004800314441118023000e173c0008a1107f62972005c0230012001c7d080230012279c404844f1422001628882231d29000600083bd1f6d000e002800280130014107400794da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23370 : (runProg 6 (evenMask 217) (s23370,get4 s23370 0) p23370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h63 h64 h78 h86 h91 h95 h96 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23370 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R (R Z4792 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u47 Z1988 47),(R Z5583 u63 63),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨Z2859,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z175,(R (R Z4117 u15 15) u63 63),Z175,Z175⟩,⟨(R u57 Z1239 57),(R (R Z4919 u15 15) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2202 47),Z6194,(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3052⟩,⟨⟨(R u1 Z404 1),(R Z4350 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1498,(R Z5051 u15 15),Z1498,Z1498⟩,⟨(R (R Z2504 u111 111) u128 128),Z6740,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3413⟩,⟨⟨(R u95 Z734 95),Z4683,(R u95 Z734 95),(R u95 Z734 95)⟩,⟨Z1816,Z5334,Z1816,Z1816⟩,⟨Z2709,Z7220,Z2709,Z2709⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3976 u14 14) u15 15) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4825 u14 14) u63 63) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2035,(R (R Z5760 u63 63) u106 106),Z2035,Z2035⟩,⟨(R u57 Z2927 57),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4178 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1310,(R (R (R Z4956 u15 15) u91 91) u106 106),Z1310,Z1310⟩,⟨Z2242,(R (R Z6400 u64 64) u128 128),Z2242,Z2242⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4402,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u95 Z1589 95) 96),(R (R Z5088 u86 86) u91 91),(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨Z2599,(R (R Z6873 u64 64) u128 128),Z2599,Z2599⟩,Z3471⟩,⟨⟨(R u96 Z790 96),(R Z4725 u63 63),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1857 68),Z5403,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4023 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1102,(R (R Z4872 u14 14) u78 78),Z1102,Z1102⟩,⟨Z2070,(R (R Z5834 u63 63) u109 109),Z2070,Z2070⟩,(R u121 Z2943 121)⟩,⟨⟨Z328,(R Z4224 u109 109),Z328,Z328⟩,⟨Z1337,(R Z5008 u15 15),Z1337,Z1337⟩,⟨Z2287,Z6494,Z2287,Z2287⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z548 4),Z4530,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1689 65),(R Z5181 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R (R Z6981 u64 64) u128 128),Z2659,Z2659⟩,Z3540⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4744 u14 14) u15 15) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),(R (R (R Z5472 u63 63) u91 91) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4065 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1178,(R (R Z4896 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R Z5870 u63 63),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z365 68),Z4290,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1409,(R (R Z5032 u15 15) u109 109),Z1409,Z1409⟩,⟨(R u47 Z2406 47),(R (R Z6670 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3341⟩,⟨⟨(R u68 Z587 68),Z4611,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1760 u106 106),Z5229,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2681,Z7097,Z2681,Z2681⟩,Z3585⟩,⟨⟨Z935,(R (R (R Z4763 u14 14) u78 78) u86 86),Z935,Z935⟩,⟨Z1964,(R Z5531 u63 63),Z1964,Z1964⟩,⟨(R u53 Z2807 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z4797 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2009,(R Z5697 u63 63),Z2009,Z2009⟩,⟨(R Z2883 u64 64),(R (R Z7762 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4126 u86 86),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u57 Z1251 57),(R (R Z4927 u15 15) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2219,(R (R Z6232 u64 64) u128 128),Z2219,Z2219⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z4365 u63 63) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1509,(R (R Z5055 u15 15) u63 63),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6781,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3420⟩,⟨⟨Z742,(R Z4690 u63 63),Z742,Z742⟩,⟨(R u4 Z1827 4),(R Z5353 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z7246,Z2715,Z2715⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3985 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u86 86),(R (R Z4843 u14 14) u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2042,(R (R Z5782 u63 63) u106 106),Z2042,Z2042⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4189,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1316,(R (R Z4963 u15 15) u91 91),Z1316,Z1316⟩,⟨Z2253,Z6430,Z2253,Z2253⟩,Z3105⟩,⟨⟨Z493,Z4414,Z493,Z493⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z5107 u86 86) u109 109),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2607,Z6910,Z2607,Z2607⟩,Z3489⟩,⟨⟨(R u96 Z794 96),(R Z4730 u63 63),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u68 Z1863 68),Z5408,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R Z7440 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4038 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u31 31),(R (R (R Z4878 u14 14) u78 78) u109 109),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2076,(R Z5852 u63 63),Z2076,Z2076⟩,(R u57 Z2948 57)⟩,⟨⟨Z334,Z4244,Z334,Z334⟩,⟨Z1343,(R (R Z5014 u15 15) u106 106),Z1343,Z1343⟩,⟨(R Z2292 u106 106),(R (R Z6530 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z557 4),(R Z4553 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1700 65),(R (R Z5191 u63 63) u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R (R Z7021 u64 64) u128 128),Z2665,Z2665⟩,Z3550⟩,⟨⟨Z879,(R (R (R Z4748 u14 14) u15 15) u78 78),Z879,Z879⟩,⟨Z1937,(R (R Z5480 u63 63) u91 91),Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z7540,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4077 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1189,(R (R (R Z4900 u14 14) u63 63) u78 78),Z1189,Z1189⟩,⟨Z2145,Z6052,Z2145,Z2145⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z372 68),Z4302,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1420 u32 32),(R Z5036 u15 15),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R (R Z6686 u64 64) u128 128),Z2454,Z2454⟩,Z3355⟩,⟨⟨Z595,(R Z4625 u109 109),Z595,Z595⟩,⟨(R Z1764 u106 106),Z5263,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2692,(R (R Z7127 u64 64) u128 128),Z2692,Z2692⟩,Z3593⟩,⟨⟨Z950,(R (R Z4768 u14 14) u78 78),Z950,Z950⟩,⟨Z1970,(R (R Z5550 u63 63) u106 106),Z1970,Z1970⟩,⟨(R u53 Z2819 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z4812 u14 14) u63 63) u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2025 u111 111),(R (R Z5716 u63 63) u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2906 u128 128),(R (R Z7802 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4145 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R Z4935 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R (R Z6346 u64 64) u128 128),Z2230,Z2230⟩,Z3086⟩,⟨⟨(R u65 Z430 65),Z4373,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1533,(R Z5061 u86 86),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6808,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3427⟩,⟨⟨(R Z753 u111 111),Z4700,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1834 4),(R Z5372 u63 63),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3993 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,(R (R (R (R Z4860 u14 14) u78 78) u106 106) u109 109),Z1087,Z1087⟩,⟨Z2055,(R (R Z5795 u63 63) u109 109),Z2055,Z2055⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z302 u15 15),(R Z4196 u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1325,(R Z4973 u15 15),Z1325,Z1325⟩,⟨Z2267,Z6454,Z2267,Z2267⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z518 u15 15),(R Z4473 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5133 u86 86),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2611,Z6940,Z2611,Z2611⟩,Z3527⟩,⟨⟨Z811,(R (R (R Z4735 u14 14) u15 15) u78 78),Z811,Z811⟩,⟨(R u53 Z1879 53),(R (R Z5421 u91 91) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4048 u14 14) u63 63) u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1158,(R (R Z4885 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2081,(R Z5859 u63 63),Z2081,Z2081⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z341 4),(R Z4252 u63 63),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1364 u31 31),(R (R Z5018 u15 15) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2388,(R (R Z6565 u64 64) u128 128),Z2388,Z2388⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u4 Z564 4),(R Z4567 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1726,(R Z5207 u63 63),Z1726,Z1726⟩,⟨Z2669,(R (R Z7036 u64 64) u128 128),Z2669,Z2669⟩,Z3568⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4752 u14 14) u78 78) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1948 u46 46),(R Z5495 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2763 53),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4104 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1213 96),(R (R Z4905 u15 15) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2159 u46 46),(R (R Z6100 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z379 68),(R Z4310 u63 63),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1438 96),(R (R Z5041 u15 15) u63 63),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2472,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2472,Z2472⟩,Z3375⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4645 u63 63) u109 109),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1788,(R Z5306 u63 63),Z1788,Z1788⟩,⟨Z2699,(R (R Z7157 u64 64) u128 128),Z2699,Z2699⟩,Z3620⟩,⟨⟨(R Z967 u91 91),(R (R Z4778 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1974,(R Z5558 u63 63),Z1974,Z1974⟩,⟨(R u117 Z2835 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3902 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z4819 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2029 u111 111),(R Z5742 u63 63),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2910 u128 128),(R (R Z7832 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4170 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1299,(R Z4946 u15 15),Z1299,Z1299⟩,⟨(R Z2238 u111 111),Z6362,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3094⟩,⟨⟨(R Z462 u14 14),Z4387,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 (R u95 Z1582 95) 96),(R Z5077 u86 86),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨Z2576,(R (R Z6847 u64 64) u128 128),Z2576,Z2576⟩,Z3443⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4707 u63 63),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1848 68),Z5388,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1097,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1097,Z1097⟩,⟨Z2064,(R Z5816 u63 63),Z2064,Z2064⟩,(R u121 Z2939 121)⟩,⟨⟨Z316,(R Z4213 u106 106),Z316,Z316⟩,⟨Z1330,(R Z4977 u15 15),Z1330,Z1330⟩,⟨Z2275,(R (R Z6489 u64 64) u128 128),Z2275,Z2275⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z540 u91 91),(R Z4509 u63 63),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1649 96),(R (R Z5152 u86 86) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2635,Z6964,Z2635,Z2635⟩,Z3534⟩,⟨⟨Z833,(R (R (R Z4740 u14 14) u15 15) u78 78),Z833,Z833⟩,⟨(R u117 Z1900 117),(R (R Z5453 u63 63) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4057 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u95 Z1163 95),(R (R Z4891 u14 14) u78 78),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u57 Z2091 57),Z5864,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z351 4),Z4269,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1397,(R Z5025 u15 15),Z1397,Z1397⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z6628 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3331⟩,⟨⟨(R u68 Z580 68),(R Z4579 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1736,(R Z5220 u91 91),Z1736,Z1736⟩,⟨Z2675,Z7071,Z2675,Z2675⟩,Z3575⟩,⟨⟨(R Z916 u86 86),(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1954,(R Z5504 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2784 117),Z7578,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4112 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1226 96),(R (R Z4914 u15 15) u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2189,(R (R Z6168 u64 64) u128 128),Z2189,Z2189⟩,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z392 1),(R Z4325 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u31 31),(R (R Z5046 u15 15) u63 63),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2495,Z6719,Z2495,Z2495⟩,Z3385⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4674,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1808,(R Z5313 u91 91),Z1808,Z1808⟩,⟨Z2704,(R (R Z7187 u64 64) u128 128),Z2704,Z2704⟩,Z3637⟩,⟨⟨(R u4 Z976 4),(R (R Z4785 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u47 Z1982 47),Z5575,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2845 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R (R Z4793 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1990,(R Z5585 u63 63),Z1990,Z1990⟩,⟨Z2878,(R (R Z7747 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4118 u15 15) u63 63),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z4920 u15 15) u63 63) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2207 47),Z6208,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3060⟩,⟨⟨(R u65 Z415 65),(R Z4354 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1500,(R Z5052 u15 15),Z1500,Z1500⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6747 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3415⟩,⟨⟨Z736,Z4686,Z736,Z736⟩,⟨Z1818,Z5338,Z1818,Z1818⟩,⟨Z2710,Z7227,Z2710,Z2710⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3977 u14 14) u78 78) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z4838 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2036,(R (R (R Z5767 u63 63) u106 106) u109 109),Z2036,Z2036⟩,⟨(R u57 Z2928 57),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4182 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1311,(R (R Z4957 u15 15) u91 91),Z1311,Z1311⟩,⟨Z2243,Z6410,Z2243,Z2243⟩,Z3102⟩,⟨⟨(R Z490 u106 106),Z4406,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u95 Z1593 95),(R (R Z5090 u86 86) u91 91),(R u95 Z1593 95),(R u95 Z1593 95)⟩,⟨Z2600,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2600,Z2600⟩,Z3472⟩,⟨⟨Z791,(R Z4726 u63 63),Z791,Z791⟩,⟨(R u68 Z1859 68),Z5404,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z7428,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4025 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R (R Z4875 u14 14) u63 63) u78 78),Z1129,Z1129⟩,⟨Z2071,(R (R Z5837 u63 63) u109 109),Z2071,Z2071⟩,(R u121 Z2945 121)⟩,⟨⟨Z329,Z4230,Z329,Z329⟩,⟨Z1338,(R Z5009 u15 15),Z1338,Z1338⟩,⟨(R Z2289 u106 106),Z6508,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3203⟩,⟨⟨(R u4 Z551 4),(R Z4549 u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1692 65),(R (R Z5182 u63 63) u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,(R (R Z6991 u64 64) u128 128),Z2660,Z2660⟩,Z3543⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4745 u14 14) u15 15) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R (R Z5473 u91 91) u109 109),Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z7512,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4066 u15 15),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1182,(R (R (R Z4897 u14 14) u63 63) u78 78),Z1182,Z1182⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5871 u63 63),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z366 68),Z4291,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1415 u32 32),(R (R Z5033 u15 15) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2412 47),(R (R Z6672 u64 64) u128 128),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3351⟩,⟨⟨(R u68 Z589 68),(R Z4617 u63 63),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1761,Z5231,Z1761,Z1761⟩,⟨Z2683,Z7100,Z2683,Z2683⟩,Z3586⟩,⟨⟨Z938,(R (R (R Z4764 u14 14) u78 78) u86 86),Z938,Z938⟩,⟨Z1965,Z5533,Z1965,Z1965⟩,⟨(R u53 Z2809 53),(R (R Z7622 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4798 u14 14) u63 63) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2010,Z5700,Z2010,Z2010⟩,⟨Z2892,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4130 u86 86) u91 91),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1256,(R Z4930 u15 15),Z1256,Z1256⟩,⟨Z2223,Z6254,Z2223,Z2223⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4366 u63 63) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1518,(R (R Z5056 u15 15) u63 63),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6787,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3422⟩,⟨⟨(R u95 Z743 95),(R Z4692 u63 63),(R u95 Z743 95),(R u95 Z743 95)⟩,⟨(R u4 Z1828 4),(R Z5355 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,(R (R Z7247 u64 64) u128 128),Z2716,Z2716⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3986 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z4845 u14 14) u78 78),Z1077,Z1077⟩,⟨Z2044,(R (R Z5785 u63 63) u106 106),Z2044,Z2044⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z277 u86 86),Z4190,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1317,(R (R Z4964 u15 15) u91 91),Z1317,Z1317⟩,⟨Z2254,(R (R Z6445 u64 64) u128 128),Z2254,Z2254⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z514 u15 15),(R Z4417 u63 63),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5109 u86 86),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2608,(R (R Z6916 u64 64) u128 128),Z2608,Z2608⟩,Z3495⟩,⟨⟨(R u96 Z803 96),(R Z4732 u63 63),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1864 68),(R Z5411 u63 63),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4045 u14 14) u63 63) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1155 u31 31),(R (R (R Z4879 u14 14) u78 78) u109 109),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2077,Z5855,Z2077,Z2077⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z335 4),Z4246,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1344,(R (R Z5015 u15 15) u106 106),Z1344,Z1344⟩,⟨Z2293,(R (R Z6532 u64 64) u128 128),Z2293,Z2293⟩,(R Z3207 u128 128)⟩,⟨⟨(R u4 Z560 4),(R Z4555 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1712,(R (R Z5192 u63 63) u86 86),Z1712,Z1712⟩,⟨Z2666,(R (R Z7026 u64 64) u128 128),Z2666,Z2666⟩,Z3553⟩,⟨⟨Z882,(R (R (R Z4749 u14 14) u15 15) u78 78),Z882,Z882⟩,⟨Z1940,(R (R (R Z5487 u63 63) u91 91) u109 109),Z1940,Z1940⟩,⟨(R u53 Z2760 53),(R Z7542 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4085 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z4902 u14 14) u63 63) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2151,Z6062,Z2151,Z2151⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z373 68),Z4303,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1431 96),(R Z5037 u15 15),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 Z2459 47),(R (R Z6688 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3357⟩,⟨⟨Z599,(R Z4632 u109 109),Z599,Z599⟩,⟨Z1765,(R (R Z5276 u63 63) u106 106),Z1765,Z1765⟩,⟨Z2693,(R (R Z7136 u64 64) u128 128),Z2693,Z2693⟩,Z3594⟩,⟨⟨Z956,(R (R Z4770 u14 14) u78 78),Z956,Z956⟩,⟨Z1971,(R Z5551 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2822 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z4815 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2026,(R Z5724 u63 63),Z2026,Z2026⟩,⟨(R Z2907 u128 128),(R (R Z7807 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4157 u86 86) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R Z4938 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R (R Z6348 u64 64) u128 128),Z2235,Z2235⟩,Z3088⟩,⟨⟨(R u65 Z431 65),Z4377,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1539 96),(R (R Z5063 u86 86) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6821,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3428⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨(R u4 Z1836 4),Z5384,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3994 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1088,Z1088⟩,⟨Z2056,(R Z5801 u63 63),Z2056,Z2056⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z303 u15 15),Z4197,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1326,(R Z4974 u15 15),Z1326,Z1326⟩,⟨Z2268,Z6468,Z2268,Z2268⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z523,(R Z4481 u109 109),Z523,Z523⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5137 u63 63) u86 86),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2613,(R Z6942 u46 46),Z2613,Z2613⟩,Z3528⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4736 u14 14) u15 15) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),(R (R Z5423 u91 91) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R Z7470 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4052 u15 15) u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u95 Z1160 95),(R (R (R Z4888 u14 14) u63 63) u78 78),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2082,Z5860,Z2082,Z2082⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z345 4),(R Z4254 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1367 u31 31),(R (R Z5019 u15 15) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z6566 u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3317⟩,⟨⟨(R u4 Z566 4),(R Z4572 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1729,(R Z5211 u91 91),Z1729,Z1729⟩,⟨Z2671,Z7038,Z2671,Z2671⟩,Z3569⟩,⟨⟨(R Z913 u86 86),(R (R (R (R Z4753 u14 14) u78 78) u86 86) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1949 u46 46),(R Z5497 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2780 117),Z7567,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4105 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1216 96),(R (R Z4907 u15 15) u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2160,Z6114,Z2160,Z2160⟩,(R u57 Z3015 57)⟩,⟨⟨Z384,(R Z4313 u91 91),Z384,Z384⟩,⟨(R u96 Z1439 96),(R Z5042 u15 15),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6710 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3376⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4647 u63 63) u109 109),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1789,(R Z5309 u63 63),Z1789,Z1789⟩,⟨Z2700,(R (R Z7162 u64 64) u128 128),Z2700,Z2700⟩,Z3632⟩,⟨⟨(R Z968 u91 91),(R (R Z4782 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1975,(R (R Z5565 u63 63) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2836 117),(R Z7674 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3935 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R (R Z4820 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,(R Z5746 u63 63),Z2030,Z2030⟩,⟨(R Z2911 u128 128),(R (R Z7836 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4173 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1300,(R Z4950 u15 15),Z1300,Z1300⟩,⟨Z2239,Z6364,Z2239,Z2239⟩,Z3098⟩,⟨⟨Z464,(R Z4389 u109 109),Z464,Z464⟩,⟨(R u96 (R u95 Z1583 95) 96),(R (R Z5078 u86 86) u106 106),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2581,Z6857,Z2581,Z2581⟩,Z3445⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4708 u63 63),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1851 68),(R Z5395 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4016 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R (R (R Z4867 u14 14) u63 63) u78 78) u106 106),Z1098,Z1098⟩,⟨Z2065,(R (R Z5822 u63 63) u109 109),Z2065,Z2065⟩,(R u121 Z2940 121)⟩,⟨⟨Z317,(R Z4216 u106 106),Z317,Z317⟩,⟨Z1334,(R (R Z4978 u15 15) u63 63),Z1334,Z1334⟩,⟨Z2276,(R (R Z6490 u64 64) u128 128),Z2276,Z2276⟩,(R Z3180 u64 64)⟩,⟨⟨Z541,(R Z4510 u63 63),Z541,Z541⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5156 u63 63) u86 86) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2639,(R (R Z6970 u64 64) u128 128),Z2639,Z2639⟩,Z3536⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z5458 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4060 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1165,(R (R Z4892 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u57 Z2093 57),(R Z5865 u63 63),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z352 4),Z4270,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1398,(R Z5026 u15 15),Z1398,Z1398⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6650 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3335⟩,⟨⟨(R u68 Z581 68),(R (R Z4585 u63 63) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1738,(R (R Z5221 u63 63) u91 91),Z1738,Z1738⟩,⟨Z2677,(R Z7078 u46 46),Z2677,Z2677⟩,Z3577⟩,⟨⟨Z917,(R (R (R Z4759 u14 14) u78 78) u86 86),Z917,Z917⟩,⟨Z1959,(R (R Z5505 u63 63) u91 91),Z1959,Z1959⟩,⟨(R u117 Z2785 117),Z7586,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4113 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1228 96),(R (R Z4915 u15 15) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u47 Z2194 47),Z6182,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z4329 u91 91) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1473 u31 31),(R Z5048 u15 15),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2498,(R (R Z6730 u64 64) u128 128),Z2498,Z2498⟩,Z3386⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4678,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1813,(R Z5315 u91 91),Z1813,Z1813⟩,⟨Z2705,Z7191,Z2705,Z2705⟩,Z3639⟩,⟨⟨(R u4 Z978 4),(R (R Z4788 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,(R Z5576 u63 63),Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R (R Z4794 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u47 Z1995 47),(R Z5586 u63 63),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2880 u64 64),(R (R Z7753 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4121 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),(R (R Z4922 u15 15) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2208 47),(R Z6220 u46 46),(R u47 Z2208 47),(R u47 Z2208 47)⟩,Z3072⟩,⟨⟨(R u65 Z418 65),(R Z4358 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1505,(R (R Z5053 u15 15) u63 63),Z1505,Z1505⟩,⟨(R Z2506 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3417⟩,⟨⟨(R u95 Z737 95),Z4688,(R u95 Z737 95),(R u95 Z737 95)⟩,⟨(R u4 Z1822 4),(R Z5339 u63 63),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2713,(R (R Z7237 u64 64) u128 128),Z2713,Z2713⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3978 u14 14) u78 78) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R Z4840 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2038,(R (R Z5773 u63 63) u106 106),Z2038,Z2038⟩,(R u57 Z2929 57)⟩,⟨⟨Z251,(R (R Z4185 u63 63) u86 86),Z251,Z251⟩,⟨Z1312,(R (R (R Z4958 u15 15) u91 91) u109 109),Z1312,Z1312⟩,⟨Z2245,Z6422,Z2245,Z2245⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4409,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u95 Z1599 95),(R (R (R Z5101 u63 63) u86 86) u91 91),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨Z2602,(R (R Z6883 u64 64) u128 128),Z2602,Z2602⟩,Z3475⟩,⟨⟨(R u96 Z792 96),(R Z4727 u63 63),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1860 68),Z5406,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z7430 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4029 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1130,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1130,Z1130⟩,⟨Z2072,(R Z5842 u63 63),Z2072,Z2072⟩,Z2946⟩,⟨⟨Z330,Z4234,Z330,Z330⟩,⟨Z1339,(R Z5010 u15 15),Z1339,Z1339⟩,⟨(R Z2290 u106 106),(R Z6520 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3204⟩,⟨⟨(R u4 Z554 4),(R Z4551 u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1694 65),(R (R Z5186 u63 63) u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R (R Z7000 u64 64) u128 128),Z2661,Z2661⟩,Z3545⟩,⟨⟨Z859,(R (R (R Z4746 u14 14) u15 15) u78 78),Z859,Z859⟩,⟨Z1928,(R Z5477 u91 91),Z1928,Z1928⟩,⟨(R u53 Z2757 53),Z7523,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4067 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1185,(R (R Z4898 u14 14) u78 78),Z1185,Z1185⟩,⟨Z2138,(R (R Z6028 u64 64) u128 128),Z2138,Z2138⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z367 68),Z4294,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1418,(R (R Z5034 u15 15) u109 109),Z1418,Z1418⟩,⟨(R (R u47 (R Z2425 u15 15) 47) u63 63),(R Z6673 u46 46),(R (R u47 (R Z2425 u15 15) 47) u63 63),(R (R u47 (R Z2425 u15 15) 47) u63 63)⟩,Z3352⟩,⟨⟨(R u68 Z590 68),(R Z4619 u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1762 u106 106),Z5233,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2684,(R (R Z7117 u64 64) u128 128),Z2684,Z2684⟩,Z3589⟩,⟨⟨Z940,(R (R (R Z4766 u14 14) u78 78) u86 86),Z940,Z940⟩,⟨Z1966,(R Z5541 u63 63),Z1966,Z1966⟩,⟨(R u53 Z2810 53),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2013,(R Z5701 u63 63),Z2013,Z2013⟩,⟨Z2898,(R (R Z7768 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z202 65),(R Z4133 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),(R Z4933 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6310,Z2224,Z2224⟩,Z3076⟩,⟨⟨(R u65 Z427 65),(R (R Z4367 u63 63) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1527 96),(R Z5057 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6792 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3424⟩,⟨⟨(R u95 Z745 95),Z4694,(R u95 Z745 95),(R u95 Z745 95)⟩,⟨(R u4 Z1831 4),Z5358,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2717,(R (R Z7256 u64 64) u128 128),Z2717,Z2717⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3988 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,(R (R (R Z4848 u14 14) u63 63) u78 78),Z1082,Z1082⟩,⟨Z2047,(R (R Z5788 u63 63) u106 106),Z2047,Z2047⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4193 u91 91),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1319,(R (R Z4971 u15 15) u109 109),Z1319,Z1319⟩,⟨Z2258,(R (R Z6446 u64 64) u128 128),Z2258,Z2258⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z515 u15 15),(R Z4418 u63 63),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5113 u86 86),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2609,(R (R Z6931 u64 64) u128 128),Z2609,Z2609⟩,Z3501⟩,⟨⟨(R u96 Z804 96),(R (R (R (R Z4733 u14 14) u15 15) u78 78) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1871,(R Z5414 u63 63),Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R (R Z4046 u14 14) u63 63) u78 78),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1156,(R (R (R (R Z4882 u14 14) u63 63) u78 78) u109 109),Z1156,Z1156⟩,⟨Z2078,(R Z5856 u63 63),Z2078,Z2078⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z339 4),(R Z4249 u63 63),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,(R (R Z5016 u15 15) u106 106),Z1349,Z1349⟩,⟨(R Z2294 u106 106),Z6542,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z4557 u106 106) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1720,Z5194,Z1720,Z1720⟩,⟨Z2667,(R (R Z7030 u64 64) u128 128),Z2667,Z2667⟩,Z3563⟩,⟨⟨Z885,(R (R (R (R Z4750 u14 14) u15 15) u63 63) u78 78),Z885,Z885⟩,⟨(R Z1945 u46 46),(R (R Z5493 u63 63) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2761 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4097 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z4903 u14 14) u63 63) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2157 u46 46),Z6076,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z377 68),Z4306,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1432 96),(R Z5038 u15 15),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u47 Z2461 47),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3359⟩,⟨⟨Z618,(R Z4633 u109 109),Z618,Z618⟩,⟨Z1782,(R (R Z5291 u63 63) u109 109),Z1782,Z1782⟩,⟨Z2694,Z7145,Z2694,Z2694⟩,Z3596⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4774 u14 14) u78 78) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1972,Z5555,Z1972,Z1972⟩,⟨(R u117 Z2833 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z4817 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2027 u111 111),(R (R Z5731 u63 63) u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2908,(R (R Z7817 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z212 65),(R Z4165 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1282 u91 91),(R Z4940 u15 15),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u111 111),Z6350,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3092⟩,⟨⟨Z440,(R Z4382 u106 106),Z440,Z440⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5072 u63 63) u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6823,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3430⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4705 u63 63),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1837 4),Z5385,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4001 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1090,Z1090⟩,⟨Z2058,(R Z5810 u63 63),Z2058,Z2058⟩,(R u121 Z2937 121)⟩,⟨⟨Z304,Z4198,Z304,Z304⟩,⟨Z1328,(R Z4975 u15 15),Z1328,Z1328⟩,⟨Z2273,(R Z6478 u46 46),Z2273,Z2273⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z526,Z4489,Z526,Z526⟩,⟨(R u96 Z1643 96),(R (R Z5138 u86 86) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2623,(R (R Z6945 u64 64) u128 128),Z2623,Z2623⟩,Z3530⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4737 u14 14) u15 15) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1887 53),(R Z5425 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2749 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4054 u15 15),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1161,(R (R Z4889 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u57 Z2086 57),(R Z5861 u63 63),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z346 4),Z4258,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,(R (R (R Z5020 u15 15) u63 63) u106 106),Z1394,Z1394⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6567 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3319⟩,⟨⟨(R u68 Z574 68),(R Z4577 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1734,(R (R Z5214 u91 91) u109 109),Z1734,Z1734⟩,⟨Z2673,Z7042,Z2673,Z2673⟩,Z3570⟩,⟨⟨Z914,(R (R (R Z4754 u14 14) u78 78) u86 86),Z914,Z914⟩,⟨(R Z1950 u46 46),(R (R Z5498 u63 63) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2781 117),Z7576,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4106 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1217 96),(R (R Z4909 u15 15) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2161 u46 46),Z6126,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3026 121)⟩,⟨⟨Z387,(R Z4314 u91 91),Z387,Z387⟩,⟨(R Z1444 u91 91),(R Z5044 u15 15),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2491,(R (R Z6712 u64 64) u128 128),Z2491,Z2491⟩,Z3382⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4651,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1790,(R Z5311 u63 63),Z1790,Z1790⟩,⟨Z2701,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2701,Z2701⟩,Z3633⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4783 u14 14) u63 63) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1976,(R Z5571 u63 63),Z1976,Z1976⟩,⟨(R u117 Z2843 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3970 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R Z4822 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,(R Z5749 u63 63),Z2032,Z2032⟩,⟨(R u57 Z2917 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4174 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,(R (R Z4951 u15 15) u63 63),Z1302,Z1302⟩,⟨(R Z2240 u111 111),Z6381,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z466 u14 14),Z4398,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 (R u95 Z1587 95) 96),(R Z5082 u86 86),(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨Z2582,Z6861,Z2582,Z2582⟩,Z3469⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4717 u63 63),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1853 68),(R (R Z5396 u63 63) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1099,(R (R Z4870 u14 14) u78 78),Z1099,Z1099⟩,⟨Z2066,(R (R Z5827 u63 63) u109 109),Z2066,Z2066⟩,(R u121 Z2941 121)⟩,⟨⟨Z322,Z4217,Z322,Z322⟩,⟨Z1335,(R (R Z5001 u15 15) u63 63),Z1335,Z1335⟩,⟨Z2278,(R (R Z6491 u64 64) u128 128),Z2278,Z2278⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z543 u91 91),(R Z4513 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1659,(R (R (R Z5171 u63 63) u86 86) u109 109),Z1659,Z1659⟩,⟨Z2649,Z6976,Z2649,Z2649⟩,Z3538⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4742 u14 14) u15 15) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z5459 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z7491,Z2753,Z2753⟩,Z3757⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4061 u15 15) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u95 Z1169 95),(R (R (R Z4893 u14 14) u63 63) u78 78),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u57 Z2095 57),(R Z5867 u63 63),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z353 4),(R Z4275 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1403,(R Z5027 u15 15),Z1403,Z1403⟩,⟨(R u47 Z2402 47),(R (R Z6652 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3337⟩,⟨⟨(R u68 Z583 68),(R (R Z4586 u63 63) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1744,(R Z5225 u106 106),Z1744,Z1744⟩,⟨Z2679,(R (R Z7081 u64 64) u128 128),Z2679,Z2679⟩,Z3579⟩,⟨⟨Z924,(R (R (R (R Z4760 u14 14) u78 78) u86 86) u109 109),Z924,Z924⟩,⟨Z1961,(R (R Z5507 u63 63) u91 91),Z1961,Z1961⟩,⟨(R u117 Z2787 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4114 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1231 u86 86),(R (R Z4917 u15 15) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u47 Z2196 47),Z6184,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z4340 u91 91) u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u95 Z1474 95),(R Z5049 u15 15),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6732,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3390⟩,⟨⟨Z732,Z4681,Z732,Z732⟩,⟨Z1814,(R (R Z5326 u63 63) u91 91),Z1814,Z1814⟩,⟨Z2706,(R (R Z7201 u64 64) u128 128),Z2706,Z2706⟩,Z3641⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u47 Z1985 47),(R Z5580 u63 63),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2847 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R (R Z4795 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2007,(R (R Z5671 u63 63) u106 106),Z2007,Z2007⟩,⟨(R Z2881 u64 64),(R (R Z7758 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4122 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1250 57),(R Z4923 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2213,(R (R Z6229 u64 64) u128 128),Z2213,Z2213⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4362 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1507,(R Z5054 u15 15),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6767,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3418⟩,⟨⟨(R u95 Z739 95),(R Z4689 u63 63),(R u95 Z739 95),(R u95 Z739 95)⟩,⟨(R u4 Z1825 4),Z5352,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2714,Z7242,Z2714,Z2714⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3980 u14 14) u78 78) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R Z4842 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2040,(R Z5777 u106 106),Z2040,Z2040⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z254 u14 14),(R (R Z4186 u63 63) u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1313,(R (R Z4962 u15 15) u91 91),Z1313,Z1313⟩,⟨Z2248,Z6424,Z2248,Z2248⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4410,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u95 (R Z1605 u91 91) 95),(R (R Z5105 u86 86) u106 106),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨Z2606,(R (R Z6900 u64 64) u128 128),Z2606,Z2606⟩,Z3486⟩,⟨⟨Z793,(R Z4729 u63 63),Z793,Z793⟩,⟨(R u68 Z1862 68),(R Z5407 u63 63),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4032 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1135,Z1135⟩,⟨Z2073,(R Z5849 u63 63),Z2073,Z2073⟩,(R u57 Z2947 57)⟩,⟨⟨Z332,Z4242,Z332,Z332⟩,⟨Z1340,(R (R Z5011 u15 15) u63 63),Z1340,Z1340⟩,⟨(R Z2291 u106 106),(R (R Z6529 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z555 4),(R Z4552 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1698 65),(R (R Z5189 u63 63) u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,(R (R Z7015 u64 64) u128 128),Z2663,Z2663⟩,Z3546⟩,⟨⟨Z864,(R (R (R Z4747 u14 14) u15 15) u78 78),Z864,Z864⟩,⟨Z1931,(R Z5479 u91 91),Z1931,Z1931⟩,⟨(R u53 Z2758 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4068 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1186,(R (R Z4899 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2140,Z6036,Z2140,Z2140⟩,Z2999⟩,⟨⟨(R u68 Z371 68),Z4301,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1419 u32 32),(R (R (R Z5035 u15 15) u63 63) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R u47 (R Z2426 u15 15) 47) u63 63),(R (R Z6685 u64 64) u128 128),(R (R u47 (R Z2426 u15 15) 47) u63 63),(R (R u47 (R Z2426 u15 15) 47) u63 63)⟩,Z3353⟩,⟨⟨(R u68 Z592 68),(R Z4620 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1763 u106 106),(R Z5234 u63 63),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2690,(R Z7124 u46 46),Z2690,Z2690⟩,Z3591⟩,⟨⟨Z941,(R (R (R (R Z4767 u14 14) u63 63) u78 78) u86 86),Z941,Z941⟩,⟨Z1968,(R Z5545 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2818 53),Z7641,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2024 u111 111),(R Z5704 u63 63),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2904,Z7801,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z206 65),(R Z4134 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),(R Z4934 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R (R Z6345 u64 64) u128 128),Z2225,Z2225⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4368 u63 63) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1530 96),(R Z5059 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6805 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3425⟩,⟨⟨(R u95 Z748 95),Z4698,(R u95 Z748 95),(R u95 Z748 95)⟩,⟨(R u4 Z1833 4),(R Z5362 u63 63),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2718,(R (R Z7282 u64 64) u128 128),Z2718,Z2718⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1084,(R (R (R Z4858 u14 14) u63 63) u78 78),Z1084,Z1084⟩,⟨Z2052,(R Z5794 u109 109),Z2052,Z2052⟩,(R u121 Z2934 121)⟩,⟨⟨Z281,(R Z4194 u91 91),Z281,Z281⟩,⟨Z1322,(R Z4972 u15 15),Z1322,Z1322⟩,⟨Z2264,(R (R Z6448 u64 64) u128 128),Z2264,Z2264⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z517,(R Z4419 u63 63),Z517,Z517⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z5114 u63 63) u86 86),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2610,Z6934,Z2610,Z2610⟩,Z3505⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4734 u14 14) u15 15) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u53 Z1874 53),(R Z5417 u63 63),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R Z7464 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4047 u14 14) u63 63) u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u95 Z1157 95),(R (R Z4883 u14 14) u78 78),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2080,Z5858,Z2080,Z2080⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z340 4),(R Z4250 u63 63),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1363 u31 31),(R (R Z5017 u15 15) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2320 u46 46),Z6562,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3209⟩,⟨⟨(R u4 Z563 4),(R Z4563 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1723,Z5203,Z1723,Z1723⟩,⟨Z2668,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2668,Z2668⟩,Z3566⟩,⟨⟨Z888,(R (R (R Z4751 u14 14) u78 78) u86 86),Z888,Z888⟩,⟨Z1947,(R Z5494 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2762 53),(R (R Z7560 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4100 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),(R (R Z4904 u15 15) u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2158 u46 46),(R (R Z6098 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z378 68),(R Z4309 u63 63),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1433 96),(R Z5040 u15 15),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u47 Z2463 47),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3373⟩,⟨⟨Z619,(R Z4637 u109 109),Z619,Z619⟩,⟨Z1787,(R Z5302 u63 63),Z1787,Z1787⟩,⟨Z2697,(R (R Z7151 u64 64) u128 128),Z2697,Z2697⟩,Z3613⟩,⟨⟨Z966,(R (R (R Z4776 u14 14) u78 78) u109 109),Z966,Z966⟩,⟨Z1973,Z5557,Z1973,Z1973⟩,⟨(R u117 Z2834 117),Z7671,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2028 u111 111),(R Z5737 u63 63),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2909 u128 128),(R (R Z7822 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4166 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1288,(R Z4945 u15 15),Z1288,Z1288⟩,⟨(R Z2237 u111 111),Z6358,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3093⟩,⟨⟨(R Z461 u14 14),Z4385,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5076 u86 86),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2560,(R (R Z6828 u64 64) u128 128),Z2560,Z2560⟩,Z3441⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4706 u63 63),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1838 4),Z5386,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1093,Z1093⟩,⟨Z2059,(R Z5813 u63 63),Z2059,Z2059⟩,(R u121 Z2938 121)⟩,⟨⟨Z315,Z4212,Z315,Z315⟩,⟨Z1329,(R Z4976 u15 15),Z1329,Z1329⟩,⟨Z2274,(R Z6480 u46 46),Z2274,Z2274⟩,Z3158⟩,⟨⟨Z532,Z4501,Z532,Z532⟩,⟨(R u96 Z1644 96),(R (R Z5147 u63 63) u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2634,(R (R Z6958 u64 64) u128 128),Z2634,Z2634⟩,Z3531⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4739 u14 14) u15 15) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1888 53),(R (R Z5430 u63 63) u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4056 u15 15),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1162,(R (R Z4890 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u57 Z2089 57),(R Z5862 u63 63),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z347 4),Z4265,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1396,(R (R Z5021 u15 15) u109 109),Z1396,Z1396⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6568 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3323⟩,⟨⟨(R u68 Z577 68),(R Z4578 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1735,(R Z5216 u91 91),Z1735,Z1735⟩,⟨Z2674,(R (R Z7052 u64 64) u128 128),Z2674,Z2674⟩,Z3574⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4756 u14 14) u78 78) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1951,(R (R Z5502 u63 63) u91 91),Z1951,Z1951⟩,⟨(R u117 Z2782 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4109 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1218,(R (R (R Z4911 u15 15) u86 86) u106 106),Z1218,Z1218⟩,⟨(R Z2162 u46 46),Z6130,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z389 1),(R Z4322 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,(R Z5045 u15 15),Z1464,Z1464⟩,⟨Z2493,Z6716,Z2493,Z2493⟩,Z3384⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4663,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1799,(R Z5312 u63 63),Z1799,Z1799⟩,⟨Z2703,(R (R Z7172 u64 64) u128 128),Z2703,Z2703⟩,Z3635⟩,⟨⟨Z970,(R (R (R Z4784 u14 14) u78 78) u91 91),Z970,Z970⟩,⟨Z1977,Z5573,Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3974 u14 14) u15 15) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4824 u14 14) u78 78),Z1023,Z1023⟩,⟨Z2033,(R Z5752 u63 63),Z2033,Z2033⟩,⟨(R u57 Z2918 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z228,(R Z4177 u86 86),Z228,Z228⟩,⟨Z1305,(R (R Z4952 u15 15) u91 91),Z1305,Z1305⟩,⟨(R Z2241 u111 111),(R (R Z6398 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z487 u78 78),Z4400,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R Z5087 u63 63) u86 86),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2585,(R (R Z6868 u64 64) u128 128),Z2585,Z2585⟩,Z3470⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4722,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1854 68),(R Z5402 u63 63),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4021 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R Z4871 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2067,(R (R Z5831 u63 63) u109 109),Z2067,Z2067⟩,(R u121 Z2942 121)⟩,⟨⟨Z327,Z4220,Z327,Z327⟩,⟨Z1336,(R Z5007 u15 15),Z1336,Z1336⟩,⟨Z2285,(R (R Z6492 u64 64) u128 128),Z2285,Z2285⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z544 u91 91),Z4520,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z5177 u63 63) u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6978 u46 46),Z2658,Z2658⟩,Z3539⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4743 u14 14) u15 15) u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),(R (R Z5463 u63 63) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4064 u15 15) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u95 Z1172 95),(R (R Z4895 u14 14) u78 78),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u121 Z2123 121),(R Z5868 u63 63),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z361 68),Z4277,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1404,(R (R Z5028 u15 15) u63 63),Z1404,Z1404⟩,⟨(R u47 Z2403 47),(R (R Z6669 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3339⟩,⟨⟨(R u68 Z586 68),Z4599,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1750,(R Z5227 u109 109),Z1750,Z1750⟩,⟨Z2680,Z7088,Z2680,Z2680⟩,Z3583⟩,⟨⟨Z928,(R (R (R Z4762 u14 14) u78 78) u86 86),Z928,Z928⟩,⟨Z1963,(R (R Z5508 u63 63) u91 91),Z1963,Z1963⟩,⟨Z2806,Z7589,Z2806,Z2806⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4116 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,(R (R Z4918 u15 15) u86 86),Z1235,Z1235⟩,⟨Z2198,Z6188,Z2198,Z2198⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z398 1),(R Z4346 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1476 95),(R (R Z5050 u15 15) u63 63),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6733,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3412⟩,⟨⟨Z733,Z4682,Z733,Z733⟩,⟨Z1815,(R Z5330 u106 106),Z1815,Z1815⟩,⟨Z2707,Z7205,Z2707,Z2707⟩,Z3642⟩,⟨⟨(R u4 Z982 4),(R (R Z4790 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u47 Z1986 47),Z5582,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2848 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23370 ok23370)
