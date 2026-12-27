import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326223) (lf 990896381558767636) (lf 90117)) (node (lf 3422855203) (lf 16107217008) (lf 3422855203) (lf 3422855203)) (node (lf 139100906021037) (lf 9371972905825460846638) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876195) (lf 1022407286104293408) (lf 1876195) (lf 1876195))) (node (node (lf 1384601) (lf 3227975) (lf 87967238717466) (lf 1384601)) (node (lf 6862972516324592599178) (lf 1026907583170199580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 9298239979323086733370) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 127558584090686) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3252619) (lf 6936768495413189017636) (lf 10805715087)) (node (lf 62125695688745) (lf 1117018059967332380) (lf 62125695688745) (lf 62125695688745)) (node (lf 113813078204559) (lf 9371909873022863589454) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395718072385586) (lf 6789122472035066576908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437673631771) (lf 1144001175831429150) (lf 1044949475913236548) (lf 32437673631771)) (node (lf 9002857885867424645268) (lf 1026907583304990750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 1130507969604599822) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16711884985) (lf 990888684574605326) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1597573) (lf 3211553) (lf 855766396733440022) (lf 1597573)) (node (lf 125906229436579) (lf 981896877879017548) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015911243935) (lf 136351522422836) (lf 105015911243935) (lf 105015911243935)) (node (lf 8707908163813707907236) (lf 1022418281489170468) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1155085) (lf 3424597) (lf 120959030247450) (lf 1155085)) (node (lf 103915460059277) (lf 1026919677798285340) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107521035) (lf 131955220676686) (lf 6107521035) (lf 6107521035)) (node (lf 9298240007367613317292) (lf 120960238510160) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161191059) (lf 3359103) (lf 6936804530807277813808) (lf 14161191059)) (node (lf 1080961229026328744) (lf 783713203426541598) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12396716465226540187664) (lf 1026938369630568534) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9224480056518695862450) (lf 990893082486964236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477261) (lf 1144008871808172039) (lf 127558114476112) (lf 33537319477261)) (node (lf 1107989974287270054) (lf 9371783753541599313964) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136903762043081) (lf 1022421578950361108) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050675347516) (lf 6789077440436839301140) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1351813) (lf 3457325) (lf 738672808569372694) (lf 1351813)) (node (lf 783718705347707014) (lf 117656670486614) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 1130506872374657072) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3490139) (lf 990882088712699936) (lf 1171471)) (node (lf 1433647) (lf 16107044892) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 139652607492186) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 6493893502061884063756) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777027746147745798) (lf 119855693643804) (lf 120958090985520) (lf 10256777027746147745798)) (node (lf 1466515) (lf 119857371365406) (lf 1466515) (lf 1466515)) (node (lf 712787) (lf 9372081016405773746266) (lf 712787) (lf 712787)) (node (lf 16443547829) (lf 666610811921399822) (lf 16443547829) (lf 16443547829))) (node (node (lf 52231030448159) (lf 12482723845) (lf 52231030448159) (lf 52231030448159)) (node (lf 1531963) (lf 9372080991117006307372) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1022420479572934678) (lf 14832853197) (lf 14832853197)) (node (lf 115457101795695841518534718) (lf 127553281146900) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335889) (lf 3309881) (lf 7674737329858134196246) (lf 335889)) (node (lf 15637815465) (lf 1144039658604183652) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 8412643141396086767674) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 124806918553656) (lf 1941675) (lf 1941675))) (node (node (lf 7600770206283894702214) (lf 3391851) (lf 990896382364074016) (lf 7600770206283894702214)) (node (lf 105015105904807) (lf 1080977167783411740) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854107422429315212) (lf 7896134317226884448332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145169) (lf 5903633720499123699724) (lf 16175145169) (lf 16175145169))) (node (node (lf 2214797333) (lf 963857190602063902) (lf 7969885255928744820796) (lf 2214797333)) (node (lf 103915996995749) (lf 8043708244528061857822) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 1022424876948422668) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264583256) (lf 846754799297970190) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 104464343359638) (lf 13825531982) (lf 104464343359638) (lf 104464343359638)) (node (lf 1126003273486450858) (lf 139649654702126) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12913288357382577569822) (lf 124805575901210) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3449251) (lf 990883187419037716) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 90119) (lf 3293461) (lf 7674737328758622568468) (lf 90119)) (node (lf 12013838499) (lf 16644087928) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198964) (lf 9372062977818008420398) (lf 138551150198964) (lf 138551150198964)) (node (lf 64328208785445) (lf 1022420480244023328) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1138699) (lf 3440973) (lf 846767993437601818) (lf 1138699)) (node (lf 26941055082509) (lf 1134993975837704220) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 117661435084876) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 1130522266879852612) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3449251) (lf 990893084097576996) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 1135039055815114780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781587041621250719886) (lf 1026933971584057422) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 7969714092754625363980) (lf 2007251) (lf 2007251))) (node (node (lf 50029859659787) (lf 11543830572) (lf 127556502929476) (lf 50029859659787)) (node (lf 12819308695) (lf 1144001175227252766) (lf 12819308695) (lf 12819308695)) (node (lf 1108003719927611542) (lf 1022435872199081998) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 990895281644470286) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3178789) (lf 127553415364630) (lf 1335435)) (node (lf 125906229502117) (lf 963883579015348302) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 9371864822732938641460) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012121219110) (lf 1022431475628900388) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 3408215) (lf 107758448312346) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 12482723868) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 119861129461846) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 138002668699728) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 3473791) (lf 7231970450385677025328) (lf 1220629)) (node (lf 1080961228892078224) (lf 7600869293167915466782) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 1144031961552830550) (lf 132505178595533) (lf 132505178595533)) (node (lf 991349) (lf 1044938477038698508) (lf 991349) (lf 991349))) (node (node (lf 10478020865789331144716) (lf 11678048302) (lf 15571058782) (lf 10478020865789331144716)) (node (lf 1107989973884518550) (lf 119858310889516) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 1022431474555158548) (lf 1794139) (lf 1794139)) (node (lf 16980484317) (lf 990874391325884436) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 188423) (lf 3522863) (lf 792716004097916950) (lf 188423)) (node (lf 3825541159) (lf 1135024762902249558) (lf 3825541159) (lf 3825541159)) (node (lf 6778593349) (lf 12483084346) (lf 6778593349) (lf 6778593349)) (node (lf 909411) (lf 1130522265537675312) (lf 909411) (lf 909411))) (node (node (lf 81605370723245044590043142) (lf 3514795) (lf 7674638256163890004000) (lf 81605370723245044590043142)) (node (lf 26941189316623) (lf 927853678659469340) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 138553766936676) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 5903624713299868942348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671562903) (lf 139646903238684) (lf 990899682509619256) (lf 10671562903)) (node (lf 31339638579237) (lf 136350046027806) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 1135043453861691494) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 990873291411587086) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636696870927) (lf 927843786745823290) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576115755) (lf 102266258800686) (lf 34638576115755) (lf 34638576115755)) (node (lf 138553297944780) (lf 1130511268676403222) (lf 138553297944780) (lf 138553297944780)) (node (lf 1148555360443678910) (lf 6789122476433113088020) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 79791760605869320014184452) (lf 3473723) (lf 990910675344359446) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 1135039056553410672) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 9371873833230728282170) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 972880880249536572) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 3285391) (lf 990899680899006496) (lf 1187857)) (node (lf 131403384938639) (lf 981902372551442460) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784583) (lf 9371909871923351961676) (lf 52232238784583) (lf 52232238784583)) (node (lf 8892402629997261095088) (lf 720652908340920332) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972959257) (lf 1026907583170199557) (lf 1044949475376365628) (lf 5972959257)) (node (lf 101716973625493) (lf 9298086841542593069086) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 120955675107340) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130793) (lf 127552878493710) (lf 16712130793) (lf 16712130793))) (node (node (lf 1318945) (lf 14362402902) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 7896134300734210031662) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832836769) (lf 138001326243866) (lf 14832836769) (lf 14832836769)) (node (lf 3178761) (lf 792714904586289172) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286731) (lf 3277079) (lf 936830092662407188) (lf 286731)) (node (lf 29140078338083) (lf 16912449543) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564735) (lf 9371783757939645825076) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 1022435873407041568) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2885902347) (lf 3457359) (lf 120958090608666) (lf 2885902347)) (node (lf 90673421238059478307651620) (lf 1144008871808172060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 131955086458956) (lf 15638077641) (lf 15638077641)) (node (lf 16175177933) (lf 127558584139844) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 3219847) (lf 6936768496512700645414) (lf 14027202705)) (node (lf 97318524526761) (lf 1144052852273938460) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 9298239990318203011150) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 990882087370522636) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 963864887183458348) (lf 990910678565584966) (lf 18143888236565)) (node (lf 16577405079) (lf 9372080983420424912926) (lf 16577405079) (lf 16577405079)) (node (lf 66526426882121) (lf 137998239514638) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089211) (lf 7969885230639977381902) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597603) (lf 3162407) (lf 7231844335302459260950) (lf 1597603)) (node (lf 8412526040113556504708) (lf 113258623975502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 9371909858729212428340) (lf 1597507) (lf 1597507)) (node (lf 132506789388489) (lf 1022425978204897318) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95117487743115) (lf 3227993) (lf 114355518177306) (lf 95117487743115)) (node (lf 130303739076749) (lf 1116994970222805020) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504387) (lf 136353804124246) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 124809066037336) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190675) (lf 98964972404764) (lf 990895283926171696) (lf 99516071190675)) (node (lf 3959840787) (lf 7600896314765679738910) (lf 3959840787) (lf 3959840787)) (node (lf 132505178595473) (lf 9372062999808240975958) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566517) (lf 882782499087351820) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454287) (lf 918833288956182580) (lf 18144022454287) (lf 18144022454287)) (node (lf 1405189058262794264) (lf 136350985551916) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696388194831515674) (lf 124804502634516) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9335178535360133824700) (lf 792714901499101204) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1237127) (lf 3195187) (lf 7969840199041750106134) (lf 1237127)) (node (lf 11342766245) (lf 119855693742170) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 139650460008506) (lf 125907840344261) (lf 125907840344261)) (node (lf 811083) (lf 124806381682736) (lf 811083) (lf 811083))) (node (node (lf 96217938927759) (lf 3457381) (lf 7969822190140798730272) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 112157031759900) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 16912449638) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 6789068428839538032652) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429642899) (lf 10603446277) (lf 127555697623096) (lf 14429642899)) (node (lf 33538930286613) (lf 7896125284738862252062) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 1022395190134030348) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 5903633721598635327502) (lf 7986798679) (lf 7986798679))) (node (node (lf 52228882882575) (lf 1080966174076698682) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550665754) (lf 113261375242286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451407) (lf 1022435872735952918) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072825) (lf 990879888884105236) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1646727) (lf 3277117) (lf 747685501624123418) (lf 1646727)) (node (lf 11611234467) (lf 783713199668314140) (lf 11611234467) (lf 11611234467)) (node (lf 963883583311200390) (lf 9150548933142830039098) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2056363) (lf 127558584074300) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 3457393) (lf 990906277968871456) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 1117010363385823260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 1080976068271980620) (lf 52232104501263) (lf 52232104501263)) (node (lf 958515) (lf 846753699786342412) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 86870479126558) (lf 127558114312252) (lf 12416393367)) (node (lf 134702859460773) (lf 963857188521689118) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 127558583681036) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 7674566188674247294990) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10625473221738958618640) (lf 14630838362) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570860061) (lf 8043744282121173909550) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777873) (lf 124808529051674) (lf 1777873) (lf 1777873)) (node (lf 3293449) (lf 828743701605318676) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 120956211937300) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 17046683655) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 119858847760436) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108474179749) (lf 137999447474208) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624254603) (lf 3260753) (lf 972880879511109658) (lf 13624254603)) (node (lf 103915728511147) (lf 12080021532) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 117661569302606) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 124807858077766) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 3441021) (lf 990895283255083046) (lf 1812127763)) (node (lf 132503030849681) (lf 9371720695450234617886) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843418129) (lf 8855419057754612645974) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 7674638245168773726220) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025429) (lf 1116987274514333740) (lf 990910679236673616) (lf 33537051025429)) (node (lf 16577454247) (lf 7896017206044386557996) (lf 16577454247) (lf 16577454247)) (node (lf 12691900403601495359512) (lf 1022407285298987028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065756268) (lf 972855591146553358) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 303109) (lf 3309863) (lf 720658410059857942) (lf 303109)) (node (lf 10847144904496058220550) (lf 1144027563976278094) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161584323) (lf 9298239976024551850036) (lf 14161584323) (lf 14161584323)) (node (lf 1080992018976014504) (lf 124809335062566) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 918813498284261508) (lf 3359067) (lf 15571058714) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 14362001436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386436) (lf 14630568026) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114734831) (lf 15235514462) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966248267908) (lf 1089564) (lf 1044943977012838448) (lf 98966248267908)) (node (lf 12148170915) (lf 9371783745845017919518) (lf 12148170915) (lf 12148170915)) (node (lf 16174948553) (lf 1117012562409209946) (lf 16174948553) (lf 16174948553)) (node (lf 16712114405) (lf 990910674673270796) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636831121431) (lf 1026919680013271092) (lf 34636831121431) (lf 34636831121431)) (node (lf 16711622825) (lf 9298122878036193493036) (lf 16711622825) (lf 16711622825)) (node (lf 137453719216338) (lf 1022405086409916438) (lf 137453719216338) (lf 137453719216338)) (node (lf 14093884496544902529118) (lf 936830091722440724) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 204807) (lf 3178809) (lf 855766398881218582) (lf 204807)) (node (lf 11879653541) (lf 1117012563415990362) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878448541828) (lf 9150503897146556252218) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958125) (lf 936849884207251512) (lf 1958125) (lf 1958125))) (node (node (lf 113810124955787) (lf 3424615) (lf 7969840204539308245024) (lf 113810124955787)) (node (lf 97318524477583) (lf 1144026463994478620) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 139654083887216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057856721) (lf 7969660049559096819724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910037) (lf 918821194328277022) (lf 7969876248729490063420) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 9150503881753393463326) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1531287650886631492) (lf 1022405085738827788) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 2089207) (lf 7305586271203111387150) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282391) (lf 13691314252) (lf 105014166282391) (lf 105014166282391)) (node (lf 105016045559987) (lf 11677777966) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232641437727) (lf 137998776385558) (lf 52232641437727) (lf 52232641437727)) (node (lf 3162371) (lf 6936714443421567451156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646725) (lf 3227973) (lf 855771894291628058) (lf 1646725)) (node (lf 12550791339) (lf 918821190502694940) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 8855419042361449857082) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 1022435875420307518) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 3424627) (lf 120957017243680) (lf 3288604689)) (node (lf 1450033) (lf 1117012562409111580) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 963883576800755790) (lf 114912858300615) (lf 114912858300615)) (node (lf 1007667) (lf 76972122390540) (lf 1007667) (lf 1007667))) (node (node (lf 14563877013) (lf 1134993975837704197) (lf 7674737355146901635140) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 9371909846634584522782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 137998238957582) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238745) (lf 7305658328797149446158) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805829785) (lf 835589) (lf 10805829785) (lf 10805829785)) (node (lf 68723570745373) (lf 981880383124226094) (lf 68723570745373) (lf 68723570745373)) (node (lf 120960776274080) (lf 16846127130) (lf 120960776274080) (lf 120960776274080)) (node (lf 3260685) (lf 7969840197942238478356) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 855765299369590804) (lf 155653)) (node (lf 2886000675) (lf 16107044871) (lf 2886000675) (lf 2886000675)) (node (lf 139100905971885) (lf 1080959575597563950) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859779) (lf 1022408385615937568) (lf 1859779) (lf 1859779))) (node (node (lf 1646745) (lf 3260743) (lf 127554086502426) (lf 1646745)) (node (lf 1417261) (lf 86868263944220) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 9372062984415078187066) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 1022425980218163268) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 3375481) (lf 7674638258362913259556) (lf 11879456911)) (node (lf 62125695688721) (lf 1144039658134208540) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405532684431) (lf 9150566958536455831630) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023669) (lf 6936696424625011425292) (lf 2023669) (lf 2023669))) (node (node (lf 50029859676187) (lf 810742499852582956) (lf 1044953873959813188) (lf 50029859676187)) (node (lf 12819308723) (lf 9371972897029367824414) (lf 12819308723) (lf 12819308723)) (node (lf 1108004270019068054) (lf 1022424877082640398) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136904835801273) (lf 1044931880103051278) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1138823) (lf 3244321) (lf 891795194289274902) (lf 1138823)) (node (lf 99517413531813) (lf 1144026464464650316) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 138550545711156) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 1022420480512458788) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 24740957921293) (lf 3473749) (lf 104459913379866) (lf 24740957921293)) (node (lf 103915728511141) (lf 1080962874132037660) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 136353267253326) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 124809335406672) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3383707) (lf 7674674293757002055728) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 9150368773764572102686) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396716465226405969936) (lf 9298185951520720978006) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007157) (lf 7674692288364302270476) (lf 2007157) (lf 2007157))) (node (node (lf 33537050976269) (lf 11677319173) (lf 127557308235856) (lf 33537050976269)) (node (lf 1107989974287270038) (lf 112161729380396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16711885001) (lf 1022424877485293588) (lf 16711885001) (lf 16711885001)) (node (lf 1711436585663037500) (lf 6936651393026784149524) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1613957) (lf 3522861) (lf 990883187553255446) (lf 1613957)) (node (lf 1384489) (lf 1080981567239487574) (lf 1384489) (lf 1384489)) (node (lf 6778560579) (lf 117660227125306) (lf 6778560579) (lf 6778560579)) (node (lf 893027) (lf 1022424879364341808) (lf 893027) (lf 893027))) (node (node (lf 43433863667727) (lf 3539291) (lf 990883188224344096) (lf 43433863667727)) (node (lf 26941189349415) (lf 16643981340) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 15301656676) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 6936615359831718608908) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777031044749778950) (lf 125353251864604) (lf 127555160752176) (lf 10256777031044749778950)) (node (lf 12550824099) (lf 125354929586206) (lf 12550824099) (lf 12550824099)) (node (lf 745555) (lf 1080989262411513956) (lf 745555) (lf 745555)) (node (lf 1135043461982748852) (lf 5903624714399380570126) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 17044242358287) (lf 12483338298) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638710399027) (lf 98967723868206) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353243) (lf 1130506870629826582) (lf 16980353243) (lf 16980353243)) (node (lf 17114783983) (lf 6051252713483388846100) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 598033) (lf 3359035) (lf 891795195900248086) (lf 598033)) (node (lf 15637881001) (lf 1144039658738401380) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 8855364999165921312826) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 127558584041528) (lf 1958115) (lf 1958115))) (node (node (lf 7600842263877932630150) (lf 3457387) (lf 855771896439357472) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 1117005965339246620) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 8043708269816829296716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145137) (lf 6936651388628737638412) (lf 16175145137) (lf 16175145137))) (node (node (lf 3825410069) (lf 963857187447488519) (lf 990900782289698876) (lf 3825410069)) (node (lf 103916265447589) (lf 927828391502659614) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 1022425976460066828) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264583224) (lf 855761998686928910) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 104464343359630) (lf 14362001413) (lf 104464343359630) (lf 104464343359630)) (node (lf 1126004372998078634) (lf 7896125293534955274286) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12913288357382309134366) (lf 124806381305882) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3514795) (lf 6936768486617095995412) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3162391) (lf 990900779605344276) (lf 155655)) (node (lf 11476983971) (lf 16643981319) (lf 11476983971) (lf 11476983971)) (node (lf 138551150198956) (lf 102266661453876) (lf 138551150198956) (lf 138551150198956)) (node (lf 13134604257418382426180) (lf 1130507970812559392) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1006739467) (lf 3457357) (lf 120957419438106) (lf 1006739467)) (node (lf 33538393350157) (lf 1144001175226662940) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 119860458373196) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 124809335308356) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 3473785) (lf 1044936279626022948) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 1144046255204073500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1071971074416656526) (lf 9371972923417646891086) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007219) (lf 990879888347234316) (lf 2007219) (lf 2007219))) (node (node (lf 50031738740763) (lf 918828890909671468) (lf 7969930297422576746566) (lf 50031738740763)) (node (lf 16577454265) (lf 9298239963929923944478) (lf 16577454265) (lf 16577454265)) (node (lf 1777753) (lf 124809334865934) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 990896381156114446) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597579) (lf 3195173) (lf 6789122477532624715798) (lf 1597579)) (node (lf 6641602578041397330052) (lf 981897977390645326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 7896134304032744914996) (lf 17114325151) (lf 17114325151)) (node (lf 13208400238163494748198) (lf 124809335046180) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 120959567183898) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 927843783054671900) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 125358687682646) (lf 13893198019) (lf 13893198019)) (node (lf 7584210991) (lf 127558584238160) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946361877) (lf 3506559) (lf 7305757426680649449520) (lf 1946361877)) (node (lf 1466419) (lf 9297969747952281223198) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 9298239994716249522262) (lf 14027448521) (lf 14027448521)) (node (lf 8121131061) (lf 990896381021896716) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478020867438799912972) (lf 837768495663366196) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1515577) (lf 125355869110316) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002698) (lf 1022435872601735188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980484285) (lf 675621314274443284) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 319495) (lf 3211569) (lf 990893083158052886) (lf 319495)) (node (lf 3288670245) (lf 1144031962022789206) (lf 3288670245) (lf 3288670245)) (node (lf 6778626117) (lf 131953878499386) (lf 6778626117) (lf 6778626117)) (node (lf 1007727) (lf 120958091026480) (lf 1007727) (lf 1007727))) (node (node (lf 81605370723245044522893318) (lf 3375461) (lf 990888685782564896) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 963882476215304220) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 139653278580836) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722499121) (lf 6051198665889813790732) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429659287) (lf 774706006252159006) (lf 990906279579484216) (lf 14429659287)) (node (lf 31339638579221) (lf 138549069316126) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134467) (lf 1144052852273938534) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 666610816484802574) (lf 8121147479) (lf 8121147479))) (node (node (lf 52228882915343) (lf 927843786880041018) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638576115739) (lf 9297996778346138517550) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909938767) (lf 1022425977131155478) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089213) (lf 6936696429023057936404) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1187975) (lf 3506491) (lf 120956346155030) (lf 1187975)) (node (lf 3959808043) (lf 1144046255673950320) (lf 3959808043) (lf 3959808043)) (node (lf 927851487757353094) (lf 8043744288718243676218) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859787) (lf 124809335242812) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 3375473) (lf 882793494203629600) (lf 1140973581)) (node (lf 131404458745999) (lf 1026938369496236060) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 8855419052257054507084) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 747674506507796492) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 1026907585385365534) (lf 990910677894496316) (lf 5973155865)) (node (lf 134702591025317) (lf 9371873817837565493278) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 124809334849548) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130777) (lf 6493974567954688507918) (lf 16712130777) (lf 16712130777))) (node (node (lf 18144022470681) (lf 14630469637) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860085) (lf 8043708253324154880046) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810641) (lf 138001460477978) (lf 1810641) (lf 1810641)) (node (lf 3211529) (lf 6936804515414115024916) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 1044949472692011028) (lf 286739)) (node (lf 55528894308389) (lf 16912539772) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576082975) (lf 112162266251316) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307766132901) (lf 124809335013408) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5033385995) (lf 3178833) (lf 846777889042399258) (lf 5033385995)) (node (lf 90673421238059478307651596) (lf 11677319196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 136353133035596) (lf 15638143177) (lf 15638143177)) (node (lf 16175177901) (lf 1022431477910601798) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 3375485) (lf 1044931881713664038) (lf 1204243)) (node (lf 97318524526737) (lf 94568603549726) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843434573) (lf 9372062995410194464846) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 990883186882166796) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 981879285692973100) (lf 972886377472131142) (lf 18143888236557)) (node (lf 12819259543) (lf 95669054717996) (lf 12819259543) (lf 12819259543)) (node (lf 66526426882073) (lf 127558583697422) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056411) (lf 990900779202691086) (lf 2056411) (lf 2056411)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7674566193072293806102) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1080977169192976462) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 8412697181293080428596) (lf 4765294659) (lf 4765294659)) (node (lf 132506789388457) (lf 936839988602601510) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552835723) (lf 3277145) (lf 120960775290906) (lf 112711552835723)) (node (lf 130304812884109) (lf 1144016568389681180) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504331) (lf 138552827412566) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 127558584303704) (lf 8523735119) (lf 8523735119))) (node (node (lf 83572884127876) (lf 98959536390151) (lf 846773493277622320) (lf 83572884127876)) (node (lf 11289668610479358230546) (lf 7896044219945569435678) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 14027432137) (lf 9372081014206750490710) (lf 14027432137) (lf 14027432137)) (node (lf 958565) (lf 990900779068473356) (lf 958565) (lf 958565))) (node (node (lf 34636831121435) (lf 927840488210939956) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416622761) (lf 138550008840236) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825607806998102042) (lf 127558583746580) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 828743699054936084) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3309875) (lf 990895282181341206) (lf 1368199)) (node (lf 11879653543) (lf 1080983766262743130) (lf 11879653543) (lf 11879653543)) (node (lf 918844288368394372) (lf 7600977394952135344186) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811051) (lf 127558583975984) (lf 811051) (lf 811051))) (node (node (lf 113810124972175) (lf 3506533) (lf 990893083829141536) (lf 113810124972175)) (node (lf 105015240155307) (lf 1080976068271767580) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793800333) (lf 17046683750) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194321) (lf 6936642381429482881036) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429708439) (lf 10604290078) (lf 7231979464182001549372) (lf 14429708439)) (node (lf 31339638464533) (lf 8412634118803669221406) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 1022398488668962828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 6124994650483552600078) (lf 16712130775) (lf 16712130775))) (node (node (lf 52231030431767) (lf 1144016568860000314) (lf 52231030431767) (lf 52231030431767)) (node (lf 94905178124558541550600218) (lf 117659421818926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909873183) (lf 124809334931478) (lf 52232909873183) (lf 52232909873183)) (node (lf 2072817) (lf 720657310548230164) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1187973) (lf 3350935) (lf 792721498568917018) (lf 1187973)) (node (lf 12550774955) (lf 810734797835190300) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 9298122885732774887482) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 1022424880303865918) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 3482023) (lf 936836689732173856) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 1135024762163740700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 1144026463994691660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974947) (lf 936825693675929612) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 1080950780913909790) (lf 882809986878046270) (lf 14563877015)) (node (lf 134702859460757) (lf 8855401012569777553438) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 1022398488803180558) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114409) (lf 990879888481452046) (lf 16712114409) (lf 16712114409))) (node (node (lf 1297054836638056472) (lf 15301640197) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 33538661785629) (lf 9150548926545760272430) (lf 33538661785629) (lf 33538661785629)) (node (lf 14564335777) (lf 124809065988122) (lf 14564335777) (lf 14564335777)) (node (lf 3326217) (lf 1044936278552281108) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 127558113984532) (lf 1138821)) (node (lf 95119098552483) (lf 17046757502) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325103) (lf 125356405981236) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 127558583844896) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476787339) (lf 3342673) (lf 120958896013338) (lf 11476787339)) (node (lf 97318390292621) (lf 918833285130780700) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107537483) (lf 119860592590926) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 127558584156230) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422740499) (lf 3473789) (lf 990906278371524646) (lf 3422740499)) (node (lf 132503030833321) (lf 95668115193886) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226540220488) (lf 9150566962934502342742) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1859795) (lf 990888684440387596) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 1135001673023848492) (lf 972891875030270032) (lf 33537051025421)) (node (lf 16577454231) (lf 9371756731943835041836) (lf 16577454231) (lf 16577454231)) (node (lf 14564384969) (lf 1022413882368851988) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 120955809284110) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 565253) (lf 3375405) (lf 1044923084546768918) (lf 565253)) (node (lf 11342766243) (lf 981902375437156438) (lf 11342766243) (lf 11342766243)) (node (lf 13624729795) (lf 9372062981116543303732) (lf 13624729795) (lf 13624729795)) (node (lf 1117020815994978472) (lf 127558583894054) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 15570026522) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 14630469660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 131956025983066) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194319) (lf 16846127198) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 229383) (lf 7969930285327948841008) (lf 1237015)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 16174948497) (lf 1144034160576086106) (lf 16174948497) (lf 16174948497)) (node (lf 16712114357) (lf 972854491634925580) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165847) (lf 1080962875541815348) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622809) (lf 8855464070661142249516) (lf 16711622809) (lf 16711622809)) (node (lf 137453719216330) (lf 1130491477466808342) (lf 137453719216330) (lf 137453719216330)) (node (lf 14093884496544902529086) (lf 972858889278275604) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335879) (lf 3211577) (lf 990899680227917846) (lf 335879)) (node (lf 12416524453) (lf 1144034161046044762) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878649892996) (lf 9298077849736501100602) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941731) (lf 1022435875017654328) (lf 1941731) (lf 1941731))) (node (node (lf 113811198697611) (lf 3457383) (lf 990895282852429856) (lf 113811198697611)) (node (lf 105015240155279) (lf 963883575726948380) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 138555109113976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856689) (lf 990873291277369356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214797335) (lf 918821194462494750) (lf 990899682778054716) (lf 2214797335)) (node (lf 93091568025198314593222676) (lf 9298077834343338311710) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1531287650886631444) (lf 792710506875322380) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 2023639) (lf 990874390923231246) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282383) (lf 13825064965) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559979) (lf 131953073193006) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364418591) (lf 127558583762966) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253521) (lf 3342661) (lf 936836688792256538) (lf 1253521)) (node (lf 11745452171) (lf 927828389891653660) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 9371927876426256826426) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 124809335259198) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 3473779) (lf 127558114082848) (lf 5436088337)) (node (lf 26941189365801) (lf 1144034160575987740) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858300559) (lf 8855401038958056620110) (lf 114912858300559) (lf 114912858300559)) (node (lf 811091) (lf 127552744275980) (lf 811091) (lf 811091))) (node (node (lf 12416458905) (lf 1134993976442454046) (lf 1044943978355015748) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 8855419026968287068190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 1022405085873045518) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 7674593210272011567118) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805829777) (lf 1089638) (lf 10805829777) (lf 10805829777)) (node (lf 11658900734476825231388) (lf 8855419035764380090414) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1859683) (lf 15234482202) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 990895282047123476) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 990899680093700116) (lf 286725)) (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (node (lf 103916332548268) (lf 1116988373153398830) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859747) (lf 1022413883174158368) (lf 1859747) (lf 1859747))) (node (node (lf 1646761) (lf 3342663) (lf 828752495148040218) (lf 1646761)) (node (lf 26941055131685) (lf 1080950779503951900) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270279) (lf 9372080998813587701818) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 1022431477776384068) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3408249) (lf 1044931881579446308) (lf 14026940559)) (node (lf 62125695672337) (lf 136347495743516) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071971074416656582) (lf 9298140911126400680014) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056437) (lf 7231844329804901122060) (lf 2056437) (lf 2056437))) (node (node (lf 50031738724379) (lf 11543085061) (lf 120959433162820) (lf 50031738724379)) (node (lf 12416606359) (lf 1080950779504541726) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 936826794463068174) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9187586568371679461560) (lf 6936804512115580141582) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1204359) (lf 3277089) (lf 120956345597974) (lf 1204359)) (node (lf 125905692598437) (lf 963883578881130574) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866527) (lf 139650057355316) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074083391570215076) (lf 1022424878559035428) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42333143965709) (lf 3490133) (lf 127556100014106) (lf 42333143965709)) (node (lf 97318390243469) (lf 1116991671687872540) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 138552290541646) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 138003474939984) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 3408255) (lf 1044936280431329328) (lf 14161207443)) (node (lf 1080961229026328720) (lf 9297942726354516951070) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 114912858317001) (lf 9371972927815693402198) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389599349) (lf 990895281510252556) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478020867438799962132) (lf 11678031918) (lf 120960775340120) (lf 10478020867438799962132)) (node (lf 1107986675349635222) (lf 113261241024556) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16711884953) (lf 1022425976996937748) (lf 16711884953) (lf 16711884953)) (node (lf 16980549853) (lf 7305586274501646270484) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1105927) (lf 3408175) (lf 747680007824130070) (lf 1105927)) (node (lf 2751782949) (lf 1117010364258517078) (lf 2751782949) (lf 2751782949)) (node (lf 5167980613) (lf 119859250413626) (lf 5167980613) (lf 5167980613)) (node (lf 893003) (lf 1022431476434206768) (lf 893003) (lf 893003))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 6789194540624220913696) (lf 81604190059559036492267526)) (node (lf 26941189349391) (lf 16912449564) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 131956697071716) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788145326) (lf 990869992742436876) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10256777031044682629126) (lf 136348368306204) (lf 990895284463042616) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 10604036126) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1144039658134224996) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 6493920524759159963662) (lf 2023543) (lf 2023543))) (node (node (lf 34636696870935) (lf 12482723847) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638710399003) (lf 7896017207143898185774) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053766861) (lf 1130507970141470742) (lf 139103053766861) (lf 139103053766861)) (node (lf 17114783935) (lf 6125039689778361270292) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 335897) (lf 3391803) (lf 990906277297782806) (lf 335897)) (node (lf 1400875) (lf 139646903238758) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 9150512904345811009594) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056431) (lf 1022424880169648188) (lf 2056431) (lf 2056431))) (node (node (lf 7600842271574581174406) (lf 3506539) (lf 7674728328156437577760) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 1135020364117164060) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 9371873843126332932172) (lf 1695823) (lf 1695823)) (node (lf 132506789224625) (lf 990874390789013516) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893717) (lf 963857190736281630) (lf 891816086621175868) (lf 5972893717)) (node (lf 103916265447573) (lf 8855364983772758523934) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1022431474018287628) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466033208) (lf 120955808727054) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 855771900802154638) (lf 14362386518) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1548349) (lf 8043699246124900122670) (lf 1548349) (lf 1548349)) (node (lf 14832836817) (lf 124806918242330) (lf 14832836817) (lf 14832836817)) (node (lf 3547567) (lf 7674638249566820237332) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3211543) (lf 891794096388620308) (lf 548871)) (node (lf 8338730055520019054755) (lf 16912449541) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 7600896326860307644468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13134604257418382426148) (lf 1022424878290599968) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1812045835) (lf 3490125) (lf 846773490995822618) (lf 1812045835)) (node (lf 33538124849165) (lf 11543085084) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 125358016593996) (lf 15638012101) (lf 15638012101)) (node (lf 16175177957) (lf 124807723860036) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 3506553) (lf 990895283120865316) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 1135043453861691420) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071971074416623758) (lf 1135020364117360718) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056439) (lf 720652912501719052) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897477251090) (lf 918828887084204039) (lf 990906280519008326) (lf 85232590957989897477251090)) (node (lf 12416508055) (lf 9372026940224896368670) (lf 12416508055) (lf 12416508055)) (node (lf 8120901719) (lf 138003474399246) (lf 8120901719) (lf 8120901719)) (node (lf 1007675) (lf 855762000834707470) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335443) (lf 3260709) (lf 6936696430122569564182) (lf 1335443)) (node (lf 8412490009117514285188) (lf 981897977524863054) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551768223) (lf 8043744285419708792884) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 127558583877668) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 3473751) (lf 108857959956506) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 963872580610506780) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 14362132566) (lf 14698537163) (lf 14698537163)) (node (lf 8523735143) (lf 120960775381080) (lf 8523735143) (lf 8523735143))) (node (node (lf 3557007381) (lf 86870344319004) (lf 7674692308155511570480) (lf 3557007381)) (node (lf 3959857203) (lf 9371756724247253647390) (lf 3959857203) (lf 3959857203)) (node (lf 16174948559) (lf 9372026971011221946454) (lf 16174948559) (lf 16174948559)) (node (lf 8389566565) (lf 7305793435686459179020) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 12080021509) (lf 1302559) (lf 1302559)) (node (lf 1405154423310975000) (lf 11543560236) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12765696389844703002650) (lf 124809334915092) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980353213) (lf 720657306387431444) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 581639) (lf 3260721) (lf 828744801116946454) (lf 581639)) (node (lf 3825541157) (lf 1026940570734198874) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 136351925076026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 124809335144496) (lf 909387) (lf 909387))) (node (node (lf 96216999387275) (lf 3391845) (lf 1044931881311010848) (lf 96216999387275)) (node (lf 91277957880799342247591950) (lf 981896874993221660) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724033677) (lf 16107044966) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662171728) (lf 6124985642184786214924) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10671546515) (lf 810734803271188510) (lf 990910677626060856) (lf 10671546515)) (node (lf 29140480991253) (lf 139648580960286) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 9372081028500401651824) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 1044916486940033038) (lf 8523800679) (lf 8523800679))) (node (node (lf 52231030431771) (lf 963872583764852794) (lf 52231030431771) (lf 52231030431771)) (node (lf 32439015923739) (lf 9371783754641110941742) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451415) (lf 1022431474689376278) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089209) (lf 7674566191972782178324) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1253511) (lf 3522875) (lf 127558114000918) (lf 1253511)) (node (lf 3959775267) (lf 1144050653720461432) (lf 3959775267) (lf 3959775267)) (node (lf 963880284776317062) (lf 8412679170193105797178) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859755) (lf 138003474776124) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 3408241) (lf 990900780410650656) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 117654589980700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 9371927886321861476428) (lf 52232238784527) (lf 52232238784527)) (node (lf 958563) (lf 792710503452590092) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 1026907585519583262) (lf 972880879913992252) (lf 10268893333)) (node (lf 134702591025301) (lf 8043744273325080887326) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 138003474382860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130745) (lf 6936696425724523053070) (lf 16712130745) (lf 16712130745))) (node (node (lf 18144022470673) (lf 14630821978) (lf 18144022470673) (lf 18144022470673)) (node (lf 33539064438813) (lf 927837187595681838) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832771233) (lf 124807723647002) (lf 14832771233) (lf 14832771233)) (node (lf 3227913) (lf 7969822183543728963604) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 990910675210141716) (lf 548883)) (node (lf 55528894341157) (lf 17046683653) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 113261777895476) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644037) (lf 138003474546720) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9597722763) (lf 3211601) (lf 120958627545114) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 963865983540641820) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769540) (lf 138552156323916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484325) (lf 1022435875957178438) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3391869) (lf 990893084231794726) (lf 1543675923)) (node (lf 132503030849709) (lf 7895981169550786134046) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434569) (lf 9372081009808703979598) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056419) (lf 1044926382410612748) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477275) (lf 1026915281966759980) (lf 120959567380550) (lf 33537319477275)) (node (lf 12013854871) (lf 9371729710346070769708) (lf 12013854871) (lf 12013854871)) (node (lf 8120901705) (lf 124804502077460) (lf 8120901705) (lf 8120901705)) (node (lf 2056379) (lf 990906276760911886) (lf 2056379) (lf 2056379)))) (node (node (node (lf 106501) (lf 3227943) (lf 7969714098252183502870) (lf 106501)) (node (lf 56628003282983) (lf 1117005966212005966) (lf 56628003282983) (lf 56628003282983)) (node (lf 13356277955) (lf 1080962874132447284) (lf 13356277955) (lf 13356277955)) (node (lf 1117024664621449416) (lf 1022431475763118118) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 112711552868493) (lf 3293529) (lf 118753564753946) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 13690830876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 139652339056726) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 138004280311896) (lf 8523735087) (lf 8523735087))) (node (node (lf 810731505810817156) (lf 98965106622492) (lf 1044938479454617648) (lf 810731505810817156)) (node (lf 1482931) (lf 8412553054010376405022) (lf 1482931) (lf 1482931)) (node (lf 16174948557) (lf 1026940568653824090) (lf 16174948557) (lf 16174948557)) (node (lf 7852564533) (lf 990906276626694156) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165851) (lf 963869285229969460) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 139649520484396) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 124804636295190) (lf 121510733439179) (lf 121510733439179)) (node (lf 69826975096895) (lf 846758097832853524) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1630343) (lf 3375413) (lf 846759199626461206) (lf 1630343)) (node (lf 12416524455) (lf 1080983766396960858) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 8043699252721969889338) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 614443) (lf 1022420481854636088) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 3359079) (lf 1044936279357587488) (lf 113811198713999)) (node (lf 97318524510351) (lf 1117004865827602460) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 136355548954736) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194289) (lf 7231790286609372577804) (lf 16175194289) (lf 16175194289))) (node (node (lf 7895918115861830975622) (lf 10603446279) (lf 7969849227131725791292) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 918821192247902238) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973368901) (lf 1022399588180606988) (lf 5973368901) (lf 5973368901)) (node (lf 2040055) (lf 6936651389728249266190) (lf 2040055) (lf 2040055))) (node (node (lf 52231030431759) (lf 13690830853) (lf 52231030431759) (lf 52231030431759)) (node (lf 94905178115550791936065562) (lf 119858445107246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451359) (lf 138003474464790) (lf 69825364451359) (lf 69825364451359)) (node (lf 2040049) (lf 1044923084412551188) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1253509) (lf 3547567) (lf 828750296124751898) (lf 1253509)) (node (lf 11611234443) (lf 837756396002066460) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 9371909862027747311674) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 936853182742134846) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 3359091) (lf 990910676015448096) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 1144031961552699420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 8043744299713359953998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974931) (lf 972854491231764492) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 1080950781048127518) (lf 972881979425620030) (lf 10805780629)) (node (lf 134702322458773) (lf 9150548917749667250206) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 1022399588314824718) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114393) (lf 720654012013346830) (lf 16712114393) (lf 16712114393))) (node (node (lf 1297054836638023696) (lf 15301910628) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 68723570810925) (lf 9298122879135705120814) (lf 68723570810925) (lf 68723570810925)) (node (lf 1777825) (lf 14764761114) (lf 1777825) (lf 1777825)) (node (lf 3195149) (lf 7010609506107596963860) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 720658405899059222) (lf 1204357)) (node (lf 99517413499043) (lf 927853682350473292) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 12080431156) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 1022408385884373028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 3375445) (lf 103360401735706) (lf 13624270987)) (node (lf 103915460059301) (lf 927840484519739420) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107553867) (lf 125358150811726) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 1022435876628267088) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 3506557) (lf 990910676418101286) (lf 10134659219)) (node (lf 132503030833297) (lf 7527055295275178770462) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396576851988690042896) (lf 9298140915524447191126) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 792710506539778060) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 1135001673158066220) (lf 1044953874765119568) (lf 18143888187405)) (node (lf 16577257623) (lf 102266124582956) (lf 16577257623) (lf 16577257623)) (node (lf 16711885015) (lf 1022418280415428628) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065756220) (lf 127552879050766) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1155205) (lf 3391789) (lf 6936714444521079078934) (lf 1155205)) (node (lf 11745435815) (lf 981902375571374166) (lf 11745435815) (lf 11745435815)) (node (lf 14161600707) (lf 9372080995515052818484) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621220008) (lf 1022418282294476848) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 918828891447050372) (lf 3440987) (lf 6493992592248802672672) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 15301640220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 136354072559706) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194287) (lf 15571116252) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256524826167014998022) (lf 1105948) (lf 990906279042613296) (lf 10256524826167014998022)) (node (lf 1532083) (lf 113260301500446) (lf 1532083) (lf 1532083)) (node (lf 8855378520966094717072) (lf 9372026973210245202010) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549861) (lf 120955675066380) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121423) (lf 1116991672560844852) (lf 34636831121423) (lf 34636831121423)) (node (lf 136901614280873) (lf 1116987273641771052) (lf 136901614280873) (lf 136901614280873)) (node (lf 1126020867820241098) (lf 1022408384944848918) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14093884496544902398014) (lf 120956211380244) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 598023) (lf 3227961) (lf 882787996645490710) (lf 598023)) (node (lf 15637749925) (lf 1144034161180262490) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 7896134307331279798330) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 124809335210040) (lf 2056429) (lf 2056429))) (node (node (lf 113811198828687) (lf 3539303) (lf 846764697184600096) (lf 113811198828687)) (node (lf 131404458762415) (lf 981897974504865820) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 139654620758136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177937) (lf 666609716973174796) (lf 16175177937) (lf 16175177937))) (node (node (lf 3825410071) (lf 927828393583034398) (lf 882808887366418492) (lf 3825410071)) (node (lf 101716973740197) (lf 9371864810638310735902) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287650483863572) (lf 1022413881831981068) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2039929) (lf 675618015739559950) (lf 2039929) (lf 2039929))) (node (node (lf 105014031999119) (lf 13825515598) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029098) (lf 136351119769646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364353055) (lf 124805307432986) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293443) (lf 990882087907393556) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384593) (lf 3162439) (lf 972865486348091418) (lf 1384593)) (node (lf 12550758563) (lf 963857187447488540) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 1026922976467779642) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 138003474792510) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 3506547) (lf 127554087010336) (lf 5436219409)) (node (lf 26941189365777) (lf 125351171489820) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858267791) (lf 9150548944137946316878) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 6125039685380314759180) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 1134993976576671774) (lf 990906280384790596) (lf 14563942553)) (node (lf 9002839869819446395028) (lf 9298140884738121613342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1022408384407977998) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712016089) (lf 6936768483318561112078) (lf 16712016089) (lf 16712016089))) (node (node (lf 88521290481808) (lf 835591) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916399665325) (lf 9150566940944269787182) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 16845094938) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 846758100114833428) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 1044942875622146068) (lf 548869)) (node (lf 11476967587) (lf 16643981317) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 1135002771931316270) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 1022418281220735008) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767374980) (lf 3375437) (lf 120957285203994) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1116979577059786780) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 113263388508236) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 1022435875822960708) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 3424633) (lf 6936804524210208047140) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 138546787434524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 936862535504150670) (lf 9371927887421373104206) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007267) (lf 7674566187574735667212) (lf 2007267) (lf 2007267))) (node (node (lf 50029859659795) (lf 11543814188) (lf 127558114377796) (lf 50029859659795)) (node (lf 12819308711) (lf 1134993975838294046) (lf 12819308711) (lf 12819308711)) (node (lf 1108004270018969750) (lf 1022431474152505358) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1024123) (lf 7674692289463813898254) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204363) (lf 3326241) (lf 82469680529430) (lf 1204363)) (node (lf 125906229469349) (lf 963883575726948359) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 8855355988668131672116) (lf 12819226783) (lf 12819226783)) (node (lf 13208400242012121219142) (lf 936838889090973732) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 42334217805837) (lf 3359063) (lf 120959432949786) (lf 42334217805837)) (node (lf 103915728511117) (lf 1144013269854748700) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 139651802185806) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 124808529166416) (lf 8523751535) (lf 8523751535))) (node (node (lf 945853788350218387) (lf 3441023) (lf 7010609521500759752752) (lf 945853788350218387)) (node (lf 1080961229026295952) (lf 98966650126366) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448525) (lf 1135024762163871830) (lf 14027448525) (lf 14027448525)) (node (lf 8121131109) (lf 846753702068322316) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478020867438799962124) (lf 11677319175) (lf 127558114541656) (lf 10478020867438799962124)) (node (lf 1107989974287171734) (lf 117659287601196) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1117012018962432152) (lf 936830092997951508) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549821) (lf 7969669061156398088212) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 122887) (lf 3457327) (lf 6936768487716607623190) (lf 122887)) (node (lf 3288670247) (lf 1135024762768031830) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 125356808634426) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 1022435874480783408) (lf 892971) (lf 892971))) (node (node (lf 81605370651179753903570950) (lf 3342687) (lf 6936768493214165762080) (lf 81605370651179753903570950)) (node (lf 34637904994343) (lf 17046683676) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 136354743648356) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 666609712409772044) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879251) (lf 138547391594524) (lf 1044938479991488568) (lf 118207768879251)) (node (lf 1482805) (lf 131951999451166) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 9372081021903331885156) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 6936642382528994508814) (lf 8523817079) (lf 8523817079))) (node (node (lf 52228882915351) (lf 918836587491065914) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064487963) (lf 9371756733043346669614) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353229) (lf 1022424877619511318) (lf 16980353229) (lf 16980353229)) (node (lf 17114718399) (lf 6493974571253223391252) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 598057) (lf 3440955) (lf 936831192174034966) (lf 598057)) (node (lf 3154485291) (lf 1135039056419192944) (lf 3154485291) (lf 3154485291)) (node (lf 118211393151171) (lf 9298086856935755857978) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 1022431477239513148) (lf 1958091) (lf 1958091))) (node (node (lf 7600842271574514024582) (lf 3539307) (lf 7969876233336327274528) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 1144027563506122780) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 9298122895628379537484) (lf 44535523139655) (lf 44535523139655)) (node (lf 16174948529) (lf 675616916227932172) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825475609) (lf 981871589245796382) (lf 990906279847919676) (lf 3825475609)) (node (lf 134702859493557) (lf 9150512888952648220702) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641470535) (lf 1022435872064864268) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693419988130136120) (lf 78071634018318) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 104464276177038) (lf 14362001415) (lf 104464276177038) (lf 104464276177038)) (node (lf 33539064504365) (lf 9371864819434403758126) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810649) (lf 124807186710554) (lf 1810649) (lf 1810649)) (node (lf 3383707) (lf 990888684977258516) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3227927) (lf 990906277163565076) (lf 155659)) (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (node (lf 138551150149804) (lf 8855274923874838855732) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076771388835266596) (lf 1022431475360464928) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3440975) (lf 936845484885409818) (lf 1812062219)) (node (lf 90671650296583557193433100) (lf 1026915279751708700) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564335817) (lf 13691043916) (lf 14564335817) (lf 14564335817)) (node (lf 16980517101) (lf 138001863393348) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 3187075) (lf 990899681167441956) (lf 14027071633)) (node (lf 11216124826914660876304) (lf 1144050653250650140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071970524325265550) (lf 1144027563506319438) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023651) (lf 1044923083875680268) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 927836090164428844) (lf 936857580453101638) (lf 85232590957989897477251082)) (node (lf 16577405095) (lf 9298275992726942973982) (lf 16577405095) (lf 16577405095)) (node (lf 5973401625) (lf 124804099981326) (lf 5973401625) (lf 5973401625)) (node (lf 2072827) (lf 990899679691046926) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3309861) (lf 7010483406417541988374) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1026933973664432206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019321196232862) (lf 8855401024664405458996) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 136905372803301) (lf 1022424878693253158) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017453136398098436) (lf 3178841) (lf 120960238354458) (lf 81000834017453136398098436)) (node (lf 130304812884133) (lf 1080966172666970140) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197963) (lf 131955757547606) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 124809335472216) (lf 7449927759) (lf 7449927759))) (node (node (lf 83417800140907063963435012) (lf 94566925828124) (lf 7969840213335401267248) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 102265185058846) (lf 3959840803) (lf 3959840803)) (node (lf 14027448465) (lf 9298276023513268551766) (lf 14027448465) (lf 14027448465)) (node (lf 1024117) (lf 990899679556829196) (lf 1024117) (lf 1024117))) (node (node (lf 18144022454295) (lf 12080685108) (lf 18144022454295) (lf 18144022454295)) (node (lf 11511308765289616048152) (lf 131952938975276) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696389844702937114) (lf 138003474448404) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 139104664395965) (lf 747678904554307604) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1171591) (lf 3309873) (lf 7305757412386998288406) (lf 1171591)) (node (lf 3825606697) (lf 1026940570868416602) (lf 3825606697) (lf 3825606697)) (node (lf 125907840311491) (lf 138550948364346) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 138003474677808) (lf 909355) (lf 909355))) (node (node (lf 113809185431691) (lf 3424613) (lf 6936804522011184791584) (lf 113809185431691)) (node (lf 91277957943850287122169870) (lf 1026932871938015260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 16643981414) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792662171696) (lf 6493920523659648335884) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118208171532435) (lf 837756401035460638) (lf 120958627856440) (lf 118208171532435)) (node (lf 33538930286629) (lf 7600977379558972555294) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 15571116155) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 675618011176157198) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696838159) (lf 1026922978548154426) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550665770) (lf 112161863598126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938719) (lf 1130517865746268182) (lf 52232909938719) (lf 52232909938719)) (node (lf 2089201) (lf 7969714097152671875092) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1384583) (lf 3195197) (lf 127553415921686) (lf 1384583)) (node (lf 11745468587) (lf 1144052852743716988) (lf 11745468587) (lf 11745468587)) (node (lf 963883583378350214) (lf 8855401027962940342330) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2056395) (lf 138001326522428) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 3441009) (lf 7969930276531855818784) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 1080981565829988380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104534087) (lf 9298185946023162839116) (lf 52232104534087) (lf 52232104534087)) (node (lf 958547) (lf 828739301008424972) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 86870344908830) (lf 120958896291900) (lf 10805780631)) (node (lf 103915996881045) (lf 8412679154799943008286) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 124803965763596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775456473) (lf 7010483402019495477262) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10625473221738958618640) (lf 14630469639) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570860077) (lf 9371873826633658515502) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810593) (lf 124807857881114) (lf 1810593) (lf 1810593)) (node (lf 3260681) (lf 990893083023835156) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 972858889681436692) (lf 548899)) (node (lf 88253503491431971867082756) (lf 17046741118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705567) (lf 117659824472116) (lf 69823216705567) (lf 69823216705567)) (node (lf 134705812644005) (lf 124805307940896) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476770955) (lf 3244369) (lf 936852081955274778) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 1116988373152940060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 139651667968076) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 124809335324742) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 3416479) (lf 1044936279760240678) (lf 1812111379)) (node (lf 132503030849705) (lf 8412490003615593103390) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843434513) (lf 981902373356781654) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 6936768482219049484300) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 94564845453319) (lf 127558114394182) (lf 15944730714125)) (node (lf 12819161239) (lf 98967589650476) (lf 12819161239) (lf 12819161239)) (node (lf 8120901657) (lf 1022405086275698708) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 990910674807488526) (lf 2072701) (lf 2072701)))) (node (node (node (lf 172037) (lf 3260711) (lf 990879889018322966) (lf 172037)) (node (lf 10846892702916925472774) (lf 1135020364721520718) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624713411) (lf 1116991671688282164) (lf 13624713411) (lf 13624713411)) (node (lf 1117024664621449384) (lf 1130522264866586662) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 774698310208405636) (lf 3342681) (lf 14764720154) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 13825064988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 125358956118106) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 14764761182) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966046916740) (lf 229381) (lf 990899681972748336) (lf 98966046916740)) (node (lf 12550840499) (lf 9297996769550045495326) (lf 12550840499) (lf 12550840499)) (node (lf 14027432081) (lf 1080983764853375066) (lf 14027432081) (lf 14027432081)) (node (lf 958517) (lf 936825694615896076) (lf 958517) (lf 958517))) (node (node (lf 18144022421519) (lf 981883683739484212) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622837) (lf 8855355984270085161004) (lf 16711622837) (lf 16711622837)) (node (lf 1126020867820241098) (lf 137998775828502) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 69826438225983) (lf 882786895388688404) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 139271) (lf 3424565) (lf 990896381692985366) (lf 139271)) (node (lf 15637749927) (lf 1117012563281772634) (lf 15637749927) (lf 15637749927)) (node (lf 1026930679425286276) (lf 8412634134196832010298) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133264657432618) (lf 1022424879901212728) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 96217938911371) (lf 3408231) (lf 7674692299359418548256) (lf 96217938911371)) (node (lf 105015240155303) (lf 1135019264605519900) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629901) (lf 138554572243056) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177961) (lf 7674512144379207122956) (lf 16175177961) (lf 16175177961))) (node (node (lf 1253401) (lf 10604306462) (lf 990896384243122236) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 8855355976573503766558) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973254165) (lf 124803965206540) (lf 5973254165) (lf 5973254165)) (node (lf 17114783959) (lf 7010438366023221690382) (lf 17114783959) (lf 17114783959))) (node (node (lf 88521357582479) (lf 13691297868) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124557991190806554) (lf 125356003328046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418639) (lf 124804636852246) (lf 69825364418639) (lf 69825364418639)) (node (lf 139654890193136) (lf 6789140490831622602772) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1384581) (lf 3195205) (lf 846764694902669338) (lf 1384581)) (node (lf 11745452195) (lf 10603446300) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 8412697184591615311930) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 1022431477373730878) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3391859) (lf 972865486751203360) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 1026940568519524380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 8412679181188222074958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974899) (lf 120955674509324) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 1116979578067157022) (lf 120959030509630) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 9298122870339612098590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 124804099424270) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114361) (lf 6936714440123032567822) (lf 16712114361) (lf 16712114361))) (node (node (lf 1297054836503805968) (lf 15301927012) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 68723570810909) (lf 9371909855430677545006) (lf 68723570810909) (lf 68723570810909)) (node (lf 1712289) (lf 15235514394) (lf 1712289) (lf 1712289)) (node (lf 3244301) (lf 7674692292762348781588) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 846759197344481302) (lf 1335429)) (node (lf 125905692565667) (lf 963882479369502796) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325179) (lf 131953475846196) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 1022413883442593828) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 909820592747806859) (lf 3391829) (lf 127555965779994) (lf 909820592747806859)) (node (lf 95119232770189) (lf 981883680853491740) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107521091) (lf 13825261646) (lf 6107521091) (lf 6107521091)) (node (lf 15906480301) (lf 1130522267685158992) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 3539325) (lf 120957419896870) (lf 12013707411)) (node (lf 797232803100295312) (lf 7895990176750040891422) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396716465226540220432) (lf 9371927891819419615318) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 6936804511016068513804) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477269) (lf 1144008872278605868) (lf 120960238469200) (lf 33537319477269)) (node (lf 855785096216887446) (lf 8412553061706957799468) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564384921) (lf 1022420479438716948) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065690684) (lf 5903633724897170210836) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1220741) (lf 3440941) (lf 990882088041611286) (lf 1220741)) (node (lf 11745419427) (lf 1026938371710943318) (lf 11745419427) (lf 11745419427)) (node (lf 14161633475) (lf 112162668904506) (lf 14161633475) (lf 14161633475)) (node (lf 9150666052578913616040) (lf 1022420481317765168) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828891648401540) (lf 3473755) (lf 6789140497428692369440) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 835612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 138553095848026) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 15571116126) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517438318590189256710) (lf 113258623778844) (lf 990910677089189936) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 117658348077086) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 9372063002007264231514) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 127558113918988) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165839) (lf 1144013270325116980) (lf 52229017165839) (lf 52229017165839)) (node (lf 1116994424494424216) (lf 9372062976718496792620) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 137453652033738) (lf 1022418280549646358) (lf 137453652033738) (lf 137453652033738)) (node (lf 14093884496544365527102) (lf 81370168901652) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 204817) (lf 3277113) (lf 1044942875756363798) (lf 204817)) (node (lf 12416589993) (lf 1117018060839911524) (lf 12416589993) (lf 12416589993)) (node (lf 56630151028807) (lf 8043708259921224646714) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941707) (lf 138003474743352) (lf 1941707) (lf 1941707))) (node (node (lf 6420178585566483398790) (lf 3359083) (lf 1044938478380875808) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 1026933971449659420) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 139654889193596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177905) (lf 1044916486805815308) (lf 16175177905) (lf 16175177905))) (node (node (lf 5972893719) (lf 927828393717252126) (lf 1044942878306500668) (lf 5972893719)) (node (lf 101716973740181) (lf 7896134291938117009438) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1022420478901846028) (lf 1761367) (lf 1761367)) (node (lf 66528440164409) (lf 720654007852548110) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 87971601760398) (lf 13825064967) (lf 87971601760398) (lf 87971601760398)) (node (lf 1126004373065261234) (lf 138550143057966) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12913288357382577635406) (lf 137999446966298) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3416479) (lf 6936723450620822208532) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 3211591) (lf 120957016735770) (lf 1646737)) (node (lf 12550758539) (lf 981871586225405980) (lf 12550758539) (lf 12550758539)) (node (lf 5973352521) (lf 8855464078357723643962) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 138001460740158) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3539315) (lf 990883188492779556) (lf 9731956877)) (node (lf 62125695688749) (lf 1080989262411497500) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967695) (lf 9298122896727891165262) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 6493974566855176880140) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 1144001175697211422) (lf 936856480941473860) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 9371927861033094037534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 1022413881966198798) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712016057) (lf 7674638246268285353998) (lf 16712016057) (lf 16712016057))) (node (node (lf 2617548835) (lf 16107044869) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021045) (lf 9371927869829187059758) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 15571116058) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 1044938477575569428) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p39371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c1d453118e6a23e648488f90e0122c648088b0a61f207c986c90f0ff54c2e4808822a5e34c2c9788d1ca61717342eb8d04915b1d442b588ad0c4d4c2648887f4a60f040c285530582a60e92981c05100a60e92980c10f010d4bfe41587eaa5fb0d9420452fb80d2148c97bd2f70fd94be645892f79202225a531ca6114c6021a97ac23307494bce38b870d0b3a160a978c5d119fd4bbe664868917554bb618a86bd05e54bae8dc872f0c8a1e62974c3d310da16ca973c549087a11a22dbc7930d7e12b43e487110b6d21b64368875118522ae48488aaa4031e340c29200a5cb21d443648db91e6236a971c65f0cb214142f885809243248443187bb8f121eec37b83cea5c347d4489465d8cba196421591aca5bf1d3435687b8a5bb19ac38d85bca5b7118431352818dde4a0296cc25f077d4b5e053844b097d4b562948508a5a7128c26c52d1891a021a40bc90f102d4b3e41287ef8fde01a28d9c7950ce609f413f91b290bb208c480885ca59b097431e4861918a2182965c5450ad94b260a4808691731a9c45c52c78f3e1ee2946c6a70f71238e4718656a4ab1e5438f8343068a4a342df49158f2a16e438f83e28fbf1f7c48a47e7867a49823cfc78b124224943f387df122622ec92a86450f3d4b1613c8674a5874a2c33a52c18f2a09e421186c10f921c4c1f152bf81ba142a45cc78b0dde22e494052bd84e6495a45cc8b90f721f9c37589130f314aee49188b8a5031e2c2d785ad0c9a4a023dfc7890f7d4ae63ca827f07c14ade35987bea4431aec91046ef8f0e248449287e70fbe244c45d86eea39b1e548e646ef8b5e16b432286ef0f314ad613f92b3883a49f292bc795067a495a958c795067a10741ef432582a60782190c32500fa0c82957c795083e46b2956c795237d4aae3ad815307514aa63ad83a88b0f054c2c0c5870e221602953c6bb0ce94a9625784ab00654a8e3c487992543497c94fc7890e9a1ab43dd462d8bfe18b294ec4a324d94a6e34387a38e5e1e8a94cc25704a2187a94bc6050481237e3f388df0cad1e863d086571226248c46f48c18d26489c15b831504811f8e3f188c0a52b17443c492930f32244c3f388b91242478a949c5d1093a1acc3c486eb0dde1ee48f985aaa523245c45d528f89664a362588032a51712a42528032a5131ee48f9d1f311754a1e200869d056d4a1616b8326a507497449352818dea1ee293fc6030c0a00ca93ec795067a0f8a93dc74f0bae1ee293cc91b111723cc445527792521ee293ac67f0a26126405384bca4e71b3c938c915122e23b2937d1b511d549b634f9220a4d7126c3c489250fbe22ec49087e712261e6437785aaa4d31a9c933c7890f75499606e827908420bca931c6010d324882930c75b02a60e8a92fd24b1241212638f85888fcb1f94424525d92122362470c8e10cad22b646d88f31159496e0848326a4b3195c45f88f311c5495e20e83dca4ab1e2c2d586ef0f39494e2a0856aa4a315243ad81530b111ee63c487b8910f16ac25e88b91246221a927c17f077d493645c924b9246244a423c8f3108d492607380e5004e01ec0aa5247876201a442f87ef91d21fba922c3410e4204941d15243886a11aa1c0c04104a20814117437786ee1c2c1c040b7807a0a9c05b524182c2045c09781f3247f201491ec9111041063e2a485b8831b063c007818ca477048408f8720a4730cdc1ee52378eb6055291ac335074548ce01f873b02714356389871f0afd4336866824f21a948c601f8177010d48be3a0837aa45b0814116522b86f60ddc39d874104ba18ea914c05304de09c4120522784a6094415b52258d2e1a4431c52238902120c26c52218f2a09cc33a521f894619d290ec05304aa021a90dc24f07594866137869f094e19d290bc17b03f9485602a8487010d484e1538328a423482c05c869f056d483e08381fca41b12443bf86e10c79482e01e80b69057244441552098022000410b8685043121f6487887ca40f14cc04352058fce244c3d052038f0e218c43587e70fc6244c46085ad0b5e1bbc32287a0a4030f5437f85b08fc308541f987e0a3ff124404351fda3fa1e8448987e710c623d41e786530e0147f632186470e020f3c433c8f91212219a8fdc11d026d47663c991d88fc3112c39980a70bfa183c46787e1107e222414a8655097d239644686570fc623928fcc6c30a1d47de3a985a10afd47062a48793238216fc258846aa3eb248c43151f38fbe24928f8c15303cd46c68d885bea3df119c01942958d160a528f6c789082a1ad413587bf23a20f4a8e5c5fd0e6a1a148e551eb82a6160a8f4c33706fd479e300861ca3cb1d6c39051e38f121acc24e87b90dea16aa8f0c789082e06041f6826907a5477e0c583d6a3bb0cf439051db8f2615248ecc4ad0b6d475e3c991c0a3ab1cc434483f50f35474e3ca833d07b947464928865922e219214ac0a70529473e19683cea39b0cf413c83dca397085430751c9891a18f28e3c789117222ec3f387df122624943cc86410f7147160c5826b0b5a1bfc1eb51c38ff6243c44951c1895a46fe2a485bea37b195c49288e1922e23828ddc7250d0e1e6a8dcc78b0a8616aa8dbc78b03160f4a8dac923124146ce2de91b18a9e154401951af887611c28d6c7590f9146ae35286a91a1118de03d8081065118d631a80850c6d) (ReplayFast.packedGroup 6 0x47ae3c391fca3c7013c9c651df8c024d5a456c5ff1159470624d9200a3631e1c97548c180a623027e2c19124813bc63c991b0924700f490849178ea24b6a488c67b24d5243e02a91c0921317448f149078f1a477a480c5ff26f523fe3c4936291fb1d6c8f548fb8f2a4cd247ac19f1de123ce3c68fc491e3012491e48e98bfe4cc216bc05305ad239e3c4934291ab014492448cd8212484a315c5ff0c550f4e3c683d28c1717f4305412f806e04ba313c5ff0c4d086601c8218842f00e410b444d80761132056c035015902a601a80a8815700d405540af806a02ba0a0c049028104fe024813e828b01240a241438092050a09ec0490279031602380c4818f011c06340cb808e032a064c047019108e60258238846f012c11b4463809a118a3dec7890f7920f648b883c9037245c40d489f922e227a464c91711991fce49187f2914f248c46a48999246229a41bc8e9106d20b6474882c8ff323a43fc484d91d221323ffc8e90ffd220e4748898910323a44414879920221e241ac9011069203e480880e90eb2404440484390ea210a452c8c911492236464888c903b232440e48e391e6238a467c8f311e1231e484890690af242442b48a192122282462c909119d21ce43988c690f721cc43d48b790e622da44dc87311352216439888486672314199484f918a213a41cc8c5107120be462882e8fe324443f847db92221f6a43bc91110ed21be488886e8fb3243c3ec4831921e20c2380c8ff0e01214e47e870090a323ec38047f391ea1c0232bc8e70cad0cce42983328fe3214419940698fe601a23f5c7f100d11fa63f580688fbb1fa403440198fba00623edc7db00314e4622586830e6612fc05082bd041e183a9c7c6a50c5317fc31448bb8baa105c0c583d10dfe1e241e986550dee193c3e08925122e22ec2d952b78f124ada1e7c78d079d0f5e3c683d687a31e341e843d58f1a0f523ccc7870f3146ee3c391ba8f831e243e045af8f1616ba2d9c78b0b6516ae3c585aa8b5b1e2c2d645b18f1616c2306c5fd0c19183e2fe860e8fc31a2c3f0537780aa4dda27cc05509f14dd60279374a6b714a49ad53498d224d22973c05525cd4bb613792eca46f014491b40b7821202da94cc6012531490e02a9242a50f09cc94352658d86499293dc6b324f546fe3c991be831f1e4c0c752398f2a48e2916c25124594836131920c8483014c120446d80aa11b2238c05508e111ae02a846a88d30154234446f80aa11ba8d7c055235d1f263c887c8a35b1e448d6422d808208b22ddc7930b7516e63c985b887c71e541f145bf8f2616fa2dec7930b7902f601e80bc817300f405c420d8c0a083209bc03f026d04ce01f813281c7013c07140e7809e039a8fdc03f23f50556028815481cb013c07240df809e037a070c04f01c102ee01e80ba817f00f405f4135807e04d209cc03f0271187e300861e8c471804311422b808208aa117c041045d08c6020823088ab010c22a44538086114a22cc04308b1115e021845688b7010c22d43dd8f2a0f721efc79507bd0f863ca83e0a3ab1e1c8ea46218c021882312c6010c491ec63c787b0a6f3013c9bc53678f0e4d9a30ec68d0c394d063499340a5bb1e4c96e529780a64a5a3ecc7d900314e3606f809b2717027433a538980d204bc40287eaa70f335c5ef82ff17654e162368603087a1c829c1cee11f3e065c80e53818cda09fc13e872126ff152c2a68032a6fb19b4335809f24fd4dee3568628a6f3041427d937489f313e49bbc43b08d54dd604e80e0a6e709e420d82f2a6e3013c02982f0a6df4dbc2eb85dd16ed4dbe5b4936d8bb633fa9b5c685042a0a429b4c33d083a4aaa9b3c78b0f1235029afd35f26cb01542c053638d621d343e053578c0a19b411782b887770eec9ab53618d6a1ab4603535f8ea616042c1843d08d54c962d19324a6bb06440ce8ef6a6b71aec9acc4a30a154d5e1dc8086a6ab33442308cb2a01b40447a584eb20194d4e225934ea6a341fc81b81c31ee54d3e80290a7032e3cba0a4c755077605241d148638f0e218a9a6d1b51195492e3c3924aa6971cb4340879b8f0e1e6a420c8f310814d2601e80430a6a138a9a3c49d23714d160cb8ddca39f41cc7e381971dfd41c635d852d0a191e763c3879c9f8b09ac8e74efda0e23bf40cb8fc485330a6433a53438a8a17342d6524b8f3624869258920912323cc44852058b9a1ee2781cef11e06065c83b4ef1832206747784863a40a218a2b8c5710e414d0601e8041062a09bc15c533f919e242441f533b8e764cea99ec4090579219e4338700a67700fc0208335076e0df299cc2151c454cde1228e3aa63b4c74034533585aa0b6c1f148d980e601dc18f461d8c021872447c8d91212223a30ec7390c5e1872468c8f311a11fee023890f0ff6031a999c7910f2a0b6c21753318d5a189a3f6c9010fda01a2997c89b03e221cc41352f78a424bdc034532d9636105459752ff80d24bfc10b532b8e5a1a042fe837d06f6083c1f2860d0f364ca6467890912310b5e16b8240a64f22bc405c90f10154c962d2808691ef245c47b8700a6474c8c5ce83eb172d4c8e1f783f518154c860f8930ba616203a402c91110094c7e03480a9263b4c243f5531b904607da98cc167248d48f608a813e8feb48f43fa453b8a76021a98bccdf262b10545ef531380a2)) (q (ReplayFast.packedGroup 6 0xb9429f842f01a648541da8c310c9733742ff87490ec6242c48288db0c4e192c35888f7179a0cb45e34c318e521cdc61d4ba184c6121c31d83890716104422e94bf0946142c3008ba1186219d41728be09743128c13184870c761804285838b07125334208845d297e2e8433a8c318e2e160c65a4ba185820e241c1838b04c6121c31d84a329661044338809b23d610bc0699215076a2e8461845e38bc64eee43988149863015477893ef270a34c457a8d1f18ea30c439187490a860fdc9dd53efa6fe160a8f5c09b0ce20e0c1c580552966107406f807b01fe0efc26e87412702484a5d0c2c107120e2c13184870c76128ca598411006209f4103827108da10bc2c180d30e1214fc90a8625076a11049918ba10d1230945638bbf8e624fba5d0cba117362efc398832d0e9247aaa66c41108ba337ca5fc74d253e4a0c47454bb8e264c1e38f85829a4714a425186bb260e1b8c3ea84a30d2214a435d94bb1a46142ca5f94cd26660e2c69754cd871623f438b8d2ea97f097ca5b82db01820be425184112426136426e85c1012a0a9406f8621083a52fc356929f1252211c5e982cf299a191c63887252545533613582cea97f2fdc6988af51a3e349463a8725030a1a049cb54bb89461e443e2850b05b634bc90984dd012a10ac06f52138902484a697c25f00aa128ca59846708ca021c0b885830e121c7c38d94bb297e115c26e4d2384be0be43ea80550a521a4425194b30d7610443e9850b01820b6ca5b8d2324da10bc06c8d2f11fa1c5c9bf82710ce934be6998bf518e61ab494f826b1252211c1674d2388220eac300871b0e1e0e242c18d331a5e348c3a6929f277e532e4638926a99307fc10b54c7854a08b2a62c71b0b05530e1f68a98a98353041f383e9151953065ce83f3155152fe33a850b297b0a6ca5b54bb80aa180430f86750e42081c285809b26fd52e63c78055270a484c3d284d8a96f0b6c081831ea96b0fdc54654b3808600f426e54b18c061c6c236850b03ba160aa57c795067a4792a56c179027152ae38583e0a92f0cf4a4b54a9868a0f82a53c10101c9529607f80bea9471ad43e054a183863dbaa4fc7250f3952761fc93af8e5e4ebaa2dc68328b5526e3fc8806a93301ec19354978836525613c83e2a927126c25f5491825a157240cd2bb1031523e3a387bca91b19342d5548b84ce50fa9d6c3b72759522613591b6a90f1d1ca28547b91861f8c972892b28f5521603d8132a90709941f05481892618faa3fc2150e6a1832a3ec4190f7951ee20b87bf0f7a193c37b83d6a8ef1064a3b547987d623caa3bc6b50f7d4eb619a93aca8eb1cbc3ce547387560e8aa38c74911f151be19f8240a8db104c1358906a8d7191c3cd5469866a0edc1bc546784de0aeaa32c26f05e5518e3a08720a8c309bc33a545f83160f525dbc687176d2eee3408689177551762a185aca8b7112c307545984520dfaa2bc337270248e2a2ac6070899514e9528674a8a31e6492f87bca89f4e041f0544d8e82479aa25c0950065300e35a8c02a7ab1cc49ea520387e2480c45d54498b1a15b2a23c58d0ab15116114861e976f1a245db5443866e0f7aa20c3f70e621e72a1fc0c30d6e0b3aa1ec6430f3150ee11982d0a8731fcc48954378df6238a967d2cf03dd50d63f687fc990319cc15d44f5893a030c35b84f4981f303c61c83e91901303e1fb83f1181d50ce0c083d0a8630cdc1bd542f855e19d29e8c54127a150b6114942b8d321892a14c69708ad509e3228798a84b0ffc3d85423865a0f52a10c26907a5507e3618674a83b162c1d58764a83715042ac541984e60f721a5c8a1118e23e42ad834b0ec9505e3f1892b0f7950563a3872527f1504e49294118fbe1e62a07c6810e5a1e62a06c09b01cd502e1399238a813025c90554078a8650029a1c4a72685501625b891d103a069aa01c43908a5500639793f9a362471c2d5892527f14ffe8e887bc90eb21d444b53fd8f3219043dc53fba36a16ac9fcc64d0f714fde468860aa7eb162c3b053f3a4be1e6a9f8c20904554fbe09683f70aba4fb63cd93eb914a24729f4c43508d14f9e3cd92e107a14f960c09396a7c71c9c2a2858d27854f863409294a7bf21dc22653dd923a1e629edc35f02694f6694885aaa7af117428253d587ee1e6a9e9c72f273921ee43d8068a7a316342b553cf922e4f363b093cb914e240a9e4c8f712494f1e13c82f6a78b0eac1bc53a78d2a4e9a9e1c44b25d54f063ef89048f4312643d053bf8e4e1d8a9dec2630c794eee19691eaa7731fac41c8236a76f213c3f553b584f20f729d9d23b02690c363f5884f061949263419248a5d74bac8dc53b1a49a1e6a9d7c6890f3546c694887df23614eb639d837aa75705049d4c80b0fb94e9e39e91e6a74b149c9d1c4a30a094e86305939f8ab22294469539d8d0e1e629cbc26b272d4dee343937b273749343cc5399895a170c2de539787e21e6c9cad2e107a54e4e08280e4a71b224445f537b8a8a4d8e24d85aaa6af117431353438b8216f23d0c78704d60fc43d05335849e491a998c2610c714cae24e85aaa5d71564974c8a111794b6e3f5884f061d49ae2a485bca493112c305524184c218f291ec10301c9141e3338506a42710d423652118b1a1d828dcc49b237148063c3932aa3fb1e3497448878f16221a8e2c4132389) (q (ReplayFast.packedGroup 6 0x54d64718850aa67500c22984350afd54c646888beaa5f223425f552d8c1612e4446c88d11a554ae230927b0bae24a444884f2aa5319f436655278f221d64a69550d8d4e1d1ca869266a5a7149c96953c59252249c46888c70c1a1d8c10793c4aa4b19eca855523aa2e24a2a90c8c911d9547e9d18926aa3b18343b1951b919224129fbd3f7121554668da9266aa2f233c36755158e221e12a89c755076e48d2a88d1b50f71543e39883eb0f35511634c9444a8af1e54a2b550da4de1b32a85c72f0f31542621581548ef3048c092876f8ef21dbc3904147805a009c0a393eeaa0f48eca7b550581da06c40f75503824a048c3905501812a03fc90580b91d6a037ca7fc4a30d86538a271c4e30cbe136aa7ec4d7098e19d2997c0fb265e1472a7dc34304fa0f82a7cc12f075a218440454f782ea04caa7ac6990c3d487e22b84530d2e487aa79c80b106204f411b81ad0582037aa78c03501ee1f72a77c57508d953b6330867309bd53ae3bf83bea9bf1e0c249863b0c4a1e0ca6f868d0c7514363a086248a0f141c28654e9809a012483143098fd6213c184549981025262a73c13d002608da9acc6bf26b1539632c866709bd538e34f9460a9c320c411b54df8f0618f2a6ec11d02652e8633d8ba0a9b70cd443d48498eb6054c42492aaa9b3197c33982b689a31a7439f87b08987130c2688674874f093401c804902ba1fba1cfc3a70e260e7aa6bc165022a15940a054d589fa038aa69c3350e410dd612e802d24760dd4a68c617045d533e097800f015153361c883850e410e561ca8720a97b186422b54b98eb6160aa59c4c908a552c634c8675053e187a968c43508a547be1a08032a3d7147c3fe513b8c2a115a75ac09501fe03823ddd1b523ea1eea6a4c71d0e1e0e92697c78d1a46238c43489290f75348e37986fd1a2f499c61dd1d1079d30de25685be979b4dfc9f7857f029e47ba5dec259045d2e869398798910b096c116487b8eaa0e8243cc04325a100563f78069102222140a0801508c5192e04a920a8473091c11c42078a521aec3488d230dd21dfc10383890e1a1c5c2c186710946141432584b509ca1b1c43d88791959081e29486bb0d220e24251850500aa142c5d094b30cea026c1c5820709be136407f92131d6a4fba103c5c1040d15662a48582840f1aec29484a30a161a445d0867505ca141469186e90efe098c243863b23d60e2c303809b08ba192c25a84e507561b1c1038c3b08da2f341df8031086210f4217838302ae0a0439081ad05061c8c66785590a82150c68b45598ab232b43a5858d0ec62414481889f1132156c2b78115027a204c4068811109e21dc441844d0a36019c031830f22751566656874b0b1a1d8c2ac889f1209081e35d85290d22128c282850b1a461ba43bf8263090e2e8433a863b23d6026c132838900aa192ca59841107564fbc2c1820704e21c2429f8625088252c43e98d2f1a922ef461b8b050d122efaa58c6bb0a521a4425185050a16348c374877f04c6121c5d086750c7647ac17294b30f9e10bc1da80d3242934be6688c491a5e0fbc5d64d2f8e4a34bc3ce53a3918e1d8a8f5c2e5094647aa7b5c5cd28293ad6138920a9d5319049334e9f90ce23ca747c7f3120536ee994860a9a5f246448988c723ea1d8c37b83ce9a471aec29484a30a162e8434886e31b7619d469184dd0d7614a4251850b02061414348838b1a5e484a6ddc7d50d7614a4251850b0d222e8441381dd03b603640d685050c9612d427286c70ce21c3438b8583242621ec26e80b71b7632b2744c1190279392607780ed2191391e0bb8365077d38de04780c69b9f03ec0788f6a8a3f203c09e451b8a36018c28f4ba1894614a435d860117421dfc131863b090e14125d0c64b17421f546674ba18a521aec34886e90c962e849ad81dd094652cc02786050e1e03649f78eb30b1a32b26e4c47f1d552e8625193a30a161c3c38a84a302060b6c69780df2426025426e464b8a52128c35d864b0a09209e08182db2666478a325c7d50d2214a42518ba10abe484c26e86bb0a160254a5c864b09b20154a5984b509ca1b1c43d88790dd202dc16d838901be17bc0d6838b1b7619d493f94b1022611cc4138dc19b9a158c75348278a36225c44d880f104e373c2b18db51b8237246dc4dcf9c2e375c0b4813c9b77373c23f851b112e226c40788271b76158c0af813d023237f26ddcdb71b8636ec6e4c19501f605a40f848798abe484c13184870c760e2423686070c0210c433a8dcf08fe146c44b8879089a3a3c2b18dc89b9f3aa42b18dce90f71a4429484a324261374a5c94b3096a1aec72382f90dd2098c2438387242a18ec23681570c0e180421886751d3e3a2471b80fd007611ec226804b048e21ea723c69109461aec72386751c921b8c75a4e479c8e1b8c75954b9894614a435d80ff0a15192e29484a30d76142c348852909462e842af921309ba19b4338845d29661aec20883ab01fe0b948f1842b1a461ba43bf8263090e4854a5f863b08da10f41c5838323d60ed439087230a82192a691c25f297930ee909805504c6121c31d874118752e863e78ba098774e141ae8624979b0efc215807b01bd2e86208845d0a521aec3488d230dd252fc25187d5090e098c31d850b0c020154a5983ab07160e0c5d0878f0e7a52e433a87212702) (ReplayFast.packedGroup 6 0x75c1d448719d2211ec7554217a66e38b2009c013042d21be1aa94c8909b1b8c31a43fb82d205846d540b1ab820a0c3cb80b11b3e573cb0896132c2a398c0b38e711ca637fc12780f92ba6376cb0e83fb10e221bc4268821060e54140f782c11b2606b4b0fc0ff012a037ab0ec34706a247ec6d955d382ce04640d795d303dd5856ae09616ac275704ae78d9f2c2e1c74ae080b10e0e584415283792b9e398cb098e70ac23573c6cf95c12c2258546afcde70326357ab08c69d2b8219b415e82bb04b2573c0589610ac3706846b85619808200f415e56179ce258560ca8dfeac23398cae095cf1b3e02c414187970c0218147388dff2c2208bcb09ce2d069e2a62b08ce710e3a18043028707068e0de41fd94c710e235c43fc960f81e6583604680a8ac1718043028bbcac1303f40778d86ac0f0dec1d194dd82da53726cfc69d0e0e57043d887d31b3d58160cd8ddc9c4710b43e44d9f8bde58126ccce231b3e0d3c6cc4e2386a20d4c71156058c0218d470d56038102088c09c40b18162573e30095ceac03133c05c55ff8c02180caf755fd807600e471252ff83fe4bfaafdc12d201957e6afc819f032a3652afccd9f0322379a058c69d2b821c1c3d885ef0fa602c2a67c0f301f635923fac805299d02c634e87072b821ec42e3869d0e0e57043d8866d01620af415b825f0fea05dc08495ecabef009c09955ef89a611623fac71d0c02180c383837f2bb20efc0bf87f509a611523facdb31d22155c75940b18d3a1c1cae087b10bd6568c1b4820f0756570430080b1054a386caf587f4aa3b040c16d83268feb2b0c55e8abf15821c9c33c87492a3902c634e866d2b820aecad183690fea1c1c3d886010c06171c2f384592b7657bc24a95e91d6605a405855f5870e5192af7c02300d602e2058d5a306d20d1c12d80410e361c741da808701d203fc058927f0226049c1c68d7d2bce36cc01b87ef100e04bc2ab95e2ab7756ec6cb47f58d3a1c1cae087b10cda17ac3fa95ef056e57c61b495a2abdf1a74ae087070f6217ac3fa81770cda097c1df8369057a04242e395edab9604caaf2c4290f911fd6387871b0c0657942358471090a57b434e866d2b821fd415d86032bca11ac240848508e601fc238870f0cc61c6caf895f31afa57bcaf38e1b1d563acc07d95f51b6535f602580471af957d601b81610fda155c6d088231bda578c0d981f0abe7025407155f185e20bbc2138eb48feb1c6c30195e508d61214383808500fe11c4ae0870f0cc619b438e8283064e57641bf82a52bda57c416d87f4abe30bdcaf7c3890b0557b61c68582abcb1a7438395c10f62198c33582832bca097c2e385e70a16040c19380db05b602e43face1b1d6605a43fa55eb91ea367c0d08d528feb36cc7408d711bfe23d40d987f4abcb1a7438395c10f6219b4af282baabd33aac23f8eb2abcf394c1238e3aabcb198c335850b01fe02542e380b8abc738340c88decabc3383c0c88df08feb03cc04687f4abbf222c25e55dd80fa01ec1df55db8592364aaecc083010a0efa91bc0f9246d543633c950cabaf05bc0ec81fcab3301ccacc4da19b42155c73955d582ea04e243ac56110e9574655a844b15795706ae895c08feb02a43fa81f0aba7207c405813caba318043e895cf8fa618d2ae6c48923bd568e30086052b4521568fa8854ab97009c05c4de19bca37841a98d94ab9313f423555c787023522ae2c15b027d570e02680491b954b6e07c92daab831eb475e54c58e1e5312adfc0d30a1556f6300860504ba08ba9d0c68308964e82addce0d0aae38428efc6010c06115a49ac07300fa042c08891de926324c449a8086ab7313242448454a6071c3c38e9302ab6f1c3c38e860507460e942138240ab6b38b46d983531cc556ce0bb8138ab63249443283d0ab5f1804038806f0c7156b66b5819d1b5956aeace8784ab53180430195a78916115aad2ce131ad6064c6fb52378fda48da9dbd3b7060d568e12d822eab43381c70083531b2d567e74c8eb10aca375aacec6012b37020c0408638ab3301f4086810723bd565e39e87b0ab2b1a9c3a39266a88b1d04a225589890e562243ac47f09d2118c43a851cab271fac430921aab230e04ac1958f8d32479aac6c1730aee562e24285a6ab13095c31d5587886a115aac2c4ad0a1515f62bd857d0e4148de41181f4872b48dc1ca5583840a08aaac0c109241555fe312825d23cd55f634f82bcaaf71c9c30555798eda1ddc390557780a2013c0f35571a4aa55c2abad56f07c155ce25385c10b7555c6ab783e2a4ab1c7c92a556f8ce609f413f8ef0a9d7098c0bd94eaa803150c2e89400aa235444481556d8eaa0e8aab5c7e3125649eaab4d3f30f71245e2ff8916aacf05bc0aa5565a49a16c2ab1c799249a4caaab0d3570a09557e3cc955da7821d829eec7e30cf64f72aadc6270ec211742c5857eaab311742888504a79f1aa42ff93ceaaaf1afc8d65555914e244aaa9c91b2aa3233c36652558b7e12cc92a554f8a9215fa902c74f24094c6e3f6931aa3bb1d548ee554d8d320aeaaa5c23326d147763ca91dcaa9312b4282551baa361832aa3c3350eb60e8aa9bc2732a6d551607a830701524c244255543aa361d82aa0c7612a7f4f2c313553d867648ec1bf553ba4ce193c1e755398ec6231c47755378822474a41dc8df1075)))) (q (q (ReplayFast.packedGroup 6 0x134c89847f789265a1a1cec06702260afe3f7881102790ad615a8661057d0e46b1b908c86eb00bc026912b02a25a6a1b6c02f2d420db48238fe30aae44bc0b9849306da411c71f8e410ef2048c01685a70af2540cb47922b29a10db67f1802f06da44ac243837522520e4423d912d073a57247be439d82b211f4897801d08f644b48998487073a431c3fb92152cea20443ff8063245e1394b27908ca45f007490a8487005e4c2a3fbc1bb08f644b40318159020a042c7be8f17033a022c3fb882103e11fde0ce806326121114055439d82fa043cb33439186da44ac1ba9129090e3f8c0ac8049006e019c012802d073a515403d80e90fba1fb440587f70722535c8639647021e040478b912d1efa592c141822b045a0cec917545582b2012401b8067003a00bc90a9675102251543f7567582fa431ca6bc113226606ec09e545582fa431c24380fb01da44b47be84fd2617167c234439d873a44ba893c46d0abe050243bd67502790e761ba91290aae3f8a1b6c36d08ea0dd4894436d9fc6056401b836d225e0dd4894839d089b15a4899439d8866124c02480670226009400e8141101a204443b88810fde118c07484e5010e05f486380fb225a1b84a2a439189260124033811302fe599cb4880e90abe4eaa1bac02f29790db601796a280cf0e44823913506da121c8958493225e1594246912908661244896806700ca044c0a088111102118c274913286db0db48909135049a440412491110722411c033806500c2090c089802d005e38fc720839d06ea423498582c10eaa1d6c1cc863b08da449c30386130c3244ac0e29129086604f4406881110ee1ffc2268ec7096a3df417196731e2e0aec25b822b225a04c40829666873b0db48909135049a44040178fe3297a44a4a6b839ca9734dfca5c568782fa591aa6bc5e722614c2e0168240a47f0a7ca7e80b88ef7470c290438fa61607d21b6c027004a0074016802f1c7e39041a0923f220209148889135071e0db4b4d937f0e421decac4946329ae59a60bf9668a9af48fc880824522220e3c013802d003a0094017913506da5a6c9bf969886db48fc880824522220e3c89a8391208e38fc720912b06da1dec3c1923b225e3f8ca6b8557101a44a4984968686db48fc880824522220e3c89a8243004e009400e802d1c7e39041b6817f09265a449bf863b28c659a21b6d12b225e044c1c8904700ca15940a0880d261248fc880824522220e3c89a836d2d3a5a1e030802f1c7e3904246845708a6185425a923b1fc6423489884d31e2e54f60cb968686db48fc880824522220e3c89a802f1c7e3904a9e874106da3f8c2ab91292d3f123422b523f805e48fc3ad91352d2244bcb4f83691fc65a8e2ab96a1a97a44a2b4fc243005a08bc30c969da252155cad98fe2ad37121c23656998722160a91fd23f22695a5e26980b8a47f5a5c91f569182fe1e0cb4856979c7e39041ba8fe3005e0d741db83b50a9a52f48948557225e5a4624985a6a47f38fc72083751fc6090c016822f0c3244a491f817f073948fe12183bf0f060e762ab912e8723090c71f8e41073a44841c683912222091489a968f22010e76b488e3f1c8209241269111220244d41ce923eac6f0644863523fac6e540a0f7c12f247e07bab49c10724155a4689a811d1fc6090c71f8e412d26540c3a0873b2d2218eab4ac0e11ef95a4e08e81230e060e441bd569189261234897855722515a3e092802d2a060d74a68568d83624232a31c33528c55a2e21a848108a55a2607b84b701555a1e04680aaad0b1d5cb21568388ee118ab40c15b035e4c8409f567f90c2204ab3ec08b01d6031ab3dd50302a959e61c9839b0e4159de41081f6aceb38fc72081ad036e54047be5673812a03fc05c56718ad2118ab37c38b07061c82b36ceb5084257cab35c25d242926064c0897f010d59a613183beaccf00740128086accb006c011808686d748ec099435d86d60d74390566388ee13a428e47f5a6121fd2b30c135246648eab2fc4d308a559763a9846cacb70d74117565984c618eab2bc1bb2b8959562979324812f025c04c8674aca7186422a54bd891a52f2ac1c2512b05594627580c6ac9f070c71b564d83ae5402b25c08b096e02b253fca7b14fe1744545564981fe482ab23c03d020e021ab22c4fb09fe19d2b21c6bf0f91134620184d0ac8310e422c42df8a02140c33a42d585aa0b7c33a563f8aca04fab1ec11706a604bab1dc28901590a5e04080830c790a3e1478647052d58e62439376ac6f185c1c05635809658ce3f5963190c20eb2b17c24d075958b601580e2ac57090401480deac5309140ff8218ac4f098c12d861eac4b22043f7800708c5588e04d82d501c547fe1b68777077d044608891feac430b64120802901c55156248853d0c7212d4a2a561d807611f43f754b3891252ca763c08f018929d61b695b291eb23d476381951da529c65458a75082a29c26afcd5f034206546ab42bd856e0af408480b8ac2b15946ed56139192235a913d22705ae0e8a54dc60115352a8609b813306d205e43c24a9b95362a842258e90ac23040c19382db05b221eaae9c04f00d60bdc1934e55882e2c9a6cccd991c4239541aa8d9cab9f03b46c340b18fa202c2ae0c3b72b4554166cb81651c2102be25b80f7015d4cde0ac81150279367e387871d03b6) (q (ReplayFast.packedGroup 6 0x11b200bc1f3208e048c092801d010202140178e3f1c82005c23c8475225e44a489a876f227615e200bc01d2222140c89080171efa11340f99047023a3f8c846801d1c7e390489a825d2202019cb1e81970722593478b4067803a44d412e910103fe005c7be807d004e01343bc80df0582019ca7088028ef311340f99047023a3f8c01b908d00ce06b40eb90c7032244c496790c7003a01f401380fb01e648ac89640178ef207cc823804d089a04747f1803700ce1f6c00b846310fa1f7407680f1245e431a3edc04d089a07cc823811d1fc600dc846801d00fa019c01387db08c610cc89a912904ba098c880912110fe1fbc3f58807105e58f4a7781971e2d21fe00e807d004e03c407591328fb707cc823908d011e0134226811d1fc600dc00e807d00ce044c013887f10fa1f6c3ee843301e203ac8949133a25a21dc78b444d83e6411c08e8fe3003a058cae241f3803a00bc04281f30abe11b40f9844d22550866045913283e708640f985f7218d48aeb008f16a26703ac0554219a25a08640ae91210a0748ac00e439d8d2e187a10cc049003a01f40338113004e00bc10c8fe3023e04848469455247e0e74281813f1022202c3f794f100723c5c90596032201140e00e807d004e06b40e19694873b48fc01782191fc6047c0909455211a012400e807d00ce044c0138e3f1c8213941ce9129226604fc408880b0ffe1fbcb1294f12c9e00e48958f17241602e47be91010a06140426a9435853e19d2899d13321190e7691f804900ce044c1ce836ca47f007491f9111a86a444291fc1131c8203c47be80f71e2e38fc10c8fe32a0206b409f88111102204c417801d00fa009c90582830102019ca6884e522625a5c89495c92256140c91f910129920d1c09c55c988665a0aa68c01d00fa009c90595f304de58dc491532f89d25a0a10cc049003a019c017932f105a53441ce9129226a095c12e82632222440489081ff06a60864303969ea9a303dc78b932f105a5724a689110ab930074ae491012c6f097489a55c9803a01f4033802729de57169159120a9df0d4ca6482832415534600e943584ae44d2997c81102260502915c263226907ce0f9908c86db20440a041f382b6012408981af2b8a2044405881f06da056c0f9480983fe08da3fbc4c301710e7601d847b0fdd0db600e807d00ce009c017819103263f8c78b9131023e048440480b92252133c01d912d01f651543f7401d80ce044c017836d023a42348238049265e431c0d7815b073a44b43fb8f7d01da50d489795c902163c5c01a801d22561134ae288110fde11d49159128803b4cbc863836d211a0e748969435225e57240858f17032605e4a7787f71efa04748238113004a007401794d10abe169cb2a8468a9a303b4b405435a9de4cbc86387f71efa03b41ce912d06da0474823815b211a06bc0248067022600bca68912b226252cc894803b08fa58743ee8811261a50d2a68d32f218e1fdc7be80ed06da0474823815b211a06bc0248067022658fc408961d29a244a2a77d32f218e1fdc7be80ed073a44b41b6811d208e056c84681af0092019c0898483091e1224895912f225258fcb0e88108fef0e74896810529de3c5c3fb9672a9df0db408e9047265e431c0ad908d035e03cc0c994ef03e15726012801d02f2123c04354efa9a244a401d836d023a411c99790c702b601240338823104a1fb4b0e8473225e05e4b3354d1873a44b4017922ba96644c21ced32f218e0db408e9047211a048408f80670226009c017945529a23c5c1ce803b225248ac07f8808a4570db499790c701f60474823815b211a06bc0898f7d245644ac8f594d6a4570e7401d9129005e1204229839d007644a4089806706da423408e9047265e431c017811f02425154a68922b1e2d0e76017836d023e0484a2a932f218e03ec08e904702b642340d780490739535e0479650a8ab11cc23b913528aa44aaa68c03501f6056c0d78049057d515671f8e4108f611fc894912f227653bc39054359c6e04fc272855f08d14cbe2f79130a267071c899436d86da44d2990d12b0ac244ca917d12d0bda44c243bc4cd01712026b4b91308fef133c898477989e244ca3bac10b2c0113263ba876b2a050dd60c881af03e10db67f1802509920db40b08165218e1fdc897436d89920dd4917836d22023f8c01b8067004a00743bc8809225e124c3fb90c710ee021c2d380e901fe042c2af8f7d225a5a3499088f1208e15dc846912b011e11dca1a965090ef00943fb817302fe411c8908353022604bc401880b10ee431a404c4c91fc600bc4044779899248bc1b691011fc600bc3bc912f1013155c8949131091a597a3bcc75d00ce044c40444c99e2e0dd49178fe3006e019c0178779225e05942ab91292262123422984b5099244b407b847f0fd24c24055808d21190dd60248375208d1de6917836d22023f8c3bc91308af3540c2bc85a68ef3124c0178e3f1c82515482381730ef242342d385e92b1a15e42f290c72256540c899912d02c244ec27481b508ee44a425b932ea8ab019c089815928aa1d74404c78322420d4c097880910c20ebaa2ac15902265154097834706a659a489054558926044c401880b2cea17a486385a70abe595c899522f9fc60e44917930b9e2e065c846522f804e009408380b90fee44bc2ab91292457) (ReplayFast.packedGroup 6 0x5cce2a185d32e6312742d9572f8a4e142ab96d56f24aa0f82b95c5b90b761c7c33983e0ae531afc957572787c619a433987c90e2216fa7f3c41f07c619a495744d59fce42440cb8f1a898b131426a8674ae4b150cb8e5723a12a434c0c98f20ae4323444459390ae3f067c0d08edeae3b126c2d8571b812e02e2b8cc40125795c5e33c957b2e2b5484367571389464afa0f2c0c103c95c4621b8674ae1f042405f570d8cb2199c26c570b886e1162b84c69b25a55c1e39986790a86112c24d860b2a6216c2880d10107c15c1635586ceae07088401951cd88364732846d08d218d5b6eb6596db08a55c062109238adff41cc0cd8efea11b3c5c0c9908cadfb01a444d851cadf701fcb7cc08303f95bde0c19090adeb1d2c2c68764ade7432c7f3819121215bc67f79095032e3c82b77c17902695bb612a8240add7199c2df56e9a45a0bbc17b82592d9d54fea9f8762adcf53741be56e5914e23aa89cc17302a93e0e7c184f122715b8e08681fca29345347f7855722915b862a185b0adbf0aecb3994649a7f5a2c8f384872afd10fe21f8552922b245433985ba9a6334fc68985cb1a6134a669d8d290b96343ab6ec34307c555feabf863d23cd5b6eb658085091a08ac30f56d9a3a619a48d656d78e921a9431493cb0ec55b56017839cada71e2c2a188f6a5334a648e4c61f23921892920c6990546187c312848d24815b46040825502660df2b67c10306511f6e39487daad9b03740f156cb8c4a55fc1155137a27e3f9c2ab9136ad931a4435d84a326b61414b24958709b94afe36192bead8f0cdc8e0c27908420f8a32bc49b0cae238c97288bf23814f6690285450b9a4f64492564f8b8e593ab62c17102a948e613c9238ad87034c28356c1823a0552b5fc277047e0832b5ec6810e5a1832947c4a70b750cee38f833b251e16fab5dc5b90b7615442598032ad73087410652078a6e481a940c5d503064a02b5bc6bb0a155ad6a8f9594ad671a9c33c95232b295ac6133936a879f244c32783cead5f152447e56ad84e6474ab55c26f0d2619d28fec5d503161efc3de864f0c9a1bd48fe52218d2612b491056a98a924d0aabec33d07c12ef634f957d177a0aea41dc2ff04ce20ec1495539aa721b3ab53c02904e20af29f9d4cb2b29210e421891e8a774fcc93345398a7214ea970d50f25c251e2a19c32d07d250caa27c795289d46f63c491bc802b11e400a56a5849a58c2ae9c06f2ba558960269624a9f3058ca7c53cf8ea24f3aa58c60129614e063ca9380a70b01549c248878936221a8e2c78d23895a3e3a0968ea9c311fca70545588f25152a0dc72f283544b60e1912cad030464b40562f82b658ba3b7c7470edd0dd60ad8374828f01d40a3552b8d6654aaa6fc26329bd348e3248d22a5d7150c97553c38e664f0a7e2c0371f8959360af964ca32701448c9563d82c658f2a6bc0f129ad58ee07a963aa8c71804a31563f82be58fa459c4b1116521be122886ea3ff05dc8ff562182065882a61c3e7298552d61fa94b4a77f1d249df56a38916169ab2bc1092cad5a86243846aa2230ffc888566d81fe59b2b2dc25b2cb5594e2469652a9930914a6455998cb6566249ac65b126955ee33c957aac1f064cb0754db876e536a48bc6af122d531e12c94c69c9303c47244dcf81fa373a5dbc67b176d2eee33d8bba92031d3448048f182b223c2b4ec74d11d10b5e12982d6919b097c466564b81fe592ab24c0952c91561e2409586abe703fcaf956998856555aa16c74128594fa624093e889f3120c27c52438902490a916c04124595a5e36180dd05ed46f62ff91bd253d5a5620f91d2a4570cec915568f845250b4269957cad1b538c26282b8a8cf0c54a3344f58ba613d2b43d2e5123e1e721e7d1f5079d59d68f987c0ace319043238d16acbf1c943b1565784b20a941944a7582ee29d21cec453073a115ab2ac47f01fa1f72b28c10b017d593e34d87b094eb29d41b5564d8aca04640a0564b812a3ad41b6c6c301bd00560268565002a5894001836cac6f021403f8326ac4701240af87eca89b08aca26822cac071ce430f56018d760c9aae4c10301c6588c9c555c58d761ba4acbc65f0a1553be2ce8580a9c313b428e54d18d261ba2a2ac5610b3150a68e1851ca64319a4339850ea6030b9433a52cf8cb219a415b523f886e114a917c10501c50446130811090ef042c43b522b867200ca8f5c0310459466e35d84a30d2219d28c9c16f26010b5634884a326b60b5489dc10323c512e624c84b8a26b180c38d870f0afe44ce241846a96f344cc5bc8b6b0b962dfa899d1331a02174c68f51338bb2173c683512f82ea07f2896d64f023247aa17ad30d1016031c007813c85db0bd433482ec859f1aac167512b8bfe1a9446f51298e121ec2890c6952b2d444691c873f220319843d844c989921362823c21f04193df6a1484de89b7136c26f86972b0d390633c860a9167153c2de487f87d20f423edc7510b1a4f3a3bcc67b2a1d1dbe39295688af309d404f45039f32466c275919289931a7c90584e2889b46d493d439188c222b20f9c47b086613a4b3841238fde22cc2cc401da426141a00bce3f1c820074042808103e6411c00b855f024644bc26485a68247005c990802f003a021400b855f08d9005e0f9904702a200bc00e8085002e11b489540678aee))) (q (ReplayFast.packedGroup 6 0x19a415d58958d6a1dbac49c6930571624635685ff11b60f2447184ef2d39623e38f91ef096216fac46c9191142156a754cea90f31622e0e081a4b1134734a7f840eb10f0e841198900b10b1acc2ee87b8b1071a4c15d57978bfe5e5ac40c6ad0c5961fe0e092dea84f4a443ef94272dc161f620a9852b0f7030c7a55879a72a1e723afc24f2b250d5e1968729117a230c3f188a110ae4b942ad835707aa1d7c3298852b0ef0fc43ce587587de4ebab43c3eb2d0d543e19694392a1d61ce926945cb0e319e4471545fa3ea517ab10c2532c4161be20992e0a913104ca4451ef867e47bab85d70b2c8216fab81d81d2e0561b64508919273961ae1b087209ff306447fc5869808200fc1bf57658d66126469756c18eae1f220b6c16d2d8146f635691bca723222c46885fd0d065d949c85289a51246e2bc0c6992f01619eaca934d2f1161961138221048147c621391f0b0c717349f1586183161754a3d85acb0bf09bc34983152dbd61762e89346b0b717143d858598d7614a437447018f121c02c2bc5cd280d615606e935ab0a71ad4933585184a20902c27c6a70cf614eaa8cd519122561362139234b0971e4c35e9218b0931eb47ee553ba3e64caa691d2830c591c06691870111f24b94493953a9a47194c6915847a77e4f2c4805845a3e65172bd7c18b28f65ebab43d68711e54b1635e92c4b0871754a0356ab8d7a5aaac20c5830b02152c235583fabe6077ac1ec253063d09de2c185810e2e1c6c2a6854b00aa09dac1dc7910d824b12c1cd39b2f91602e294980aaff75fec1f15837884a5c9ac1ac0c30bb23e6213bc2770ce960ce34885292e95511e2209446b06314a425184dcb05b04ecc16582f885646b2c16c3ab246960ae9d4813eb0530de453a837e9dd3068c7745827888250b2b47c2732d1d60962159260a8c31d2c747921091cb1a74058946088b7122c22d44b991ca12e2c11c18b2ed1608639e981f8d2a1892c0ec04300821892b81d7030c3d4e7e394844b273e5e22c0dc10123c5388e3608e22a787150c9e15819841e0d62bb3c5412ecd07be07d819103dd51262a09448b02f081415c58158bfe1abc24e88e2b02705442a68126a8e317fca3858118eb64c12bc0c2290a1a5e04a2c580f8e2e1c6c8cd580b89461aec348850526b6561cc0584dcb01b1d6c9c0580b816602d406f580980aa4dfc2be8126b00f05c496c5805812e02f2bb8c91325765c942a189191142246c445977129255d4e26f975309c1600e3358720b0031074ab857ff8a4e17e2bfed2b325625fee139840eae935d241ea433b86720ceabfcc1850b615fde39787870a825dbabfac18b03022beabf9c59d0ea61562bf8d0dd2fdf17bc8b757eda9ba544abf5c7550e760edc3c257e987c6474c19b840eaa2b1c24a8a57e7832e3c2abf2c12d137d5f8e361850a9cf3184c3504da19b4239e2bf0c47d02455c4e2939712afbf058c2ad57dd8e161c4c3c257db83863e6a3d0c6870d6e1e82becc6b711c55f5e2748626afab0614baf57d38ec21554abd57d1a3ea4aec2a181852f215f3e33982b8906f08dc41b8810af9b1a9436757cb810a0902be4c5d3268d5f1e22e862caf8b2b4cb548aeeaf87081412057c18d4a1d2431457bf8eae553abdec41f28155eee2938504af735ee42f785eb21e55ee68cf85f721f15ede08b812e83df045c0b081eeaf6b00dc01d855caf67104493e57b18e921d8a7f3c33d1fcd5b6620f96d8ad2b09ccb4a57af83165ccabd6c9172dca1b3abb7c5ff2edd21ce4398068af5748ec09b56bf867e5afabd4c4ad0b7509de13d827700655e9e28984b8af4b12b495f57158e6619f4b8a9248af4708fca6d57a18e66234492454698e7651a2bcfc42724c15e7609b8fe2a593054c0ef40d183c6078406892c8911b2234a49579b90da0f4abccc5490e415e5e35788deaf2b0eac93052118e524842bc9d29110ca5e462d8865507a55bd639496f4af1f1504a23576b8e525daabbdc6a92ef55e3632a83d4af171b0c2568674af13112cabd578788ae138abc2c1852e495e0e25b900eaf031104094855ca4231d2c908577f81f65a02bbec083010218fa1c5c38b14e92066b92881903515dee28986ccaa431aa433c844b0a2655eca9086ccaef3064484a577784525d4401582bcaeeb06145bf5773a9ba0782bb8c1970ab95dbe3a888f8a6af236c9ab558dab1a141abb6c23307560e82bb5c5ff0e925b4ab5cc3392d715da62a186ab04d61e3433e97252e5e1bcc37e83d6aecf16342ad576584ca238abb1c6bf2e210f5e3c688bd118623e4972865307ad5d862458452aebf150c24e85b0ae831e340c5972f89365d02b5cc2712d715c46251972ead1b09bcb88869f04de1804a1682292d195c463008699285a5c44ba8530189464c04b97575d89c6120426d575b808200f415a57598d8210a48d657578b2e5bf230fc50d2e9e187aa31d42d288a518cbaac4392e9d51263a59448aea714cc22b5751a85a5114ba7c48d08a533be33e867919dd5d36293974b8946137aa2cc74128b15c5e2259716ae931bf44715747abba485aba2c0a70d160a4aba1c08100f60c7a25fc499097d5d0692c9724a87f3fec792819d21b52116a1f973325222112b9fc68b11c55cf612f831eae77068c86d573984aa0efab9bc19920e95cd6139833707fa0f82a05c3fd2815) (q (ReplayFast.packedGroup 6 0x15fc9ab891a95bf1f3caaf8cc4959f4f049e948538e822f5cbac885324312a3e34892c490a76584429841132b61d0420d8abd151e3124c3b83f1122646d4be88b34951f4a7c49287df30ee311a429d96132b61d04391870b10a62c5c5478acf276a0f943ce8913236a4a7c6614acf8e461c1c63e92a30cf61a1c3448c7f18ae1af45cf4a8fb2b61d0458b8b35124a1f7cc3a987727a61c1c3828afd159e2bdc54796a9309653fc5758aff0fb62b7a57ec74115f92cd63a387232b2a4a7c9338d431a6a193c3598d09095a14b495f8b81272a2bf258bc74732b61d0439194070ba2190c2ea85cd162e6354492929f32bd2c5e3a3995b280e17543a087231a422e0459a92a328161a2458b4d218e8e656ca0385cd0ba21d04391870b1a424a8c34391c118ae5c4c6304d218e823484684485390a660b2a0ec7411579214ecb0995b0e821c2c429941d276a0f94b6387470e461e7448991b5310a2d0aa0ec6ad32b61d04a0e8b43082e311aa0ecc470e8e5004391870b0e1232dc9a18abd191a61dc1f8868712321dbc46385d7195631b6930941d11f9214e3a08c9d32c21d043848853186e32da429c70b292a1d1ccad94070b9a17543a08853166a64c463648538e8e656c2a186ad0bfe1e1c3a0872310a6246c48c891311b651c495d83cb2e4a5b8424b8c8d0d86149cab048538a861e1c3cc879d0c8a0f0c1e288530fc65b82cb0c74117ad48663a08cca98ef1d249e68900973f31dc90c8b9eb2bf34245c08d21b2623482c16c7411985557e3a4867b2abd555633d97c12aaa1e622b6c7230e0622ac463856d305a1d92caec6b30ba21ee2b3ac5cd2cea239aca3c49d328d656e39f8741199165663a3951f3179655e35486ab17dd1d7e07e875eb2ab628cc5e5531a37254c4a2d59538d7e1412ca8c505329f1214236594d8ea61e12ca5c30d049e1d8a9cdc6870dea1bac9cd9362b293177495b59478d664f62ca2c6a727b1650e2569902910f1a2c0538886b2831d3c946593f8eaa1e12c9ec0dd257e47e4295846cb2771f7ca07537b8b9a4deac9cc7470f7164de3df91b1124964d610583a4b267497c9e9593181ba47c2c97c5130ba642c2c96c4650a0d60660969818b2571ca433d94112421580690894cb2409539e2a49398a5ff091497f4835901e20d4a73530f8546560a89dc103227658040724375836e03b41ba930f1d8d4fde9fb93beb253071c82559278aea141ac92c10906512236b2d844b11194ae695c80bcb2471aa45d0541f84f2507a995c5450b964caac90d6bd2c1f4ca4a07531da63a583ac8fc49b11c564761f58c24b2374f049a551fd882e47f2962c795258961de3979876a4331e4c90c573b833a5ceab6ec27d2db95e2e3c9978aad6f14b4b5b54e181e253820a3c06d028d638e3a798e2a8b71ccca2d58818e9a6202c18c691306123963c788e4b23319b4959565b8e664922677c67b19dd51fe342947e84130824b2d53c58e4e4f121a5c72b069558d601c9634b22f01f431f591587d20fb45cd568d8d7a0c54b465913917a230c47c92e50ca60f52c88c5290a09643e65a87cb196564363e78ac0b2171f2c3e78cd6b2131f3c6575907809a01242b759058d2a6072c81c0dd23f112e624c84b89d1f17f474798e4b20309bc18a82f0b1ff0fc454658fd886a1152c7dc6a70d995cfe359973ea8a71aeca29487f830a21fac7cc5fd0d061e3435a826b11c563963938760aa331e3ca8c553bb1ca1744a9d58f7895e142ab6fc26f2dbd63d65628185197d47f645d91d123f934762ed8d1cb1e70f0420458f184de1af418a82eeb1df1174b4e58ed84de1012c75c1852e3963a61e08404b1cf175c65458e58d6617443e058e38d66175c3e058e184de0bc2c6fc6cf0d9a59543b0548b85fe522aaa6c2732a990dde1bb94dd0b0563762eb8aaab1b734fc28358d987e6635e13382ff2e894e561f8987703024e52c6ac7df284e0f1c3ce58d38d1a5c0e3a09702b1a359c429d46438a86190aa8cc6c311c93aa6114942d09a60ad2324d25f281d190e75486430c9254643cc58cf8e52112caa158cd8baa060cc2287b8b197029c7695873a93a060cc3957678e525d9ac64c67b0f31631e12f9230b18b17f4a1c940eb15f04b480c55b1894e1714c5795b0afa75f4caca568390fa5a0aa08d4111209630e13591b6aa87550cabd58c18f1a09a4b9fc4992e7d62fe39492489d531e1c47b88f9124a246475458bd8e8e4a32c5dc8e7317347cc90258b78e7e0ffca2b58b58d4e4812c59c58d0b9e42d2b64c5292d915d261f682690cfe5d22a30c7290a8251829b5d1d12b294cfe33c82ff28fe4cfc9b5483f907e0a52c58c4152b29616e20c9266ab631a6cc2d48558d66060420b85dd2b621f021acc32d04d208541ea885506b162be38485bcb15b231c90858ab865a1d1c68bc4150d6a09ac68b53ff882e47842ed93feb1531524a5758a78302105cad89266b14b0bfc36758a38cf21d1c3948929124e5f4c46888c70c1a0d243b158a18d6a1754944485f9106217ac4fc4152ed15f4e2fe87470f121ca4494892711a2231cbe988f8b13b037436192bf0ce60bcac4dd76d2f6146de35b849911bd219e0c591b710d64b943f1891f10cd5f6624e97d8b133060c0d448678f361914b7043578a8604b4394832d030a0fa41ab85b10caa194443383d4b12f) (ReplayFast.packedGroup 6 0x1cfc38488fd276a162cac394cb19ae1a440f285e725a5079639f82cf0e121bdc47e8153276a11742cf8485197e150c50787470e16329424e86b302a654ec2d58411117e49849558891243a13dc0fd81e491ff1bdc16788530e7e1c24a288c9511fe32fc9e198630b1623f465948ff8e7e514442986f7059e1d0447f8ca50d662674659858d0a820e461c88cd0933b325422581ad0abe5abc0a992512b0e41748c285e90bca43ac8bf80fb02b60e3c0a148ff8e7e514437b9277133a313c64a82cf10a654bc659993117be334420a88ff269a62faa97c73f28a2214c64a82cf0e4616342a093a0a4ef1c2461b88530e7e514437b82cf0e8e17f43858ca50d6649dc65286b305063254a9798c12382313a4ced73513362674c0054d98b1623f2a28d4d9059e214c34086f728a25adc3b783e525615ade35986b52d6d514642982cf28a21bdc3a3973f084e323c9e98919122615b48da87b9195a1accc988c9eae7f5cfc5e78c3f12422ad2b9fc853059e51443a393d3122646d43dc86b517b154be3c48c9517be2ecca978ca4ad6f1c2c38491c1186e2f42a97c2672e7d1bde37b873f2a5e2d2a199c333003154bea9796b7124a4a44a2e873f0dee060c562552faa5e5ade37b873f2d6b4b7c668552f8dee1cfc65f8853059e1bdc39f950d924e231c49488d12cb648445cf545b8e7e313aa28c64925bd1bde16788530d021bdc3a3872329b2516c6248abf281e514448d891912261044445856d236a502c65687b9175a5aa432692d7191d516e16788530d021d1c391945b25be51ac49354d9859e1d1ca0388530d021c8ca07945112321044a358cb8a8b71044a2848bb9232503a37bc2cf0e8e214c37b88bb0d024d2c3b789130d5a46d43de841716892e7e64a96a9196522ee39f82cf0dee516c46388c5173e1d1c42987bd124a2194c5f92111696325465988bb2d5232faa4ac7090e0615faa35c8c724ba0b3c429870b0e062404bb693bea8b72e7c493948e83ef059c0fb885d90ba0eb23afc4ad2d6d1bde37b875f07de63fa5cfc41716951d7e39f86f717660fb456246f7859e214c39f83470e4660b437b8747169628345088cd7082e532cb5996b52a1a16542cb875e8adb0b3c2c685410ad91bde39f982d16960f94167874710a62b1437b8c95173e2f7ca4a98a128d632cc65f91d719492e7e22586830d261c1c38296ab062a09bc24b94d90576083c050952f28b51bde5a587090e0e1c1437b984b29fe32fc5cf8ca48def2d2c20b8bdf04d61bdc9a18cbeb05b0b3c3a388530e461a041f89451082e29dac05c69f09b1532e3a398bd29966392b41c73f16954e5e96f8ccea4331d3c5784d09a4be1efa63fc41307a50b3e39d9683059e33725c0c5d32ac50b3e63f8b811a120b3c3a0873b2d92328a684d1c52432214c9f08d08970331fcc0588531a121a04167873b0e0e2e04651982d0822502c626841517ba612c9cb582d8e762e0465188531a121a04c718cb12d524e5e94a8cbc97031cec4298d090d020b3c39187090e0e1c1435d94ff253a2b0c5ee8c4d082a4e5c0c28b80a723126c359985d272222fa974c44b0d02524cbb8879b0336068cb9292e92839609620b83d2b01724943ef8853281e3422bebc5d116cd5ebe0538f2e8a0319cc28082f68973112c25c571184d65f62b63c6b90f915a0e3e782ceaac74ec49a343d787ae16caab0d4dd1fa551f6c0596c8920f09cc1fe92568def06042ea945d11861f8c972892b120e1bdca3e54958e9e176ca3e97a1125151ae24c85dd31f224a4a3b541d8a86112c2ae53b58e121c0c2c453578a5a5e92977c3f1030214ec37b93e6859f0b3c3d992c58e761cfc3eb52198e7632f2661c6790896330c9e94d35a8ee2d2263ec74f30ad2e7e2e897ae86bb1a9c3df42cf8e7634d4651921918fe31f41ae8d0910a61cec38387032c861afcb8880c1082233542a1940f1236244c42392bb23ea2e7c626929d08462ec45ee826705fe0b3a5cfc18b173e5e4290cc73b243232f21aec35d0e762d2269ac35d0e7634d45a4521998fe471638493429a87150cab14d3590a634243408c7f0e761c8cc1c8709170134862e995629a131cec39f8cda98ff1cfc39d8c7f19b5330e93c97a698ff214c39d940f12362344b2d8c9298fb1cec66e4c57acb64ca43cd435d8e7633743818e230e7633545ee835d2d32328a5cfc3f115850d7639d835d199d0d9e3c385fd2fb2246ca07435d8d52214c33c873f0e76336c38587090e0e1c14381993b11ae23b448b86cf19620be417f842b235a1974c128bb10cd20d9c1ae82b697034d0c65e4b35afae1b3258bc8650fbe51ac1e948538e761d044298cc695ff4aec8fa91c495fb2464463891b11b61d24391870b0e0618a4bb6876295ef5e942f591d895bf121c12e863e93ef5c9492693d290a750744298adf32b61d0439f87231986248462389f70f325cd497749f78bfe27d44fb86b50e8e1e1c48d8913236a499c208841928162d0c5d592ef3002099c4718cb70936127411a8c8d193a5b2466249218d6a09ac20a83f1124261da56fcadf243108d635887490bfe150c3c3867b2aaa557c3cc8ba13256012c11a85971236246416188db119e5f6447188a1118e189c366849f2f6a5a0cc6f4adf90a6656c3a08cc30d621d2439187090e061f3c56f8cc50b16163433d8cab0f32))))) (q (q (q (ReplayFast.packedGroup 6 0x5441cb820d251515563918853059e07949a686910d020f949a5891b11a2182c220853527a21c1c382919b25f64fcc48c88c70ec215543b1856d0aae165c2c584c7094a125c22496bd0072244c95d88db06e61b1c38487030b562de42bf8f4d88ba4f94235862b0c4e01fc243804b0d5e4dd47a68edf202603ac97b52fb8e46214c348868107ca4d2c48d88d10c16110429a93d10e0e1c148cd86c7269a214c340872307ca4d2c48d88d10c1611042718eb51232231c1b984b5059e4fcc340860b08925af401c87610ec6165c2ab856d201e3d2402380f125f54fce167885307ca4d2c48992bb269a07943a493e59a1e34ecbe48b88a7a3129c2e084d8a69b33ac0f282cf10a61c8c384940f1232231c9088cb529b21d843a48cd2a5d30fc456352778e461c2c384870329b2054c20e94730ecd49260f28cc09a4f104c9f24d0d8e964f42675c73f03ca337a673c10305b260f2547c4e516f2350c68f48bb8e7e3252280c6ab075b0bfc5d041e58a022a3c0f283ad0e124d0c2ed88bb19112a3e5478853180f4f4cbd0891a96ab62fcb09969c87871d1c1e145018a021c2461b83ac964b270c4d2892112712a3e39f8cd110a61cfc1d68709268632542258683059e1d1c391870b0e061ab4c5f93f72a1a499c46583ab0822229cc4345018a021cfc42982cf03ca0eb43849343164a22ec5478ca5281e4ca4c5f48bb90a61cfc64a8c8f281e22ec9fd8918951f0b3c429873f0e461c2c341844b151e334445d93f708225e52547c2cf10a61acc3a38a8f281d2c96592940f123623445aa85d7317e32225aacc9917ea321a592cca50bae32ca547c9191226231c8da9267082231b2324c415164914061d682cf10a61cfc3848a8f0c92140494f8929124e234446398bf24224d0c5a84501970e2dc42c6850126862d525dcc3e5269522ee45d82ce951f214c3918649151e1a049518b44951f1924167873f11762e1a324c73f16961044429940f123251ac5a243ad83ca0b3c4298723075a19242ea8a8f0d02503c93b8b44951f079432485d5075a5a0a45dc7470e461c243818a8e8c930eb4167874710a61cfc3918cbf16821a0465c8bb90d5a2f543248ba9180e31148e6841b1175301e20b83ef0a7519263918853075a2d0439f8cbf19721ab43408649188a105c9514649859e214c3a3940b082219225fac58d0a012ee63a39630875b0eb45dc82cf10a6503c48c88c70e8e1c8c38494d90ec10eb60f283ad17ea301c2e88c98980f0eb46548bf583ca17342eb8c9a8a03112c9e993eb28350eb65fa80dd075a14b495f850700aa12bc25580dd0d86109c280823f08da01e4019885f829a079a1d6cbf5059e2ee44299713075a32249e08cae875b5c4c27282cf1772217c0f2874710a60d1c391858d0b9a0eb465d83c3a7e663921d6c7890e8e301c1e1934b1236246446888cf118e0eb49248cea980f1504c624bf597ea0b3c42f8747180e1ad420a926718b762b44934c0783ca17345ea4bf5859e2ee442f885317ea10545e94bf597ea2fc44908ae897eb5adca07864d0d6a244c95d96e1030a2a525dcc1e50e7e5cfc2e68cb32e7e2ee40f285d10e7e32925dcc2cf02a64ed422e870929b21cfc39199310e8e4d84aa08cd090bf1cfc42f8cbf1772217c0f285d10e7e34345fa8bb9269a217c39f9931180d2fd65dc885f03ca173439f8d2697734d3442f8c5b03ca1734429873f25d22fd497897012e260ff46738bb915e61a0c053888ca5d34ba416787232a9631da974c70929b1316e16781e50b9a17442a188530e7e1c8c38487031796319c639971318b63124c5f93a11196162c45398ef0afd217e42f8c49059e214ca0786810e4649de35692a308222bf242fc2cf269a07943a388530e46217c974970108420f949a5891b1232234446392770bae326c924971319154ba69a68bd510bf214c391940f1236222cbc4885f25d22a4a42fc74103ca17441678853281e5e243918347123623444678919118e0eb45ed8bcf2eda2f421d6c6810e8e1a9c9e0957b0d9e1b34c7296bd0ec6112412580fd0b2e147442f83acaf131c2c8e0576dae6a5b229e0d78926524f4a9a6d3c1059e5db43a38853269a1634a2dd40f1232231cc72534daeda516c1678853281e2464463891b119e222c35a96b70822502c0f285d10d021d1c3a08723269a2ae464c8ba725d23224b6498a5195d516e167976d10a6516ca07576d83ca0b3c429873f0e165cfc2e68cb3083a498495583ab0466611c668573f8e7e32faa2dc6b50e8e246448988c7236a499c2089276a7831cfc627945b03ca0b3c3a38853188a1734621940f278231b2a2dc6b5059e214c208945b2d6f1d1c324c64924cd58c6324952f8d6a616a9fdc41128d52a3ea5f929f08ba249c2bf88c727e923fe35d850491770f9457e934a8def128c547456d849a5af20f2c6f711fe0b3c3a381e527f61ef420887b90d6a1acca03885311761c249a182cf118e15b46368cf52e262fc2a28c13d2c62204a9fdc8530c9207929a6c41d18d949de6548c6d8e461c2c3848c6c87234aec9fd41e58e7e0b3c47f81e51966214c2c694cb19ae49dc65f86f70e821c1c3828391194a5c4c8cd96c917be09cc35a8c4f31ea62ea1c8c58d0a821acc1c85277a38a23fa0f2c8ff0e124d0c0f2499da3e665720f2c6f702a623fc16788530e82) (q (ReplayFast.packedGroup 6 0x131a547c69d080209cca5587b094231a241fc879a91c306c47c648c98a8a5cc245dc4a32fc521ce94f92831201214e241846c8f831d3c2ed87c08e7f1e4cc0185be8e7715043a787008deb0fa40c294228dd717f4c3845df90c60f522d9c26b18fd15ae300863a898f492c26386f11875131e93386eb2495128633d879a893f1cdcc0c444387de1a24134886b123a06143cd86f107a90f3e33d92e086ef09741164371812e02da1b3c5450b9a1d3c9fc4333a95204da198c68727a90cbea0b85ae859f1e4cbcc4235ace263441e7879a84030064020803f06f9062600c9828830f0944b68411b87e25f4200cc72310a60b3c00c874b0b1a0cbc1b38331059e006411a818710a61cfc39183470a8216343a5876112062264c83890b11a2596c48292910bfa1e2ca308a0d1696325466b85cf0cf2550c965856b0c1a110c08d845d04020624b9985b3194a125c35f97ba831306240c5833286cf1f3c0c343318662471416780190b1a1504429872306ce4e8445d43678b1a1d2c197433190a60b3c00c858d2e7e1a043a587232822639211ac235059e00643a5858d10a61c8c197d55d281d08d616780190b1a061c39f87232d3233443828ca483cb128cc88401983ca00640c38b5d085210ac20f82cf10a61c8c3848235065e061c215841f0662061c3e788530d021c8c5a38c4b1a4e2b02198c18708560b3c429870927820cc45a0934316750cc62088187083e10a435b80c3059e214c34083470e46503c2808ba11236246418188d11142231c547957b0c1a00ec1b383310b2e0dc437a98e486cf236c42382cf2f822dac168433180964bfa197c32f0f9e4f045ed42358d02150c11a8d21163508d62a18681046a348459742358d0209ac1b341e58032061c5ae84290856107c0f28853059e4f0434087230e1208d41978331168231146938aba8663214c34087230e124d0c61f8b3b1a4e2ad2197cbcf26862f5211ac543281e246c48c88d1119e22844638371046a2f644d386a5098d08d6a078919118e150c45083711236233c46886ab046a27f426341e5830e1f3c42986810e462d1c5ed8c4b1a4e643200cc73f19a2214c1678749030e2d74214842b083e07943a0873b0e7e0d1c3918709189e28446598a0d16962f7c3e786b10c6a335c33c8019197e4d0c1bb8b9f08965484c679717231216542cb8301060621cc2ef40198d6209ac3c68a0d14221d242fe9741192a1d9c65286bf0a4e128c282845d2a82189c2cb88d711b62324b6988e1121618341978331093e12849df96a500311d9e3c6876696bb0b3c0c381e510a617f439f87032c862d74c878ca532161aa433c95212eb22e7c5ef8cd1197e1d243c58b7f11b6233cbec938f05861b3a5bfc2cf0e7e22fc48597c918da2d2a5aec187059e1c0c3e7964310a61c24a078b5d2eb246b43518b7f199a327c9e08c8f19ca4d0c65c4ce597b2214ca078913257624644638681059e5f241b38b4524ee2daa5bfcafd059d2dae624826b17b12d760c382cf10a6503c3819643321232643548afd19592a3e224860a94bb5bac3e448a78d9a64ec47647678ba61d9a419c5fd0aaa1fc6475977a8ecf062c24e971110d222fca3686ff0b651c163a584610d5e5502315c6b10c4d16ae34994668aab1e34c6145298cb21412263c6810d9e1b3407e96bd0496182c2248039180e5bf21b8c5972fbe1d9a0c3d2c510a633ac603885319d6061c489940e830f229c16781e506e233cc3a4818710a633ac39184c719d2503c48c88c70ec2162ca4a845d0c4e1abc8eb8ce4898f4844c9d8904830f33ac3c38371269a07941678853068e1c8c3848703281e246c48c891311a2236c46392bb2cb65af49088b5d19da33a467985430e924efca3887610ada08042c5857f08ba189c315864d0d6208dc2d888330316061c3f843778e82561c22d949486e30dc41bb844106e50dde0f2873f19be214c39184c686e30794660934d03ca214c391837707ca0dc46758681169a2e0465343778aaa0ddc1b8c52906e219cc348934d10a61c8c383870519d61a04a07891b11a2182c22084dd2a024d6a2aad34d03ca214c391855519d61a046a145558ba62d321bbc1e5059e214c39f8d15281e246c48c88d1118e5af4908820f1a020ddc3a48d0e86ef0b3c39187090e061d843b1858b07560dda1b8d34d03ca0b3c42987230e161c2438387050e06466c1b891c519d615546838b6b281e246c48c891311b6231c95d92111a0216acb70864d27ca25fe3a4955a8b57062c1f08c688aab214c67586810e4607949a687070e0a466c1b891c50e1615545bf940f1a86244c95d83e116725f5453f455590a633ac8e2940f12264aecbe49248898f1a04b07860a86e71a4429a93d086e31cfc0f28cdf07ca1c1c382919b0d224d340f282cf10a61c8c38487030d024d2c48d89191226247446888db118e4aec40e860b2422110429a93d106e60dc433a84dd0d4602849f287490c4e1d8422e858b0aae131c2bf8d1e898f131c5b5989915cd131e39187090e0615fc547437394b628e45c0897e86e34bec26384a50e46214c16781e5269a1a4434083e52696246c468860b088214d49e884492d7a00e448c88c72422244c95d88db06e60dc4383870523361b1c38587090e064fcc3b087630b16165c2ab856d0aaa341c52e8d1f1a763d34357858515fa) (ReplayFast.packedGroup 6 0x158c6df456d9432059c2b64de59c1e381c70880fd08fe093c0b58a19142a491a6a3c5ef068e56f46a34d4b84ae4a5a6a3c3470cda180432d8ccb19a6337c33c872d0d4a503c48d891d11a2233c40e947f0c161b345da80fd08f60adc15c83e501422b1c2049919169a351c7038e61036a37926a3cccb2d7a28641a9856d02ce06aa6a2c601177701fc03e8638977307bc3008bb90fa218d25dcc60103de336438e86050e0e2ee41bb8cdf1776332c5da872d114e110430588c5123247549a58c2507ca0de2453ccd30d4a1804665866b0cb6301c64b84d90a22229a694c6010c065a7a5dcccdf19b207bc54d8cd30c0218d43be870f0e36196c33d8ccb1772301c64b92d31a16329c2bf8cb508c23a5a5dcc72d0cda180432d8441091a182c31c88c504ba24645dc82b68adb332c50a856d248d342e30196a0953718040f7863519b2198c33582f904c24cc4907807f0922121c194850901621c6c30091f7153635146a38d0b2356349433d97ac95372a6c6a58d0f0e5a648a54dc6790d4a1b3c47788ed24ba1f7ca078d15122e34ca12cc6011996334c66f86a50e5a2e820f7ccd903de09647168a9b1d7a398c12686010c061eb42e385ef1ce211641a795409537336469481ef04b21c7430086030e0e0c8475e87ad0b8e17bc1bc91cd1ce21164b878e1b2982586c54d50cd8bce3af22d1cbe105fe2ed212cc7d70e1e198c335871d0e2a180432d87070f0a09642d185e70be24e148ef850509b2332c66f8ca71986325a694ccd90e1e198c335871b0e3a1c5432d8707219a1e1412c85a30bce17c49c285bd23be141426c922705f23afc3008d290d4a332cb8a8c96a44f02c43878707219a1e142f8865b0cd6179c2d191df09b2198c38e82590e2a4e14282871b0b7a17d40f7866d056e0ae4913837d1d722de4c8c8408a44f19ac38d85bd29ba59cc0ef9466a19b02c43eb41ef8e1e1c74300860503de08bc1c08231010a0e9405890cd02a205343eb870f0e3a1c1c38a93850cc619ac38d87850bce17c42de946aa19b181430081ef046202c4387871d07020e941178243010a582c02093030e3619b4301870724fe433415680b323f60f8422a93fb0e7e1724aa08db31cba0d4473550cd80824c0c302860103de08c4058870f0e3a0e041d283a1045e02049be81dd02aa1f5c12cc70f0e0e16743c241ef80824c0c38e86010c0a1c1c0f7837b219a0964a63822d244e04749be920f8206483c19352278e1e19b438e865b0c0a489a907c70f0e3a0b6c16c83a0a19b1c7438381ef06f6518433686010cb643340ba93fb245a094494b82bb282e483a866c71d0e0e07bc1bd83470e1e1804a6e8d49245a02c4866954123be122c3c287d6a19b4334b0b8ac6aa8318046658a19142a398c7298e1b1d22059c07c84492b255436387871b0bea15faa55c6010c0a0a8ca54c2590459505e331866d084e56dc0eb82f2a7f71c3c38e83a1074a05bc0ec86630cda10bc178810103f907be1b794610e1e1c74300860503de1f5c05887ad045a48b412c83a1074a505c21381dd1ca64fec5f05417810201f40fe842f282e384cb2495ad158d07be38787070f0a198c335871b0e3a1c542fa85e70be2168c2ce93850b7a141475c8b79035a07baa39c39705e507be1b783471b5a384c6fb81ef1d45518638786630cd61c6c38e87150c021814383991928c20ff41ff822d010a1f5c3c285e70be216742de938528d71414a33cb791d71518638e866d07c1515eacc9216a44f489c6a454238cd6180432d86030912508626f8458a63b38346b08ded01e6058498e541b9d0206cc6ff53cd8e921c9c9e68628a82f198c336823d05e14feeaed8e3aa7f30d441a9910ca7ef5f944a4533f84ce4cfa9b4c01930d2515a965c019295d1f9e9b4841d0fce095419e92caa7e70434b9e53e589424e8e9d18918a7a319ec94a534da5be4a0cc4052ffa182432c1448f0aa5f709cc95952d597aa0bfc5d452cba3825b7412052c5aff60f7a950c03108d549de32c9596a497107400f93692dda1f9a924c01f26d210743f38255067a470412051e5a3de47927b5c5451ed54716381870919e146568cf8f9b09d646528c4c5270a0d404e392955e9e9b1d5c2a48cf09a9b1aec02a804f09464b52695c6b3327133ee3a68c48984f01b403885a694d31214247850494cf22ccb5d4a5d808259aa1edca5d1896309c67d8cd907b634ac5338a690bb660045c543db87b6170cb9543db8b862454bd483db25662d9267dccfb1a76353267dccfb0bba335c2a49399194133ee67d8d3b8b86063a67dcb8b14ce29a4c004c279896297466c8cfb184e1044500875b0a9233c4ab84c278a921d6c19e8c2700321cfa678c05100aa1622613d6a90abe34ecbe28c2719e24a84a204d3b8e5e1a1c9518ccc9a0f1ce48ee4cfb9a0e297466c8caf0bb62d1a5b2ccfb0bb6175c5b24cfb96e6177467d4d218b82149c2714d1f8a921d4c39f4d079896341cabb8a012ae1341e20e8c4a9a030cd400c840b06f533ce397868718ad33b634f92d299d7112cbd74c7f8eb60cfc3904a5d9896107c52e8c7f19d62d1c2ec990899d7555c6504a5d989660dc389871f14b933a605c80bf0d26025a672c69d0f6131fe8df86672d8121fe196887e98db0fb4a104c3ba2b63fec2ab916a973f126c2d74b7f87de09a420a8b5d8d6a))) (q (ReplayFast.packedGroup 6 0x531c1b182831ac239940d1960d1bd94ba6064817b1b3e5b8a906ce850c02181407e80f101ee390c6c18d61248e531c9748e651c4a0a0c43740c986163a1412a9297019203f40788e4305b2360a185c47324190326064838d1b8e04540ac9345006e4ee49d540c984aa4a5c16083871ce60e346e393fb1026204442787ff0616390c16c8d83039e032427284eb1d06342c748430b84aa4a5c16086010c0a092c7128e912b8208b431a82830d8e0c2a0a0c80d02824fee1c683871b8e39cc99b81d31d1948363008e8508fe21c474387832cb12a6e30086c715363a420a0c14107123a447468e730e1e198c717866b0e3619b4300877f241a59644268e85090e124c72182ef1d0614142bf8e87058e15842748be8828320346e38159022a05049dcce8d2713157c30185630ad23a1cca78e82a6fb06b49be8d83020637b40d792171c194df60e88e8ca68b012c0248e2f071a371a99cc04b1c4a57f40ff93b880cf019c74153238e3a1c1ca55837b2c154c0e08a9388a5fb0ab4b2452e9812a5602923c095016d489e0b0812e851b52ac1468e6505060684054520f9cc638b41a78e70a3ef198c33694731a9546ae07680f91afd36fe6df81af036235d2897c04f00a60bda71fc6cf24e2128247dc8fb0815387e04081fc9c0f04048974dbf9b72070c6bd4db5afea5dd45454d9583ba049a642cd9507ee0fa46424d9596220fac5594d738b463362687c6010c0656e262bc5571b652ee61b295b2960731449748cde888f124c223499fa9ba24d2453cc570adb06740c98d94888f09842b5428d8c021814a54425985120a342b68e3e83df09643e981ee84b3111c453877f04b1229e66f860119961cb43408cd3088e0eac66e9411277d096666f899f088e18046658bb5114e568c12c48a799a61804665899f114e111c1d5871d0c0a1c1c1db83b319ba08b41bf93bf07ca646a4cfc8a70c021c1c665899f32322c0c1fe91e9041e6482581c447158e229c6d994571c3606446ff499f914e111c1d5871d0c021c1c6658cd3133e0edc66e93bf1216241446887df2d7a4d2c10783e506fd267e628991d081239c2453c99f088e229c1b295a31c5a18046658c25042a2ed46ff9919169a515c8fd8e1b035e376a4cfc44725fa229e7388cdf0cda1c741f092e918a1133e9a0899e888f36fc38e8a151432285c3008ccb1c0e2c0c5dc930303de1b1c38786630c0635cc1d18d491a1e2d34c8c95b70816229c12182570506398ca688e1b1ca63af40b394b3099e4b6c7488447192d343e6b98d490e3a1c3c1d18ac71c0e06b46878c51085e06041738d779b6a35dc0db8ddc9ae736fc38e87072dce35ca6f0c257048135ce6df8e0716062ee4336865b184a1024207991905722d3468791fb2b4237845638191030606c46d68cc11ae61704b394d0f8e1e1c7430283a31a92106c12082571c36376c0d78dfe97731c74300870706f2332c5dc8cde960736fc49a8b030e0e1c741bc91fb1b323092581c9351b7e07bc1f28e1f054e343c1fe91fb1606309262bd3451b2d2c0e33586010cb6180cada86e523562c445818ad92d3e1372581c60116061a043988c56a35719ac300865b1996337c340872d27aa246c468860b0882137462b8c969a1f1c740f78e1f1b7e343c10084089c3f24d46df871d0e0e5b9c2074e0783de18147038e1f04a6090418a91ab292e102a8d5c1ef1c0e387c302825304820c5449a83971b7e19b438e870706f2474c66f93230dc639c270fce07126a05bc387871d07420764b7142f185e210ba703c1ef0cc619ac38d86010c0a381c6e485f70bde1f5412b85bd2b120904a868505282e519a703c1ef0faa1c7438783a1074a07640b781ef1b9207f403f807d0ad53796126824f1c3d36fe0f78dbf2c1656f46f24dbf8e3a36fc107866d07c218046658cdf18a25af4462891925d24d2a6f2c6630cb61ba42f58ebc9b93198c32d85f70dd136fe1b7871d0c021c1c665920119bd1b8638787070dc21e125dcc66d0cb60adc6128bb917691336266845480cf180c0334d4782de07f2687d3030e1e1c7418a831b054e4a5c45383a097730fd499c49358e1e1c7430283a305ae3522453c70f0cda1c7432d82b9114e0c541d2842f029a07749be48a78cda196c15c831506364a5a2c2c7510c5107de07c81f684271a943548d0e83df07bc1d58cd90c02181410983b7076618d43eb8cdd016208b471680b1176a334c3a4860119961c9c35286790cc619b4b6b953904660be417f828917c235c4b2482f08427336450a8a191436285c3008ccb03de1c6cad18c25177202c466f87d70eba1dfc3c08e2d1d66084c6a388fd169a161445383bb126a37246df48a7914e120c75545858e1e1c6ca8685851c360e24a0d48a79d6611fc2af8601199619e450a8a19090211944538ca70bde145c70d81690245351e7598cd30d4a18046658cb50ea2351c313993b11ad351e6a38cb49b7f1c3c38e87150e0e01fc07495991c3605a4091855f270a3a6c6a3c5611d7d2ee661295a30c02332c5da82151c5a2a6e3bf863484b30964612456d8f5a393212cc2151c5907be0f78a9b0c0218d43ae8cd90efa2ee43e882590bde17ac6a38de501f21c7430087071996334c50c8a1519be309433c872d0d4a503c900891b11a2233cb5e860b0d9a092c23d856d1cb639840b4812329ba) (q (ReplayFast.packedGroup 6 0x46ac6e48e45012a1dd47264067884e038a032c0672b52019c30086032d3e0ef4055806500c2090c4cf81410c0218146d982172b4608b41a38363050639c40cf8d831ae21fd4b3b42178282085c4298e2d0582092c1c68e531bb60c2c6c983751bfd0ef6055899f00ce34a468781410c02180caf795f12b0e085c1c68d711bde0ef2055c0ab1d6508666ca838d2b8502ae03386012b0e05040338d291a1e3aac07d81692bd218043018e9b009a360c6b880351bde1fa403487ed2612226c41181f1035a477c22c807f096a02ac10c851d0112364c27280e09b07019caff8d28933f019c69486010c06267c6c195ef1ae1267e731824f049a394c716899f2645360e0a08d8300ce34a468795e91bde0504079803500ce1804ac38ded1d3537be0a081931bfd37b6026931a8dc31804370856a9ba3098c43c46e18dc218e2694cd291d79372e6fb81911b590c7e028831e9b9303e40798d5c9b8f05a40ad8dd09b2b01340258e309b0705a40b38e5a90a7090c94b821688ab03ecae743dd8cc619ac28295f2877b37fc7558ddb077a5dfa1e2c70f0e3a181412082e707450ef675996151d35050603384551a5205046c185f510a604040fe83bd0e1e198c335871b0cda1c740ed81d707ba160c90981170bee14146fb8ea31d2e39ec75c8e6b09d20f1462e43bd90a60404387866303fa076c2fb87c9077a36546e48da38616367a1dec66d0e3a040442981fd03b60f8c2fa804f00861c3c38387850fa210241de8365010e24cca114d958cd6180432d86030fae02c4b2494209b0717bc22a4141828211542f78d8a9a5334a40334d6186de56f2499c6050c06013c04a8932953713f4921493380661c6c38e81d7024d0506033814109ca490c8ef84890191221675584eb1d3505060a086010c06019cb4f88851d35050603381411a52573475545098c021b9499841418282115622a8066828319ac22e866301821444284814100ce17bcad48eb908ba1c3c38d8eaf0afe158456d485d8a8215720a0c0670282115630086032d3e386a0a0c0c100ce198c3358455028256a468788850a122a6c42e94dd022e032464c485d80ce03040a0888510ba2a6c3358d0f0cc6142449980671a1e56a46c181971ace35946b08d6e9b07019c68795a91b5236c46d58d6189d6133254dc8852b521c3c38d857e9267358c0cb8da4910b1804ac3485d80ce05046878df1018237bc2758def0cd6019c68786630a1256a46f9870f0e3615fc6fd84cd8ac2326222ac0c100ce198c33584cd08aa142c92148538106477a22ac06710a6133430086030bde21742458455096a37dc0e58e971d4603c4a6b88011136598a42ec6010c06116425a8eaf1bee072c74b8ea329c2470ca6b48538c02180caf78eb8899b1804301848909990e0675c8e970ad2374a0a0d42323bd03260648ea709d63a6208bd59f022e15842b18dca822f3a542b48dd0819313b42788e9280cf3a2c0648ded00ce368ca6e8e8d036a045c6e381411016207c2f58e8501f607d208bc067022e368a1a8c04f28950c7e08e927e861b57dc905428d8c06214a0a0c119271204fa08bc15b29ba371a045c85d03e9019e0458067051a578a064c5ef1c19022e0458e570252093c1268e4326463892033c0c91d0a022c72b816300ce371c08a81411ac20c34097811701fa24d4721430d8116395c3008605068e0d4c1a88e251cca0ab4118414180ce371c08a80c91d0a022c72b81630c0203dc08b812f068e0d4cae38e24822f04540248e850116395c0b180370c06200c403880b0fde11cc23b91271d05019e03388070116395c0b1830d1c4a37b408b812f068e0502186c067100e022c72b963d1bd9019e0648e85105a019c07e80f1241a390c6c18e2f0617094c16c929680cf00dc0648e8500ce022c72b81630fde012c717800b0116395c300830b070238941a9893280cf11cc23f847700ce3a1a185c34729f103266f681170116395c185834701910c2e0458ded022e395c18580c9819253e2054c08d01ea02a2185c08b1cae0d4c7128141ab7a3a42064c6010486093c7488e430dca124431c408b811617ac745408b828220ac09480370e361c74302860306160324717804b241a022c7218247051a38340b088851ce60c3416082c91b06013c18f803d01fe02540198d9501bd0c7e14680c91c5e022c721824700960c2c01b8d61063e4c72186ca9b06160c32442c24700960b1c54d830c90df040490b431f8c0218141418289110a3892045c08b1c1a0a362f78e8a81174ba46c1831f1ac2022c0a0882b019238bc906804b06164c2401b8161051a067471282450fda208c0f881bd1ce64df41c48dc6863f4ba46c1825f028220ac0648e2f241a012c18580370cc619b43008605298e0424712824510de0a9c466831f1bda0b0417b808f267238340b081b10fda1ff4062533982f607f421087d3081521be3028601298e389497480c91c5e050441588050cc619b4732835510de0a0c6f68117033204bc0b081591c1a371c9f9838905ed489e08b9226a5d3050441580c91c5e4834402804f268a38949748e0d02c24ce401e809524fe044c9238e6506aa067c0975339806e03247178141105648349a28e25048a0c2c02592e91c1a058499c828326394ce671282450206097c18f82c126714d1612f81412612180430295a3045a) (ReplayFast.packedGroup 6 0x5d640058a1a80b7014c028871f0e220ea2022c053009e19cc33382f68017002c02289e10bae27a202bc05712ca175c4af40578bb61774514404580aa014c028875b0b121c7c2a483a9084e01142ea85dd145901164af85d112cd002e02a8053009e014428386c323f212b4251932126e2197c17b82f90822109c005875b0b124714a0180450a5a53bcabf897512ee5acc4b64045a38a0154027850700a2175429694ef2afe295452c96b3149d002e00585db0baa28f2005c9650b9a259a004c04b29d2411417180090d221a5c022400985c653a4004868d077a016c833804b208a015c17180090d1a48b4820800b1dce12dc4c6828920921b6c837405b85c6002436c906e8013011c7ae94e90012419c02cc105063d0026837805900ae002c773800905c6011c7ae804b208a095c308861320ba410425b898d05124124081832280b3012c822804529d1015e171804b208a015ca74400b85c6012c82294e90016015e3498699008b41bc006c257090e18e2005c0472c923d72004c0471eba002477380ff008900260048283050e011c7ae804b208a0b6482482e3001a002c02c805d00b60a248209583245a0d1c1b1836f0c0e186c8268fab20ba486ca7c885b014e4f7a022c0090506011c3258f5c80130a1c17180471eba002477380ff012a0acc21980ba8013011c7ae804b208a0b6482482c10012015c02d83072a8a212c98480ad008a3eac0cb9026808b53a422a804b208a08f411f80471eba011401f845920ce041427e808708d611bc2cf802b2971116622a84b5096e4b4482e44558906120483384b720b90a1e0259045008e3d7416c90490582002402d9055050e115477395450336409a22ac04b208a011c7ae82d920920a1cb39843380965d64171804d0d3e26849a68996850f0b8c0238f5d00964114141828705164104773922d0d2e52921ded05d090263f2171c0471eba012c82294e91bb2375c1de807f08660b8c17480d526ee19d2219c0471eba0ef403e807f00964114a748dd91bae10cc16f92a1048110ce1de807d009641141058240877b53a40259045077a37640238f5d07ba375c16f820b0482095c83743dd81c600ac01497cb08d50ef60238f5d00964114a748dd91bae0b8c17482df0cea58e48374351868a470218fc48309fa14f2185c105090613f4b16846a842f2f840fbc417179107cea56818d80320daa0a0c081010a04e409980192da903b63c787950811024e12781f680c70a6ca04406186a63ffa02fc09100be36e40498065088219ac32d85f71b9a03c46ba81412ce5017e03085f700c2024c074818d0616085c03181f300be5cf490b842703cd018e01e8933242d017e0308093031a0c2c10b817b00be018c07486630cd61c6c38e86010c0a180c38381f3298e0a9c90b837f0bd206b447e92d90a161d7423881170286204440a8881116e1664076430b80ca1104335865b09b259cc75180f11b15085e49a818d00c2024c01e80e903e602544998eb501be1c3c331866b0cb6180c2f482770a0a5be4236418d80c20634a7b41f3ac1235fc0788e44831b018404980e900ca1104335865b004e02e40a0c5ef09b103b60328e951d3a07cc7584061812602440308141015635ec07780ec828301840488093004e1dd470940618122377408c80930e361c7430086051c1e03c407e8d7b1c0a02540559649298e049c1418141012238041858e0303fe017c03080e9068e5324a798828828356cc49a40ab807a181430183508127024c04880ab028217cc2f28e12828303dc04885f51c1d02ae387871b0b06024c05580f5012217dc076ce05077a386a055c09301ea03ac07b809100ca1104335865b09ba383c6e68d871c8a3a741858d9f1d4e05046f84093812235640558d6301da359407880fd1aa235746d1809281db17cc07640938156358c0488d590bea0194220866b0cb6024c26e8d6f1aaa1c3c38d8d670b06355c0a0c56300ca18040e38b6f08962d42076d4c5051902ae6aa814100ca10cc6aa80ab1aca355c08c8d6f09d2071c07640ab812235642f68d6a812303cc0558091299e0ef46b841418ad235ba048c0ab01f603a43008605007a531c0488455248e38a404a8e671be2050418f84591b5239dc1aa81b31f89050607d809101563aac22a830b009e00f404a927f01d21c3c38d871d024e0ea4130803d0e1e1c6c30182db07ba5a6c90a81790b0503b602f80630281024607680910bd6362a049c4fd0c0644ca048c0ab012a03a404880e30582085c027803d24fe044c18583bd0c0a1804a63805f00c2376c71d8dff1c5a0c7c6d981910dce1424097880310622022048c217009e00f404a927f022602ac18583bd0c0a1804a63805700be018c03080e900ca00ec38786630bf6139427e8ebf1d36376c71d8dff1c5a353c219831f08b206d40ff8db30f923a040c881ef0f6a1edc3738509025e200c403887d102e1f6441684630126024490496290ace17344718609031a0f2c42845099b66181430094c71c5a0d54ada88cd1ce111660ee82db01bd0ef62488508842f02ac04a804f007a49fc3028601298e044c3ba82168283050409f43758866118a10bc0ab0616017c03080e91c5638e46fb81ff035e085c07182c1045b20dc09e42178276017c031806509ca13f41c08e97027e10cc0a0c8111102118a055c0f901f6)))) (q (q (ReplayFast.packedGroup 6 0x1fd4268807700ea01cc03c800b05ee00f40208329100601946b58e2b04b2112c4ca480380ea01e423185a70fb246923fac2f7096a01cc03c880304de4d04058869d2f1614f43fa8815025a24e240ac9b9137654844d9480380ea01cc01e804300ee01e44018983137233ac4984803807e010402188030896443c8028215025a24ba401c03f007a26544a180a7025a3b6a3fac03f007a010c76d978320091dd63ba80bb0f66251c053899b26821f5a3ecc03f008640643dbc55723091dd603b807500e601e4005803f007a010c3ba8edd0aae3cc23bac07700ea01cc03c800b0eea00f479e4775807a179c79d46dba3aa1e6c1f789aa8db3126c9ec464b80924eaa31cc2153241188e2fe93108c373f3c784819720f9184633d87a28c13072c0e190388bf73dd40e38f508bd341e4a50902e8acf3f44bf3907e86b30fcc0c283588ab31ce4a1544cf9da63f2c0c98fb488df059c7f6446981ba4c84b4b44598eae156222ac46124a510ce17b89f486470cd410042f388020a1a02ec6810d122652010d1cd1385002e02e800b010e0bcc1918433063e0084213815308aa162c3ad804100865d642358589276a14fca6f862308b2288c530873327411166020804302a6008423593b5063e109c22a94df0c46494401f803d03c217a422c85d1144229349a9894088b300fc01e8043143a24fc9a98a2e88ab1d6c1d1871f08d61622219c05d32620bca191c05d2e260bcc02e81530016021c010804100860c8c34b981d0c425a849da43238016021c02e82f306460c7c2c5875b02a6109c01097592d521674235858910921c7c1199261075610cc22a8a6114d628e45368a650d524f3222ac5d1145e28c4c238a348867293452d8a5114ae1ccc63b4323863e054c21393490bd2078218fc75b02a66102179c05d0016021c01e80432eb20bcc191831f08aa60c4219845906e6296a22cc03d008660c42eb83731455115651185cd0bae28849ab8a1c863f002c043805d05e60c8c0109759063e288c2e685d7144228742369942863f002c043805d05e60c7c19180212eb2115423484330c7211642378a3914ca296c23085c1232d11be399803d0086175c5158a311466129c2e086ad09c21a6c34f8a37131e64845d082891e7d116653185d7145d115602e800b010e008422a4323aeb2287c010832308ab128cc9e4323886655cc51d431f85e60174213800b010e0104021975905ee0c7c5258a1f148e1a5cc0e86210a1a1ce44da8a45148218f4356934115fa47544c8431f8016021c179805d064617342eb80210082010c22a831f0e72189432f8697327a287218fc041008618f418f86210d2e287222ac68d303a1c2418f8a2b26862872191c03d0082010cbac8a230d2e607431087090e7218f4c1884332686296a179c05d0016021c01096652cce0bcc22a8323095a64f2191c2f7096a109c01080432eb20c8c5258a25148e2904359845914864d04346861d31a62644c0e8a4508de26d222cc2f7148e1a1c359851308b10c8e0108469096a00fcbac85671472299423084cf0a7a29ac19185132012155c9fb918b2676169a267c2f714de00840219341099e1a3430e98d3303a169c53689bf0e1616341fa91c1081a45822b3c5d713b911be57e91d488ab5d6418f843314b628ec2eb8a2a886710cc2e685cb147110ce2378a4a863f03740108041008611b4c9e90710cbe607431087390c790bce02e84270016021c010975908da0c7c22a84330d860374c81932105e6125c17c85670b9a293452890710d5a5c5452945678a0e144451f844b0d061ccca96443388aa5d64005808700ba0c7c2198a3b08df17445124455aeb2002c043805d063e1e24010846d328610cc5128a3f14821264225868308aa4d044c8846f2f2e232cc5f91cb148a4cec4da446f84ca09a495989cc88ab289425a80430a7a18e45218513230110cebac800b010e017418f802108da010c2eb8541145e112c39984330c7245ec2b093a08867175c517844b1462010c21985610faa169c31d918288672d543ea8a34863f0084236803d0086292c5328a6108960c7c52d9943147211847968323099e029c4a44323947212d4021853d14d6144c8bc431f8e661a0c225849b0b9628e406e85070a2254b202ec00b010e5d64b33805d063e260419186c3095a475c0aa843312b211bc4b5844b12c20084021846d0a0a14b431c845488df1b0c237896e8a132b3c908446f85ee25ec34380210d5a11b428285110a5a25cc22cd55327a50c8e4ae85d712c20c8c69d897a8647525c2eb8961129e1e5cb5489590a9200fc01e80410b7e197c339866b125a118c1f8894d267a04b44a5840d31950c7e02e800b010e5d6419184592d520c7c50e85dd1445116622c85dd0bb2292a22cca390bb6289218fc54908b2177449f8d3b146e525c4e485bf082e0604335831f08c626ca18fc32d0e6e1a1c18f4459aeb207bc231803f00865d649fb845914de170c17b900508962982231c75b00320cd41674459aeb225244df93f706620fdc489891d23ea2074a4b89d30302622ca19432380ba475c0058087064602ea22ad17b0ad2417a219c03d008634821dec1bb034d0c8e2ed89e4863f0fac9f343078cf64a8a17bc73d32090b8e00c833530d10a1e137869d2c3102eebac8a1680bb002c043975913da285c2ea89528017) (q (ReplayFast.packedGroup 6 0x1e60518305051d01de08294d480eb057c0ae914c80e71d54723405d82be04fa021c27b01b6027a020c86b25ca1f8c48f85b10c8a1e8a01fc68d0c5e580a01ec3a305ae0e9200fc72f27625b8200dc4f5271a5cca005c01f064601dc504800b0e9227ea005c3ab00ee007c17183e514122054005872d102e4f94500400b8016270c00f8043003650b44fa401b803e0104021801b0a1a27d200dc9870036007c99d881507de1b6c40a801f003227d4504868d0e4a28043cd86ab05fe156448d401b902a007c02080430cee143402e400b8402285c00f800b003200fc02091e907fa236419b807300361d6420f82c5134a24e401e89ed2c8660dc07189dd12a601d40618078807b205400f933b14121c9400589a5003200fc02091e907fa261c133868912720b141f28787007a010c3cd891b10825d144eb825913ea17f428097d9050e280203ac01f00e601d400c803f008247a40fe82c500160ff446c8354858b107c00f8759003200fc02091e907fa002c4d2898705fe5b1c5004079807e00f4760819d1e8901de99d801f902e280436d801f135e0d343558a0f13ae1cc433d8077130e0fd417f8e3e80ef002c0398077102e0c9c1a683291045007e3ec89dd0db620b440a867d135e1e1c39887990a2619f435b807300f2205c3ec84b50a7a006c00580e3135e007c03b891b1226233c36882c51b0a46dc16182411ef50b16289867d007e010416582c5059246dc7198e751b4e389c1c383531cb1212e33984dc90930bfcb5848298e6263223ecc8290fb120ce33d986e905b205c5004829902e280440a9557135e002c4d2867b08224b8420f89c290471024bad481784021f3c50b4815869a283a401c19d03223bb23fac67910650d5601f803d239d0186030914706aa3fca3ecc201142d195e133821507e60a5231fc0192a4d0d3e3c58656869b08043e58a1685ef1aec2969548840308043e88a090e8e18fc49488cf001601cc03b834f064e080417b86db0d6a010450089f50cf21b3c17f8987069a5d6c94389af13860f941d6463f84021b6c35a952f30a6254c2088415138649244f2920513da170c48a4559919e607433b86ce875b0cb468b434f8fa608061008a0e869b002c039807708060c9cbad4061869e0182100c6db0e5e0d3435383ad069a1b1c100863f130e0ca60058073007a010403b869f04e60c9c15c420184021fd44eb420186520cf43ec841105c64cec100940b0ab11fd649c89af069a1b6c3ec841927a6246c42098d912a60ca497d89868fb3275cc99929f13f51b6e00589a48653002c4d2832927a6244c8fa86db069a19ec17183e513861dd620a877486530d3433d89c7082a1dd497083e506511dd61358b5c898f0fbc26347658e5e1744ab1434d94020d3431f46db938610cc4d7463f80162c921a6c7d5067a0d34171820107fa15661f283ab0e5e002c50489a5130e1d1c35a8689275e14ec48c8419118e254cb7a924b13c90d3650489af0ab24f4c8ea8987069a09ccb0c83e528e915663a3800b134a246448988c7236a54bc4a9924b24222792219c41528f10d36348869313150be692f98c88043112c803400b80424cec0054287b062277212cc04100861a5c31240bb8d4e1b3a005c021017601d40398041008601dc03c89af0e6e0a1c4c3825913ea0bdc30e87390c4a283c500867713f60fd4353874d001655a212cc25905f2283a12cc987017601d4039807700f20fd49a58913236a002c12c42f98fa20082143c9af004202ec01e801f008209bc9a08a01069a27d414389d70d3e2ef415c83e505f210cc3e88a0e886719e4353803d00864d2c48d88cf0da2144426e84a3094e277494a89ec869b01040218558850f00fc021844b180e283c1438939025a1eb480242f38d164b5a010c0bb00ea01cc03b80790016008448991b504b34b7c4fd4021804209643448a090e4a1e6c1f291cd05c61b6a12cc9872682280413780bb0042282403a807300ee01e4353867b05e658641f2825885e70084504869f0d3227d49e089d684b3002c3b74021941202ec3a38a0f004209643c48433135e275c4c3834d05e627b449c8357138510ce50782f700420964171840313161d944ca4021941e09644eb8259086618fc10a8347050600841e083e7080a01dc03a8347077e00fc02091071fb2171c9fc402184b210cc31f8215004200fc0208939025a612231fc63f14110d3634d803d00860d3231fc63f05c626ba31fc9d70eea26bc1ff80bb00ea01cc03b8079001618fca6587d313a11dd614198e90ecb0cd410083ab0e4e02ec3a3807500e600f4021807700f2002c31f94cb0eca28044819831236a34ac4ee463f8b8e1f621a6c4a70b8a1382194c2e3136109663ba807700ea01cc03c800b05ee02ec3c4825906521fd43a38729069a01dc03a807300f2002c12c83290fea0bdc01f8043100626dc526812d0fc2112c4c993410c7e401a401c0bb0e8e0bdc3c4880313720d5ca4b89ce900701dc03a807300f2002c8dc88bf11a262fa1a6c07500e601dc03c8943128224c42fe844b0a8646e4a9888bd114223e41a6855c8feb0bdc52f89bd14ae1ccc2258543237222f4450855d025a2512194c2e305ee24e44fa803f007a010c3d6935284b3170c17b803f007a010c12c8a5f128a112c8028f2f034604b4053915b137a100c4cc42598fa6) (ReplayFast.packedGroup 6 0x144029839e8d93029c33f826909365e140c288bf1186222c42092e5097a5d14364893094c3014c12b80868fb3059c3ec4a5f8d561aa43528bec8a5f14bc295808694b729fc2ea85dd15b929662e685d115b5295e8ae8ffd0aae45b252ac56305090d3e1f6834e94a7198432c912e94a30614c5d4a4fa04e06dc7b3434f84d21a2c1a7481983062062526c2e526f219d21acc12d06b1292e00c833707fe4402523c3e907592916135841507a5290e0c480190102096c1b5837a94830cd41db837c8e771cdc196873a947b0974131837c934f64f42138673133608fcb4b49a38722244a311c32d0c45237e35686a71805214e1b1822a8fef09c4823460d8eb6484a14fc10b053e182e04b87f687970124b26847927510a160af8599264e017213dc6790e4e17f44d389a307961aa43e58be10f121d1c13d8bd5093a65742e889292996656446888cf11c605ac305860d31f602ec23e824b050a145c9db427b8f962f841e59521179e5aa45e9858d04f50f2e1e587cb17c10f2e5e88a3d17aa1a9c3a387890cf21c9c2fe896d0a862f4c4298bcf09365c1cb2d9867119610443f988df06560f2c13283e31791214e3a386070b8e250c2938a2d0882561c42985070b165ffc51fc1d70b0128f63a394e717a6163442998cf0882250c5e74a3b8936651251cc5d50b5928de3a68a370fce2d1251bc74f0e9a32b251ad2e5126120d634c9602845b0cd41bc4011848e20d43fe80c5001e00441164a33882a528a518c18518d90f4637f83d0945f31248e68c04945b250cac384f48d735e6cbaf46458c8a1f2c6684645945a1c9435c8b450ba65d643ac8c9f0d7e590c957841118922dac3228abe8d7360bc35c8a2d0e4a28bc2e58ccd195a1f9c62498c912264aecbea8abe945f5a6464f4a2d8f9a333a515c16b2c65283e9ad961f306519160c28644941b126cab2939c93f30944be145318a6256fa4f9c2ff2e0927563c5991e935b43b40ca916289a702f405f8027290912fe01a8039007600dc7ee8ecb09a63f6a01fca0d140e00fc25f89ad0e5e4fb450749ad8cf61f544ff49858e5e283c9f598c88c5f18bca224489891214f201fca0d007e12fe49b83f707e20fe44d689c12e6a261201fca07141a27ac397803f13aa1a1c25f879b13b6246445097b50a7e30da01fc72f13f200ec01b85c12d52278c42e88a112324d2c3cd89f30cf65ea49a1873913fe276c3888551131600fc31784611542402a25fc687097e49e43cd460f8d02183c9a54a0d941a1f445034a258e663902511c1f903f6021a510c917250649ea456c6ad08c2175c4564a1fa4765bba50ec7532a9d285e1f8850c889b113444e4a0f8a865ed2504c74f2a7528063d1924d2655183e994860e897f00d401d84be8c1f00e401d872d0c1d27ee0e2815d12f659fc90d49f5987e0fac60949ed82be05947d4400b801647924f2c00b14cd2776005945293af002cb9649d3801647ba4e8c00b311d273e00598b6939b002cc0649c98016602213bc00b04ed271e00598009387002cab840d1801603424dfc00b240d0cee005833a937b002caba4539801614e24ddc00b232526e6005922a936f002cab74111801604424dac00b24a926ce0058bcc9363002ca2749af80164fba4d5c00b26fd269600593808777002c1dd49a180164c924cfc00b2365266e00592a49333002c9454997801649fa4cac00b1de1264e005921c9323002c90a4033801600ca043c00b010d263e35a896a931b12dc772498b8a9e152423849879a1212824c1c6c1048125ee0ae813c828305040408085026604e4017822708ad24b639793949077006449647358d5620ea1acc73506b125ce19b936892df1cbc5c047058e4e1c124b6c6a72c0125ae3a7967492c31cbc6a1495d8e5e558a4acc72f1a4d061e00c818692a71c5c0f942018a260802370c795283d07de20c81f689231244370494f8c0a31fa4a6c7292f1d252e399941c911b1a0c44649498e4a55524a3c72f284d1b6e0ac86da86470414191437588ea0dd24a2c191244d010e25780429013091440449438b8e5c224a0c6a732ad24fe1a0981292730064a18437980320de21bfc01906fd0dee00c837a8e8700643a140098092002237cc6f9312124ce00c93c492631e34ba4492f8d864c02496c3352c0d20ee33f883a923f092cb1a46438e5e190a433c72f10cd24563c5972e91b31a64bbb42d58d760b52447d1df243d21ae00c920090a71c9caa1482d8e625a1a1abc78b06ad1d063a793fe8c3f1d0430f401582be0052411c0532ba5205e33e97a6902b0dbc98747d9849e48da36dc115025d1b465a58b2f07de2c4a1fac3f907ea2a9a1aac35507f20fdc5cb464587e261e22d9c401224104961d483a1024a5b122acc3ff239914360c085b28a030ffc89044eba0c613ac83344f58a4e4e94283964b29c913ce157829d05bd0df600c837c8843002c92292c281530a2c0cd80a887fb06bc09f4355a96a2a621a6c17727b50ca601a80f70fd503ae01a80eb0fb90c8e27e80e0860b01fc03e863c85c71d2c35484610597189c44784f2858b0e7ca3783a2852303743618421278d0a3e3a3874d1a710a1e2eb85dd16d907ce0bc81f284f7175ca654259967e2d1c59d84990a2609645a6952b168909663e68b49168e2cfc3ed8b448403126435484f2814719fc13382ff0521))) (q (ReplayFast.packedGroup 6 0x162c5c0cac3156a2adc5628ab927a6144c3c385410e962464878919f1d4242bc807834b0bb23f12534caa915262a644168ac4815f1b1c05790cd10431df421f4705891648fa310c621305d07c604281f08c431f1c0f040af8f9a1b1c21f8791015e1d640f940af8f9602bc410862105660a843ac87cb0f9a1d0c36085f50bce1e442c587050f8e3a0c2628ced1c823a0453447058f9a17d42f885e70b16590c3e48e410cce078c1558def09161c142d38173036d29a60db8def0e09188615982a1055a1e44a2294f50c42102438584c50f8e4b12410c0af05661f3436085f50bce1e44b3980b9012e1f1c35f81e3235242e487d81b51c7d1b0603f807b0b4d02be3e580af003239d221fc4930c7a07c604085a6815f1d643e685f50be2179c36380af0d3e539473d974d09c61f242458e830b4e020403d8e8126ea18f43e685f5036e2d245a28b3d0fb62cfa057c7910bce17d40f987cd0d8e02bc32c86690d821afc77482b91cae43ec47a8ac3157204be55f87db156d02be3c881f30f9a1f2c36387c9255e3a0c20480af09265a442d38081290208a473b40af8f9610243e4879103e61f342fa85f10bce1b1ca22845b1d565ea4057812f1ce629a42d3817f1ced04be6c98ee8815f0d1c14182a31d0e0d8c5c08ded21f636ec21f8d3911ea07c40898821261220140979005201e02bc76d4eab8f9610243c881f3288a1f243e685f50bce162c87d88f508563aaa536c60914da4092774d6372932169a712c48b08720e72706d00f032242ba0dbc1b70bf5260e10289829b270b6c242429985520a626a1ce0d1c4a449247ad35d1f7a064c76d4885910a364a267c8f5099e350c7748fac9dcf200c7d84edf9dde06747d94d57965e0fc45a54d53ae3e3ca40ce8ffe914f06440c98ede8adb229c6ac856d1aa606446ab4ed58d3255fa769d8f701713b2e0d08ef69d93436c785819b20fd3b0681b90e1038a41fa264c3e907ee313a155c0b3016a132214dc29b055619d2755cd390e093a9e87d8f3f034245c2543c4c901712a0e7fb8191212d1c165418a8114fa29ec3828a869d3760bc0aa4e99a1f645c40cf901a9903197c6404e938cb2625a748ce931d223f42749d43f0342067c76d4e91ae763c2a746d0df1faa068c7874defa1f642e40c8901a9b7736ec6f74e8b9faa3c3c0cb90829d0f0a74a174e85832e3c1a741c1731afd3a063e3879103be10b40718275271539ee34f84de9cef0cd41be4e759fce10225ebc6790e4e546cc72427b84f62f5a6c3cd871761084e353821285630ac4a1a4e738cbe5f3a162d75908560b1272bc77d1cad399e7c191429ccb3f9489183532205398e33d95531cb71cc42504e59809a012c0238f789caf124c9664e538d2a5b2a722c037007600d476a4ded9bda3912724c24f04963f5a6f7cdef1f3e05747e44e0d9c4a38326f6c0f91bd939166f680fd01ea3c1a718cb1b05fe2c4a69ccd39035e06d48374d39a05206ec85d41b78c1206da242c507090a38c22f4cd390bd10b163ac82c4932f049c4cb41b7836e3da2721d7590eb23904b4c961e9c8303fc04a8d7b1d6938fe36382589c0701247014e3b837e3d3a719c63d0c6a0974c0f4e318d7e38be2858da78a0e12ac2364d2981f2369a2f4c5e91a523d7c0e7901c9b0b36146d34e29835e06e40dd90a29b7705846dd4e278496093c85f4d8581fa3612712c24b049e38948854e0d9c1a3896121959110b5383612691049c07012c0238f529c030b04404446f96d611ba6f7c16302c205648154d399a5234e40de81b91e9d37b66f680f301f63c626f6ceff01ee43226e7c99b23f137263eb87c503c136ee0b3815b1f4136ce02780ff010d369e7248dcf1efd368e0ef8d7f03c5096612c8b3c9b3f312462089171885365633d87251c7d1cb69a5872d1b75361e17f8bdc935326a417f89889aeb05846ba4d8581de3dc26c1c0550902021a6bfc7912a121f14a814d7b9c46038a0dbc1bf036e41ba6bac16502b240d20b4c15b02d23e9a4fdc11913f535c63ac8335074135be34c8d678e72479a6b2c7190e1a0e8a6b1c7170e1a35760b7817d0b05355632d866b09b9216e42d8d55048e445a6aad12510b70924127911290570764ab34013849a58bc42c885b101620ac009813c939b0cf44e648f5899e068447a4d518a2631fa6a7d4c11531350e0cc819b1d91133e78184ce9a73408483c81b71ec534a669481c9036607147a84d298bd206c40d78f5680230b2400846098bf618240d781b51eb9349e5548a7703162aea2fdcd270c1217ea693cf5f203a07448404d2183b6529a687c15f225933ae9cc85c3225131fe4948c778cfa5542636c737292130164cc926c980715142e785ac97db09bc5e6c6010d3219d25dec5d5177a150c8d89475124a244c3df92bb29192ef620b8419308651d43a6891325764a0454994971891131e13484c697030064c354b7f8d122dfa5b5c16502d205ac7e44b5d967e2d342e68b4096ab009c0a680de8c3318648f596528003012417a80c700021f7259cc2d92b912c96a81956695fb1e1ca874acf80325092304c1b10c112a86423948a91ef50cc8e887c09153118447b88a924a521b60c283d510da239a10ac12d042a3f72537d0e1200206448504a6d82764d440d781b71ec929ae6da8b3894cf075c1764a659e7a42dc0cb901894c7) (q (ReplayFast.packedGroup 6 0x3a4485d4f538e4a2e824c3c6a7130d049638f81249ea3094c942446f82c211ba7a2c78b30291cb6340872c8a631aec29849f38cfe27ca1a6c11f06990ff60ad83fc81d7011c07542878ba20a1a764c1071d911e0e3c1966882d305840b4461984ba18620f2c6bb03c928762ce8a1c90a7096c42949538e22254a4c1c2511305108653184209e7f1e249c849c9805a2722747c41725dd1abe3938e8e81a3109c06842cb8d5e0b2a798d0572142071c8bb4ee79dce06d40e08dea9dcf39fc0d98dfc9b5f3aec70a81b51bf121f66d78ee71c290dd643e8374842f085c0fb841318a136fe04b8dbe9e5f078c1c481de9e5b592415096449e53100cb244f0f8f461cbcc464f09a01642ac0cb8f329e0f500cb4585889e0710fc2768eca850309c41404eff818e003c09f4ef38a0e15c4739c66b0cc6142a713d7a926ea16ea6dfcdbf241514a67798e730a5134c68cf8f3d096e461256ece27217a09348624a599a62296456e85d715d134c657a8afb0b962b9a68dceb52c3e59ccb2484a32a31340e6988d030ba2173467e4d039a06175c68d4efba4d249bc05d4ef39ce60ae433485049de3180c335866332a13bbe75c8ed11d765402774d67319da5922773c1911bf13b7e5638abb0b9a2ae2189c3130622021a76bd16f216e065487c42599dae09647e881951f79096676b819f04b13b5e7fd90db0322426a769d0b72032064487c4ed19e7a42dc0c990f89cdb39b40ca8df8850364d414044af895e15e2767c6790cfe2eaa765cf491d8a065c7b249238052082c49143619d960d840da81bb20493b2e83f9037038e43e2764d5cb29ed13c6278918c9d57102c20482ad06f934e610f86248e0b34e43824ea7a2be12dc7944ea18cf619f456b4e998936007a748c1b503623e72278c4f11f293a365628a9915264b845544e858a262ada741cedf032606447684d7f9d063ee46bf907a9d073a0c6bf81931dad3a0e7428fcc891f123c2714e8187da0fc45d94e7bab7a36666cc8a98932f02cc4cb8dbe905b2c6c5978b4b105a2c9a6dfc69f054219d2401c803239d35de6df8d769b0b1a7c15d4d299a523612008c0ef002137262898ae49b270b6c91e4d7b817e133a5c0c19503223ffa5aad0b903263cfa47ac1931e69223e38981268f870a9cb87456791ea159a310d5e11b511216bf4840a887f403c79a8197215d0d8685b81af20d506de1b093f080c317c40db86bf00c205e43c88133005e653c282866b03e61f14aab40618be2223c0db86bf00c205cc74d975916aa1212030c6c70f9a10fc03085e7036e1afc3c886211af601842f385f50f962e043e194a50816133c87d8d3914ed1f0e24281b68c431f0c3104d7bae5206da5c0d699036d223e3e686c09043208473d8ecf03423f8a410d0c71dfe068c7e347c3ac921afc2859359095e02f2310c4e329da128c245888f086a14120dbc5f50f9a309c0f886c10c4205e40438493104205b43e687cb0266009c07081b70f85208631081790f9a1b043e585f50d8e04cca6e8dc9004e35ea310c0610c422084b248b808c431f34360862102e601840aa802724162e02410c7cd0d8217d40308b812416009c4104b818be21f340f88c270d8218840b980870916179c27187cb0bea01846c98fe708163a42310c6210f9a1b045c0975901c92e063e587cd0c4217d42f38b808c4317d4310401182ba004273dc19d033e3c5a425c661109539d6ad484d89c1b38348784d7b9af6077a72bc4e3005612a47be4e3f866e4ae2410c1df1042078a6f7cec91bde3c940c9909a9bdf06547654da3a6ea16fa6a9cd531d19229e4538da31f81200e773880303263b3a6d1c19d1df535fe0c8819d1de5136632d866b09b132364fd9130983b2a3417f8a92815f0cd41bd40619bde01843e685e70be202bc0bc94ad0b4e04cc2458121055619ac31f40af8f9a1b1c21f80ae970329b43e1c7c3169102be3e687cb0bea179c057858b1d3238fa4cbc71d0e36265a50fc271132909660cc907e80c337bc3e685f100c205e4ac582592ce6141a382d03b21fa071c84142598f9a179c2fa86c71bde01840bc85a709262e0460e90fb0f8e1f2c2c58e570bd232341078705071260bc69c82588e0b37bc3e28e4102f2169c3e58743092617d405787910e0a0de438e8d7f1b4634e43e1470582f2169c24981f1143e1c14302822f241d307673a8e4303c52e06a2294ac904305cca84406180c21f342f886c11bde59cc35f8ed28f872cfcc958b4a8e0b307460a8e7b1841018603087c70f9a1f2c2fa85e70d8e17c40f886c11bde02bc3c8858b01722e0413a8099179a520474c40618f9a1f2c0f88def015e1b1c2c5882100c2493cbac91ad288a496c967820f1cae32342f4c74b0e9232b2030c6c70f9a20843e58def015e162c2f48e410e261d143e1837b0e0a395c6468061183a305473dc7db182d17a63e686c70bea1b042f48dee8e0b1e443e487030e0a563a2f4c1e30172096401391390bd139d60b682591d6a17a2382c45b0e0a52c26f7c0af0b16179c2f885f50f961f346f784e30916169c0bc8e911c7f2b0c5629013157d37be05787cd0f9638fc6f74e5799b6324c6038cc6991b2f5c6648cab0a12323271fc1790b4e124c2fa85e71d4e36ea6f7c0af0f9a1f2c2fa85e71d2236ee5618ab5158a142455c4d938f9a1f2c2fa85f10bce) (ReplayFast.packedGroup 6 0x117e4908ca68427084c22f8cb319ae1f346688ca50fb6336a22fc21308be310c3e6990907e232b43528cad193232c44f189e704d9117e109845f18961f346248c410fb6313222fc21308be1f342738cd5194232ec1f891712285139e27397590df20fc439284a11236236c33d8a01122e32e237cca5f07e21c94250891b11b61d2c33d8c9b193e1bfc80985178ac2189a273c67b07e2328c5008cbc88bf084c3e6845f2eb233543928ccd19422f6c2ff87a12ae6324222fc7cd08be42f448d891911b6231c48b9211199d117e64f8ca30b1a404a109c2130df232d2136c5ff0f0e19ec39287490942365448d891911b6233c46397c10c4e1b34bd88761048e117c28b84e702d61fac471883904d609b411b46f9842632cc10986f898d7244c8da92df1236233c46d874d0c4e13a4c7d46f98df245846378c5d27a231aa8b0d1630df3310c6568caf07e21d3433d86ad0bfe326439798772ad214ec48d88cf0df2459429f93431912144cc7d5147a286451c45f42138426458466f4437aea250b40158031086e26528c6d32b22e31f8c48e949ea2c3084c8b08c508b27164cb1951658f0e1cbca1c90bca2c345c4653504fa2ca45842b1904ea2e3334cc3b891b228f236c48b4213a28e084c66b515fb172450a8aed1f33179084e8a38c4f0426457c978874f0f722494948915ca2bf32942eb927b1252224466884610402457a8add23f0b7d451e3eb915b228e44a43a7878922e2109c3978541217a246c48c8c9f11b65dbc1968c1522f7536c119938ea2e30fc433d877517a145a61f88f7ca2c70fc464c8f7d1951457eab98c94a2bb32948a18cbea2b7312c6209129a25249ea8a3d049194121b61b386f110d9450e2e588c8a27319f4bb2512fa4d244a649287df2a4943ee2a281850b9643ec4645127a7d65d9a892c5eb1afd448eb7297cca22f60c490981e487a30f44bc846ff8f36244c95d81850b5e16b432a86ff0bbd3f962568fe504ea411a837c41520dd444e19e92c4a21f1f8c48e929aa217127492c932aa20f03c4a148e36a20b0fcc99f5103883a4406abb89c285971184165486d830a21b432798baa1f70cb439590df8f1a644a464c1851191436e2059468a19b19ec39286a7094255a448d891911b6231c84f4a45882a4dac522509fad3a15843b04f018e622bf2741ce831e01420e20484ce9fab0cd41d44fc19f8206540cc8fd49f833f040cf90829703427c5c090de91eb43c447a90ae9b97372c70950c7abf23822862c5670f5a133a85fc0a12bbd428e06e90a2a17b0fc430850bb88023392851c6c30626519283ec40908160ce410e837ca0ef59b475550758b8a4a3a833c71b0e1e419a780cfc91e02065c83a506fb0a64744522434384fa0d0c10650678e3a1cfa753cea722d1418e337850aa09349ec92f98769e3f3c7c7f58197212540b63c9865f0cce129cb8d501da0ee071c8164f8d9f1a41248714f698eda41e40e9901c94c7298c7b4505f82d235d47e7505d890e0a5c5304d5580ca11046aa505984b60e7a82bc2610f093dc67b881c3038a3d72472c78f19023a4c05888e523c540e612795448c671c1c38787848c6318cc31880868e5b11243964f718392070a22bc4571ee2500a7c6d0492071070e7c690a303864162798d0b720d60714798504d8eaa40ea7d0c15f02ca05ac7d04f9988fe46826ebc417187d238608b83fd1bad06f67cc81b1216906ce0de81b311c106f685181bd1ecd41268248e29204e0704810502f8cc219a43744777986e141c2a7969b2a291db60e381cd205d05c63b6877702e259ea824c1b3035e4162823c793095a287c7f2421b8436083269ccb2716960fac59742f586760dea001c6991a71000617a80010fba1ff4001851e85370a6cb245039a102071481c504596220fd45484c85990a30441f88c3c981f1dcc3b48720955f303c5518b0907d62aba820c07f322d40ee00c94d2a06b237c3df4bcba39a2a4a538ca7108322a4a324c64917962cda815c725290d2f2e20c8bca8c93105c32450298e8e54443b146238f1a188a804c6a73175401ea6094c3172d40163979568879b0f3447c500186aa2b145d983f318450fbe1f78e81173a0fe462743ef95522a341f78ac49fff09c40194ff3a99a64fa7f6c21d03111b7636986dc9fcb1a4c9534fdb9bf6385c0d88d8e8133592405e96510132142a6b6ce15032635b2162c15305893c36625818519753b7676e8fd31e1a065c8404edd9fb63efc0c98edc9fb706740c88ef89de7649c7794fd989be1b4c33a4fd7a0d65f6c85b46dd8dba19d2760cec11fae06e40d790a09faf40940d990569f971aec2874fc79f8e432c07a8f0a9f8f03e40798f1a891f122c2474fc58eb661327dac0650076017c6e9804902ba0464c154fb1809e01542834319830a1ae218bc3170632021a18dc31b063a021a7d5c68112dd3e9e20b8c4e97f34a7c5fc4f9d8f121d349e492de9f071a44c2c4f7f88ce07927bed2930f3a244c95d91b512113dee96f8cb89ef30df42074e3b9c76137a7b7c467006538ee2529786917319ec939861085bb19ec45c42d385a60b7433a4b898d4e1a945c44a4f83963dba304c5bf096627422fdc6090bf6293c0dd8e3a9dcf128c9ba4e19ac92079a1fec11907f9382e25199529bbf3b9c70c8ddf039a382a7b8c6972e953da64e983a29d23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32d43ed8cd2897317f425c43bb928255cc2e187d10b0a0eec5e78bd117a6144c63f927a8b0b170c1f283e90b0a448400c8c1b18263084a908c1487771cec26885bb092e0eec33f867d17451cee20a826b0e7620843a38a472272304a410c78d1926308465885410cfa126419687370e9e175c75b95348e77305439d8c988feb0f941f68ce5175d1dde6538cb519821ddc0c2849d2286134445f88c3146a2ed23bdcbd517a2457c5e94777996a3304612874b21f516161f283ed224233945d18ba517261fd45d544ab9a0647b40c28cbc877709ac20a8d2e84271bb482440418082313c10996990775117ea6e84ce8777084c1dd845f0bee145a22fc2130776109c06e8fb1257e12ac42f89a68777084c22f83bb0b090446a4c81108b0b14b43eb445f8b0a010422f45e18d7633a4b3990628b0b084c2c285e08c5b5a6c28345e184260eec2f087931f6217e42e0862d0ebe0bdc06c9673186e274438487110e364e14823808308160dac267462d87761f5a2f0cfb10fae12b43af82f701b2653c01889948777010422f8213077617acbd443bb8082117c10983bb0b0b17bcbd443bb842601043aa93170f26337c1dd808107725ea42f385c10c5a09743b9906706d629042f043bb8eaa1f5425687931f62337c2c285f90b820eec3b9877f20ce4c542f0903b0aa2153cb4d87770a0a036432c80332e06566c1b5907d2759178620497ab0bc211743bd85068bc352fc66843bb8b0a5fac20487d51f6217841dd8083027218b4797877bace6133a1ddc3bb0c5b545461b45e180fe01ec06996c30272561493b801d08da19a46b3802b006208bc15e9387064202f441045859f6226842f396c31166653a28bc4272d99117ec7a8cdf19662f7c65f8415131d0106109969908be3144109804108be32d43ea85170faa33746608185128e2414908451787e213940d685a905ee55cc22e8cdd0e961c9464b86870a8216343cd8919114222acbb38d0d0ade17849dd933688bf010422f87d50a2e110e2218c428a2f55cc61f8c430a12313222fc04107e2084c29686bb0d8e13940d6845f01ba615421397a5257e4bb42e48da7081602647c484731e4a459cb3e80f10ef5117e22f892117a5117e22f87d52ae624845ee849f9ed62f5222fc7d51242117c2848bdc88bf24845e743d38e4a1d8202dd42d1a010106020821300b61f5a0a4c70b0656127ca15405b98a2312c6218c4902921a9c02d8611122646d41e941498eaa0f941fb8c0b0e5e0edc18384111075016e308805b18921d3448991b524d2104448c87930eaa5fdc195814908be00641db94db20ce0dac922837d030e5f0a22fc54118921d3448991b5251a246c46d86a70cf6302c09685171e1d110e6228f6b18990f4e9028c4486831a94be086270466117423440418fae084c02083f1196a32bc4f4867b0d4e1dd45e99713084e016c1a08c89195232b40a4929b0bfe1d3448d834f11b60f4c5d340418082084a1e9c0dd214609bc29596970a0e08ccbe343cf8466536a020c3f100825c4c02d8c67079e330464b8545221e63aa1e7c3f110da016c213971301ba0fc465d89f11972322c353929b1236246446d83cf2a26536c0a68233047e18b422e8dce879f306419697f68683109c1a0833f13364afc2fb96cc80b7109c57b85510a9e016c4d340418eaa319c0208bdb17c22f6433d86a7225e17fc528841117aa1e4c397854122ca2bf41958bc300320edca8994db20ce491441d94dd030e0f4a020cc6707e209ac1e78041082a33646608cd30cf61aac2a285ff0f463c0448d8c2511b61044a6d82330c5101060208442879f319c3aa83f108be10441e7892119b2334c33d86ab30ee4b8448d8c2511b60edcbd485e70bd61ddc0ee92f50b09319e3a7875119a5117e22f841519b2334c33d854130ee17fc780891b184a236c8bd445f8f261d541f883cf029230dc384871b06d6248466c867b25c230941db94db275a290412883d3a0fa0902020c3f10a8a061402083d2888732ec8978cc0879f0cac19a8d17184a0f3c66c421384261f3c109845f0886337c65f8c6918ce127435993d918e531a665f8cb325e23294ab588c88887117c2218e9f18f631d46348b03231a1f546414e9f988a310c7b587d51899110e8028e9f196a1f542215005a00a3a7e74f83f1217a3df464c50bd87e23dac7be87d519453a7e22f8ca908be326c1f887d51d3d412637d86f30dfa437c2d8444387e21514653932b117a1f8c450891d08864d2c66e874b0e4a43ec6128bb51996511ca16500588be330274fc5d70de232f222fc45f19be117c659845f0faa32942eb927b124e22ac66d93551a192806a01915a93c71e3419687371d3d1be62eb86f088bf117c6218c512ae630fc620993324f5117e37c845f196a55cc3ea83f10f26109c64486870e5e1e6c48d88d10d7a326465886b3195a17fcc5f98c119562e9c346968d062a1024b6f46f9aae61be43ea83f10e5e325c343879b1232231c9088cdc8df355cc3ea874f07e21be435985d713c6279e343900493c7175c1f886f119251be664383f125362464463921119451bc669586b7a4be527a22fc45f17a6248465a44e78e8e614a22fc45f17a241245f0445f8faa117c2738cd319ba17fc39287a1192e0dcc220987727d62532273c6b704d60fc43a784151a2e1eec37889130f39) (ReplayFast.packedGroup 6 0x21b693d85d7124a1f7c43693af0de22ec2436d27b124a1f7c3ea886d115b52745d4486daae6217e5db87a290a3326c4f089c690771fcc48382208fe708843f9840f25611fd69d785450e9e17344d147f3a5f608823bbd1250acd145e61e83f3178108860019699003901064509766803b0104001801d04410f0e07b96fc8443310c3e882210fa631442e68c4b189a0d3e62d98bc844312e4622401d80065a641a78cb50082000c1108545069e06143e885cb19ba1ca43a58357184a007419a8c972f0a1b24b8388bd176a332c45084032f010d3e02087d30082000c11083c30eee145c110874706ae0d3cb8985c7003a0c845e28405200e30bc5cc82ff2261145e3bb8221030a1f4465887290e8e0d5c6578c1709a200742f78c890a2e627c5e947778442061447387e312561734c5d92df0d4e3332329c69b0b8e250cba69649242646221a7c185195e32245d386a70427126c1a783ed042512ae13d8bda87871f4466a86a714a232c2110c7d3097232ec110801d09720f0c660401d80321a6c2e3852712865d3400e964e87871f4411084b900321b1c65e8ca90b1a1504645939f196e1a541e180dd0a2e17dcc6d43c389720f0c3e88cbd19521d2c96a8c8b17aa19f425543c38fa2088425c84d10bde3304201851719521d3c2a086a7197a2f54394858d066a10541e19267196e249c4509780803b3ca400e427b84f62f72110c221097232a22fec7e1196d088625c87d11982150465e8221197112e62e197a88957105477d422198321d442ff878d065a1cac42887f31f3a236c481909e800701043e58041000608842e543bb8ba261743f1892b1a550886020822100061f441dd87d318dd0eee1dd87d30bae335493d8927115634342308c4887771f4c63140038442314402082210fa2000c1dd8c5d18e217448ae985c87771a9c9028925252261743539205124e231c9088c648007088400195731889087e10f92990fed000e02082210fa2000c62185d70d4e49ec494888b077612ac28984990cfa12f48cf80a10bee3b42255cc590fb63122001cc5d1396314c6328c5f0a8216342e188b3273e27946308029005a1a5439e91212e0604dc2028c0d000604b4bb090148777170c4c78c54844301043e5804104420eec6538cc1196a451c66943bb877612ac3e98cae895708841dd87d10eee175c3a787d324f6335449389250b1a22ac94892531192118469b43bb844212ac1dd87d1097217f4498886c8bfb1a9c48a8c988973006434e826f0806593c46c84b90ca632246548f3f195512e63538c9b030a2944670970719ed08863e882210bfa172a110c7d30fa2088466a8ca1195e15042c688ad199908863e884ab0776170c268883b0d4e217c4f487f5174e2794110867f2ae612e242fc3bb0b86134441d885f2ae620ec93d8929111649d464987db191d217e5d887db175920ee42f8c99194620ec64e874f0b1a083c5eb44b98f1a32245d38cab0a2609a425c477b884e5e8a39dc3e9065a1cdc86f44ab8956172c3e98caf0fa21ddc39d85d70fa649ec66a8927115634342308c348e771ddc3e88737065a15043c687d324f633544939471199912ae39d83bb09561f443bd894119525f542e887e3125625aec5e8cb092831f44498c6a714a232f43ed8cb88ef70eec25587d10d4e1dec48aca5119351dee6158cfd0d7233d2364c3ed0d91194e35385d724f624a449292911192263c64544ab8b861f443bd84ab080a401cad891210ca624544a08c88922b175c8b744ab8b862454ab98931191212ac4a0d521195524c6353927b1252236c4678917191e144ca9449158b86194c9a1853f184232c4667832d0e6e175c410c5ff1f39194e353878d184232c4410832d0e6e1d3c93d85410ca64f223bdc5c30fa21dec20295b1224230545d28c870fc232723bdc5c3122a1a742e195b1094e22cc3bd883b055a5d4a48acca319321d1c3bd8c87193a1634c674887a7965ec2436cca9030a12742e886a719622e9cc5e8929124a219449847f593d21fd242fc9e1107608844f2483b93c21fd6b5f89e4895727a4255477b93c212ae4f2821f2d7d0eee25583bb17c22f44359877a87770eec2e584ab07761f443bb84150fa633543a39853124a4a44bea8cba8eef1f4c65046b98e8e0d5a255d57309560eec3e98bda89570eec25585cb8fa63362255c5c309560fa43e987f50032307a255c7d10d6a105413585c30f1e1f4c3dd8cd5120616e42dd92dd0e121c4432f866709561344c028ca10b96175c65745cb9da2541c53244ab8e8e291c9088c2e877725041dd85cb09562f844a0877a895712ac35c83e507d2593c00c8c248d73171c3e8877719b912ae3e88415095606144b586b907ca0fa4b278019182d12ae3e884ab07ca0fa4b278019183112ae20a826b0f76240c25592111951172e1dd87d110be20ec5f78bf717ce30245ff85130e9615042e587290b1a221c1ab93e325d62e545e39827180120ee4a0883b10da5e1445f87e3125624544c7c51318ed2456c5a8be890db2ff45f88beb0bae144c63f8d2a90bf250442f8c97194e330428997d518ee22fa42fc26b1282105442f867d10da105465e8c9b1aa25652436c1852ed21bb448a485f882a322c6438c890a86282235cca45082a09ac4c786b919f920ee5f28a5117c50eee1dd873b8fa217f666e8585994e)) (q (ReplayFast.packedGroup 6 0x3e4a5b5cd7520be057c7cf4a5196d629448ce4be3860a41720cec19d1db2064c7dd419d833a064477a4bb7976e3b340c98fae976f06740c88eea931f263c5224bab975643bc23e90e4975711fc23d90e696d711fc5d5446f88de2dac5db488f935626cc4478032947728ec86c4bd78eb62cd25e2c1530145135e051815309ae2f142f78bc7ace6077a5e2c2c5178a028c3eb85ef0eb6051c8624bc589ae2f063e885c8976f43440b181671f9d2eae23d918297032e0402680471f212e063f696fd112e140cb31875789da3e4223cc47908fa45e226bc2c509ae1d5a528c47d2301147623f851d25f224423abc5c70fad135e52884d70f5a2e0226bc0a30ea617bc2f58fb11756135c2ce875302a623f42c392f303be1c6c06c82df0eae59225d5c0a31737051c5cc84ce94a3028c52887ad17331f9c2044b9582a62a0c0f04b818f4a593a59ac153260e4982528c0a30ea617bc0a384cf1506294257ec4ed220d2bde23f847b22b12a0e0a98427307d29462f78a47864a028a522ca8321ad28ee7fc9098946b3e8c80f81971dc528266af8e0893e3407c7b080112111272e7d981951f9126f684b8ff7032e3c8a4d1d3050e42014c4d58923840a248a4d0d5b3027252b4ad597aa915b02c4456498f931e06540cf8fb8931f41ec0cc8fcc92d73f045c04941a1263fac0c890ce92633d1c0c88f60828f04e409b94ad028d244623f85988eaf09c44d942c5814610ac0a98757058a07843e685f503f2160c464c71f05990b16b4c81530eae01fc03e9841058a1e0492748ad84e61a747498c810ce921b68b6856520a920f684e8ffd032e3c9a031c10900c653f2411c1971ff51fd69858fe28fe705d4b30477b8812103c96296dd0e3a0d1460247358d7a617a358c197202915162568c370d76151438d89b70ce911563a884548ca71d241ab40a3920e028a31bc6b517a117f6a6090071815164e96a8cba8993132460583f11845145e488939b25190fd628b83f507ee2e6a2c8c5610ad241422a2c04f00aa3f2a25cc93119bd0d463a392888527322c5d485fd1831099664d85131915028e11080a3256108f6c5e84b91979028e14982210146099411e91030f5a5c641a892b52d250d460fc81fb069229948fd8135004e0d44071841d03cd12e6c5a896a86930d242e885cd193108f611082932e32107411e964903c5127e865909103263c6a1e9d0d32ef23fba132c2210526028c88187ad0fa65c646538cb519822ed466c867f0f161aa4a4b92b3064235cc1328e4b22150d26c738c9a81470a4c11082fb01450d06b7f819503423bb217dc3ff2561028e11080a305250b361d483a32bb2264a11ec1e123f64312051c4b90fa61f44b8c8653083a4ad405e823d06420d2424f834111be0b341e9878b05f6304c6448c8f19260fcc2a280a286831e2c6128c97176a33646b983f30681127e60c8cbb1752322c1f992d5014e3c5c3d68f1a87a732bc36c8c9085f70bfc3c580a71ab63c7417d85cd07e6305a1a4cbe117b62f4c5ea8a3b179d0b365da8ba70db22e8a149c2912d321fd2148c7f504421fcc149841d2202502c9b382cd0a5a0d241488cdf26c232cc5d98cbf19a232545ef85cd0a8a17fc345849b04ce49649b142919f6264643ca8290859b337c3eb8cb3083a440465f85cd19ae1a9ca058bb31426646400c87950eaa4774a6d83b704664914c5a86d90ef633444948c95270e2f7c9a6884704ce117416680c123110d2604c91168683029c6ad82fb814e126c39a42938fe61fd41108795323220f41a085930a5a3ec414882210fea64644a081ad146e1074a05910105262f7424f8bd28527164434483f90d6a099c1498349275e3224656891b0bfe2752149c59104ce1a241fc8347119227ac65e89ef115a322c48d8919014e2104463829305fa0bec1e940998d7659249ad80988b2720f420e940b047a1074a0591010b220fe42c993af122646d431b8bdb316a2f4a31bc3f9275e244c8da891b119e1ad490289f3195d164e20e9101119232ec65e874f219a32e22c8cbb117523dac5d3434184421fd43f9883d32321e541a0852d1f621644148c27906a20374148823f24ee27722c8c2210fea1fcc41e8341107a1074a05910132322ed466e8cc117c21a2413387251422246c4a08cd3192e14be2ff86b113a90f4e3a5872507a61d8c2c88592847b09e41a8926505221b0c11e823f104618dc297899b257d0d0620e940b083a32d466c8bb519ba19ec1fc874b0f46246c46d886d17c20d04669486d87f219ec3d1891b119e27ca41ec019083a1e541db99190eaa491419b931323ba20f43bdc0dd134e1dec21e8dce907b1074a0594db10da619491643498b9a3dac96383f91761028e17f86ab0cfe1cac3a595390d9e23bc476976f107a0d240514989806211b24a0c6bb26b6445c94e964892630fdc61249158d522cd2483cfe704411fd61108fe70fe9239ea208c1e91b30fe45d4486d883a2146bf68a408a6b14d434884de90771a1c5d147f590761fd466f8cb3328e32923fac83b04421fcc3fa8ca7196a4cac3f1891d2e6a52745da47f5907608843f9973510a22e9464c83f90fe9214624e8f7d0d660fe49ec8ba69077088441d8cbf1426271a41dc2211076330450d89c6907708843f9833710762144464886d07ca0fe45d489891379232665489e9138d) (q (ReplayFast.packedGroup 6 0x39b470a4b99845a61441cf4b3787da0fe459b4b3580e201bc2b54afd80fe02fa54dc33515360e7a56ec1830302311254dd7c306f911e623f8478948f064c78946b19e721ac48594341868242324f8ce93056a3204931822e8f5f0cf4c5487af2589272eaf58d591c12068c6cb49a3ab5a384a011c0290046009c13a89dc92f306145a04969860a18d405c862500565d3a14cc6d5053124c64988f6c8147028c87a494195ba093c724824b03224212307c9690c1e25e2491c75b074911ae911846a914f366c70281911bc51fd6b0b8e1a8da726941f1469b92460902347c5c70d365d32257c0d9095d186e4e5894086e347eca568139010620f20cec19d0c350b5e4538e8a821b2a0caf940d39f4a064481140a383263ce2008c0010022028c4f8817b0faa4b62051c00100221b7c37380a30d1e034c08685f502a61d6c3f3893517ae16042c181db084e1c7c9828253307a0dc43e981f90812360c16b84e3040a5a9a1b8c011021a094c2fa80a302a61d6c2c18717058a160402a87e703d2000436f86e70daa06b41b8971b0f6212d451184c908e65fc47c4916715fa426a069c68f01461d6c5cc80a30eb6000406986d28d1f17bc00080110dbe1b54051868f0fce2a6c0a989350eb6018c38b85e70b05018e08480628d1f028c3ad814680c7018cb8d401181461d6c0a9800113e2004434785f502f6160c38f92ab04aa1f541df468f814627c4008860b8eb617d459a401193e2028c3ad81530002076c00885f529d61f542fb95d91735004605180010fce182c00844678416605a008c0a3000227c434781db0fce1d6c0a98467035a1f4c0a385f50bee07e40fd84c90fea160452380111346021412b8b9bab8a61024d1cd8318751a3e0ed8153134653ac2fa88fd0b021f542fb854b2bb21a3a4d1c7e70c16041c21381db0eb6054c2fa85f711fa160416287170e3e1c6c2a59305134600a46f082412b8a0214235417f82fe5ce25ccc1470acd27c605187e7000227c4305c7d30811034e3f38409080a02c407682a10c16054c5ca81df2336034c2f049f181461d6c23386d3828e0962347d5c508d5182e347878f0c150ec612783b08c171b4c085860a937b160c162871f1361243e3a98146919b451484a819b1e41119e00080a308ce1f4c411c8230b9120f64878580802326f441e87f51e3e233400889f1032e3b0c7718b6b89da44b2008cfa31fbe3d1c0088fe29397272c0cf973688cf000405187d30bde119c3ad8b9a88cf179c2f7800101461a440a9875b11fa2e540ef8581028e1c5c38d8d4d08ce026254dd0c521052a0e17698f12c91291e07780fd1f0d23360b188cc935f3c648478193219123c6ade82b082d305a45b548cd82ba3e8a447d1fb03bd000600080a3031e000405188238bce5aba159cbb71df9013615082b30ce9000602695d500011ede6c38cd48bfb3ec47b7850689af160402a89ae88cf119c06c82df04e2223a162c7030e12160a000c001009a135c051855f058a1d743e885fd0fce13222fec5f50bee07a48b38ffb22d65fc40b285fd115e24422fec1ad261a202c478905303ae426c7c4848381e213b471b42c5800201340fd85f509ae0b1405187d70fce23f4384964f19ca02fc2fe839d9e4a208c84d430ba0321edc8d2400181460c2c00042ab89c626641554001809a17d40518bc50b0201540008465144623f42a582c50fae1e9c26b839d29d623321cec04d0bea028c2c0805508ca288c3ad88fd0e3e152c26b83a517c609441ce4001800201345e280a303f217d447e854b0b020b143eb87a709ae120ca7595d9077e233612d839d873a0b3227cd199201e155c8be42cda036469c2ab9186800301340fd8bc501461d6c0fc85f511fa1c7c166842703b610443f38581058a1f5c3d383ab074a08cc7a88be33082490c2398d43075601342fa80a30b02117416285f709ae06b446691370002061465c84f9198123366248c5109f3237c94f874d1a45000685790251eca42dc07e804900ea13b400044e19f32469a241d24322910c2e3e88b98809b013426b80a30be2120c6f7825923f6051ca6281e103be160438696492ce613e418582eb29c5120e02685f10146135c16288cd23f6051ca6281e103be16043868753020a120c27e87d7153613e4185853d0f5613841758dbe919b013405184d70ace2334b3985271729233696480a2904b01943c1cdad0aae3aba2b8c2a7119a415cc9243d3a1c2064c795438388fe11dc8c8404d89ae17e4a56804d0acd0b4e2ba8570809b028c26b85f90b3a52b4162804d04b21f0c15380b70fae0c840768e750d36592425482d303c5013605184d70bf21674a568beb0f1e09643d3804d07a61e0c92781530eb60c94541893f04b6077c1c180ab1dd23894390404d809a028c26b85f9295a383407d8beb04b21eac769878f035a059c0fa88251106054c3f38325150624fc0ef8405015659cc15084b505be2fa2278cbe509e101365f5878f0146135c2fc859d295a291c12c87a70f560134927878302a62a0c49f825b03be3ba40558e252cdd013605185f9295a3b4c12c878f02a6077cb24967301620a841568a8305be01325f5c0a309ae17e42ce82c50fad2fa6b318be7a0160644855404d9c1a5bcc07e83d3049e12d45f38fd121da058c026847709d25bf25f3c03700723f0a5f2c4e909da) (ReplayFast.packedGroup 6 0x2ee4064871b0e1e160c23a830d0126198c32d810d010a390475a95f30fae078414886e905ce0e02042c4b50e361c3c2c18475061a0de41fd80650076198c38e87150c061c1c27293a52d364e1404283c508f21f74b7e8dff1016383c6e68e9d1b820ff2086c71b0e1e160c301878281931c6c387871d0e0e1cfc3d140698cda1c7403494ab054e103c24288e107120df2034c70f0e361c7438380c911c21cfc2e484b50e3a0e9c1fd86630cda196c75583e30822043436386e90f9e0ddc0f78283055a0c34034907703ba587c27293a505821174a5f89fd061a0de4032803b0fd24bdc1848e6480d31c74383871b0e1e1cfc1bc83a707f6019401d8e7323ee342c6be857f00d2058444d8a590a461882086c66d0e3a0f8c049841f0fad0326049870f0cc619ac38d866d0e3a180432d87070e7e23841c688050dd21f3cb2c81ef090e0e242bf850507c62a0c08681e309ba03240fb864916c22d9c7b58b5e900b024c38786630fae0e243e447e980ca00ec3f496fd100a383c6d489451be1238638e871b0e1e180c093858301561e0e0ef85fb1ce611c408b8b3e8433097c7234093812617dc03284410f0617bc049410ba5be2afa049c0930be225042ce810b0f9a3bc4335871b0b7a0862118c6010c0a0ab4118478389b21e0a118c36f04610586032803b1c2e394496d816111c125062f3809291c3059c6ce48b7819229ea412caef0bae2b823c1c10b0b4918ce4d48a048b4b019430095d0892319b438e865b06fe0adc6a743798122383c07e8e048433296475c409381260de410c86330bd61e0c2484379812617ac41240938432024c2d2810b0fa20de2438c11714f90de638e8379041e1dee3008ac532422af22d2c5a50faa1c3c38a870713411696049871d043218cc085857186f639ea10cc77f04325facad9456d8b8257b226ec0650882368210cc77f00ca05a662b8eb2812705a426e86331ac2024c2b68218861b0c346f2824b1c4115b632d8065088219ac2d244dd977205a223acdc70ef5024e0b487cd0faa1f445dc809287031c6c33585bf07f6019401d870f0cc6180c02f858308f25a6c3f78505102229641c040938c661c3c3838571021611d438d866b0b7e1c3c3318601001a352c2bf8505292e29642048e171cc239441a3809288eb53746a443fb80ca11ec23e8e9c874f0feca824169904a05a403284410cd6196c3ea870f0e0e15c42d241698bf21c6c03284410e1e19ac38e865b0e0e05a426e856c82d31f4438e81691d5664640b487d10e3a3aac33683e30c660ddc156871d1d5611bc3ae8065088219ac38d841b0b7e352cb0f8bc1074e39cc6948d7d096a342c23a41698efe5fac3e8840932321f44204866d0e3a0f8c3e884090efe1c6c33585bf178212d4032844110e21d741c3949707122facaf384792c3e017c0b48055116d229e20c8a768f07097410cd4dd04310e9e5f2830c8433017c03286031d5e384c6fb8e2b1cba374c23e824d074e04640d788111f6a58fc2af969b1d2d042e10c85f50432042c2f395a4843308642fb8783021656923c1c5eb0433086408580650e1e19ac38d87830b7a17e4a6e87d10f9a05d42c1829103de07f47578d6b1d723a8c6e98df7020211f414384b7038e441c6c548538c0639cc23880c919311e0e0328441021619ac32d85a589ba1c3c38d871d0e0e15b639f8bc08703385c4708dfa861b379471e4219821608644d185f5104a08662f7856d02170194220866b043216943c18133004e0c3408581070be62a1a085c30d043216943c18133004e180c2ce994f021617c473a410b9d725374331866b2ce602e428781df0bf6042c278838116bd1e8e26980b10b911e0e1868dcb0bea0862186c5e70431032606482871b1d08660328441043217bc2fb84d91d921e0a146c5571b59086638d870f0eba019410c830d0bf253742c1828d022e0d847578df71ba611f408c8284861b1f5442986331a8a56742f582190f9a07bc3e8870f0cc619ac38d87150c02180c38394dd13420c342c197352d360a4428281171d6a17ec5bb8b7316be2dbc5b88d570d021e8c5c48c6a90a708643ea87070e1e1c541db89a08ef738440af8db888f3012c0248dbc8433372c3ea870f0e0e2fa42b888a70e36019422087cd0fa21c7439f875d0c0a17ac5e084b508f21e1443889410432214c3bd8e1a90a70ab4429477b8fa218143bd825504822904428d49708111dee1fd8091096a01943e8875d0076180c3bd96491ce635f4238855f17de5f847588e9d09da36223bdc0550cc619ac38a8997071221443bd421980ca110438786630cd61c6cadd857f0432141404883fb05223ad445b49418496570471644798e3a1c1c38d870f0e7e2f0425a85eb0faa2fa42b888a70fa21d74331866b0cda1c5430086030efe56bc755846f07c60ddc4cb82ad128211e4685969b001a13942af8bef1c22383c07e8b8097df02445c08df3032236aa5c0c06500765f8428e804b1c6911e603284410cc619acadd8505012259b41cb8d7d08eb22dc23c84751d2922de032803b116e2e0474e48b780ca00ec03488b70aae36c4a2a8da486ef1c74300860506ee3de25f5c6630cd61c542078389132d2fa686395f91bba06646cb4be58496091c70e4a099abe2824b028d58978b37dc6b581971b592ede00881fc804b009403681329737)))) (q (q (ReplayFast.packedGroup 6 0x31404b84ce86130c242898b3c818b00ec3b487730b9203141678123936a0cec20440c5812e1f340918ac700760f943bf85c90f260f2c205840920fa50b419d837d018a303c157829d0a9e15442da8675006615e424884bd1f1a131e2ee85db15b512f646a82e929b51246175842e87970f144e1841102d224940f787df07965cd442f812487970f2c5848731154505a63df92670e9e29f42ee8ada8247025c3e6877f1c8a1d742e4849108161024a168123192e337c65381691dba0cec2ec886b1a49048e04b85c90eba39143bf87cd09221024205846f1dba06746bf8e83067611fc1be82a31bda200c12784bd0bb617745138122897b2cfc2eb8b3c89230f941e08edd1afe12441ed8c970a26329a248c46f1dba06746bf8e8313862d9423f84110d4e12442ed85dd19c233fc513851902461cbc1278ba0892311d423ccb690a262d6a23ac6a708fe19ec308891b1226233c8da80bb24ce03f4127874f12c6048a238cb03078a2abc1e584478f721d3c55c43cb924a1f7ca928124878b1a9c3598ae0812f172404b865f0cee0f143bf83cb13ae1dfc3e696730b7e46fc0f1871f05220dec20884271d190f2e01d865f0cb21e4c02686a1081e184c19d837c878b025c2e487730ed20f141e543fd96960fee1fb8b26879700ecb3992770cbe1e4c2df89d70a920f2c2fd967b00f602fc34c959a8797032452b8a77131e24c42768b3c878b00ec3bf865f0cb21e4c02685bf0d42103c38f861306f907be49287df0f3a04960f78ad6818b049453c4097807617243c98097096616d44e88c0e812f172406296af012d0ea653483a795260de620a8aa88463104453440978f9a0314b3985c903c616fc2a780970c5a109c36241ef87522c2208ecac915962884568409780761e4cc028097143e19d2062c5c9237e172408e9673018a0de42e481170f9a1dfc35185bf13ae1c7c1bd81ef074e13245578b0301221d341d48231310a105c55543a98cfa24a449288cf0fbe1b349e98dc8874f02841d38cdf194e1a1c94d84991236222c25e851319b10e9e52b83818bb60dde2ee8c988463652494f87c119f107be64b8dd703de24943ef8231099227d456b40c58b921dcc08e81170f9a59cc06286252cae0ddc1bcc5070c5a10f42df43778d4659cc2e486c513ae03241848a57169651d448d88db119e2d345b2867d069210443da82ed0d9a08cc289862916c50d26397984f060e1d3c5b840c58b92047408b96730b7e0314186c54f0c5903163bf846f0f9a1da43b996730eba1e4c2df89d70e3e03241bd860f061204944c7861b126228ec57b80f10076011cacd8bbb0d8a59ec05c82c10052022406287fd11621fb42cc8243049a295c2b1822f20790c2664b8b51169e175c52b411780761e4cc028097022e5a9c4ca411d8ee617242df871f1a3e17242df854f2ce618b408e42b796ca30e468895fb16110a3664b81ef124a1f7c118d475192907beca487c119c104762e4877f0b7e1c7c7558793023a1f34a4b86c482d3337c6038b8282c3325c5a88b5316ae2d6c3a78733309d04965408a89150a330c53d411d80760134c02411780760ac4c02401382b6004a088c7950a89043628884e082131b9408840b1836a1db2055c1531f89024e38881248123132455f40138372004a042c5c7145901a60af83ca80cb1a24263405f882e23da01dc05f1d7a017c032844100d2024426c803a80d317d4034403b8126180431a86c700be0194757847d010a35ac0488ea3096e03dc2918897112a4c2401d9689011a37da01dc05f010a35ac0328eaf08fa01a401d80ab29ee575408e8df71ba6066cb118e6b17720dbc72e824d1c5502ae02f8bc4812317dc034408580ca017c75780691d920a32034c0690be2017c0348e131d7a019402f8ea308f60244049803b0c02111c31a84931c9a1b1c3e796590ad607bc72e824304ae3ae40b38e3900961f642ee92f680d301a43e781ef00be19ac38d80850a5a16f475c91350691021602f85f880d3024c30086351d7a017e2f5866300be013c33580550a1e1c6c3878cf101262cd402885e7022e2214514405f8bd6179c2f780690b8e02143e987ad0156537402f80930c0218d45048eb31c363afc6ed8dff0ac65a02055c9cb0b4902162e185c70162024c03284410e3a196c30287a32e1e02fc03f807d0ad651343d692b917d2124473840698bde021405594dd00d103266ab8a7680d302ac034810d02c224d408486010c0a531c049884d0e361c3c2c18065088219b438e860304be631c24a80c908e2230473983a9040e59ca0b0c069021a19b432d82b7041e1dec336871b0e1e160c38e83e104421c74383871b0e1e1cfc3fa871b0e1e160c04986630cd6180430186352d361f3c282811703de3ad4429410d8e361c3c2c1871d0e0e1cfc33683e10c0659246bb8e7303be11c408b8b1514fa2db45998b37030a379a055c06901261c74300860501562fa408694c706fe601c6cc410d97d2019408681690e3a15c2086c06502d20e3438e87070e361c3c39f80930cc619ac33686010c6a596424387cf071215fc28281ef05de57cc52c81e31fb622da064c0930e1e198c3eb95e524b502ae034870f0e361c743018be9024e02ac6bb85831ce6077c238887080d301a4042cd550cd61c6c2df85c880d301a4042924729ba0432042d4dd0462) (q (ReplayFast.packedGroup 6 0x5fac2e480632fe6152402185bf0ce612c4259896b0812048c20789c3051b05441cb8033041a034e15682d680c7010cbf580430f9a034c66c85c905660a44031803b0f2630dca8a81710bf6540476e84cf31e60f6a031c04301a60acc01d87cd05222d942e487931dba59cc2fd81b302e20e5c2089515327e16fc391865f0cce601403191af31c210bc81a88df13ae24941f287df051a4e7415b42b38f9a0a445a3411d8aae06a2069c11d01a6010c3e682910b9200ec3c98c37052f545412bc1710e09047602187cd05222d34bf58b4b0b920feca3a8913236a1a9c4b584091386104451b926681a7010cbf580430b92034c08e8125881225aa08ec7cd14a217244eb89c3081e0f946b78cef023a325c66f8ca70c221264289891b217e1dda08ec03b08220f943e682910eba17243c99497023a1c140b8839711aa54542df91af007e396412b8edd0f86216c694812484af17749b64125a1fa4c648a8411d8e5e0e044c340d38f9a0a445a6811d01a60fec20483091489034e3e68b4d13ae270c20783e5082235bc67780d2823b2da45958b7708f204b42eb901081a71a9c397853b0e9e2cfa04fca7b14e629f45448a8b24f6497c41440438b92010c04f811d01a636ea08ed4dd0b02121c41e40d38086027c2e4811d024a034c31a942d04ae12b4ca98be3007653743c9833b186e1c4453a83a484af095c0f7800284af172409294dd04ae102c1f78117052e06ee80e81b50376407a14bc3052eb20c841a0425780760cec00c94dd0f264b04b93973513ae0c843e283e506d601ec07285fb060a38c44d7846f08f23654355830c824b0a5c09c411d813e1f5a08bd09d2fe2064c79340d389a650b4820977d0ad9027e01d804329ba17243c997f3022e027c3b987690f9a5eac1b58291158e2f1c4e3812501a65e94a4c97a5095a1da43c982bd0676036415983a5132a095c10290da81a70f1408e80d2824b10440f0411d878a249409287df281e2af4a16811d07de4a6a058cf8d01623da47149020813f00ec2e4879300861dcc3b4836b00f60204bd587cd022e5374bf982e1095a0d2404f43419c620d021a4c337057a1da4a4b962b07490b8601d8043069217243c987730ed20dacbd587cd0676303c2da809f86761e4c08b94dd2ada0e9421782e7047e0b844ca959b013e50b42694349807617243c987730ed20dac03d97ab0f9a045ca6e97f3066e270c20889d707ca525c1d280e5046617ec5a68873170e0d245c2411780761dc453a40438b92010c08b96af0a1d053e259814f2e05143e0f782211b7513ce5588415152d045e2e481170a9216fc25891d70eb65a84aa744e1a4e25dea25ec4cf095f59cc0d9446f96b2144c5b343b18e8e48621d0c74f17e50c3658f8b1d0a122c8a182ccd516e62e2c2848b5685eb1d1c3a78b74857b0c3461b42b183823da20d9c2b1036607340e081d51ebd06ce15881b3210207247ba42b185620af45279078857b06d40df8f62856306cc8714117808636ec02187d70b920af417a803b0f261d6419a903b06fe16d426781170f8e260c049411780761e4c08b82b11cf10bd615e804303de102ca168634857b010c0f78409099e0af418280be857b1f5cbac87590b92102426782f5057a1c2438f85b5076219643e3896913f20e821d8c409099e1d6415e85510e125d64b398793235a23c4208942b2efa3a6c2fd882c857b00ec3c985bf0cbe19cc25884b3205a0af44e990410c2e1c8217ad5d9277907be7f387d6812f2d242c68b3e8087172402196af012d034e933929f0e9e2bb204bc0430f9a0a44563809701a617244eb87cd05222b1c1bc841103c62a4c06b877f097a27442da887b047e2652069c5c913ae1dfc17a8a690efe0bd44eb84bd0e3e109c248887b012203161198872812f172402180972d5e1f343bf85c905222b1c4e3840b081241f4a1683b10e9e031425684af1329031601d877f20fa102420583e50b921e4c0628411066a303c1be854f0aa216d4743803303c6035c36240c5878a499c092872f03dd010e2e480c523ae172406284ad0f9a1dfc3c980d3158e010c4eb8c3705ea11bc23aca77082e2aa2237c71f056614143618a6887632b2c5798c0715d5033e064819c808700ec04b87cd01a6172406284ad0efe1e4c1d8840b081241f44ca8c37024615e402180cf06fa28f4217832709e6095c04943b187ca1f3456385c9138610440ce83b1292e2a4a1d8c46f124a0ec43ef8ad70c222b4a237c6b50f822ae21d8c9250fbe4a6c56242b38ed21dcc287425793f214a20ceca7d15122a143a7872f309d034e06280971c8a133c2e487cd0efe1e4c27083c1138611d476e8d7f136a325c1ed8519169a00ec6bf819d08fe1dfc741846f0ed21dcc3ae949701a659ec1cb94990566200c025933481a73a0c0ce8edd08de1d741d285fb04ae58441d885610ac64e0c069850f890e4e12270c4ad20fa30dc4ca8043085e378404944758efe11bc4e18c37033a26d42a783c11dba0f6c2088e831afe0f943ae84750bb60ec413096110c590ec66bf847f0b3222d443083b1100511d623a8b4a818b172406285490979137601d967889233fd48a9855722a911c623184c8879700ecc5440c5818a1f341e58ac709224eb426e80c9098e11c226eca5709b329dc2ed8ab8897b00ec3c98609181d12464eb85c88797) (ReplayFast.packedGroup 6 0xf944eb81bd08f10dde658874f1946324c66d8117b2666212033c00107f6010c020849100ce0ef41bb8117292e125465943bd8bb60ef4b3981170366106c25e43bd8bb60ef225ec5db092a32945ef858d306912563788637092912463498ca719be325c66e8725273a126448d8cb50bb212441f284b9160650b413997211995124666f81172e6a12421dec5c91dba045cb9a81228083010c1fd8041169a0bcc1d4cb3d16962cfc37c8b488083010c1fd85c9077a117c02083a888bf0f944eb83ee8083010403343bdace602f405f85fb004e01ec0aa4041877a17746958edd0de2249c094804119650ea66538cdd196a0ea42ec81bd8b1a59cc0de90f687530ea466e43bd974a321c64c80a70383176c0e043a9994e325c5da8cb50b1a029c2ec8f3a80cf328c6588c9319b61774359874f13cd010e01d80010b921e4c7f2803b07f6019c00085c90ebe59cc3c98c370e2215441d4840b099e537409b8a75008648d21d4c03b0d7612b43c989b70cea1a345a58b3b167e2d245fa8b4285e72c4c1fc8b4a8383163479d4067807600041fd85c90f263f9461b875f2ce60bdc03381c108160fbc120c45f0481070601d86bb095a1e4c4db89d70cea0f9434686d705e6176c65887470bb607046448ba71956029c0da83a885e708bc76e406788ba337c64b8cdd0e4a0ef49ce8919115615442a7845d05e606d40e3806702aa020c23642f3897a33720e0c03b0bb632245d38cb328ea029c48d8913123a222c8da881d2a5e069c5e981c10dc2499c346864d05e632aa1deccdd0e4a4e7448e881d123222ac5da8cb5097a029c3a585410b1a15bc1fc83bc897b343465a44af97c2143462844958ede1bc43438c868923325c65a8c25025a449c94d42e59a66173c6a04117822e59cc0d985fb085e0e5c35e9900822f1a4c76e811702da1af417244799dba16ac0b682e5885e3e3208bc03b1dba045c0b684090bf63e341b78827085e0b9415c43a18f7a51dca4783a088df2ddc2e68b7c88cf0bd43de445999ea176c5b0444387e2110a1fdc7d500010ee6b39940d247a620a1d4c44b1e090e3624d867b0f0e6324506943712350d563a491230c550d26443833a86831a9c684861086771d24118430da49a300a184c5d505b90c169ee973285c3060c53542b7968e17540c186ef051b4b7c66642418376045a033cee1206612dc818406395762ad436c8ab880b71f34148404d809a2bd42e78afa809b17542ed8ae880871c4438f842f05ce0e9201ec5d51a39000601e804d00021f5c215977280030004026804329ba0af201ec0011582000401e87cd158d00f6021804d0b92000401e97eb027204dcbb9888f00f6009c2a88c3700cd00f63d985c929ba5fcca6e97eb026e154415b4001809a00f4000806319aa537409485c919b2116466b805b12322284bb38cae8247537409c813700f6009c2a88c3701c217ea000c03b007a172409181ef0002118c11042318d4a189a091c03b009a17240918043009a08c41178b4a846300f4021804d025208bc5a4952512322284bb38b3e845f53743824161ad5e0a42091c46306e1018e3d987d680b74f4c648403d8086013401e97eb29ba00443e68705169900f602680432fd61724a6e97f30f660a4409c81372b66020403d802f005a009c08f8551186e02e407085fb0b7e0ff432f86730cce359c1178d6705221d541d28a63007a090420882b926e605842058ea6809b01345608063009a048c5618ac50076549448c88c70fae17242318fe7156a2ae49e096f5157a0eac02d4123809a2b04031804d15863a8439487d70b921d64bac8fe708122ad45628a9915523a34549939d07d620cc208891b14ae29dcb2188db119e5abc55f85e9122a2ada049c58d202d013603185c90246018c026804304621f5c5a3828d007617243c98463066a18fc3ac9759235a3f9c2a880932c86196425e81b3030e5884205950108ce0902146cb470fae107c16b83352ce617ec1c48eab015d08c600887d7168e08c42578fe7210508c63eb841f0249013603185c9009a048e0f796af0441027e0968c20809b010c031803b0b921f5c026845908c6048a026c7d71fce0134205896a809b17243eb8fe7009a1f5c3ac87c90cce590cbac85bf0e121c7c049958f130633bc4b583e508120df41d5838d0e0a2d2c52f86111236246446788c70d9a11bc2f4965e809b17243eb8fe70f8e00ec3c9896b081218fc2da804d05ad024662489211641018e0318ac100861f340318ac70b921e4cbf5809f0a922874bf988fd08ba0a343918739060a0c241f2823107ca0b841aa83072d5a0242184cab5158a33cc55e430588ba10441708307157d0b86a5f8b06813f010c03187cd158e027c2e4423188ea229c5e5414db1ba2ab204fd7eb05c2027c0a697fd04620c14a8a83b907525e94068898b09290c1601d87930b7e182425884b32af200cc43d823f075108c6bf58230813f00ecbf5879302e25454bee8c370b7e027c32f8667060a270c43d81b308ea102459c950119020fbc24843058d4e10440b489250fbe54945728af314422c1a170d7eb057a0784118d7fd084e08c215ec70514ed0ade01d87550f2630dc2df8609013e12ccabc85fb2ada0e9417380e685670fc4625428d80763fca091c03b0a9216fc3048673096212cc4b58409081e0a343d740638086))) (q (ReplayFast.packedGroup 6 0x474654872f197a1d1c2c6955d281e527ca208cb707ca110c46c968f1831047608e81251ed62cfa092cc7d16e904760218c7d1961020e1488b4d196a337c66e872f022e244c95d8cc10b9e020a08bca11293e2ed458197350971033e3a398cc817f00042e087d5019e337c65f8cd7052202fa067c7d50522033c08b8cbb16820b9433d8ca932821cbca094117856e042ca928913236a62d459f410b83060c22067c291169a336433d8cb51982060c186950a817f2d2c0c190091965027e01d87953111020e0c1945c8083060c596400180021104020809f0b925a2cbdf8ac50f9e1f3456180832a162464450894d1571027e00085c92d1606cc00080410b92027c563968b088202fc06782f702162bcc5868ae5089a2532085c10b124e249445087df27a62b2c4a68ad48217047455c40cf819e2bcc586894d114a243490840cf8762020ca85891b1232244c44588a1236a042c08b80cf104a04944a6927b15c5045e1d884ad2f4a1414351926709e6253455684151529042e48991b51236222c1d88117019e05540a6810b082e29f208bc4ad0a0a1a8c3618a7124cd033e1e281170f7102fe00080410b92027c56384410faa033c56280bf1236244c44591b5029e0f142238825156a205c55b4155878a1efc93388250e9e04920a7d7a5157e0e9c94f40cf80761f542e48ac70f26110423a814f019e30dcbaa8296829f0f140b481179252249444587df017e2b5c5728817161102fe041950a813f00ec000968b0b92095c2e489c7017e045c02083b10002110404f8af3161a2a242c6894d0bb643dc44e91b511321ef40dc9448813f010404f8116824b2b2c40b8ada822f00ec05f80012d161724020844115b2045c12b8af4822f2c3c3948b1130da253205fc7d500020104563968b0b9228744e3803b0b921e4c05f97552a2a275c4e1817107ca1044382819c810719ec3438ad2808301042e480010772114c03f848d1fce020c08b81550249045e2058d7a810717241dc845301061e443ac803b031a0b3a020c5c902c2010205cc3db25bd010608b80012d16172402080b90fae355c5a682f703660ea208bc0012d161724020811700220a440f792ad0b025c2c1dc868d029d045e000968b0b92010405c81ab169a1f5c17b8116835700ec12b41a9830a084a091d2b9099d010600085c90082048c0aa8409059e0ee4229848d12d5055621b970a8247102c09182cf0772133c57e84528247102c9d6803b00321e4c0d440d385e65cd41fe4041800201041399735059e02fc38f96412eaa0f840698834817f00ec2e48d072e1501062e487930002048c38494032eaa010403f80bf05ad048e2e48123081e275a091c03b0f26413205cc03b000206b40d585c92e161a341dc845300fe020c24682412ea2048c16b9673017240b42fd80270b7e15240aa42418772117c05f8241081e187c1b782d6877300ac01884b113290b962ed8ca8859f04dc09c802f059d00f601e82e486ef34f42e78d2c835706ac3eb41b38eb6553a0d5c00100761724b458a1d0f2606b4b858739035600ec3c981ad186e16fc91f807f26ea17ecb3c81b2859f020c2294257a92a62a20d5c7112eaa095c3c241a9a09a010601d87112eaa29d43c2400180821f3c00041a795ba04464bc8b2e8083000402085c902221f545638ac5156a1cbc9e9891b1232236c4638ac3034e2afa088c5c9008200045638ac50faa027c0888ab515724f4c48991b5023b49ec55b4111af4a2ad41d88ac315724f4c48991b517ea2a4c55e98530d1a04441bc410b8bb649ec53d409f89b22ad49e98913236a042a033cacd0baa29e2020c04110460a42020c00107f6010404f85c900ce047466f803b08e200ec1f28463239a0dc48008c2317be48840968ca507721774c3d411d8076152408e847100760fdc1f281a908c647346098bc327a6106492f84e6835300ec1fb84631841047601d84b925962c0a04fc09f1696172404f804107f6000408e8b48834f1ab42a4875b12fd0476a4f8913236a246c46d8b4d0e8e047459e86b324ce00ec2088b3b167a1acc5a285ff034e2cbc49098c108c62c6c58984090e69069e20889c2823b1d1c17b8b4508ba23a2052d02f05dd027e02083fb0352172404f8cdb192a1d1c8eb8ca5014a17743598499310a24a449288911036047487b90eb21e612dc2ab81aa823b06440d884f708ba1604a6e8edd2ce63d2a052ccdb0e8e32942ee9885124a206c85890a9216a12dc08e409f808217240d483fb28ea244c8da809f0302475c0528747310a31044e18411253e327a052cc4d1946270c2089948813f00ec00083fb00821724a3a891d103a244c8da8919118e06a404f87470e4a54bcc4282cf175606940d380a5025a118c60940a5806e1b1c05380a523ae277c5e88ba50256652c18a9072859f1d1cc4282cf23ae327a04fc03b28ea247440e8913236a0ddc0d28463013d0dde66782cfb0fe4a7a021c5d5008506a61fd80410b92337c64b803b0a92118c3ad81470b0605440d481810b7e182462884b109660b3c4eb87af081e00cc3a183970fed06a6612812d2536247440e81a9014235fc25b8fb6837b501494d40438e8e1c948e3928080830fec2e4804300822d3408bc3a900cf0f944eb80c880830104021800107f6124403383770e8e06f464c8c89022e32ca0dec5c90bb6) (q (ReplayFast.packedGroup 6 0x8c41a48019066a23741d5857d0fca50ec49140918826336c394854303064204a2e88bd118622849728a3128665224a368bb318460f940cf832b2f023efc31a822e81073f9c01e4043807a000402180830306027c3e797590a86251c04888d712264aec8fa97330b5a03543228e0b2d0a1174208811b189a0cec625409f81061f3c04f40d597a2285c620409f83065d640488913257647d46018bd3142e310a048d525056651d2041c7cf0122174c04140918eb2107c3e79643067a060c6518ca1193e1c944a389050239020e397818330e651743f1891d288263240b840438f9a00f600085c1008632fc01d80910086020c01e8001013e336c5a587470a8600443eb87e70eb623f41928427066a313c38b841117be0614a9d906f194a0f94740919b040e290c9149810812300042e08091008632fa048c043010600f4000809101b604c4492929101a904c66528b4b0ba204c495b40db812200ec3a98b4b00225c4c47e81530b0e0cd41db97eb0e2e15341d28465030e3784912820b05be077a06ad85d1949027e0218083012317540c198450baa5ad2021c083007a00042e0809f0122010c39780d502aa1e7448991b5197a1d1c06d81b28263104419240dbb10a326a06ac0010b82020c04f8043007a024406a80da824b054426b40db8b8205a206accbd1936177437883f711b25cd460c4043807a020c04f80910086035409280db0e8e50046208921064a109c5e841259aae3df459e40db994645a462640d5808603543f380db124a1f7ca20949f164e5cd417940db8e8e657459e40d580861f9c5a44091813e020c01e80010b821f5c0488cbd024a0554a4f8913236a06cc14781e508ca3dfc35d935b0d22128ca97813101aa036c3ad82770296054418b808700663e0c12e96be826307dc5fc412582d206b40924091813e00f43eb808300020244493892511421f7ca07944102621c94a4f83e507e2050460583ef188e3aa43719444828300ec35d869109461e5494e86750132212c2a18947088206642ae4131812224a446d80430fae079422e8f7f26b62d2400880d91372333cc408233029a0c92048c7d71efe4d6c0988141008607942328f7f0d764d6c34884a30eb6024413b80d501b6052c0a8831700663e0c52e96be81230244996929e826300ec0f284651efe1aec34884a30f2a4a7433a96c9013209f413f884b00660d1409280110a6204c20a0c0112e2603644dc875b064a23f40a989b3040e0a04c0741318032272409886310282021a021c1830baa010c3779396818b03f4515409f810600f400085c10faa027c0a7818d018a06ce6228b41124206ac5ea40c58faa027c0c685d10faa03146258b4719422484b898bda818b06cc0628325084e31244908bd8818b00441928153076e0cd420880c5124506ce33d9525165e244c0c2811b0a864aec2d887b5168a194478081611ca906360b4818d0fce2d1a0c6c18d0fce54941fe819d82c22d120c6d3670c221f9c48991b512321cbc2a18b450bfe1d3494f88f908220cac9628161922646d448d88db02c1053e00085c1007a020c3ea809f029e06340aa819d16f631e44908bfb0357109c192419d868210441928b40831b0634159879f0519063616e818519f6501a0a7c0010b8200f404187d5013e053c0b4c7e71681053e00085c1007a020c3ea809f029e05a41fc83f702e32ebcb9a8c1e82d31e7c96f87e71709053e3a982dd029e0f940ca81992ac226f20a7c75306821044889811780320cdc369409f813e045c2ea814e822f045c0a7ccbb0e5e053a0aac3f11889045e08b810b1895027e0aa85d50bba027c1fb88d9183232eca05872f08220c1c65c409f993605a465d809f0e5e32e45ea8419060d05a665d86111236244c46d91b51972058694f890108220f3a0aac16102aa0fdc60c810b183d05863a98337003205541f289b082ab055465d8611122646d47bd41558f3e042c146414f8cf61a9c7478c448257060c51c41178306480a041ccdf007a00042e0808319823374397811712264aec0958b4d029e329c24e87e711fa14fc2d8818518a1053e00887d726b63dfc06c89b90eb623f44d98325301e082c0a6c207302104ae01d8cdd0e5e045c48991f525761f5c34881ad03065ccc65384a303ca1aec3ad812516065b8462884af0caa046c13b86f5082215ec6128ddf2075049601d86bb26b6128c34887950dc2466c16a950128fa212c4e686150dd10476c4d8948817f404c19d97cd0d9a03f443a4083807a00042e08cc10faa336433d950b1226020c5a680110fce054c1db8c512a8e104408d40838faa336433d950b123a207448992bb1232228448d88cf0eba157c25a81832e66329c2a1872f2dc2193404184b9184a04b40d2855b03d607b428e86cc810719eca8589131236247440e808316060fe4b9a8bb48107060c95d96e10c9a28643ae803f2e66233c468867b096a020c6659921144a1b3c366844901fa092cb7e81eb02560692041c03b0032060c95d96e10c9a195439784a323ea19ec3a9869701063144257811b0bbe1b0c208832b04ee4e946ef857c810700ec467867b0dc25cd46b986ce807b00042e08291017e1f5c041811d197e00f45c782f516ee11bc2a1858d0e520e444818760807b00f40c18cdb196600ec3a399473176193435a832f17be3e9c37b8ca4823b) (ReplayFast.packedGroup 6 0x2aea08dcac702362aea158c2b105ca3302167c2cf06ed0bee2f3800085ab0b3c5b985db0b9a2dea167c5d50bb63462158c5d50b9e32d2058cf8d056202c215dc381074d0a1e5bc83a916f20a1c2e685d516bd0a4e8ba91730aae400a117c67d17be33446528c4f04d644ac3f841c188322f520d5c5d5035646e200fc18b0e5e0cb41f5879b003e244c32a945e83571f8c495835c83431a9cc9b400180021f2c010c0010fa6008400085c303422aea010c0010f9600043e9802080c7027405f402180c607041178ac10002171c0e08ab50d4e00840e0849b0cfa4f6455c8325035610445498aa904d646f455f422f83822b1a031c1c1004200042e385c30f5a2b1c3f391cd15261ad403141c180021f2c00087d3034300840d0801d002200042e3878f03821a742018153064a1d6c19a834105aa135c13a81df2ce6547415d41c1838200840d0801d002200042e3878f0f5a054c192875b066a16040c4968b03be59cc862822f074a2f8c9d3922c84cb19f43458bae83831f4400041a18002008417d8010833f49a4c298bda804300043e5802082831d1c561402180421f4c00040218002171c2e18021038205040e085c30b8e1e943d487d10f5a067c5978b41168e2cec5a481852f0a1b242a187470e525c1c45e8b130e762d0c4508b27066a5e020cfcadd033e17542ed8c8b188a32ec65e8ca9082e5654c338925196e219469f91e1286643542c08ba918325374a2c419fa10242740d0819f1df23efcb39823da9ba17ea0e0cac70b86171c3d287a90bd62d342e58c970fa21e3c6608cdd15ba5c1cc9798b31996329c65a8d3f0b02141ca6e81552189008600085c70b86008456381418fa2048e55a8a7715822aec56186a70baa0d42010c0010b8e170c01087d1192e322c59d8c9119261a9c06740938e8a095a010c0010b8e170c1e787a50f5217ac3e887ad02462d0465d8cbd028209ccb9a8c19066604b40498ca903820b3c1e88465196e5a2c71980208383326c13285dd2021024e2ed8092828353ec5d480a70382050414941c1997a32ec5a08e3f038232a411e85812d160fec2328e330e090fee64d82650bba3cda11ed4dd12720e244e691d282471eb43d487a5047a048a167cd3f07a108f6139849b059e2d1c5a486a707764f6459e8b3f2e6a0ccc1e884652d1608f471980a11aa50f4613990d507c10b3e1e085d5030616bc3f1892b25be51dc21b98bd145d0506b6596db059e00ac05e84ce824753ec0a08b4716260fec0538b5d047a160486a8122847b34fc4468b42824753740914141893617540c185af0fc624aca3b8437317a08f421083d10282152cb6d4437a39a2f6a210c35d047a10443ad89ce87f71a9c51b928887a3331c5d887e118410f3e00085c30f4a1eb46608b4d0fa2060cb928cdd117a0cf44639211196a1d6c4d843c58bf629da1ded04f0b2221b21d4c28708b105b60b685fa85d74e4c17582dc874f32d42ec8ca6800317ac00043958baa00ee2e88b68804700ec01143918076606a14cc03b05310b4e01d82d2871700ec3f9436b807617821a2c03b27650d0601d8fec867700ec36e432f807640ea18bc03b2af10a6e01d829a861b00ec7ec430980763cb217bc03b1b7d0bd601d967a85e700ecb8d42df80763a1a16ec03b14990b5e01d8b2485ab00ec521429f80760a7a15bc03b09890a5e01d86e0851f00ec210428d8076254a140c03b08c507ce01d81f2801700ec00541898076062213fc03b227509f601d89dc84ef00ec94e425780765eaa120c03b307508be01d838a842700ec497420b807653fa103c03b2d5507de01d95c883df00ec53a41ed8076466a0f5c03b2c89079601d836a837300ec16f41b3807659ba0c6c03b0af905c601d950282d300ec1ca4155807654020a8c03b2a0d053e01d94e2829b00ec31f4141807652ba06dc03b0985035601d91e2818300ec91d40bf807619d201ec03b0e410006000803d017e170455d40bf807a2b1405f803d0002170406a80db018104c63a4891481b71afc3e68e0b2d3200ec56187cf0f2229dc3ac9759235a2a4c2088d27155209ac53488673166006419a83e507de2ae42be81890e0a08a456f40d5817e00f4b9480c18f9a2b0cc868ab7157e19eca92874912c2246c46d88cf122902fe01e8ac5007a0004060854301b603543eb81310a86035405f8c7d15723dfc9ad8a7701b223f4192815313a626acc0782070416248a06ac7d502361cbc06a85d515822afc53b83072e260e9a06dc03d01b60302098cac3156e1744a0a411b95824f4455b40db98fa2ae406a85d50fce29da06ad4070e9a2afa062cc7d1571030601e8ac6817f1754c3094151561020e2e8899d268d010e54891d5154d00f600085c1007a010c0418cbf02aa1cbc3ce891323ea02fc0608b40817f311450b975917a9010e01e8043017e3f9c0608b4a817f010c01e80011fce02fc060c22108560c9205fc7590f1612d46ab87cf0f9a51d45978b471692246c48c8913030a19ec39288db119e231c95d91f50dfe0f4432284110bfe1a9408e80bf0e920cac2a388f8813f06145984091918e19ec39786a52f9a252480997b1048e012c2ca80c50d99010e01e800100861f34041803b2eb21f3c66b8cdb03061e446278bdf0e52104c13586ab316632cc04885d30c8a32943a497631c160d5c060845d1846))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4a2b5c40104e655f2172c5410bfe1d4445442178d3a346c47240cf819e1e3c10587d10ac21a3c05a80b30ade0f9420082170af60b942b5457b80222a4c1bc85792b2a4a7c5824579924a219455488f3153115ae20083e50ad615c62758a768ad71e3c10584010d1e1a7405a82ad0b8e15843e886c70f4e15ac04242178d1e02d40598561158e004410b82e59286539c90982e4842f15bc200878f04161e9c34e868f016a0ab42e385610fa21b1c10b856ba39202040fe81390ad5110e1708442842f1f443638635085e33045a682e1042e42922b7c5c70ac2593c89085790ade15c456345798e1609cc1f0456f8b8e44842b087d10f1e082c2b78571802202122b7caa915262a6420a832d15865f4c55e456d82f6485cb7181012bea63822b5c42f0a8e29ba067c0cf1826158627b84d0819f325c353869d0ac2100413987d119d6495c55a8c8b1926033c59d45618ac22ad41f48c3e8ac3325c2b087d1192515861a386a70e8e2ad461f8011065a629c59d455d997617545a3455380d60cba2a3c217265a2d32128c25120b1088e1d9822304590cbe3ad832e8a8b16740734539ad7201aa08dc11b1589140e3348661020a0352280c50109ef17ac2f785e701cd0ef606494748007000c1de44f3800613da073c00301cd0ea600183a88043000c01040018006000217dc00305f50ee600183b8822f000c08b42ab80060aaa084c003021111e60018a228637000c18d431380060c4a238c0031ba1119e00189a68017000c005442d8006270a212c00313c909f6001827c8463000c4eb42038006274a068c00301a1080600189be83bf000c29c4087800626e2038c0032c8d01be001897280db000c43c406b800626aa02dc0031349015e001899e80ab000c4cd405380062662028c003246100ce0018032809f000c04340458e4a19ec3cc8919118e246c46788db0bfe1a944a490130e925f34bd8804509e61b340b584972caa238c41882c3040608da022c6a5046255643664025aeb21f2c008969914be0d1c6528c9f13b62f440128c4107e21f3465187250942246c2388918804b0044b6c97bd07ca2e9417f88b8800700943e5800303be27a2001c003009e01542a985448007014c50d856d24f624a4448804f00aa01442a985d708f224f40088019004a141c0ef87d1000601141ff85032c9e159410089d880a7013c02a85530a0e077c2b5806d00d601bc038898100ae00942a9856b00aa013c3e88977008a1634281404583be309a012c04f00aa154c28381df0ad624f4036806b00de01c40298025052225944af897d22522602012c93d03be15ac02780550aa6141c2b0806b00de01c4216802512ca0044001805b084a011431e940b064e15bc733442d927a15ac02780550aa6141c216895e804b014c0ef8061127a15ac2a98055009e15c44be89710cf6118429d8547231e144c4ad85c1004a119c80681992159151e2a98055009e151c2b1855c8ae310b449e40538ac224f42b589750022077c02982908adf158431941df80aa01442c0856b03be15bc4af855300aa013c2f3853a8adf154c7d8442d80a600420efc42d0bea013c02881de8aa717dc2a9426d8d5209b22b6c561140915ae0d6806d00d6013c02881fd0bf5073e0e790268ac3154c3e785610f2e24f4036806b00aa01440fe85f50b020a422a9c04f00a2077c2a94425884a000a2b0c7d31425154e02780510bf6255a11ac7470469108e2c0855280a7014c028875908563f52022c423008909065508928808b011452982408abb1d5c8c5454780aa013c028906109da3d622a2c50713c114ee27891948a3317742e98d40880f061454943bd803226e401e422f892a08bc20485eb0bde179c073805100aa3d341de8a48845f1f3c3e688b3092a1e4c66d8cd71846284c627878d065a5d645ef822f095a47648ed86bf0b6e14fc2a88cb300c210443a5858d13c61abc7348cc90a32101a117cca5045e3254b548cb30a531f6c668422f994a5d64627878d093208ba28cc3a91799125626484951589143e35a87c0892b132424a84c915310f0e25b83c28a1b15d40f944f78952009c1d480b3061913ce12786ce89d72b1c55d91fd1551136682a81af21b905b6777816c874f17eca6e83a6891b50b4a22848d0efa54ca269c6871d31133e0c692a8899711fca7844c588fe05ac3f544c394b629fc57d85d315cd13062b18142897b056c74444b180222a4a257c48713123782224d7a9089110ee015843b150d12561f58aa880471a4c011449184c6264223cc4eb1eb911c6467809088df004454c4385870a160a233c95d12cd118e56283eb1531117e1bc8ab308b31054563444d8b3a6532224d2e70b71110e6da8c7a886f1b9c193442d80a24d92210d68b1e0e16842c04403a7ae5a721fdc67d2ef50f3e1e7829081cf00042fc4063a81a018c07342d5845a08145cc401d8022007419a9810859f0b541678b8c87630ec457a874b161d0f4620e9110879f0044525801c82db06b40b68ed2875309d47ff41bfa242561a0dac1bf1eca3e6c0da8f72837f0ea40d881bf216d0ea687c81cb20fd0e9e1d38fd31e86072c7d643a7874e3d2c0d88fbe874f06fc0da8f408743132c26080be81c7077c0f0842d01c50e062e985d51a250dde1588b5c86db0e8423343518d1220ea172d18906da4e92062cac7018a) (q (ReplayFast.packedGroup 6 0x104581816880831f4c00b4021958e005c3e986070082005c02196c900220082021c0170f2a010413981ed00221f4c010c4b919be2d347d58ca6803f00842fc40178082309400b801f19b219e42a18ac719be004409683f727aa2efc5a6891d0882060c4b7881d034a329c0f482fb19d9007e3e880ce802f033c3e88bb5003e3094021812d07ea0c846b9840f002e5e72021ca9316162c4482280db0085033e66c8041096a309400f80cf029505b627b8ffa829719e42a18be119be28645638cdd142a12e43558011025a3d4c3968e63169a3c3c181830112de5d5a06dc8431091033e563801f184a010430384ab19b2002c8828bb4803f525c6288041003e2b1c0088185165a2e3419683e906b2033c58c89132696002c5c8401f8316007c06d8aa715220cb41f3826907aa21a4468947e81b7007c1e0818b0082645406d85c7080a426a06dc01f322a0f040c5840d0295007e1e0818b0082007c06d8c8502d310240a5c4f72135036e0058cd8803f01045538b0b0cf2002c00f8b10819f4aec8fa978d019d03462a18c6c819f150cbfc40bf846e20e41944041992e0104b2d88d3114a112c2a18c6d158d0106614965b11964aecb928aa70022010205bc4f7149502d6251829680a7060c5cf402f8b0e1174a5f834908220eac5eb400b8b8e15843e884b5047a033c1ae800b2c9e56c4890802f0afa00441438ed6805f002c01785f10a6614dcb2787090e06171cad8835d0ac212d411e80cf0b0623f40a3857f029606fc547825908ea29dc2618293085e06d41898216805f002cb2785c7224256c41ae85610fa212d411e80cf0d3a039c017859b1c762e5425a823d0fa2171c1ae800b2b62593c36380e70ac252b4017869d2242166c71d8259019e1e3c53b84c302aa18d474890fc805f52b489080cf04b215f2005c4b5019e0d7483a80b7016a10041f285c7005e002c137827501b648bc9648570801700bc2b0875b028e24fc05b84b5019e1a743c780bf094a12a40298203001614cc06882010b3e052cc2040d18476086a005c0b70d3a1e3c05f84a9094a080c01785610eb6051c49f80530d8e12d4067835d20ea02d42e387d101ce1e9c2cd800b043e15cc71d8635172a0af2017c4b5047a1f44067835d20ea02dc05a84010b8e1584353878f14b20ec43dc8927005e034406d8169055a0adcc108447154a2be45808ab10a86188a0b4c4b5019e0d74363823d0ac202dc83a80b514b21a9c3e883b10f7200bc06880e70d3a1e3c2e380db017e1294254820303e2493c3d3840107ca138c24795a70b4e087c0b98053024e1c442b5828e81b70a84a7640d188020f94068826f044903462e3878f074240648c285f10aae4692017c5c7295a17e43d3878f01a214cc36387d10b8e1a7409c8137010200bc06d8673053a4724ba940db8a221b1c05f83a1092e55fc2238ae315e20b2c58240d18542036a05ac5c70ac21e3c00880b503c60a1c76882a101b652b407340b58eb6051c2b3893f016a0ab415080db056e039c155859b0b3e0cfc106823b009d02de200835d0b8e158425a80cf0d8e03443ad816d0022051c2b3893f016a02ccb2582e50a96159c05b893f0eb61e3c3d3803d05720e4c0a5816914de0bb42a342b98a9600c426b85890be2490c21d416d81a241d420083e506ba158425a823d0ae21f4420083e5064a109c549846f155262ac56140d18cce41d41ae85c70ac21f4425a80cf0d3a05b407384df3016122c0f885a7295a05cc0f182b901a260fa15cd64b0789078e00882871da505b683a840106ba171c25a80cf03c60a1c15c816d022242da15cd07503c610041f2857083c714cc334907508020f941ae85610fa212d411e86a7019e004452c83b10f7224a446781e3044b2a4c1bc857883c71444363869d084e03440f183110702035c39e8ed5044a21dc15c4381b1f619e455e435da0ea171c2b087d1096a08f4067835d2c9e44842fb85f50702110c2beca590af9110e38488fd088515f638586a70f120ec43dc8929124e111c5528af915c62c042a1849d0c461baca418aa8888f111c54e83bb153d0e061ae85f50bee1584aea85c72242593c3e884b5047a033c00883810e8e110c14398bd124a4a442be98af0d4e0044c2e98cd165115f6c578c33185a1634a6544438e121c0c162857f0296561c0fe80b509c50e060088c21197a0e04c57435d8802158422183e50fa212d411e80cf06ba15f41f280110b221d1c35386b9319a2cba2c8c011181647f4593457d802230643a386a7188a2d042bdc32d314d0d760088c21197a15bc1c0835c8adf2d2420b8c4c86bb0d74492886510fe31321c0c3812fad110e20083e50ac21f4425a823d019e110c208856b06ba565457c85d115c515ae20885791526109c2b84447b2aa2af2221c5610fa212d406785f508862964261875b11fa054c0fc81fb1191110e2fa84010b8e15843e884b5047a1a9c363917708ea46a4200837915261e9ca758bd7088e2afc31a89292482236c480823314ce0e7a172c0b3055a00ccb5f86c4847b2b1c11e8561002108f6067856b047a171426887d12d5230c46288b4d194e334c6128cdd196a0aec3c6832d0b1a0b9211ec56b158e1f442b085c7047a110caea856f182204b47de456f99ba3094660865319a508f60678b4d158e171c11e8cc10ba6329a11eceef047a) (ReplayFast.packedGroup 6 0x2242af85751da20d8409084e9027e11dcb12881081130a1c768400580b2012c6c9849f049e3f1c03694dd048604149c980e105820b9c015828f0112028c002913302410016034964d000a20da044c05900da35b4a6e8243009604140708089004e364c7e3849f02ba04640248def02f204d41b0836f027a03ec137410980b201b46b6807529ba197c32c8133021217e42868504826701b402c972301b25374121815d02665ea41bb8ed08267139402c8243023235b4025806d0f6602b4768836109fa04842b485e3027d048687681931e65042627e92e281b301640368def00220dbc137804b03ba090c08c8347035a036203ac0592e4637bc025806d00ea06b400881dd068e0dbc121826f0232036207dc24d00722034408880b2612207c3f78473067614f425a963b03ea3c2a06cc15d027a01deb52881280eb01d402c8d6d009601b41758077015b17e43e281f280ef012c02c8d6d00ea0bac0368ed10bf20a340f985b90eb60a1a03ac0592e4601646b6804b00ea02b4b4c80dd01b20f3c0ee85f900ee1602056c0810bf101d602c8d6d009601b40f983990eaa1d643ad839b051e01641e7806d0486057408c8def06c204f4409883900e9020627f82dd0a0607aa03ac17902721b04099836f004e09bc70080de80e705e4b514059809601b4080817503b607f2025c06d29ba01d4025806d010235b47608243023202b4051815f00e65c8c02c897b1e16202c40f8b5503ea3f1c07d82d9021223d2039c17706ca095403991ff068902b60258075010235b403681f30ed602b41b2817e815b012c03a808100da35b412183d3015a127cb9189fb068e52b2056c25305b2339c154813b04fd0166036804b00ea0204b91812104860464760897b1016057402484cb11ea041402c825305b210da02cc04b00ea02040368d6d04860124b91815d02323b044bd8811101a4c24090808d0326202c26588f5015a09bc01a8813109e127c7e392ff2c7601a418784b521da1b1c02c40ad820a0dbc40a958300223f1c141829d055e4de4b0e80ad067607ac87484b509110486126824f04de205424f411f88fe204440587ef099603ec785408180da04040ba81fd00220d94040811481431c3438b8582810305d4080860b03f901d60368def020205d4a6e8bb7068e0204025807505b20b52040c06d1bde04041a692170bea0f7c110822729ee0484a6c404b80da047c10c81010096510c040835f242e4aac1104081843206dc1cf4075919a020411d819b191a455a025c06d043205d4080811f068e17d41b78365036e07f42fb81ad022a157c02591152086447487f8f132236012408c815d028a0934124404b809602848848f21209645348a58245023201d40a282499016132a050c04b0492028481f8ee520d2419401c847f01ee28aa050c249014104ee09d81e0843301b408f8def06ca5c8c1b7826f049a0d1ca6e8ec10142090a08fc06d23f6047c0bb839e823f01b48fd82931ada04d4090811f04320e7c18b95dc843301b408f8121004e0a4c6b68def23f6004407080df0d860e7c18b8219292e63b4177429380da05d40808bb6851f291c861426fa182064c78842439dca064c81b41e58e22079211bc7930b721c440a842279e72066c8b5408181023b920d1c49314c1028608c815d28a102060cd905280db159c0db806d0202020476d8fa9006a066c08c839d0bea1ac44f681a303fa485c13096f10bee299421f856301ee11fc325824d049e3f7405084d48347159c0db85f50346159c0db810100da020476d85f50d6227b47d48119035a04f4405804903f217dc21f847f29e2090c0ebcd8313220b32040c567036e01b40cb85f50d623b9404081d70022155c9a784812d1610d4ac38697003217dc23c8e572c4e089c043837c83af01b40cb8567036e3b9404081010bea1ac4b7d85f70aae4d3c11b968a836f04040eb8d46810301b40cb8f330ace17d4358813b2c9a204444080810347160408ac907079d020635881971e66159409d85672df617dc5328581087e155c0e384e9265e4d3c5af843109ea114a036c56702023bdc7de808103fa075c812806d0bea1ac2040c5671f7a3bdc137817b2de2068c1ce81b701020452137c56702fa1ac40b790250ac642da040c081049e093484880a1210d06de07b81b6822b055c2b3816f204a3ef477b811502fa1ac401a864b08fe06de2fb90ae81430a8c0db96cf2e861f4c47d406d825202842b38101035a00440fc812901420d1c99b8557269e204c4308165032e01b4b788471217101b690d909100da42e2130c07d1c3d08f6ba38755071508ee7728f1b1dee3cac4fd8f20846f3b9c26d422581e23b1a0d7c119009206bc07d82be843f12d430c421b8bda0002018d6a100623782036c26100d9070e0e18217842e072c0e38f56842f3d8c0e89020841b307456041f1956e08040f842038bba176457a42018cfa13849e941f1958a06fe3e88ac3037e2adc27b912103e106fe0df8ab703c61cf40f8d5211579078e3e88ac2837f1eb47428ab70fa21f2c3c78ac7037e17442eb8abb157210942a4894e837f2b0c563867d1a5624a446798fa834b49ec55c41698f962b1a0a5c11914a9036e2a88032819f104c24e85d303161d9c37d86ed0de61bf41eb4043956e118455f4041862a09bcc4940218b520084563801105c2))) (q (ReplayFast.packedGroup 6 0x386358847f0116011cb458e45269e0f0c07040518272014206cc0110f9617bcb7d826100e204e406c40f99eca074481240d99fce0362076c16b02c64052070c5571db500fe2f7803e80971c7c1c2403f802207f4087810101d25bec1308071077e5b8c01f823d2466243c11b878f0f2a1994337879101da132428582871cdd00fe00887d52df629943e880d907820cf47f392c508220e1c01f8231031e5ea4ab983b90b7616e422483db081e12cc2a880330fee33bc07f403f802229943e880d9067a4b141c483871c063f9c3ca96fb0f0253ac18b80e126be157c1c3875d09ca012c01f86b1087e13549a789ed2fc2147412384b71e2903861438507087a11b206cc40909920e72010cccb00423302036c231257a55341398d8501f2038422d859d01f6162cb4a806d09ee17c469880d91912322c63e8c9481f75a5407080f90b3a0dda07cc0f901f503fe2788ca726de1cbc9518c9e81f7038415a827329f65cd41f089f104ba5f7207cc2732a9a0ad410483e081e732f44998cb681cb33641ed855c81c70f6c16740e1ad2a09ccc41806d0fad03666658cc12786325a013c027005a1d6c09240d582a6551c00840c1885e1b0c1d28e2f017f0b9cb1540adb2622ada055c0e50d760352051c1c70295027e3e5822e812b1d4c210408b800a3b2a044c1a71a4d021ec98831e80ef1ecc2a3407580220ff2036c795115901a6338850280bb179410d405982ca0664bdb4051800a3c0a01ed93108cd00e63a384150d6e614a009c0051bf236340098e15036200f2009c5f71b1a3aec0e587930cde19943ca850b1d4a13b404f8b60800b00e400281551d76001401c8155002639f46fc81cd007b1e4c3ca8110807304540a980590026078400296490072004415382a1012a03fc0fc811500a201743ad803d1326166c11f84d6807b0064b5c82ef00d6199401e405d80220164055811480a31c4c38f80870b12160c2f9805080b3004c00296492ce61a7c07f95f303c200440fc92d3022a0cd4aa392ab0766264c6c1848b0b01014621a843a807300e40db94dd04b100e600980052c9200e40aa961f2c962e6c2b68d6480730014b248013012a07840088223066a11e408a875b0b36160c26b87170681004e00296492ce61a7c07f805d00ea06b400881db03ba01dc04595f300b243e481b80390446096400980690a4a13fc14f8051045901a68618223206e0cd4251869f301601a4306922300a20e92034d0f1023243e427289ad11fe14142b48477064e051496790cb10220da412380fd2c4a05748694039823259cc25196490d3e03fc97e82a1054e0bdc18490c10372432cb8690f10072092c87680fd0ad201a423b90f50c96122c0ab815d1b660ecc8694059800a017403a80112ce603fc04a81db2c9213440ee806d2e6a022c19a95f3094601dc94780190d3e064402c82a105ee0c240dc970d014602b40448399007a03040f98439084502b675583871fc1028e002808b2be65924b39869f00ee016418480ff054206e415392fd00ba064404a807503b600440ee806d2e6a08cc04484bf2de62f9c7068fa9048e11dc0ad81ae811300441b2801c80b301740ca800500ea076cb24801103ba022c03b8347035a0a0c12c8089097a204c4178013223253248868369054a451402c91308027592411180ff00261a6a045c00500ba109c03a4089a0a6065481b4077800a017403a81db2c9200440ee8347035a2e6c43e8e151baa0a9c1b28e4f00b2397a03ac15500e71e543c981a680db5a64071405d800a37e40aa81dd204a076c83f8011003206b4b24809500ba42540d983872d7201ac08a405d868e0eac02c9091054a0a9c116405982b603e4127808a802759cc0aa84272be6128c07f829b0d763d42002c013000a01b402c907f002237bc1b2909502ce0dbc843824d1dee03cc1a381ad0115016603680051bf2004c08a81750022005600c81e5065d004e0368e07000a01b4a6e90251dee41fc6f78059068e0dbc1b29087212a017400a8073093e0a2400990a105ce4e4c857824d01e6056c02480351bf258cc23f90b300ea07ca039c2d92479005602e800500da37bc02c8365212a0dbc843824d068e41fc6fc94dd204a3bdc03990af002a42cc0f980752122040c12982d92c5501d612680f302b6012401a82892c66004c23b90a1215642e41738575095d01ce02e800500da37bc02c8365212a0dbc843824d29ba041400a90b302f2068c85c405d800a01b46f7805906ca42541b79087068e3bdc83f8df929ba40940ad8049211601d485981f300ba01cc85784fd216e0d84855856900ee050a039c08908e611dc23d90ab214e15d421a965d00e5022612680f3006a58ca02ec1ff204a093483f80f302b601242f890af00ba11dc23d90ab214e15d49f44075a04a422c1268ef720fe03cc0ad8049006a005403a90af27260b04404883110b21f742ca83ae80eb07fc126847f00bb02fc48f82c1247a424200acef720fe03cc812815b009200d42728015215613f485790b706c2047c260405980da04dc0368113000a3bdc83f80f329ba0164a56806c80b30d8485b902520fe056c8598563071e0172002c06d00b237bc5dc8004809710e422b400580b25c8c6b6804b00da01d432f866101b25374121811902ba04246c9849f1f8e093c00288f5015a17e414681f30b7a) (q (ReplayFast.packedGroup 6 0x2d0c0148b4b00b6301c59d407580522d2c02d8b3b00ea01dc3e68b4d033a4f4a03bc09916821e4c0148b4b0e5e016c1408b3f012e03ec3ac97590f9e518c5a383211c62018427b913e80eb01dc03a94970e722c9c04c8b410f2600a424a8a77081204b40b6875504ad01d653b8b1b0e7202d45a68b2701322d040148b4b0e5e016c59d8331025a01d448d8919122621044508857236a47d42198b2f07962cfc3a7885d088218745a3819f31ae1044589827302920f8a03bc0b5169a02645a0802916961cbc02d8b3b16924e7448991b5017a2c6c2738411085a01da05ec02916961cbc05a8099168203ec59f8b2714ee0dc4096807510a205b205ac09916822c9c27b87cf0f9a2d1c0c7805b00522d2c59d872f273a24645a48787167e018404b85410e963ab41a5409980b62cec0148b4b27a602d458d809900b62cec0148b4b0d0e244c05e86bf167a2d142ff85551fce2cba05ec09900b62cec48992bb2372246c46788db0f9e1f345a38b490c8a016c59d802916961a1c3c3895512a204c40228b3c816b5d6404cc05b01322cbc05a8b1b1676151c135849b169a016c59d802916961a1c8de8b4481332d3405a8b1b0d6a016c59d849b0b5200a45a586870e5e29dc2e480d325361d9448c89132ee22cf442b91b508820264b9a8b2702924b1420884e716921f545a38a3724d1026602d8b3b00522d2c94d891b108229dc34387871626029c13398d711c62d1c04c8d68816b525c01480c900522d2c5a6805b16761a1c94d891912361cbc269849b0a861e1c5978b450bfe1ab43a683cd11c500a602d8b3b01da2314014965b168500a601484f7016a34ec5a0854301122cbc3c680bd0fc624ac45f80ed00b62cec3e887d31bea1f2c5a48b47169a1ca43a3867d0d4e565447c83c913a902f605a8a7700b62cec0148b2f2f0a34ec5a04029816a02f45a0802909ee16ca05ec73d079500a602d8b3b14ee2c4c053873d01da228405b8b27025a03442208e53005200b4a7d80bd026e1eb476d40ed81fe03b45a140ff81fe016c59d844b0d0622f444480b514ee205c59e94e71682150cb8e9493032e252cbd088a281db1f2c0768b41117a249c5a68909167a13dc53b805b167603b45a08543117a63ac597873d0d2a249c3e887d3000a2d2469f8b4726425eccaca40ed9a7602d659f87d1169202d43e585c3169a62b4493927b2f522cf205ac7d116922cfc02d8b3b168202d48dc98ad117902d63e5837680b704145a5805b169a1f3c5a3867b0f9a2d243978759016a5b6419e841f07ca2d143cd8919118e047205ac05b169a041405a87cf168e1f345a48b3d168a2cbc5a5895512a2032413640b580b62d34037c5271c165d8c2518e4309ee5d7202dc10516961cbc3c380ed1682150c1b38b3f00de1a5c0878109167a02d45a285ff0e9a04445a398c9060e246420888c711f20cac3ad811d16921ce402d83e2822313dc5074109a7a20eec084410f9696150c0878b3d1efa4f441dd86d11a722d1c3178b48821f2cbc5a5872f12a22d142ff874d021e2d1c33d98c91e02246c48c8b27119e02440b08b48821f2d1429384a3169623fc22e969d11ae1f7c1de406f820a2d2c0768b410e5e2d0c340940f27c2246c59e88db0946149c5a292a300de01dc361840282132d1c3ea8b4880df04145a580ed16822d0c340872f27c22cf45a292a308221ab429384a3281e246c46d810900de502c1f296c9168e22e420186c31c6101be0848337020a2d2c5a186810e5e2d149518411283201bc589810516960fe453b406f821204145a58b430d0203b45a08765167a5b245a587b30e5e2d1c63e8b3f0fae1d4c0378b4508220c1a084c10516962d0c59381090c722c4a084c10501da2d040848b2704e629dc1998075025a05b2084c79516962d0c34083e526961d9448d8913167a236c8da840f04ee082c35186bb16362d1c5a2929f12020b1c45c41058fa22d242e387cb0fa62d345a380ed1682002c1dd8b13167a19fc347852709ea346c22e8b45117638c41aa8b1a81ff1f4c5a340edad5203b407f8b3d010b041404240edad522cfc3d98b4b0e5e03b43ea80fa820b5aa408240ed96961ecc39796a9167e040c59e85d701d9040e2e097a881ff2cfc2eb87d116921f4c1a78b4681f72d245a68b4b1ed62d043a7855f020603ec2eb8b3d01fe04162e0869725a613d4459845108d9040e5a4858d28b62d0a07dc0ed169a1d3c5a587d516923dac5a080fb129a11041b980ff8a122cea07dc89d114246d448c93fc81db2d345a58b4705f26502075c47f014503a62f781f901d229dc2fb8f3502ea022c0b78ee502ae3cf40788b6a81d303a40e385ef1e7903a62f7816f1dc9038699994b72a3a0b6c349827e81b3174c2ea8ca6807f085c0e981d5039a3d3a003c0110bde17d40fe81012df60984038803f2dc607a400391a52f72453c79e91411f3605ac23f824f01d6202c02891fb026a3f5c835811312f501462f78a64808f1d6c98383a2800f00442f785f501b207f4087810101d25bec1308071007e5b8c02881392de21ac404584d5087e03b4023824f08fe03ec07f875b000e038425a96fd006e00d476d40078abe1ac423f808b008e15fc784854b0206114c25a96fd000e21d2081c08b008e39149a783752ca903fe1438449099a3c2207dc5ef087e17d428392772e96) (ReplayFast.packedGroup 6 0x2ec43a08ac2804b1f4c56087d3004a312c00d8cd90fa233543a384f700a600a420b8057183e0cb41f4872b10aa47f43808ca1197614fc8ec405780a600a43e980251896006c66c8561175e0fb43a091fd195e0a0465d40538fa60094625801b19b21f4466a87470f1e00441108561065e0a045d7854d0a9632ec78683ed20de020c5ed803d194100963e980ff004a00a419e801b0fa633643e88cd50e8e13dc5608053292e0f8c5ed80570d6a633465d40538fa62b041e0801b01ca00a43e88cd501fe307c3958cd90e8e27fc50184f70822106ca478bdb1252249c49286b51116210442388c725222a3c5d783f304ce041464880530cae099405382952e8a32ec662820f0496084417e97a9031e1a5439e8625194232bc220849901861d843b18a2109760b442628839047104163e9801b0fa2335466c841b17b61ad40148ac1003633643a398cd2ae632ea07fc33d00361f4c66c87d119aa1d1c27b83ff22222b3c2808559082219dc6628933033d03ee00898cd005100be1108ede80431f4c00d87d1004203ec237801115762b0455e8ac332aa628caca8edf0ba22adc3f3993106f200ba010c01b004103ee3e887d3005203ec00d80ff1976306465b8cbd32aa628caca85dd0562104420b81c119361d6c62286c3028e2a3c13c96e9042a2ea207fc0290a86175409587e312564b7c66798bd199903ee00d8abb158e2a645608abd15861754caa403b8076146468283951a2900ee5be803b1721033e00d87d681671064120850e813f129c2e0869f01665d4a030cc191532042c27b801b013e308c3e88060813f17540c1801b181647f4a3d84c900a6002c6094061951e1f5a025c1011b45011600d8c96804b0044560401b9fce13dc3e587cd004a00a402580453216336c6278cb3003632fc03085d92f523292030c7cb008a642c3e68cdb009632cc2c6806100df13dc8d2401b8e521d6400d8bdf0852590c2948ca4808b5d64037867b009600940148fe7008a310c5e9895915710116022806f009600947f384f70f9a033c33d8029013e31344ac8ac2813f018404f40cf80c22f7404fc58d2349011601280290b9e176403787870f9a027c64d8cbd13de27ac35f80451971027e01280290bb213dc04f97a917a1027e01280290bb201bc33d8fe7012231044ac8ab6812313dcbd4406f8f9e3f9c625802500525d64048404b8f9a1f2c27b87cf1fce00940259759005201bcc85809197b609ac209892d158101be02597590052024466d8bdf0e52006c65f8281013d006e209826b0316608c64a806f194a033c42286cb00350246397804b0052063c044975901f61aac135867b012232f4067838d194601bc64940918cf6256455d8833128e2614c6488ed1232244c048864515fd03ee5ee8bd50e4a062c4fb8305179e01bc5e8404b989e312c626804b0e4a5d645e486ab1741012e62787252eb22f24355867b138a270418183011892012c62298c92026252448d85970b2a0b0c4678f450a5e5bf4366404ba3b65aa46208201187d00967f3804b04421f2c5628fe7009608843e687cf2d322ae40218ac3157e24ec49b8aa9004a1d647118a9301fe19ec48b835501f61c9446b8303060214549e783490fbe1de4515404b8eb2388c21596990f22054c19285f503f616045eb82c50096133c1ee81e681ff1f3cb4c8025305e199c3ac8e230cba10ac3e68fe709ee3354c868ccd17b6312c3928011044217fc0a681530f42152c64881e108d617d42c040fb8e4a19ecc1786a308561b3447788ed24ba231c3ef97c11b3e5ec43bc8233075635c42374025956e009465040ed9ee2070c0e78f6681a7071c0e58f5a81a34254c94914e81930bcc69840bd854e5cf205ac25f064d02962b9832e805f1f2c5f094e717aa1f4c3e880a517b62f7448289250e8e62f42ea80290e522f649fa802e814b227c3e984f70fa212ac890873d17ba2f6c3e58be1014a1ca4293868f12862f64220976b016a14045e180d1152502d619583e517ba2f843c78bc9065a47f45e180291e523bcc01740a5a5222f3c8dc85d500525c9405280b7096102962038bc8806f056401b40999246025e1d983b5009d012656287b300921d1c1d580770e4a547a03bd29f157d01260248335158e01dc1db80970ac22b0c562872515860de4549847508220eac03a8abe812f2b1c03b8049076e0eac5468ac30e8e025c1f78ac50d121c949d1879a812f2b1c03b8a8d075601241db83b308ea2aa41348ac306f22a4c2088abf0132025c55e409980321a543e991c906c613dc3d840758d5a1d1ca9f876308ba242c46d862904664aac2348074812f1ab42ff87470f121c9c3429847277e40a4a9f823312161174471846909de2ada03bc0490822502c03b923904f20ffc2424077809210445638a93114e0edc88187e715762ae403b84f722221f5a03bcac30fa63dac56240498092525c02483ab15262b1c45386b522061f9c76f8ab90e9e1ee449388c700ee5bd456140778fa2031456240498092117c549404980922b1a03ac043157101265548475153210440bd84f729d617d42fb8049157e2b042ff874d0d5a01d43e88ac508c61cc433d8e5b2ad23c04489853f236a23f40d28edf23b22ada03ad2d92bb262740438ab714422ae2024c7d50d7a0efc96c8255014900de02480372605016e008802980ea)))) (q (q (ReplayFast.packedGroup 6 0x120c27680f11002226c29086c7019e1dfc8d3404987061244086400f9eca42cc85790b701e213b423f815f0ac60a14488800f0ff622ba00ac00b03b606b400d85ef0bea17dc3ae80cf0d8e012408a80150abe3d9485990af216e03c4276847f0167057c29088971126203c9868efe8093002c0248ac6802b076c0bd85ef0bea17dc1f28007022a0664a5d80a1016600541bf40b386d23d2480a900f203203c42768d0e814f002c1f74093885600a2042c00b081d02060058cbe80f3357400340618b36119451f992c80bf0204175405b83c200a202bc27504e2154a029c3390681011622a8abe807b229c563402f8fce00a2010c021009d00960fd84790043061c04c401783e22ad2005c4f7007a011400591210041002e00b8045007a13dc3e887a700ae002c5d890bb00a63132005c0570f4e009400b86a7008a00f427b8747001642ec5d480fb1519002e00b874700ae0f9401286a7008a00f43e9801b0fa2016c005802f0052048c03098cd0af63112017c6a7002211bc5548abb156a0eb494481f1152664c4017405b8e521d1c5cb8ba9173a0cb42a191fd075a00a45c9805b10422eb202dc5cd0ba22e9cc988ba480af00f414184050fa200f402b80111586005c02280250fce2aec4b68ab880af015c00b87d10052016c2ea805f189a2b0c0c1945d292e1f8c5ee892b1a69017e014801700b6175401286a70e8e633402f8057292e2aa202fc017004a62f44948283004a005c35387d3041a017a02dc02900ae0a0c01280170d4e01143e987d1188a32f4a4b81c10b26565402f892880af0a0c01e98e8802f011401e80250fa613dc00d8cc1002e332c8908057192e002c02d405f8cfe545a02dc01b198213dc5638405002200a4a4b83211ae65bda02bc01b007a1f4c0228cc1002e332c39e8c250fa2337427b878f00ae2ed485d8ac718a20614096835701263ef202bc7d309ee006c01e80451982005c665912107ca30940b48011014e04b440c802880a7308465e8ac307d247f402d404589ee006c0228029016e014cbd482ba80a713dc012804500520214059805700a602dcc5e8929119e0fecbd48c9880af02dc01280b30d4e021402b8045005200f427b87d1184232c402f874f0bb631343dc8929124e210446788a110ae282c503867d0e6e1504096885d0ab61104222844b0b1e331c89085b330420f945d8820f01760d6c03c9334816f13dc0c740b389ee063c27b97a9003632d43e88cdd010a01140148025194e0aec289849905c6334a042c045004a006c3e880b319ba325cb5480850b0902ce0228029003602cc2ee85db016e5aa404282ba816f3224a738c86816713dc0c780b32ae63222059c0250d4e01143e8874f0f7202cc0428c5b192502ce01286a700ae0114014803d00361f4405b8c211926328c02f800b189a2ec4059949717b902de1a7802480af009402b81bf00eb55cc55a40578fa22b0c0b480450052009427b91db1572014e2ed834e808b00f401284f70036004488197a9037e2ad400584052b6100f602b8053008a006c2b0802509ee1f4405b803d07a22b0c55d8aa900ea2a4c22c80e480eb1ca419a8abf12da01d4bca8ab8807b015c02987d309ee01141e88561004a1f441408425116600b45618aa9157203cc01e812e81e72a3433f86a715260834a9198b0816f0114213841100ae014c2b08025016e039654695951252233c4f98a92816f078c02bc7d309ee01141e885610fa21e3c110832f0502153402b8c4d197a061405b842706421edc8484057808a13dc1e882210f1e0cbc2a680250502014c353856100ae31145d4826907da02dc20884270f762f5406ac8eb13e502de110815309ee02da02bc04509ee0f44110878f065e15340a98057016f078406a85f503f207eca7b83b303ae160202bc78f008a13dc1e88221065e14fc02985610032009420884272b2a24a449288cf2522219402b8b9d030a5e4cc7583e52c9e2e8a02bca3113e62f22029c7d309ee01141e8801b0ac200945da867f18a2014c1408cc1158e0fb43648c9700ae104421397d11ae623acbe68cd280af054c0f080d50bea17dc0fc81fb0766160470c8d8309c5014e27b804507a208840b440458036158400c80250fa61f44029804507fe14042ac964f199609ec6b98c970d565c52022c01b00a602dc66095730036014c02b8cb50fa233742c680b719821d2c2b08bb518a209a401284f7008a633c665869522420f9456388b30c3e62b4107883e816f00a4029801b18a2062c02b8cb50b9e020e27b90b680af014c00d8c510052006401284f7050233040c580572242593c66597070089015e01480530036314401282810f1e33040c58561176a09a427b83e50f5613ac3648c97000a3d9402b83192142329c109842e80af075485b40538052006c2b0802509ee1a9c02980b700ae1d1c072892510ca020c1f280f3050213ac07f98cd188903fe8fe91e1175103ce6218ba723c22ae2041c4f7004a02dc07285610fa21e3c8908ecf010503963a39269317a621420b85d51882310c8ed8c4481071d1c19a8933188e32ac19782810a7e6184079405780a602dc0148019004a1f446268cb10ade0a0465e91fd03560f94b278c9280a713dc525874f004a1a9c01485db0f72249c3e88053315a3132029c0290e9e009435385db0f72249c2b087d1315a) (q (ReplayFast.packedGroup 6 0x4c45548a990102021c06383eb0e62048c1968029158e2b0c20b8234810f000c04385492d5230dc00b408781022aa454c80c700360fac2b840818022000c040854902a613dc8ec80d324d5020607d8011000611bc55d80810036167456380c71552000c56198ab15263df405640818036004406380fb1552000c5638081024619ec3ba8a93326203f2040c011158e03ec554800308de2b0c0a998ab29762a4cbcf95d9010d0196014809300ca020405a841d179202f4628872f014e19ec250891b119e02ea05ec2ff173902d62138028810300a4213802909ee03bc08e841d014e03ac898406580ca02d407282690cfe01941e08093082200a435381430102032405e849d014e34ba064c14301021a9c06480cb0352031a064c3c12e260324053810d01a9050e1e0809f0502000a072c0e500cb024c0148143084e0514353841100ca19ec1e080a70eea2e4a0a2c4270b45050e01484f7084e0f0405380eb023a44c206ec085239901e606e80788217042c03c4049809201e2055c0ab00f104fec49807881fb1b1c07e4041808201e205cc0b900f104f629a80788047008c03c413b867601e209cc31b00f102ce0598078826f14c403c400d8d8e003209ad07100f104ce13e807882631f3c03c412f83be01e2096c1ed00f104aeae28078824b534403c40ef8d8e03ba091c7d500f1048635d8078823f1a4c03c411d8d8e0c8208dc31d00f104663738078822b14b403c410f8dd201e2071c33d01e10186295806081330cd404c40b98d3e02e200ec075003901ae213806a816b006c05a40c5818a031a05cc02b09e502ce348830c80f3045400d807919b202cc63e8cba80f301e4657801b021e046466c80b30e5e1d3c56080e301723332071c01b00f2043c0d683c101c6336405986410d121ee45d789252e6a1f7c47341199896006c66c8079021e02cc3978417022a000c1f88181162e24943e0864f0c82218cc124115995e01e656080b300f20454087811907ee2ef208cc119183d01e63ad8119158232ec2a4807905f6063a08cc01b19b2043c05982811976610c3a68ccc821f043c08ac01b19b1043e5608029002202cc39787b3013e32ec0878ca130ba1f8c48e8a11175e5cd41598f7c821f2b0401487b301ee02cc03a9931189624845ed4107ab1a17e205cc0b30f324a8c4898417236a02e2081c3531eed035e49283c7128d01ae00d801101ee0cd419291f1255617d406b823f00d623f2054ca9b04a239da02cc0a929360162019c343006503e6332867105e10376083836a81a71d6c2c485830b364dda04fc011050203da03ac7e701ed014e00c81b3070e14e2001c003157101160228f65039a3e2a022c1d503964282021cfd701a603e2001c01b1552031c56380451526000c5bf8a8c80072aa400d804515261164563874f018e157c0018edf30a624943ef93d300e9000e063872f018e006c563874f008a2a4c5548a33124a1f7c021886508662a64a078abd285a037455d939d0f3a2ad41f2844f0206000a021c6ed2879000e0228a931552031c00d8ac70e9e28cc492886508662a6449388ab0f1a150447c832b00061d5456180431a19000e3c980530312000c114809e81bb01145498aa9018e006c56386b508b264da022c0c700362b1c0228c7d157501163c9801b158e1d3c06380451582037436184ad021e053c5f68ab5180e2af2087c0c70e5e2b1c053984f09ee043c23a40dd80362b1c55b8a21157d01163ea879300362b1c0638ac3008a1d7c256810301ba081c53b847506a2176c815404580362b0c5638ab70bae49ec49388ab0b1a0112089c5d5216d044600d8ac6821f12b48ed88b33279033e36380ce821b09ac20a86b50f75042e296801e81b7001406d8566821341944c6905a820b0a2c046903881ff09e4a0640dba9ba29b201dc1bb09b24272001c79301b6000a005c00b007503f6005811a81f7002c24a40f780160a42079c00b200103c600592c481df002c9c340cf8016033a075c00b081503960058bb28197002c64a40c980162f7a063c00b158902f60058ca4816b002c66f40b38016335a051c00b0e85023e07a931e809f002c20440498532624a00ac4c704062b9a007c00b03b607640fd81ad02f617bc2fa85f7002a012405a8f652166409485b800f01e213b42b1875d019e1b1c059401583f605ec2f785f50bee466400a84731f32098c02740158bea17dc2f7919903b241940af81ad215e04648cf8563027e20443ff81db1f2a023c0fd80a3002a459c5dc84f9017a1394921853a817b032cb3e80c705823cd407780bd227902d600581db03b207ec0d6817b0bde17d402480e5016a03cc7ad8f9b0232057c07585630eba005409f80cf1f12204436388830a36148425a80fd01ee3e043e18ec4816b17d42f7817b03f6076c072804903b217dc29d849101fe03ec2f7817b03f617dc0ed853b019217d407281d901fe057c08c8049035a147c05a40c98bde07640ed80ff02f607ec2fb853b09ca17d40728f9b01d600547c48bb91e92155c9218f8e816b225c3fe80f109da08942918ebb058202d48a082c9070e447a05ac4b5016a097c36f86d51b06032207fcf5b09da41aa079c00b01e206b471b88011136148436380cf0efe03cc07dc00b0d8e033c3ae80a3235103ce00586c7019e1dfc83640e5801601240d691a51f2e) (ReplayFast.packedGroup 6 0xf9454c8829122646d455f9537253d000e05b80010036027c8818002800b008c917809b027500060028029001600240e38013000217d427b801b0bee033c0038155020206dc703803f0b0200ec04a8fa920d2155c82d400789ee00a4021801b09ee00240008029000e02d400a8111031e175455d400780025bec130816f00e2002400994dd0bee006c27b800b0052072c00c8033066a0a040c685070116130a002c0090026001c00c8123000a13dc19a802b00660a0400b402b815a001600d8001020207f40be81b700260554003800b005200240e3802b0502160427b85f700f25a2c002810900ce2b1a015c001001217bc01f4007824600a40058009038e072c0008007036e00aa003c04f04c25d1c003808501e63d54a7d8f8529ba02d41158f4702062a62004c001001205bca6e96fb04c201c40288045157600dc00d8ac7018e00d4208949715261ad4c9b404580020024b7d94dd008e162c02285ef061500d6005804f006a000400494dd2df605bc130807100a100de004800b000200a427b9177039206dc7cd40098052002427b8f30806b000c14080888013011c00580130002098400483e5015a05540808e0710de03840fe80e90336006c01a803705160164546834700da013a01bc4f7228100d60cd83e51fe23fa41458105151a0b04036842e801302b4000801302aa381c028800100260554005810103fa03a413080e110de381c0238029009613dc7d0800903d217dc068914120d6093c80c80f5011a00d401b8283011e11fcbdc403781d602141ec834706fa1b6c01b880708fa11fc3fc91a322fe087ca9e404bafde0002023c0010bea01ba005c00b01050116ab98a00807f00a40028014802f063401f400b8002005c0b781b72dc613dc005804f016a525c19e8a9301e20e5c7b290910592422a005c01b09ee00042fa96fb04c2005c0b78071137606dc00994dd03d200a400c833500660a04197818d0a9600fc28397eb275a290426180d9001652f41f28cc109c64d3c27c85dd037a338a01fc01b0052033c09a80d9010e3302019c019000206dc009802905ae0e6c0224017800217bc019801700020984b7d80290126040400d8005002a02fc04c403b9dce5d7200ac04d2f520052019c029005600042f780428057013c19e9497002e0004130810110de037c04d83e1010a001c3aa80bf0749005e00b80e3009d005e0008029006621bc08081fd02fa011c1cf8e070036004c19a80af1cee02a491a8205292e0ba438880eb002e049c16f8055050d005e61b804a802700ec6fe802b002e1e4c3c887190e1a1e5400096fb04c200fc03d8d6302de05ec14380c100ba004a01fc795009e1c5c01496e303fa04040348d7903a236da01dc073002d00ae0008029005639fc6fe81c9038a36440db8dd880570004014802b039a072c0e38dc5036e3602015c001005237ac0e981d51b6e06dc6bc40178f2a1e4c3c8802915762b1c04485d51bf90006014800109ee36ba000c029002e00ac00081b48057005c01485e70369005e014801729ba01f4014801729ba00041b0401782aa00a400b802b009e0a0401d80010ace04440448113157500ee00b802b009e00a4052859b0b3e167402d80cf026210bc19a875b127e0b9c01083a5019a014c01d402b80fe055402e856726f214440158063007e104402f813b0cee044435386cd11d646d403b402b864613f4015913280ff005c2a2800700fe039c052833d0aee021401f83e080ff005c2a28029019e04c400f807d8bce0d8200bc15509ee159c00b801b018901e6773813c802f006cab985bb1c4e5ea49bc807f00f6007c2d38017024500ee07580a7007501a60a6801909ba0e5c07c4063867a0f8c01fc6690ce603fc13c80690a0900ce01f80ec8047027427d922e800f00cc011808108364bec01497350f2a13dc031800702aa348403c4007836a001c0b7804280c704440a08111156e2aeca0080c68067008c040841b0822006c97d8029067a09cc067806315260f841f284f70222063c35a801506da24a449288470fbe2adc0618ac3018e62548dd8647156a0b4411982730f2a02e425380b326860ab42a785510065018e03e84f7019e047c011808108364bec0148795031e16e42dd85510cce018c1d3882b012501f627b80230102106c97d973500fa3484003816f012501f609484f70046020420d92fb0052159caf981b480f3036c01440238102106c97d8795019e047c08a84f7004601e403e807f0156041a03ec01b019e0454011801f024209cc3ca833d25f6020420d807902e60e6c1cb84f7023e00a409c8125036a0554055813f00fa18ec3fb861702e204ca03cc4f725f60d840144023867a4bec040841b019e09cc3ca812d09ee04540908023023e5bec130839100f217d4058813f025600a4021816f072e0e6c05d82f50c2e028a05dc0270bfa1fdc31d40b1a5f6020420d80cf0f2a048408f83910236575c056c4f70127010c01440878bba326a040c27324f9016e058805a809f013c04380810052024c07d91fb0075021e049808709ee0962049c0fb009e5fbc07d8087010200a40568093016b05bc00340ad81f6021c04080ad1bd23d840aa80b502ea17bc1ce40b581f602b47b08101010207f2056c0fb010e020401481c7000e05bc0ba8f551b86055451a40938396074480f4087810e))) (q (ReplayFast.packedGroup 4 0x46400f8151004a39dc03081f7001e079a003c005003603dc008833506c65e7c4fc9810800b001400385f50bce0962003c011000a4eb4067801b01ee004419a800506fe0dec12d83b5025e006403581530b02006c00f80a113f2003c267400580220cd400d80f70eb6054c003800b004e0284a7b81ef01ce042cbcf80052591002e00d80f70eb607cc2fa85e71735001e00380ce801316041468588800f006c07b815300220cd400c81ad076e51a4226801d2f3e378410e820500ca0e7a001c0c7000e000c004811115862ae47b58aba800f001c09140098012000c55d400980121f9c088800702460504005811080130444003812315861d1c004800bb08600a2004c111000e048c56187470f662aa4a008ab732622a4c22f987d0072035c32140078036001c00180c4800f2b1c0048007018e19ec067859d076e2f5c208872f25462afa004c0cf0ea6001c08880090822045c23a4009800e04441408029018e2aec2ea81a0800f031c0038a93009e002c3ca8a990e62004c105811101222ad455d937b0a2e002455c40138036000c07e4007809e001c54c8111018e006c72d8913236a004c01e80768027107488087e7157662d455c400b818e2a640058a93000e396c48d88cf13e62a32005c0dd009d00262ea802e800f031c027811101e6) (q (ReplayFast.packedGroup 3 0x1e002801b00ea03ac00382ad0011001e002801b00ea03ac07b80070b36033c2cf81390bea13dc008800b027e0dbc2b3400b8ce2015a004c01b01ee001c2cd85f10bea054c3ad80110016002473b80972d862e52005c005003601d407580f7000e166c067859f027217c42fa811f00220cd400c82d30cca19bc087800b005a006c07b8005002201ac49f8de106ca0072005c153066a008409b8b94800f001400d807501d6033c07b8153002202840138007001601ac007810b1729003e0a9875b066a00640a880251cee018400795f303cd002e013875b02a6160c2a583a90142047c00d83350032012409f80410cce) (ReplayFast.packedGroup 1 0xc000801100320cd4002801b01ee01d43ad815301d6001c2ce8123076e53bcc9f80272f3e604427b8487001a00c401297ff0919)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39371 : (runProg 6 (evenMask 217) (s39371,get4 s39371 0) p39371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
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
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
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
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h42 h46 h52 h64 h77 h78 h91 h96 h106 h111 h112 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,(R Z7141 u46 46),(R u1 Z4 1)⟩,⟨(R u1 Z819 1),(R (R Z4454 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1535,Z5302,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6294,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3645,(R (R Z7304 u77 77) u111 111),(R u68 Z171 68)⟩,⟨Z1070,(R Z4745 u78 78),Z1070,Z1070⟩,⟨(R u68 Z1848 68),Z5582,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z6594 u52 52),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3854,Z7502,(R u68 Z365 68)⟩,⟨Z1189,(R Z4891 u78 78),Z1189,Z1189⟩,⟨Z2016,Z5724,Z2016,Z2016⟩,⟨(R u57 Z2929 57),Z6782,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z602,Z4120,(R Z7806 u52 52),Z602⟩,⟨Z1340,(R Z5042 u115 115),Z1340,Z1340⟩,⟨(R Z2237 u111 111),Z6068,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 Z3097 128),(R Z6978 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3470,(R Z7179 u77 77),(R u65 Z23 65)⟩,⟨Z899,Z4482,Z899,Z899⟩,⟨Z1593,(R (R Z5349 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2609,Z6358,Z2609,Z2609⟩⟩,⟨⟨Z228,Z3710,(R (R Z7366 u46 46) u77 77),Z228⟩,⟨Z1110,(R Z4793 u78 78),Z1110,Z1110⟩,⟨(R u53 Z1891 53),(R (R Z5604 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2805,(R Z6657 u46 46),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z422 65),Z3880,Z7633,(R u65 Z422 65)⟩,⟨(R Z1230 u96 96),(R Z4932 u115 115),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2055 u48 48),(R Z5802 u115 115),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2945 121),(R Z6835 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z666,Z4187,(R (R Z7838 u46 46) u52 52),Z666⟩,⟨(R u91 Z1389 91),Z5114,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z6134,Z2276,Z2276⟩,⟨(R Z3183 u46 46),Z7042,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3531,(R Z7212 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z966 u115 115),(R Z4602 u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1712,(R (R Z5510 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z6456,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3739,(R Z7407 u46 46),Z281⟩,⟨Z1129,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1129,Z1129⟩,⟨Z1951,(R (R Z5631 u32 32) u96 96),Z1951,Z1951⟩,⟨(R u117 Z2847 117),Z6719,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4018 u78 78),(R (R Z7682 u46 46) u111 111),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4983 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5837,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2981 121),(R Z6885 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z715,(R (R Z4369 u32 32) u96 96),Z715,Z715⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u112 Z2376 112),Z6194,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3237,(R (R Z7066 u52 52) u77 77),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3586,Z7272,(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),Z4690,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,Z5536,Z1782,Z1782⟩,⟨(R u117 Z2741 117),(R Z6522 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z329,Z3803,(R Z7457 u46 46),Z329⟩,⟨Z1166,(R Z4855 u78 78),Z1166,Z1166⟩,⟨Z1975,Z5654,Z1975,Z1975⟩,⟨(R u128 Z2902 128),Z6749,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4086,Z7749,(R u4 Z557 4)⟩,⟨Z1319,Z5004,Z1319,Z1319⟩,⟨Z2194,Z5998,Z2194,Z2194⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z6922 u77 77),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z4428 u32 32) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R Z1498 u77 77),(R (R Z5246 u32 32) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2425 u48 48),(R Z6238 u77 77),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3333,(R Z7103 u46 46),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7152,(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R (R Z4458 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5311,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2580,Z6310,Z2580,Z2580⟩⟩,⟨⟨Z175,Z3674,(R Z7322 u77 77),Z175⟩,⟨Z1088,(R Z4749 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1857 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z6612,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3861,(R Z7518 u46 46),(R u68 Z372 68)⟩,⟨Z1205,(R Z4899 u78 78),Z1205,Z1205⟩,⟨Z2026,(R Z5738 u115 115),Z2026,Z2026⟩,⟨(R u121 Z2933 121),Z6788,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z614,(R (R Z4140 u32 32) u96 96),(R (R Z7815 u52 52) u111 111),Z614⟩,⟨(R u91 Z1373 91),(R Z5050 u115 115),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2241 u111 111),Z6082,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6997 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R (R Z7186 u52 52) u77 77),(R u65 Z29 65)⟩,⟨Z908,Z4520,Z908,Z908⟩,⟨(R u91 Z1597 91),Z5362,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2635 u52 52),Z6378,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z249,Z3718,(R (R Z7374 u77 77) u111 111),Z249⟩,⟨Z1117,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨(R u117 Z1907 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R Z6664 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,Z3884,Z7644,Z440⟩,⟨(R Z1234 u96 96),Z4941,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2059,(R Z5810 u115 115),Z2059,Z2059⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z6846 u52 52),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4204 u32 32) u96 96),(R (R (R Z7849 u46 46) u52 52) u111 111),(R Z677 u46 46)⟩,⟨(R u91 Z1393 91),(R (R Z5119 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨(R u128 Z3198 128),(R Z7049 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3543,(R Z7235 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),Z4616,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u42 Z1726 42),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2726 53),Z6476,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z306,Z3763,Z7428,Z306⟩,⟨Z1135,(R Z4838 u78 78),Z1135,Z1135⟩,⟨Z1961,(R (R Z5641 u32 32) u96 96),Z1961,Z1961⟩,⟨Z2869,Z6733,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z525 91),(R Z4046 u78 78),(R Z7708 u46 46),(R u91 Z525 91)⟩,⟨Z1290,(R (R Z4988 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u121 Z2121 121),(R Z5866 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),(R Z6897 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z719,Z4378,Z719,Z719⟩,⟨Z1458,(R (R Z5222 u32 32) u96 96),Z1458,Z1458⟩,⟨(R (R Z2399 u78 78) u106 106),Z6204,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3263 u111 111),Z7071,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3594,(R Z7283 u46 46),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),Z4716,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,Z5541,Z1813,Z1813⟩,⟨(R u117 Z2745 117),Z6549,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,Z3823,(R Z7464 u46 46),Z334⟩,⟨Z1174,(R Z4868 u78 78),Z1174,Z1174⟩,⟨Z1982,Z5679,Z1982,Z1982⟩,⟨Z2908,(R Z6764 u77 77),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z564 4),Z4097,(R Z7757 u52 52),(R u4 Z564 4)⟩,⟨Z1328,Z5010,Z1328,Z1328⟩,⟨Z2207,(R Z6013 u46 46),Z2207,Z2207⟩,⟨(R u128 Z3083 128),(R (R Z6930 u52 52) u77 77),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z758,(R (R Z4436 u32 32) u96 96),Z758,Z758⟩,⟨Z1506,Z5259,Z1506,Z1506⟩,⟨(R u112 Z2493 112),(R Z6256 u77 77),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3351,(R Z7115 u111 111),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,(R Z7160 u111 111),(R u1 Z13 1)⟩,⟨Z869,(R (R Z4463 u32 32) u96 96),Z869,Z869⟩,⟨Z1553,Z5339,Z1553,Z1553⟩,⟨Z2598,Z6330,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z192 1),Z3684,(R (R Z7339 u46 46) u77 77),(R u1 Z192 1)⟩,⟨Z1098,(R Z4767 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1863 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2782 117),(R Z6622 u52 52),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3868,Z7568,(R u68 Z379 68)⟩,⟨Z1209,(R Z4903 u78 78),Z1209,Z1209⟩,⟨Z2030,Z5748,Z2030,Z2030⟩,⟨(R u121 Z2937 121),(R Z6802 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z653,Z4154,(R Z7823 u46 46),Z653⟩,⟨(R u91 Z1377 91),Z5056,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2250,(R Z6092 u111 111),Z2250,Z2250⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7017,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,Z7194,(R u65 Z33 65)⟩,⟨Z915,(R Z4534 u115 115),Z915,Z915⟩,⟨Z1659,Z5389,Z1659,Z1659⟩,⟨Z2704,Z6422,Z2704,Z2704⟩⟩,⟨⟨Z257,Z3727,(R (R Z7385 u77 77) u111 111),Z257⟩,⟨Z1121,(R Z4823 u78 78),Z1121,Z1121⟩,⟨(R u117 Z1914 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z6678 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z469,(R Z3986 u78 78),(R Z7648 u46 46),Z469⟩,⟨(R u57 Z1254 57),Z4968,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2066,Z5815,Z2066,Z2066⟩,⟨(R u57 Z2953 57),(R Z6860 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,Z4266,Z707,Z707⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5124 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2320 u46 46),(R Z6158 u111 111),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3209,(R Z7056 u77 77),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3555,Z7252,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z4630 u115 115),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1750,(R (R Z5520 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u53 Z2731 53),(R Z6482 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z315,Z3780,Z7439,Z315⟩,⟨Z1155,(R (R Z4844 u78 78) u115 115),Z1155,Z1155⟩,⟨Z1966,(R (R (R Z5645 u32 32) u96 96) u115 115),Z1966,Z1966⟩,⟨(R Z2883 u64 64),Z6737,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4069 u32 32) u96 96),(R (R Z7730 u52 52) u111 111),(R u91 Z535 91)⟩,⟨Z1300,Z4993,Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z6902,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z723,Z4406,Z723,Z723⟩,⟨Z1470,(R (R Z5236 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2415,Z6214,Z2415,Z2415⟩,⟨(R u128 (R u112 Z3302 112) 128),(R Z7078 u46 46),(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3602,(R Z7294 u77 77),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R Z4734 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1817 u115 115),Z5556,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u117 Z2750 117),(R Z6562 u52 52),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3829,(R Z7475 u46 46),(R u4 Z341 4)⟩,⟨Z1178,(R Z4873 u78 78),Z1178,Z1178⟩,⟨Z1995,(R Z5698 u115 115),Z1995,Z1995⟩,⟨(R u57 Z2918 57),(R Z6769 u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4104 u115 115),(R (R Z7764 u46 46) u52 52),(R u68 Z580 68)⟩,⟨Z1332,(R Z5024 u115 115),Z1332,Z1332⟩,⟨Z2217,(R Z6022 u52 52),Z2217,Z2217⟩,⟨Z3087,Z6940,Z3087,Z3087⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4440 u32 32) u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1510,Z5277,Z1510,Z1510⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6270 u77 77),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3357,(R Z7125 u111 111),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R (R Z7167 u46 46) u111 111),(R u1 Z18 1)⟩,⟨Z888,(R (R Z4467 u32 32) u96 96),Z888,Z888⟩,⟨Z1573,(R (R Z5344 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2602,(R Z6340 u111 111),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z208 65),Z3692,(R Z7357 u77 77),(R u65 Z208 65)⟩,⟨Z1104,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨(R u53 Z1874 53),(R (R Z5599 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),(R Z6642 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R Z7593 u46 46),(R u1 Z398 1)⟩,⟨Z1218,Z4920,Z1218,Z1218⟩,⟨Z2046,Z5792,Z2046,Z2046⟩,⟨(R u121 Z2941 121),Z6823,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z658,Z4178,(R Z7833 u46 46),Z658⟩,⟨(R u91 Z1385 91),Z5079,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2267 u48 48),Z6114,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7028 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3505,(R Z7199 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z941 u27 27),Z4550,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1694 65),Z5413,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2715 u115 115),(R Z6434 u46 46),(R Z2715 u115 115),(R Z2715 u115 115)⟩⟩,⟨⟨(R Z276 u78 78),Z3733,(R (R (R Z7393 u46 46) u52 52) u77 77),(R Z276 u78 78)⟩,⟨Z1125,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1125,Z1125⟩,⟨(R Z1945 u46 46),(R (R (R Z5627 u32 32) u96 96) u115 115),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2834 117),(R (R Z6690 u46 46) u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7671 u52 52),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),Z4978,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2073 112),(R Z5829 u115 115),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2974 121),(R Z6874 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z711,Z4290,Z711,Z711⟩,⟨(R u91 Z1429 91),Z5163,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2344 u77 77) u111 111),Z6174,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R Z3232 u64 64),(R Z7062 u77 77),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3581,(R Z7262 u111 111),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),Z4640,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1763 u106 106),Z5529,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2737 117),Z6509,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z322,Z3787,Z7448,Z322⟩,⟨Z1161,(R Z4848 u78 78),Z1161,Z1161⟩,⟨Z1971,(R (R Z5649 u32 32) u96 96),Z1971,Z1971⟩,⟨Z2897,Z6743,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z548 4),Z4074,Z7743,(R u4 Z548 4)⟩,⟨Z1313,Z4999,Z1313,Z1313⟩,⟨(R (R u42 Z2157 42) u46 46),Z5970,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6910,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z737,(R (R Z4424 u32 32) u96 96),Z737,Z737⟩,⟨Z1474,(R (R (R Z5242 u32 32) u96 96) u115 115),Z1474,Z1474⟩,⟨Z2419,(R Z6224 u111 111),Z2419,Z2419⟩,⟨Z3317,Z7085,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3635,(R Z7298 u77 77),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R Z4739 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),Z5562,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z6582,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3837,(R (R Z7483 u46 46) u111 111),(R u4 Z351 4)⟩,⟨Z1182,(R Z4880 u78 78),Z1182,Z1182⟩,⟨Z2004,(R Z5720 u115 115),Z2004,Z2004⟩,⟨(R u57 Z2925 57),(R (R Z6776 u77 77) u111 111),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4113,Z7797,(R u68 Z587 68)⟩,⟨Z1336,Z5028,Z1336,Z1336⟩,⟨Z2225,(R Z6040 u77 77),Z2225,Z2225⟩,⟨Z3092,Z6964,Z3092,Z3092⟩⟩,⟨⟨(R u112 Z791 112),(R (R (R Z4449 u32 32) u96 96) u115 115),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1520,(R Z5287 u115 115),Z1520,Z1520⟩,⟨(R u112 (R Z2502 u111 111) 112),(R (R Z6280 u46 46) u77 77),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3376,Z7132,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7142 u111 111),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z4455 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1544,(R Z5303 u115 115),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6298,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3647,(R (R Z7305 u52 52) u77 77),(R u68 Z172 68)⟩,⟨Z1076,(R (R Z4746 u78 78) u115 115),Z1076,Z1076⟩,⟨(R u68 Z1851 68),Z5585,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z6602,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3858,Z7506,(R u68 Z366 68)⟩,⟨Z1192,(R Z4893 u78 78),Z1192,Z1192⟩,⟨Z2022,Z5729,Z2022,Z2022⟩,⟨(R u121 Z2930 121),Z6783,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z603,Z4126,(R Z7810 u52 52),Z603⟩,⟨(R u91 Z1368 91),Z5046,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2238 u111 111),Z6070,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3098,(R Z6980 u52 52),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3471,(R Z7181 u77 77),(R u65 Z24 65)⟩,⟨Z901,Z4510,Z901,Z901⟩,⟨Z1594,(R (R Z5350 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2610,Z6362,Z2610,Z2610⟩⟩,⟨⟨Z242,Z3712,(R (R Z7367 u77 77) u111 111),Z242⟩,⟨Z1113,(R Z4795 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1900 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,(R Z6658 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),Z3881,Z7637,(R u65 Z427 65)⟩,⟨Z1231,Z4934,Z1231,Z1231⟩,⟨(R Z2056 u48 48),Z5805,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2946,Z6842,Z2946,Z2946⟩⟩,⟨⟨Z669,(R (R Z4201 u32 32) u96 96),(R (R Z7840 u52 52) u111 111),Z669⟩,⟨(R u91 Z1390 91),(R (R Z5115 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2285 112),Z6138,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7043,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3534,(R Z7223 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z4606,Z970,Z970⟩,⟨(R u42 Z1720 42),(R (R Z5512 u32 32) u96 96),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u53 Z2722 53),Z6462,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z301,Z3741,(R Z7419 u46 46),Z301⟩,⟨Z1130,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1130,Z1130⟩,⟨Z1954,(R (R (R Z5638 u32 32) u96 96) u115 115),Z1954,Z1954⟩,⟨(R u117 Z2848 117),Z6721,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4026 u78 78),(R (R Z7685 u52 52) u111 111),(R Z518 u27 27)⟩,⟨(R u121 Z1279 121),(R (R Z4985 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5853 u115 115),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z2998 u106 106),Z6886,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z716,(R (R Z4370 u32 32) u96 96),Z716,Z716⟩,⟨Z1448,(R (R Z5195 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u112 Z2377 112),Z6196,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u128 Z3242 128),Z7068,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3589,(R Z7275 u111 111),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),Z4692,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z5538,Z1787,Z1787⟩,⟨(R u117 Z2742 117),(R Z6526 u52 52),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z330,Z3806,(R Z7458 u111 111),Z330⟩,⟨Z1167,(R Z4856 u78 78),Z1167,Z1167⟩,⟨Z1976,Z5655,Z1976,Z1976⟩,⟨(R u128 Z2903 128),Z6754,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4087,(R Z7750 u46 46),(R u4 Z560 4)⟩,⟨Z1325,(R Z5007 u115 115),Z1325,Z1325⟩,⟨Z2196,Z6002,Z2196,Z2196⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z6923 u77 77),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R Z4433 u32 32) u96 96),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R Z1499 u77 77),Z5249,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2426 u48 48),(R Z6246 u77 77),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3337,Z7108,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R Z7154 u46 46),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R Z4459 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5327 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2581 u52 52),Z6316,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3675,(R (R Z7328 u46 46) u77 77),(R u1 Z176 1)⟩,⟨Z1090,(R Z4750 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1859 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),(R Z6614 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3862,(R Z7520 u52 52),(R u68 Z373 68)⟩,⟨(R Z1206 u32 32),(R Z4900 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2027 u111 111),Z5742,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2934 121),(R Z6789 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z615,Z4142,Z7818,Z615⟩,⟨(R u91 Z1374 91),Z5052,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2242,(R Z6086 u46 46),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7005 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,Z7191,(R u65 Z30 65)⟩,⟨Z911,Z4522,Z911,Z911⟩,⟨(R u91 Z1598 91),Z5364,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2637 u52 52),(R Z6386 u46 46),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z250,Z3719,(R (R Z7379 u46 46) u77 77),Z250⟩,⟨Z1118,(R Z4815 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1909 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2810 53),(R Z6666 u52 52),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u42 Z453 42),Z3885,Z7645,(R u42 Z453 42)⟩,⟨Z1235,Z4950,Z1235,Z1235⟩,⟨(R u112 Z2061 112),Z5812,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2950 57),(R Z6852 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4258,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1394,(R (R Z5121 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2316 u46 46),Z6150,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 Z3199 128),(R Z7050 u111 111),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3546,(R Z7244 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4618,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u42 Z1729 42),(R (R Z5517 u32 32) u96 96),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2727 53),(R Z6477 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z307,Z3775,(R Z7430 u46 46),Z307⟩,⟨Z1137,(R Z4840 u78 78),Z1137,Z1137⟩,⟨Z1962,(R (R Z5642 u32 32) u96 96),Z1962,Z1962⟩,⟨Z2875,Z6734,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z529 91),Z4050,(R Z7719 u46 46),(R u91 Z529 91)⟩,⟨Z1291,(R (R Z4989 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u121 Z2123 121),(R Z5868 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R Z6898 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z720,Z4380,Z720,Z720⟩,⟨Z1459,Z5233,Z1459,Z1459⟩,⟨Z2412,Z6206,Z2412,Z2412⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7072,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3595,(R (R Z7287 u46 46) u111 111),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),Z4718,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1814 u115 115),Z5551,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 Z2747 117),(R Z6554 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3826,(R Z7465 u111 111),(R u4 Z335 4)⟩,⟨Z1175,(R Z4870 u78 78),Z1175,Z1175⟩,⟨Z1984,Z5683,Z1984,Z1984⟩,⟨(R u57 Z2914 57),(R Z6766 u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4098,(R Z7759 u46 46),(R u4 Z566 4)⟩,⟨Z1329,Z5011,Z1329,Z1329⟩,⟨Z2210,(R Z6014 u46 46),Z2210,Z2210⟩,⟨(R u128 Z3084 128),Z6934,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z759,(R (R Z4437 u32 32) u96 96),Z759,Z759⟩,⟨Z1507,Z5260,Z1507,Z1507⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z6260 u77 77),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3352,Z7118,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,(R Z7161 u52 52),(R u1 Z15 1)⟩,⟨Z879,(R (R Z4464 u32 32) u96 96),Z879,Z879⟩,⟨Z1567,(R (R Z5340 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2599,(R Z6334 u46 46),Z2599,Z2599⟩⟩,⟨⟨(R u1 Z193 1),Z3689,(R Z7343 u77 77),(R u1 Z193 1)⟩,⟨Z1100,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨(R u68 Z1864 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2783 117),Z6630,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z387,Z3873,(R Z7576 u52 52),Z387⟩,⟨Z1211,(R (R Z4908 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2033,Z5751,Z2033,Z2033⟩,⟨(R u121 Z2938 121),(R Z6814 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z654,Z4158,(R Z7824 u111 111),Z654⟩,⟨(R u91 Z1379 91),(R (R Z5060 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2252,(R Z6094 u52 52),Z2252,Z2252⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7018 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7196,(R u65 Z34 65)⟩,⟨Z917,Z4538,Z917,Z917⟩,⟨(R u1 Z1663 1),Z5391,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2705,Z6425,Z2705,Z2705⟩⟩,⟨⟨Z264,Z3729,(R (R Z7388 u46 46) u77 77),Z264⟩,⟨Z1122,(R Z4825 u78 78),Z1122,Z1122⟩,⟨(R u117 Z1917 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),(R Z6682 u52 52),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3987 u78 78),(R Z7649 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1256 u27 27),Z4970,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u112 Z2067 112),Z5816,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6865 u46 46),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z708,Z4270,Z708,Z708⟩,⟨(R u91 Z1422 91),(R (R Z5125 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2321,(R Z6162 u52 52),Z2321,Z2321⟩,⟨Z3211,(R Z7057 u77 77),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3560,(R Z7253 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z4634,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1760 u106 106),Z5521,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2732 53),(R Z6486 u52 52),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z316,Z3782,(R Z7440 u46 46),Z316⟩,⟨Z1157,(R Z4845 u78 78),Z1157,Z1157⟩,⟨Z1968,(R (R (R Z5646 u32 32) u96 96) u115 115),Z1968,Z1968⟩,⟨(R u128 Z2893 128),Z6738,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4070 u32 32) u96 96),Z7733,(R u91 Z538 91)⟩,⟨Z1302,Z4996,Z1302,Z1302⟩,⟨(R Z2131 u106 106),Z5958,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3028 121),Z6904,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨Z1471,(R (R Z5238 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2416,(R Z6218 u46 46),Z2416,Z2416⟩,⟨(R u128 (R u112 Z3304 112) 128),(R Z7079 u111 111),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3613,(R Z7295 u77 77),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R Z4735 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z6570,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3830,(R Z7476 u111 111),(R u4 Z345 4)⟩,⟨Z1179,(R Z4874 u78 78),Z1179,Z1179⟩,⟨Z1998,(R Z5701 u115 115),Z1998,Z1998⟩,⟨(R u57 Z2920 57),(R Z6773 u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4106,(R Z7773 u111 111),(R u68 Z581 68)⟩,⟨Z1333,Z5025,Z1333,Z1333⟩,⟨Z2219,Z6030,Z2219,Z2219⟩,⟨(R u128 Z3089 128),(R Z6942 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R (R Z4445 u32 32) u96 96),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1517,Z5282,Z1517,Z1517⟩,⟨(R u112 Z2498 112),(R Z6274 u77 77),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3359,(R Z7126 u52 52),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R (R Z7168 u46 46) u52 52),(R u65 Z20 65)⟩,⟨Z891,(R (R Z4468 u32 32) u96 96),Z891,Z891⟩,⟨(R u91 Z1590 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2605,(R Z6342 u52 52),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z213 65),Z3696,(R (R Z7358 u46 46) u77 77),(R u65 Z213 65)⟩,⟨Z1105,(R Z4787 u78 78),Z1105,Z1105⟩,⟨(R u53 Z1879 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),(R Z6646 u52 52),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3877,(R Z7619 u46 46),(R u1 Z401 1)⟩,⟨Z1221,(R (R Z4924 u32 32) u96 96),Z1221,Z1221⟩,⟨(R Z2051 u48 48),Z5793,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2942 121),(R Z6825 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z660,Z4182,(R Z7834 u111 111),Z660⟩,⟨(R u91 Z1386 91),Z5087,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 Z2273 112),Z6122,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3180 u64 64),(R (R Z7031 u46 46) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3527,(R Z7200 u52 52),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z945 91),Z4590,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u65 Z1698 65),Z5416,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2716 u115 115),(R Z6442 u52 52),(R Z2716 u115 115),(R Z2716 u115 115)⟩⟩,⟨⟨Z277,Z3735,(R (R (R Z7395 u52 52) u77 77) u111 111),Z277⟩,⟨Z1126,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨Z1947,(R (R Z5628 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u117 Z2835 117),(R (R Z6692 u46 46) u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z493,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7673,Z493⟩,⟨(R u121 Z1271 121),(R (R Z4979 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2076 112),(R Z5831 u115 115),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2976 121),(R Z6875 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z712,Z4298,Z712,Z712⟩,⟨(R u91 Z1430 91),Z5179,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2345 u77 77) u111 111),Z6176,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R Z3233 u64 64),(R Z7063 u77 77),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3582,(R Z7268 u46 46),(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),Z4646,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1764 u106 106),Z5530,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2738 117),Z6514,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z323,Z3789,(R Z7449 u46 46),Z323⟩,⟨Z1163,(R Z4850 u78 78),Z1163,Z1163⟩,⟨Z1972,(R (R Z5650 u32 32) u96 96),Z1972,Z1972⟩,⟨Z2898,(R Z6744 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z551 4),Z4076,(R Z7744 u46 46),(R u4 Z551 4)⟩,⟨Z1314,Z5000,Z1314,Z1314⟩,⟨(R (R u42 Z2159 42) u46 46),Z5981,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6913 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z739,(R (R Z4425 u32 32) u96 96),Z739,Z739⟩,⟨Z1475,(R (R Z5243 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2420,(R Z6226 u52 52),Z2420,Z2420⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3641,(R Z7301 u77 77),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R Z4740 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),Z5565,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),(R Z6586 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3839,(R (R Z7484 u46 46) u52 52),(R u4 Z352 4)⟩,⟨Z1183,(R Z4882 u78 78),Z1183,Z1183⟩,⟨Z2007,Z5721,Z2007,Z2007⟩,⟨(R u57 Z2926 57),(R (R Z6777 u52 52) u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4114,(R Z7801 u52 52),(R u68 Z589 68)⟩,⟨Z1337,Z5032,Z1337,Z1337⟩,⟨Z2230,Z6042,Z2230,Z2230⟩,⟨Z3093,Z6965,Z3093,Z3093⟩⟩,⟨⟨(R u112 Z793 112),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1526 u32 32),Z5288,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2507,(R (R Z6282 u77 77) u111 111),Z2507,Z2507⟩,⟨Z3382,(R Z7133 u46 46),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R Z7148 u46 46),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z4456 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5304 u115 115),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6302,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3651,(R Z7309 u77 77),(R u68 Z173 68)⟩,⟨Z1077,(R Z4747 u78 78),Z1077,Z1077⟩,⟨(R u68 Z1853 68),Z5586,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z6606,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3859,(R Z7510 u52 52),(R u68 Z367 68)⟩,⟨Z1198,(R (R Z4895 u78 78) u115 115),Z1198,Z1198⟩,⟨(R Z2024 u111 111),Z5730,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2931 121),Z6785,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z609,(R (R Z4137 u32 32) u96 96),(R (R Z7812 u46 46) u111 111),Z609⟩,⟨(R u91 Z1370 91),(R Z5047 u115 115),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2239,Z6077,Z2239,Z2239⟩,⟨Z3102,Z6982,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3472,(R (R Z7184 u46 46) u77 77),(R u65 Z25 65)⟩,⟨Z903,Z4518,Z903,Z903⟩,⟨Z1595,(R (R Z5351 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2611,Z6370,Z2611,Z2611⟩⟩,⟨⟨Z243,Z3713,(R (R Z7368 u52 52) u77 77),Z243⟩,⟨Z1114,(R Z4796 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),(R Z6660 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R Z7641 u52 52),(R u65 Z428 65)⟩,⟨(R Z1232 u96 96),Z4935,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2057,Z5806,Z2057,Z2057⟩,⟨(R u57 Z2947 57),(R Z6844 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4202 u32 32) u96 96),(R (R Z7843 u46 46) u111 111),(R Z675 u46 46)⟩,⟨(R u91 Z1391 91),(R (R Z5116 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2287 112),Z6142,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u128 Z3196 128),Z7046,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨Z88,Z3538,(R Z7224 u111 111),Z88⟩,⟨(R u4 Z973 4),Z4610,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u42 Z1723 42),(R (R Z5513 u32 32) u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2724 53),Z6470,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z302,Z3756,Z7423,Z302⟩,⟨Z1132,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1132,Z1132⟩,⟨Z1957,(R (R Z5639 u32 32) u96 96),Z1957,Z1957⟩,⟨(R Z2857 u115 115),(R Z6727 u46 46),(R Z2857 u115 115),(R Z2857 u115 115)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4038 u78 78),(R Z7693 u46 46),(R Z519 u27 27)⟩,⟨(R u121 Z1280 121),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z5856 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,Z6889,Z2999,Z2999⟩⟩,⟨⟨Z717,(R (R Z4371 u32 32) u96 96),Z717,Z717⟩,⟨Z1450,Z5199,Z1450,Z1450⟩,⟨Z2382,Z6200,Z2382,Z2382⟩,⟨(R u128 Z3244 128),Z7069,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3591,(R Z7279 u46 46),(R u4 Z155 4)⟩,⟨Z1023,(R Z4706 u115 115),Z1023,Z1023⟩,⟨Z1796,Z5539,Z1796,Z1796⟩,⟨(R u117 Z2743 117),Z6538,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z332,Z3808,Z7462,Z332⟩,⟨Z1169,(R Z4857 u78 78),Z1169,Z1169⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨Z2904,(R Z6760 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z561 4),Z4088,(R Z7751 u111 111),(R u4 Z561 4)⟩,⟨Z1326,Z5008,Z1326,Z1326⟩,⟨Z2198,Z6006,Z2198,Z2198⟩,⟨(R Z3075 u64 64),(R (R Z6928 u46 46) u77 77),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4434 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1500,Z5250,Z1500,Z1500⟩,⟨(R u112 Z2491 112),(R Z6250 u77 77),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3339,Z7112,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3424,(R Z7155 u111 111),(R u1 Z11 1)⟩,⟨Z859,(R (R Z4461 u32 32) u96 96),Z859,Z859⟩,⟨(R Z1551 u78 78),Z5329,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2582 u52 52),Z6318,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u1 Z180 1),Z3677,(R Z7333 u77 77),(R u1 Z180 1)⟩,⟨Z1093,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨(R u68 Z1860 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2780 117),(R Z6618 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3863,(R Z7527 u46 46),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),(R Z4901 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2028 u111 111),(R Z5745 u115 115),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2935 121),(R Z6790 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z622,Z4143,(R Z7819 u46 46),Z622⟩,⟨(R u91 Z1375 91),Z5053,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u42 Z2245 42),(R Z6088 u46 46),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7006 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z7192,(R u65 Z31 65)⟩,⟨Z913,Z4524,Z913,Z913⟩,⟨Z1599,Z5382,Z1599,Z1599⟩,⟨Z2639,(R Z6394 u52 52),Z2639,Z2639⟩⟩,⟨⟨Z251,Z3721,(R (R Z7380 u77 77) u111 111),Z251⟩,⟨Z1119,(R Z4817 u78 78),Z1119,Z1119⟩,⟨(R u117 Z1911 117),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2817 53),(R Z6673 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u42 Z459 42),(R Z3974 u78 78),Z7646,(R u42 Z459 42)⟩,⟨(R u57 Z1242 57),Z4951,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2064 112),Z5813,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2951 57),Z6856,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,(R (R Z4261 u32 32) u96 96),Z705,Z705⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5122 u32 32) u96 96) u115 115),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2318 u46 46),(R Z6154 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 Z3200 128),(R Z7053 u77 77),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3548,(R Z7245 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z4626,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R (R Z5518 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u53 Z2728 53),(R Z6478 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z310,Z3776,(R Z7432 u52 52),Z310⟩,⟨Z1152,(R Z4841 u78 78),Z1152,Z1152⟩,⟨Z1963,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1963,Z1963⟩,⟨(R (R Z2880 u52 52) u64 64),Z6735,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u91 Z531 91),Z4058,(R Z7723 u46 46),(R u91 Z531 91)⟩,⟨Z1296,(R (R Z4990 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u121 Z2125 121),Z5871,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),(R Z6899 u52 52),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z721,Z4386,Z721,Z721⟩,⟨Z1464,Z5234,Z1464,Z1464⟩,⟨Z2413,Z6210,Z2413,Z2413⟩,⟨(R u128 (R u112 Z3296 112) 128),Z7076,(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3596,(R (R Z7288 u46 46) u52 52),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),Z4726,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1815 u115 115),Z5553,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2748 117),(R Z6556 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3827,(R Z7470 u46 46),(R u4 Z339 4)⟩,⟨Z1176,(R (R Z4871 u78 78) u115 115),Z1176,Z1176⟩,⟨Z1986,Z5686,Z1986,Z1986⟩,⟨(R u57 Z2916 57),(R Z6767 u77 77),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4100,(R Z7760 u111 111),(R u68 Z574 68)⟩,⟨Z1330,Z5021,Z1330,Z1330⟩,⟨Z2212,(R Z6016 u46 46),Z2212,Z2212⟩,⟨(R u128 Z3085 128),Z6936,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z760,(R (R Z4438 u32 32) u96 96),Z760,Z760⟩,⟨Z1508,(R Z5263 u115 115),Z1508,Z1508⟩,⟨(R u112 Z2495 112),(R Z6262 u77 77),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3353,Z7123,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R Z7163 u46 46),(R u1 Z16 1)⟩,⟨Z882,(R (R Z4465 u32 32) u96 96),Z882,Z882⟩,⟨Z1568,(R (R Z5341 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2600,(R Z6336 u46 46),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z202 65),Z3690,(R (R Z7349 u46 46) u77 77),(R u65 Z202 65)⟩,⟨Z1101,(R Z4775 u78 78),Z1101,Z1101⟩,⟨Z1865,(R (R Z5596 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u117 Z2784 117),Z6634,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R Z7584 u46 46),(R u1 Z389 1)⟩,⟨Z1212,Z4912,Z1212,Z1212⟩,⟨Z2036,Z5752,Z2036,Z2036⟩,⟨(R u121 Z2939 121),(R Z6816 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z655,Z4166,(R (R Z7827 u46 46) u111 111),Z655⟩,⟨(R u91 Z1381 91),Z5072,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u42 Z2256 42),(R Z6106 u77 77),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7023 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3501,Z7197,(R u4 (R u1 Z36 1) 4)⟩,⟨Z924,Z4542,Z924,Z924⟩,⟨(R u65 Z1689 65),(R Z5408 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2713 u115 115),Z6426,(R Z2713 u115 115),(R Z2713 u115 115)⟩⟩,⟨⟨Z270,Z3730,(R (R Z7389 u77 77) u111 111),Z270⟩,⟨Z1123,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨Z1924,(R (R Z5624 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2821 53),(R Z6684 u52 52),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3988 u78 78),(R Z7650 u52 52),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4973,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2070 112),(R Z5823 u115 115),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2955 57),(R Z6870 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z709,Z4278,Z709,Z709⟩,⟨(R u91 Z1423 91),(R (R Z5126 u32 32) u96 96),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2326,(R Z6170 u77 77),Z2326,Z2326⟩,⟨Z3230,(R Z7058 u77 77),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3563,(R Z7254 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z4636,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1761,Z5524,Z1761,Z1761⟩,⟨(R u53 Z2735 53),Z6494,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,Z3784,(R Z7442 u52 52),Z317⟩,⟨Z1158,(R Z4846 u78 78),Z1158,Z1158⟩,⟨Z1969,(R (R Z5647 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u128 Z2894 128),Z6740,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z541,(R (R Z4071 u32 32) u96 96),Z7736,Z541⟩,⟨Z1305,(R Z4997 u115 115),Z1305,Z1305⟩,⟨(R u42 Z2138 42),Z5962,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6907,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z725,(R (R Z4421 u32 32) u96 96),Z725,Z725⟩,⟨Z1472,(R (R Z5239 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2417,(R Z6220 u46 46),Z2417,Z2417⟩,⟨(R u128 (R u112 Z3307 112) 128),(R Z7080 u52 52),(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3620,(R Z7296 u77 77),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R Z4737 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),Z5558,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z6577,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3833,(R Z7479 u46 46),(R u4 Z346 4)⟩,⟨Z1180,(R Z4875 u78 78),Z1180,Z1180⟩,⟨Z2001,Z5717,Z2001,Z2001⟩,⟨(R u57 Z2921 57),(R Z6774 u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4108,(R Z7788 u111 111),(R u68 Z583 68)⟩,⟨Z1334,Z5026,Z1334,Z1334⟩,⟨Z2223,Z6034,Z2223,Z2223⟩,⟨(R u128 Z3090 128),(R Z6943 u111 111),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z4446 u32 32) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1518,Z5283,Z1518,Z1518⟩,⟨(R u128 (R u112 Z2499 112) 128),(R (R Z6277 u46 46) u77 77),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3373,Z7128,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R Z7173 u77 77),(R u65 Z21 65)⟩,⟨Z895,Z4470,Z895,Z895⟩,⟨(R u91 Z1591 91),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2607,Z6350,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),Z3707,(R (R Z7359 u77 77) u111 111),(R u65 Z214 65)⟩,⟨Z1107,(R Z4788 u78 78),Z1107,Z1107⟩,⟨(R u53 Z1885 53),(R (R Z5602 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),Z6654,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3878,(R Z7623 u46 46),(R u65 Z415 65)⟩,⟨Z1224,Z4925,Z1224,Z1224⟩,⟨(R Z2052 u48 48),Z5794,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2943 121),(R Z6826 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z663,Z4184,(R Z7835 u52 52),Z663⟩,⟨(R u91 Z1387 91),(R (R Z5102 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2274 112),Z6126,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7034 u52 52) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3528,Z7205,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z948 91),Z4592,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1700 65),Z5417,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2717 u115 115),Z6450,(R Z2717 u115 115),(R Z2717 u115 115)⟩⟩,⟨⟨(R Z279 u78 78),Z3737,Z7399,(R Z279 u78 78)⟩,⟨Z1127,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1127,Z1127⟩,⟨(R Z1948 u46 46),(R (R Z5629 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2836 117),(R (R Z6694 u46 46) u52 52),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7674 u46 46),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4980 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2079,Z5834,Z2079,Z2079⟩,⟨(R u121 Z2977 121),(R (R Z6878 u46 46) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z713,Z4302,Z713,Z713⟩,⟨Z1435,(R Z5184 u115 115),Z1435,Z1435⟩,⟨(R Z2346 u77 77),Z6182,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3234 u64 64),(R (R Z7064 u46 46) u77 77),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3583,(R Z7269 u111 111),(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),Z4648,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨(R u117 Z2739 117),(R Z6518 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z327,Z3792,(R Z7450 u111 111),Z327⟩,⟨Z1164,(R Z4851 u78 78),Z1164,Z1164⟩,⟨Z1973,(R (R Z5651 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u128 Z2899 128),(R Z6745 u111 111),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4078,(R Z7745 u111 111),(R u4 Z554 4)⟩,⟨Z1316,Z5001,Z1316,Z1316⟩,⟨(R (R u42 Z2161 42) u46 46),Z5982,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z3052,(R Z6914 u111 111),Z3052,Z3052⟩⟩,⟨⟨Z748,(R (R Z4426 u32 32) u96 96),Z748,Z748⟩,⟨Z1495,(R (R Z5244 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2421,(R Z6234 u77 77),Z2421,Z2421⟩,⟨Z3325,(R Z7091 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3642,(R Z7302 u77 77),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z4742 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),(R Z5572 u115 115),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),(R Z6588 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3840,(R (R Z7486 u52 52) u111 111),(R u4 Z353 4)⟩,⟨Z1185,(R (R Z4889 u78 78) u115 115),Z1185,Z1185⟩,⟨Z2010,Z5722,Z2010,Z2010⟩,⟨(R u57 Z2927 57),Z6780,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4116,(R Z7804 u46 46),(R u68 Z590 68)⟩,⟨Z1338,Z5034,Z1338,Z1338⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨(R u128 Z3095 128),Z6972,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4451 u32 32) u96 96) u115 115),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1531,Z5289,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6284 u77 77) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R Z7134 u111 111),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R Z7150 u52 52),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z4457 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1548 u96 96),(R Z5305 u115 115),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2560,Z6306,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z174 68),Z3671,(R (R Z7316 u46 46) u77 77),(R u68 Z174 68)⟩,⟨Z1087,(R Z4748 u78 78),Z1087,Z1087⟩,⟨(R u68 Z1854 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),Z6610,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3860,Z7512,(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R (R Z4896 u78 78) u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2025 u111 111),Z5731,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2932 121),Z6787,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z612,(R (R Z4138 u32 32) u96 96),(R (R Z7813 u46 46) u52 52),Z612⟩,⟨(R u91 Z1372 91),(R Z5049 u115 115),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2240 u111 111),Z6078,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6995,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3475,(R (R Z7185 u77 77) u111 111),(R u65 Z28 65)⟩,⟨Z905,Z4519,Z905,Z905⟩,⟨(R u91 Z1596 91),Z5359,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2634 u52 52),Z6377,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z248,Z3716,(R (R Z7373 u46 46) u77 77),Z248⟩,⟨Z1116,(R Z4798 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1905 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R Z6662 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z436 u77 77),Z3883,Z7643,(R Z436 u77 77)⟩,⟨(R Z1233 u96 96),(R (R Z4939 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2058 112),(R Z5809 u115 115),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2948 57),(R Z6845 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4203 u32 32) u96 96),(R (R Z7844 u46 46) u52 52),(R Z676 u46 46)⟩,⟨(R u91 Z1392 91),(R (R Z5118 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2292 u106 106),Z6145,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3197 128),Z7048,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3540,Z7228,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),Z4614,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1724,(R (R Z5515 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u53 Z2725 53),Z6474,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z303,Z3757,Z7424,Z303⟩,⟨Z1134,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1134,Z1134⟩,⟨Z1959,(R (R Z5640 u32 32) u96 96),Z1959,Z1959⟩,⟨Z2859,(R Z6732 u77 77),Z2859,Z2859⟩⟩,⟨⟨Z523,(R Z4042 u78 78),(R Z7695 u52 52),Z523⟩,⟨Z1288,(R (R Z4987 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z5862,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3000 57),Z6891,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z718,Z4374,Z718,Z718⟩,⟨Z1453,Z5207,Z1453,Z1453⟩,⟨(R u112 Z2388 112),Z6202,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u128 Z3246 128),Z7070,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3593,(R Z7280 u111 111),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),Z4714,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1802,Z5540,Z1802,Z1802⟩,⟨(R u117 Z2744 117),Z6546,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z333,Z3809,Z7463,Z333⟩,⟨Z1172,(R Z4858 u78 78),Z1172,Z1172⟩,⟨Z1978,Z5678,Z1978,Z1978⟩,⟨(R u128 Z2905 128),(R Z6761 u111 111),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4092,(R Z7755 u46 46),(R u4 Z563 4)⟩,⟨Z1327,Z5009,Z1327,Z1327⟩,⟨Z2200,Z6010,Z2200,Z2200⟩,⟨(R (R Z3078 u52 52) u64 64),(R (R Z6929 u77 77) u111 111),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4435 u32 32) u96 96),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1505,Z5257,Z1505,Z1505⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z6254 u77 77),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3341,(R Z7114 u46 46),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,(R Z7159 u46 46),(R u1 Z12 1)⟩,⟨Z864,(R (R Z4462 u32 32) u96 96),Z864,Z864⟩,⟨(R (R Z1552 u78 78) u96 96),Z5336,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2585,Z6326,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3683,(R Z7337 u77 77),(R u1 Z186 1)⟩,⟨Z1097,(R Z4762 u78 78),Z1097,Z1097⟩,⟨(R u68 Z1862 68),(R (R (R Z5593 u32 32) u96 96) u115 115),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2781 117),(R Z6620 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3866,(R Z7542 u46 46),(R u68 Z378 68)⟩,⟨(R Z1208 u32 32),(R Z4902 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2029 u111 111),(R Z5746 u115 115),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2936 121),(R Z6791 u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z623,Z4146,(R Z7820 u111 111),Z623⟩,⟨(R u91 Z1376 91),Z5054,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u42 Z2246 42),(R Z6090 u111 111),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7012 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7193,(R u65 Z32 65)⟩,⟨Z914,Z4530,Z914,Z914⟩,⟨(R Z1603 u96 96),Z5386,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2703,Z6418,Z2703,Z2703⟩⟩,⟨⟨Z254,Z3725,(R (R Z7384 u46 46) u77 77),Z254⟩,⟨Z1120,(R Z4822 u78 78),Z1120,Z1120⟩,⟨(R u117 Z1913 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),(R Z6674 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z461,(R Z3978 u78 78),Z7647,Z461⟩,⟨(R u57 Z1253 57),(R (R Z4966 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2065 112),Z5814,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z6859 u46 46),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z706,(R (R Z4262 u32 32) u96 96),Z706,Z706⟩,⟨(R Z1418 u27 27),(R (R Z5123 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2319 u46 46),(R Z6156 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3203,(R Z7055 u77 77),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,Z7250,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),Z4628,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1744,(R (R Z5519 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u53 Z2729 53),(R Z6480 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z311,Z3778,Z7434,Z311⟩,⟨Z1153,(R Z4843 u78 78),Z1153,Z1153⟩,⟨Z1965,(R (R (R Z5644 u32 32) u96 96) u115 115),Z1965,Z1965⟩,⟨(R (R Z2881 u52 52) u64 64),Z6736,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z532,Z4066,(R (R Z7727 u46 46) u111 111),Z532⟩,⟨Z1299,Z4991,Z1299,Z1299⟩,⟨(R u121 Z2126 121),(R Z5947 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),(R Z6901 u77 77),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z722,Z4398,Z722,Z722⟩,⟨Z1469,(R (R Z5235 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2414,Z6212,Z2414,Z2414⟩,⟨(R u128 (R u112 Z3298 112) 128),Z7077,(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3599,(R (R Z7290 u52 52) u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),Z4730,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1816 u115 115),Z5555,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2749 117),(R Z6560 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3828,Z7474,(R u4 Z340 4)⟩,⟨Z1177,(R Z4872 u78 78),Z1177,Z1177⟩,⟨Z1988,Z5696,Z1988,Z1988⟩,⟨(R u57 Z2917 57),(R Z6768 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4102 u115 115),(R (R Z7763 u46 46) u111 111),(R u68 Z577 68)⟩,⟨Z1331,Z5023,Z1331,Z1331⟩,⟨Z2213,(R Z6018 u111 111),Z2213,Z2213⟩,⟨Z3086,Z6937,Z3086,Z3086⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4439 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1509,Z5267,Z1509,Z1509⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z6266 u77 77),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3355,(R Z7124 u46 46),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R Z7164 u111 111),(R u1 Z17 1)⟩,⟨Z885,(R (R Z4466 u32 32) u96 96),Z885,Z885⟩,⟨Z1569,(R (R Z5343 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2601,(R Z6338 u111 111),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z207 65),Z3691,(R Z7356 u77 77),(R u65 Z207 65)⟩,⟨Z1102,(R Z4781 u78 78),Z1102,Z1102⟩,⟨Z1871,(R (R Z5597 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2785 117),(R Z6638 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R Z7586 u52 52),(R u1 Z392 1)⟩,⟨Z1215,Z4915,Z1215,Z1215⟩,⟨Z2040,(R Z5791 u115 115),Z2040,Z2040⟩,⟨(R u121 Z2940 121),Z6819,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z657,(R Z4171 u115 115),(R (R Z7828 u46 46) u52 52),Z657⟩,⟨(R u91 Z1384 91),(R (R Z5075 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u42 Z2258 42),Z6110,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3158,(R Z7027 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3503,(R Z7198 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z938 u27 27),Z4546,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1692 65),(R Z5409 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2714 u115 115),Z6432,(R Z2714 u115 115),(R Z2714 u115 115)⟩⟩,⟨⟨(R Z275 u78 78),Z3732,(R (R (R Z7392 u46 46) u77 77) u111 111),(R Z275 u78 78)⟩,⟨Z1124,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨Z1937,(R (R Z5626 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R (R Z6689 u46 46) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7663 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1268 121),Z4977,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2071 112),(R Z5828 u115 115),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z6871 u111 111),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z710,Z4282,Z710,Z710⟩,⟨(R u91 Z1424 91),Z5134,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2342 u111 111),(R Z6172 u77 77),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3231,(R Z7060 u77 77),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3566,(R Z7261 u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),Z4638,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1762 u106 106),Z5526,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2736 53),Z6502,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z321,Z3786,Z7447,Z321⟩,⟨Z1160,(R Z4847 u78 78),Z1160,Z1160⟩,⟨Z1970,(R (R Z5648 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u128 Z2896 128),Z6742,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z546,(R (R Z4072 u32 32) u96 96),(R Z7737 u46 46),Z546⟩,⟨Z1311,Z4998,Z1311,Z1311⟩,⟨(R u42 Z2151 42),(R Z5966 u77 77),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z3037 121),Z6908,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z736,(R (R Z4422 u32 32) u96 96),Z736,Z736⟩,⟨Z1473,(R (R Z5241 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2418,(R Z6222 u111 111),Z2418,Z2418⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7084,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,(R Z7297 u77 77),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),Z5560,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,Z6578,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3835,(R Z7480 u111 111),(R u4 Z347 4)⟩,⟨Z1181,(R Z4877 u78 78),Z1181,Z1181⟩,⟨Z2003,Z5719,Z2003,Z2003⟩,⟨(R u57 Z2922 57),(R (R Z6775 u46 46) u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4112,(R (R Z7791 u46 46) u111 111),(R u68 Z586 68)⟩,⟨Z1335,Z5027,Z1335,Z1335⟩,⟨Z2224,(R Z6038 u77 77),Z2224,Z2224⟩,⟨(R u128 Z3091 128),Z6949,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4448 u32 32) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1519,Z5284,Z1519,Z1519⟩,⟨(R u128 (R u112 Z2500 112) 128),(R (R Z6278 u46 46) u77 77),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3375,Z7131,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R Z7178 u77 77),(R u65 Z22 65)⟩,⟨Z897,Z4478,Z897,Z897⟩,⟨(R u91 Z1592 91),(R (R Z5348 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2608,Z6354,Z2608,Z2608⟩⟩,⟨⟨(R Z225 u77 77),Z3708,(R (R Z7360 u52 52) u77 77),(R Z225 u77 77)⟩,⟨Z1108,(R Z4791 u78 78),Z1108,Z1108⟩,⟨(R u53 Z1888 53),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2789 117),Z6656,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,(R (R Z7627 u46 46) u111 111),(R u65 Z421 65)⟩,⟨(R Z1229 u96 96),Z4928,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2054 u48 48),Z5795,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2944 121),Z6829,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z664,Z4186,(R (R Z7837 u46 46) u111 111),Z664⟩,⟨(R u91 Z1388 91),Z5109,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2275 112),Z6130,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7038,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3530,(R Z7211 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z954 91),Z4598,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1703 65),(R (R Z5509 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2718,Z6454,Z2718,Z2718⟩⟩,⟨⟨(R Z280 u78 78),Z3738,Z7400,(R Z280 u78 78)⟩,⟨Z1128,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),Z1128,Z1128⟩,⟨(R Z1949 u46 46),(R (R Z5630 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R (R Z6702 u52 52) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z515,(R Z4006 u78 78),(R Z7678 u46 46),Z515⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4982 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2083,Z5836,Z2083,Z2083⟩,⟨(R u121 Z2979 121),(R (R Z6879 u46 46) u52 52),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z714,Z4310,Z714,Z714⟩,⟨(R Z1446 u96 96),Z5191,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2347 u77 77) u111 111),Z6190,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R Z3235 u64 64),(R (R Z7065 u77 77) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3585,(R Z7270 u52 52),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),Z4682,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1771,Z5534,Z1771,Z1771⟩,⟨(R u117 Z2740 117),(R Z6520 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z328,Z3801,(R Z7451 u52 52),Z328⟩,⟨Z1165,(R Z4853 u78 78),Z1165,Z1165⟩,⟨Z1974,(R (R Z5652 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u128 Z2900 128),(R Z6746 u52 52),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4080,(R Z7746 u52 52),(R u4 Z555 4)⟩,⟨Z1317,Z5003,Z1317,Z1317⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨Z3062,(R Z6917 u77 77),Z3062,Z3062⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4427 u32 32) u96 96),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R Z1496 u77 77),(R (R Z5245 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2422 u48 48),(R Z6236 u77 77),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3331,Z7097,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3644,(R (R Z7303 u46 46) u77 77),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R Z4743 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),Z5573,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),(R Z6592 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3841,(R Z7497 u46 46),(R u68 Z361 68)⟩,⟨Z1186,(R Z4890 u78 78),Z1186,Z1186⟩,⟨Z2013,Z5723,Z2013,Z2013⟩,⟨(R u57 Z2928 57),Z6781,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4118,(R Z7805 u111 111),(R u68 Z592 68)⟩,⟨Z1339,Z5035,Z1339,Z1339⟩,⟨(R Z2236 u111 111),Z6054,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u128 Z3096 128),Z6976,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4453 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1533,Z5291,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6286 u52 52) u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R Z7135 u52 52),Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39371 ok39371)
