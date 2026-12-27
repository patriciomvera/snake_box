import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s34515 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326265) (lf 90117) (lf 90117)) (node (lf 10847144912192706764806) (lf 125352379449351) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8560262142083443769540) (lf 8855446081551400173658) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227497) (lf 6789122473134578204686) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 11879669903) (lf 9371765743541136310324) (lf 11879669903) (lf 11879669903)) (node (lf 44535523155985) (lf 1022424877082640398) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 7305739397988488773654) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 1080962875541815348) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 9371981917422762115126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 846766896543399972) (lf 8120901705) (lf 8120901705)) (node (lf 8121147495) (lf 1153018272636338212) (lf 8121147495) (lf 8121147495))) (node (node (lf 103364831641740) (lf 1135019265344110668) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228358177) (lf 927853681478058060) (lf 4228358177) (lf 4228358177)) (node (lf 141302345490649) (lf 1022424880303865918) (lf 141302345490649) (lf 141302345490649)) (node (lf 3547567) (lf 7969876248729490063420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 138547525812344) (lf 7046766629) (lf 7046766629)) (node (lf 5436448837) (lf 9371972933313251541088) (lf 5436448837) (lf 5436448837)) (node (lf 1080992019110232232) (lf 1153035863346249742) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731336846) (lf 1008905279020646452) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132506252353743) (lf 1022420479438716948) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 1153043560464629782) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 819738705199775878) (lf 100064484589622) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669479) (lf 119860592590926) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020317460381850) (lf 1022425978204897318) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496543862660726840) (lf 7010609516003201613862) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14966841499) (lf 113258758340686) (lf 14966841499) (lf 14966841499)) (node (lf 14161584323) (lf 9298185946023162839116) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 140750776721478) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 8560262135479863541828) (lf 3260687) (lf 3260687)))) (node (node (node (lf 122887) (lf 3473751) (lf 122887) (lf 122887)) (node (lf 1417387) (lf 113261241024556) (lf 1417387) (lf 1417387)) (node (lf 1062963875027648652) (lf 1144040757646000230) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859755) (lf 7231862348601457147924) (lf 1859755) (lf 1859755))) (node (node (lf 1695887) (lf 131950455947269) (lf 1695887) (lf 1695887)) (node (lf 1466419) (lf 1144013269855305780) (lf 1466419) (lf 1466419)) (node (lf 712787) (lf 1022425977131155478) (lf 712787) (lf 712787)) (node (lf 974899) (lf 1153011675298037792) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 15436144742) (lf 10805780629) (lf 10805780629)) (node (lf 3825655849) (lf 123159932829786) (lf 3825655849) (lf 3825655849)) (node (lf 53332690001999) (lf 1044959919931719728) (lf 53332690001999) (lf 53332690001999)) (node (lf 1139548161054703804) (lf 1153024870511509552) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15100813465) (lf 8926462038) (lf 15100813465) (lf 15100813465)) (node (lf 56630151012419) (lf 8265123242996786741326) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108474179749) (lf 140752723886174) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195163) (lf 1153043564893814872) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605869320014184452) (lf 3539301) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 8265123224305089069100) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 1022424876948422668) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177901) (lf 1153029266679037972) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 94567060668460) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 1035927976699150390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063285182484) (lf 1022408385615937568) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2007157) (lf 7010609512704666730528) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 17046757502) (lf 14698111123) (lf 14698111123)) (node (lf 8389107765) (lf 138553766936676) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 855787289937690684) (lf 14967070927) (lf 14967070927)) (node (lf 141304359002353) (lf 8560136028093227171896) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 99517145063587) (lf 119855828107354) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436416069) (lf 1035947767908483158) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 7969822179145682452492) (lf 135805189808295) (lf 135805189808295)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3440961) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 1144039658604183652) (lf 12282290339) (lf 12282290339)) (node (lf 6107553867) (lf 1026940569861783642) (lf 6107553867) (lf 6107553867)) (node (lf 108807456308923179341512744) (lf 7674593210272011567118) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885804043) (lf 3359091) (lf 2885804043) (lf 2885804043)) (node (lf 12819243151) (lf 119858847760436) (lf 12819243151) (lf 12819243151)) (node (lf 62128917192781) (lf 1022439170734014478) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958119) (lf 1153022669743390742) (lf 1958119) (lf 1958119))) (node (node (lf 10182836929063844724740) (lf 1135006071204577332) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 9372080996614564446262) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159866572952) (lf 1022425978070679588) (lf 123159866572952) (lf 123159866572952)) (node (lf 8523800663) (lf 1153022670682914852) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966595739) (lf 113258758062158) (lf 14966595739) (lf 14966595739)) (node (lf 4094107697) (lf 8265123241897275113548) (lf 4094107697) (lf 4094107697)) (node (lf 141302345490593) (lf 1044959920871243838) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260681) (lf 1153040264479834172) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3457359) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 1144052852877934716) (lf 11342766245) (lf 11342766245)) (node (lf 100344827885064449117683724) (lf 9372081019704308629600) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909387) (lf 1153049057485979662) (lf 909387) (lf 909387))) (node (node (lf 13758472331) (lf 3441021) (lf 13758472331) (lf 13758472331)) (node (lf 7583703085) (lf 8412724202890844700724) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353741) (lf 1022435872601735188) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 7969786158045244817434) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410071) (lf 13691297868) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322647) (lf 131955220676686) (lf 135802505322647) (lf 135802505322647)) (node (lf 8389402715) (lf 140752723427366) (lf 8389402715) (lf 8389402715)) (node (lf 1007707) (lf 1153035864956862502) (lf 1007707) (lf 1007707))) (node (node (lf 14966841487) (lf 1144027564110495822) (lf 14966841487) (lf 14966841487)) (node (lf 1613893) (lf 9371981929517390020684) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 1022439175163199568) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 8560226107782356140102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3342681) (lf 1171591) (lf 1171591)) (node (lf 1400971) (lf 125355869110316) (lf 1400971) (lf 1400971)) (node (lf 44535523106831) (lf 138001326563388) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 7674638249566820237332) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 819749699107340332) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 12214517814) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 1044959918186889238) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 7010555469509138186272) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 16107233392) (lf 14563942553) (lf 14563942553)) (node (lf 8120639529) (lf 14630715482) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 1022420481854636088) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529086) (lf 1153030368069730352) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2886000675) (lf 139646903238742) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 9371927887421373104206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 7674485122781442850828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211553))) (node (node (node (lf 1646727) (lf 3457383) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 9371954890327439704108) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 1022439170599796748) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 1153040261795479572) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027071633) (lf 1144008872412823596) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 8265123229802647207990) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 1022420480244023328) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131061) (lf 1153025968949411872) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894363) (lf 112159246434380) (lf 12684894363) (lf 12684894363)) (node (lf 139100905971885) (lf 138553901154406) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 891816086956720188) (lf 1843297) (lf 1843297)) (node (lf 141304291885296) (lf 7969876246530466807864) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 99517413531813) (lf 1144034161180262490) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094345) (lf 1135030259721961558) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 1153029266142167052) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457325)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1080990363466727526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 9298194960918998990938) (lf 13758980235) (lf 13758980235)) (node (lf 128108608659625) (lf 6936804512115580141582) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 12819193999) (lf 131953475846196) (lf 12819193999) (lf 12819193999)) (node (lf 101553901283135817486237712) (lf 1022399588717477908) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 1153029266813255702) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 12214919222) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 123158993305676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866572952) (lf 1044959919126413348) (lf 123159866572952) (lf 123159866572952)) (node (lf 7986667575) (lf 1153035864822644772) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819112079) (lf 1008919575289135182) (lf 12819112079) (lf 12819112079)) (node (lf 1441185969646010416) (lf 9298140910026889052236) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 141302345375905) (lf 1022435875822960708) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195149) (lf 1153035866567475262) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3244369) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 8043591158634331406380) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323589) (lf 9298240002412830916708) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958125) (lf 1153003977911222292) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 8855464075059188760628) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353681) (lf 1022405086409916438) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419117745) (lf 1153024869035114522) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972893717) (lf 1106006) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925142) (lf 14630469718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794701) (lf 846773493613166640) (lf 794701) (lf 794701)) (node (lf 2072701) (lf 7231952435987167510576) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619568782) (lf 123151745466375) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 918844288368394372) (lf 9372081008709192351820) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 1022439175700070488) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 1153040265150922822) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204807) (lf 3244383) (lf 204807) (lf 204807)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1022401787203895308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501029) (lf 7010591491709087449108) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 94566926172204) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 5973368853) (lf 1022413882771505178) (lf 5973368853) (lf 5973368853)) (node (lf 2023651) (lf 1153018272367902752) (lf 2023651) (lf 2023651))) (node (node (lf 1270064574753816586) (lf 1106040) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 833265998702641304) (lf 126458870415456) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12913288357932669026382) (lf 1022431476971077688) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 141304358887647) (lf 8560262124484747264048) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013838499) (lf 1008926169741606919) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1026933972792016974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273252903) (lf 1153003977374351372) (lf 57731273252903) (lf 57731273252903)) (lf 3178789))) (node (node (node (lf 1646725) (lf 3260777) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 1135001672419835948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 1022401787338113038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211047) (lf 7969714098252183502870) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 8855446061760190873654) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1022431475360464928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958565) (lf 1153035864554209312) (lf 958565) (lf 958565))) (node (node (lf 10805747853) (lf 1008918475777507404) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 139654083887216) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1022435875286089788) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304157569248) (lf 1153030368606601272) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 8412490009117514285188) (lf 123153356161031) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 1144039658134208598) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 5903624714399380570126) (lf 66527500755045) (lf 66527500755045)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 1144040758250029158) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 9372081016405773746266) (lf 14698504387) (lf 14698504387)) (node (lf 1080992019110461640) (lf 1153025967741452302) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 855780697633505422) (lf 8043699249423435006004) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085573325) (lf 1022408384810631188) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 1153035863883120662) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517546404981246148614) (lf 1026920779659116598) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 13691191372) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 846767996055027750) (lf 122610245066955) (lf 122610245066955)) (node (lf 66527500640313) (lf 8560081975002093977638) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819062935) (lf 1035941173053407310) (lf 12819062935) (lf 12819062935)) (node (lf 1441184869865881632) (lf 9371954907919625748556) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1153045214564843680) (lf 1022431477910601798) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326221) (lf 1153030369411907652) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 100067101294636) (lf 15637815465) (lf 15637815465)) (node (lf 936861435992506508) (lf 9372081021903331885156) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958115) (lf 7305631310497920057364) (lf 1958115) (lf 1958115))) (node (node (lf 1216014781417381894) (lf 3506559) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 16174686353) (lf 1035926878395613236) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 1022418280549646358) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818464107209818288) (lf 8191327230915257237530) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893333) (lf 15033491552) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 16107044950) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1022425978875985968) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 1153022671488221232) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1297089471455625232) (lf 126452763508822) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649892996) (lf 1035941170838683726) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132933) (lf 140751984877656) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277079) (lf 1153040265822011472) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598033) (lf 3375461) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 8043708252224643252268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609573945547) (lf 1022413881831981068) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389500973) (lf 7231970434992514236436) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 1026915281966759980) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 139650191573046) (lf 33538930286629) (lf 33538930286629)) (node (lf 729109) (lf 1022425977399590938) (lf 729109) (lf 729109)) (node (lf 1859795) (lf 7674674284960909033504) (lf 1859795) (lf 1859795))) (node (node (lf 1269899) (lf 16912539772) (lf 1269899) (lf 1269899)) (node (lf 101717040758936) (lf 139653010145376) (lf 101717040758936) (lf 101717040758936)) (node (lf 140202833862863) (lf 1044959920468590648) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099734106302) (lf 7010609525898806263864) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894341157) (lf 1035947770123173978) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 1135020364117508174) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 1153011673955860492) (lf 131407277777095) (lf 131407277777095)) (lf 3309861))) (node (node (node (lf 1384601) (lf 3457387) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 8043600170231632674868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1022413881966198798) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 6789194535126662774806) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 98965106901044) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 9371972910223507357750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 140752723378208) (lf 6510288983) (lf 6510288983)) (node (lf 16980549813) (lf 1153049058693939232) (lf 16980549813) (lf 16980549813))) (node (node (lf 87971266199692) (lf 1035940073541779532) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325175) (lf 8043708269816829296716) (lf 17114325175) (lf 17114325175)) (node (lf 6510288929) (lf 140750105632828) (lf 6510288929) (lf 6510288929)) (node (lf 3260675) (lf 1153040264211398712) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 1035953267547095140) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 139646433427542) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 7969669057857863204878) (lf 66527500755017) (lf 66527500755017)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 125353386246244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 7674566188674247294990) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 12819243175) (lf 112162266251316) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434569) (lf 1022425976594284558) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974511) (lf 7674674279463350894614) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 1080962875676033076) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 9298239977124063477814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901657) (lf 1022420480512458788) (lf 8120901657) (lf 8120901657)) (node (lf 8121147479) (lf 7231952429390097743908) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805797015) (lf 1144026464464650316) (lf 10805797015) (lf 10805797015)) (node (lf 4228325425) (lf 9298086866831360507980) (lf 4228325425) (lf 4228325425)) (node (lf 123710025179297) (lf 1022425979815510078) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178761) (lf 1153029269363392572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 139646903238776) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 8855473106447699329120) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992018976014504) (lf 8191327224318187470862) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887797121270128132100) (lf 3375485) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176328683662) (lf 8265123228703135580212) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178595473) (lf 1022424877485293588) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 1153049058022850582) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 100064618807350) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 123159127523406) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 1022431475763118118) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496542763149099064) (lf 1153024869840420902) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12819030159) (lf 1135020364721520718) (lf 12819030159) (lf 12819030159)) (node (lf 13624729795) (lf 9371972922318135263308) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 140752723689542) (lf 811075) (lf 811075)) (node (lf 3293455) (lf 1153040265016705092) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 11543429164) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 9372081023002843512934) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 6789149498030877360148) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 138547525812229) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 9372080995515052818484) (lf 3691421747) (lf 3691421747)) (node (lf 745555) (lf 1022431474689376278) (lf 745555) (lf 745555)) (node (lf 111830139851395718072385586) (lf 7969741125347505913888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 16107044869) (lf 12416393365) (lf 12416393365)) (node (lf 8120639543) (lf 125358956118106) (lf 8120639543) (lf 8120639543)) (node (lf 69825498701911) (lf 140752723509296) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 1153025970023153712) (lf 2089087) (lf 2089087))) (node (node (lf 15100813457) (lf 9060679766) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 8412697195586731589710) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705543946405) (lf 140753059471464) (lf 134705543946405) (lf 134705543946405)) (lf 3244315))) (node (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 9298140892434703007788) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945487) (lf 1022425976460066828) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484325) (lf 8560181044298291658772) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 1135001672419213317) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 100063611895862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721043) (lf 1022413883174158368) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389599349) (lf 7969840204539308245024) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698111115) (lf 927853682350473292) (lf 14698111115) (lf 14698111115)) (node (lf 8389107757) (lf 139653278580836) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 1022421581634715708) (lf 17114587355) (lf 17114587355)) (node (lf 141304359002337) (lf 1153024871048380472) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413499043) (lf 1135026961791287386) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 119854821228630) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 1153024868095590412) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 1144039658134208519) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 9298185953719744233562) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 1153012773601722382) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3391859) (lf 9597722763) (lf 9597722763)) (node (lf 16040583345) (lf 123157382692916) (lf 16040583345) (lf 16040583345)) (node (lf 53331750395921) (lf 1044959917650018318) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 7010609507207108591638) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268876947) (lf 1144013270325116980) (lf 10268876947) (lf 10268876947)) (node (lf 31339772698647) (lf 113263388508236) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034163352) (lf 1022431475628900388) (lf 15034163352) (lf 15034163352)) (node (lf 8523800631) (lf 7969840206738331500580) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805764239) (lf 981897977390645326) (lf 10805764239) (lf 10805764239)) (node (lf 4094107681) (lf 8412697194487219961932) (lf 4094107681) (lf 4094107681)) (node (lf 141302345441489) (lf 140752723623998) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293449) (lf 1153043563014766652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 6715425585324827770924) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082885) (lf 1035953266674679908) (lf 114912724082885) (lf 114912724082885)) (node (lf 811051) (lf 5903633724897170210836) (lf 811051) (lf 811051))) (node (node (lf 11611021453) (lf 3473789) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672337) (lf 8486511179185817124916) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 1022439171136667668) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419314385) (lf 1153018271965249562) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5972893719) (lf 13691314252) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 13825409102) (lf 135801968320663) (lf 135801968320663)) (node (lf 745549) (lf 140754334040102) (lf 745549) (lf 745549)) (node (lf 2072827) (lf 8191327237512327004198) (lf 2072827) (lf 2072827))) (node (node (lf 855771900466610318) (lf 119855693643862) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 6778626117) (lf 1080976068808933452) (lf 6778626117) (lf 6778626117)) (node (lf 1859779) (lf 1044959922079203408) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 1153035867104346182) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 52232238784527) (lf 1022395190134030348) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389533805) (lf 7969786154746709934100) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 11543814188) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 119858981978166) (lf 12148170915) (lf 12148170915)) (node (lf 119860928987282) (lf 140752723296278) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007251) (lf 7674638256163890004000) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 983045) (lf 14564139161) (lf 14564139161)) (node (lf 94300641405253634983526424) (lf 138553095848026) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364451407) (lf 846777893270290488) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902398014) (lf 7969930285327948841008) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422871587) (lf 139647037456470) (lf 3422871587) (lf 3422871587)) (node (lf 127007486173379) (lf 9298167932724164952142) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003056068993060733092) (lf 1152999579327774732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244321))) (node (node (node (lf 1187973) (lf 3178857) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 9371972904725949218860) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439662223) (lf 1044959917515800588) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484269) (lf 6789122477532624715798) (lf 16980484269) (lf 16980484269))) (node (node (lf 14027202705) (lf 819754097153851444) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 8486484158687564480566) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1022421579755667488) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 1153029267484344352) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094669) (lf 981896877879017548) (lf 10403094669) (lf 10403094669)) (node (lf 16980091061) (lf 139653412798566) (lf 16980091061) (lf 16980091061)) (node (lf 6510338137) (lf 936852083230507068) (lf 6510338137) (lf 6510338137)) (node (lf 141304291885280) (lf 1153029269094957112) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 125905692598437) (lf 1026943869403299936) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159881) (lf 1144037459110920278) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 1153030365653811212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 126452897874022) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 9372026973210245202010) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404841) (lf 7674674275065304383502) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403045515) (lf 3375481) (lf 10403045515) (lf 10403045515)) (node (lf 12819161231) (lf 12080578612) (lf 12819161231) (lf 12819161231)) (node (lf 101553901350691461298454544) (lf 1022401787740766228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 7969885235038023893014) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 927841587856785462) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 125358016593996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 140752723410980) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 1153040262869221412) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966595727) (lf 1026933973664432206) (lf 14966595727) (lf 14966595727)) (node (lf 1441185969646010400) (lf 9371927886321861476428) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1153045214564909264) (lf 1022439174357893188) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244301) (lf 1153040264614051902) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3260753) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 8264952087519248678956) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 9372026978707803340900) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 6493947549655459119124) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 1026919679140855860) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609906966728) (lf 1022407285433204758) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9445818464107210014928) (lf 1153029267081691162) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3825475609) (lf 14630821978) (lf 3825475609) (lf 3825475609)) (node (lf 9076626847213796245654) (lf 15033172054) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1024097) (lf 1022420481317765168) (lf 1024097) (lf 1024097)) (node (lf 14020088513050675347516) (lf 7969822198936891752496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999903581619536014) (lf 123154362794070) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 8412634141899923931268) (lf 981897974504931406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 1044959922616074328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 1153043563685855302) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204805) (lf 3277151) (lf 204805) (lf 204805)) (node (lf 33538393350157) (lf 7600977387255553949740) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 1022405085738827788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693645) (lf 7231952420594004721684) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 94567060389932) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (node (lf 679957) (lf 1022418280818081818) (lf 679957) (lf 679957)) (node (lf 2023635) (lf 6936804522011184791584) (lf 2023635) (lf 2023635))) (node (node (lf 155037179535378) (lf 16912449541) (lf 155037179535378) (lf 155037179535378)) (node (lf 101717040857256) (lf 131956428636256) (lf 101717040857256) (lf 101717040857256)) (node (lf 123710025195727) (lf 972878681226281016) (lf 123710025195727) (lf 123710025195727)) (node (lf 141304358887615) (lf 1153040263674527792) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476983971) (lf 1008926172358901850) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 9298185947122674466894) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108203214782563847118798918) (lf 6493947545257412608012) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173))) (node (node (node (lf 1253521) (lf 3309929) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 1144008871808794668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 1022405085873045518) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523751535) (lf 1153009475603660822) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422724115) (lf 918833289090400308) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 9298167919530025418806) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1022435873407041568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 8560262115688654241824) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894357) (lf 1026932874152804428) (lf 12684894357) (lf 12684894357)) (node (lf 8523341879) (lf 16912449656) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018337) (lf 999902478013808700) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162371) (lf 7969930289725995352120) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 1135030260460388448) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 1135033558256894038) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 1153002877996924942) (lf 66528037642343) (lf 66528037642343)) (lf 3391797)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1135039056553410672) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 8486529217773582450784) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110461608) (lf 1153029266276384782) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42334217707533) (lf 3473785) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176731369638) (lf 9298077846437966217268) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178595533) (lf 1022413882368851988) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 8191327228716233981974) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10256777044238889312262) (lf 1035927978913873974) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015777091751) (lf 138552156323916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868874) (lf 1022420480646676518) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 13872496543863466164312) (lf 1153018272770555942) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966546583) (lf 1080977169192976462) (lf 14966546583) (lf 14966546583)) (node (lf 4765294659) (lf 8486529206778466173004) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397715736690848) (lf 1022435875957178438) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162383) (lf 8191291225207982391364) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3359063) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 7527091331768779194412) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 9298240003512342544486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 7674566191972782178324) (lf 1958091) (lf 1958091))) (node (node (lf 1216014781350232070) (lf 3539327) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 132503030833321) (lf 9371981916323250487348) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906933904) (lf 846759199962005526) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464106941382832) (lf 1153040262198132762) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805780631) (lf 15301910628) (lf 10805780631) (lf 10805780631)) (node (lf 3825655861) (lf 983126) (lf 3825655861) (lf 3825655861)) (node (lf 53332690034775) (lf 1022431476434206768) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131196) (lf 7010609521500759752752) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319065) (lf 126452897726550) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 113257751429198) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 140754334449752) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293463) (lf 8560289163674697580624) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335897) (lf 3391845) (lf 335897) (lf 335897)) (node (lf 90673421238057828838834188) (lf 9298086849239174463532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 1022418279878557708) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 7969840197942238478356) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715087) (lf 1035922481355735084) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286613) (lf 8486421108292781178934) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973254165) (lf 1022435873004388378) (lf 5973254165) (lf 5973254165)) (node (lf 1859763) (lf 7969822190140798730272) (lf 1859763) (lf 1859763))) (node (node (lf 1794203) (lf 17046683653) (lf 1794203) (lf 1794203)) (node (lf 101716906541208) (lf 126459138850916) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321423) (lf 140749837197368) (lf 15101321423) (lf 15101321423)) (node (lf 9445881521099733975230) (lf 7674692312553558081592) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 1080983766262743130) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 1144027563506466894) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 6789194529629104635916) (lf 135805324288167) (lf 135805324288167)) (lf 3162407))) (node (node (node (lf 1646745) (lf 3285391) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 8264961099116549947444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 1022418280012775438) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735119) (lf 7969786155846221561878) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 1008905281637974068) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 8855473083357955145782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901719) (lf 140754333990944) (lf 8120901719) (lf 8120901719)) (node (lf 16443547829) (lf 1153012775078117412) (lf 16443547829) (lf 16443547829))) (node (node (lf 103364831690900) (lf 1080976069681348684) (lf 103364831690900) (lf 103364831690900)) (node (lf 2089151) (lf 8412643151291691417676) (lf 2089151) (lf 2089151)) (node (lf 6510223393) (lf 140752723607612) (lf 6510223393) (lf 6510223393)) (node (lf 3293443) (lf 8560289150480558047288) (lf 3293443) (lf 3293443))) (node (node (lf 10846928731713944436742) (lf 1035953267681312868) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564335817) (lf 1144052852273938518) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 1153003977508569102) (lf 66527500754985) (lf 66527500754985)) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 1135032459483644004) (lf 11342766243) (lf 11342766243)) (node (lf 5302231115) (lf 9371954915616207143002) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 1153009475066789902) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812045835) (lf 3482023) (lf 1812045835) (lf 1812045835)) (node (lf 11879637135) (lf 113261777895476) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192783) (lf 1022431474152505358) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 7969822184643240591382) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 98964972961844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1135007169977974838) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 1022421580024102948) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 7969822192339821985828) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805797007) (lf 1144026464598868044) (lf 10805797007) (lf 10805797007)) (node (lf 4228325409) (lf 1035940071327055948) (lf 4228325409) (lf 4228325409)) (node (lf 141302345490641) (lf 1022431477373730878) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211529) (lf 1153030368875036732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 139647037456504) (lf 7046832169) (lf 7046832169)) (node (lf 5436448781) (lf 9298194964217533874272) (lf 5436448781) (lf 5436448781)) (node (lf 909421) (lf 1153040261392826382) (lf 909421) (lf 909421))) (node (node (lf 9887797121270329483268) (lf 3391869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 981883682867068980) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1022425976996937748) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 1153009475872096282) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 1135007170716205110) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 125358150811726) (lf 100617327796375) (lf 100617327796375)) (node (lf 794715) (lf 1022435873809694758) (lf 794715) (lf 794715)) (node (lf 1024123) (lf 1153030367398641702) (lf 1024123) (lf 1024123))) (node (node (lf 14966513807) (lf 1135020364855738446) (lf 14966513807) (lf 14966513807)) (node (lf 14161600707) (lf 8855473095452583051340) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 140754334302278) (lf 811043) (lf 811043)) (node (lf 3326223) (lf 1153043563551637572) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3227993) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 119858310889516) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139599) (lf 1135039055815180400) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224444023323630321834) (lf 6789194534027151147028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 810742499852582956) (lf 1140973581) (lf 1140973581)) (node (lf 3691405347) (lf 112162400469046) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 1022435872735952918) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 6789194540624220913696) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 16107217008) (lf 14563877013) (lf 14563877013)) (node (lf 3825639465) (lf 126458467762266) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701903) (lf 140754334122032) (lf 69825498701903) (lf 69825498701903)) (node (lf 69826438225983) (lf 8191237171017337569328) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1335331) (lf 138547391594582) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 981897976518230094) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 140754334580840) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277083))) (node (node (node (lf 1253511) (lf 3408231) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 9371927868729675431980) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 1022431474018287628) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 1153030366190682132) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 1135001672419213319) (lf 14026940557) (lf 14026940557)) (node (lf 93091568007182266614972436) (lf 1135007169977696310) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775721031) (lf 1022418281220735008) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131109) (lf 8191201133424225517600) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805797013) (lf 927853682484691020) (lf 10805797013) (lf 10805797013)) (node (lf 68723570810925) (lf 131956831289446) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114587343) (lf 882808887701962812) (lf 17114587343) (lf 17114587343)) (node (lf 141304358904033) (lf 7969849224932702535736) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 125905692565667) (lf 1135026961925505114) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 1135026961187029078) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 1153025967607234572) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326247)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 1144039658738401380) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 9371972930014716657754) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404901) (lf 7674638246268285353998) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403029131) (lf 3424627) (lf 10403029131) (lf 10403029131)) (node (lf 16040468623) (lf 125356405981236) (lf 16040468623) (lf 16040468623)) (node (lf 62127843418129) (lf 140752723230734) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089199) (lf 1153024868766679062) (lf 2089199) (lf 2089199))) (node (node (lf 12147925139) (lf 1144013270459334708) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 13690912844) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564262040) (lf 1022435873675477028) (lf 14564262040) (lf 14564262040)) (node (lf 7986798679) (lf 1153024869706203172) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819112087) (lf 981897977524863054) (lf 12819112087) (lf 12819112087)) (node (lf 4094042145) (lf 8486484170782192386124) (lf 4094042145) (lf 4094042145)) (node (lf 123709622460577) (lf 1022425980218163268) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326217) (lf 1153049060572987452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 98967589650476) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 9298194966416557129828) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 6493929535256949604372) (lf 614443) (lf 614443))) (node (node (lf 13758505101) (lf 3539325) (lf 13758505101) (lf 13758505101)) (node (lf 7583703081) (lf 8855446060660679245876) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579089) (lf 1044959918052671508) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314353) (lf 6936804518712649908250) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214797333) (lf 13825531982) (lf 2214797333) (lf 2214797333)) (node (lf 7010591510958326464662) (lf 138552290541646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1024091) (lf 1022418282294476848) (lf 1024091) (lf 1024091)) (node (lf 2089211) (lf 6936804530807277813808) (lf 2089211) (lf 2089211))) (node (node (lf 999887088542466190) (lf 119855827861590) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 97926681079912863791333380) (lf 9372026965513663807564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 140751447810128) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 8191327255104513048646) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 33538124898341) (lf 11543707692) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232104501263) (lf 1022398488668962828) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194637) (lf 8560081965106489327636) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 11543830572) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 123157516910646) (lf 12148170899) (lf 12148170899)) (node (lf 729171) (lf 1022405086678351898) (lf 729171) (lf 729171)) (node (lf 2007219) (lf 7969786161343779700768) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 1089656) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 139652607492186) (lf 101717107974313) (lf 101717107974313)) (node (lf 69825364418639) (lf 1022421581366280248) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544365527102) (lf 1153035865627951152) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11208532131) (lf 1008926169741606917) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 9371954909019137376334) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9003074083391570215076) (lf 6493920523659648335884) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277089))) (node (node (node (lf 1253509) (lf 3211625) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 9371981911925203976236) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 1022398488803180558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 7305631311597431685142) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 819754097288069172) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 981884782378696758) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470487) (lf 1022424878290599968) (lf 52232641470487) (lf 52232641470487)) (node (lf 1024117) (lf 7969885240535582031904) (lf 1024117) (lf 1024117))) (node (node (lf 12684845205) (lf 981896878013235276) (lf 12684845205) (lf 12684845205)) (node (lf 16980091053) (lf 16107110512) (lf 16980091053) (lf 16980091053)) (node (lf 6510338129) (lf 1022431477239513148) (lf 6510338129) (lf 6510338129)) (node (lf 1157564759124345056) (lf 7969885253729721565240) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 125906229502117) (lf 1035951068658057312) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 1035953265466703958) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 1153035863212032012) (lf 1908841) (lf 1908841)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1135033558995271782) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 1135026961187274842) (lf 14698537163) (lf 14698537163)) (node (lf 132506789388489) (lf 1153022669206519822) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 16040386703) (lf 138550545711156) (lf 16040386703) (lf 16040386703)) (node (lf 101553901350691461164236816) (lf 1022405086275698708) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 1153030366324899862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256632912558071889926) (lf 100064618528822) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407757334) (lf 126457528238156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376087579) (lf 1022413883576811558) (lf 6376087579) (lf 6376087579)) (node (lf 17114783927) (lf 1153049058962374692) (lf 17114783927) (lf 17114783927))) (node (node (lf 14966841505) (lf 1026933973798649934) (lf 14966841505) (lf 14966841505)) (node (lf 1441185969645944864) (lf 8412724216084984234060) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1013431976446263456) (lf 1044959921273897028) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260685) (lf 7674737355146901635140) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3342673) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 810742498980167724) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 1135032458745413732) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 6493974571253223391252) (lf 1941707) (lf 1941707))) (node (node (lf 1215980696489771014) (lf 3441023) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16174686381) (lf 9371972909123995729972) (lf 16174686381) (lf 16174686381)) (node (lf 8265082710607389065360) (lf 1022408384944848918) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445818464107210014896) (lf 1153030366593335322) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5972959257) (lf 14630838362) (lf 5972959257) (lf 5972959257)) (node (lf 9076653869361651826838) (lf 15301640278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402701) (lf 1022421580829409328) (lf 8389402701) (lf 8389402701)) (node (lf 141304224719037) (lf 8191183127821809025072) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999903581216882830) (lf 125351037157383) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1026930679425286276) (lf 1008919572671807566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280612) (lf 140751984681048) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 1153049061244076102) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204817) (lf 3318163) (lf 204817) (lf 204817)) (node (lf 33538124849165) (lf 9298077842039919706156) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644899552838074382) (lf 1022407284762116108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693613) (lf 7969822183543728963604) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 981879285827190828) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579237) (lf 12214796342) (lf 31339638579237) (lf 31339638579237)) (node (lf 5570600981) (lf 846761398985261082) (lf 5570600981) (lf 5570600981)) (node (lf 2023603) (lf 7010591498306157215776) (lf 2023603) (lf 2023603))) (node (node (lf 155037179535370) (lf 16912523388) (lf 155037179535370) (lf 155037179535370)) (node (lf 101717040857240) (lf 15033368672) (lf 101717040857240) (lf 101717040857240)) (node (lf 140202833862875) (lf 1022435875017654328) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358756543) (lf 1153043562209460272) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8338730055520019054755) (lf 1026940570734198874) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 9371972923417646891086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798886) (lf 7674566187574735667212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227941))) (node (node (node (lf 1384593) (lf 3342697) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 9372080991117006307372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 1022407284896333838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 6936723451720333836310) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 927840488345157684) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 8486529194683838267446) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 1022439171941974048) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958517) (lf 1153040262600785952) (lf 958517) (lf 958517))) (node (node (lf 12684894349) (lf 1026932874287022156) (lf 12684894349) (lf 12684894349)) (node (lf 1564855) (lf 17046683768) (lf 1564855) (lf 1564855)) (node (lf 53332689952801) (lf 1044938474623098940) (lf 53332689952801) (lf 53332689952801)) (node (lf 3187075) (lf 1153035866164822072) (lf 3187075) (lf 3187075))) (node (node (lf 8412526040113556504708) (lf 1144037459580928096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 1144040757645852758) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 5903633721598635327502) (lf 62129454243913) (lf 62129454243913)) (lf 3424565)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 1144046255673950320) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 8855464099248444571744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855486620552901755048) (lf 1153030365788028942) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071953479747289230) (lf 9371864822732938641460) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573321) (lf 1022418280415428628) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312604388730732592) (lf 8560262110191096102934) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282175639) (lf 1080963975053443126) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091735) (lf 139651667968076) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868826) (lf 1022421580158320678) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872496543863466164280) (lf 6936804525309719674918) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12819062927) (lf 1080977169327194190) (lf 12819062927) (lf 12819062927)) (node (lf 13356277955) (lf 8855464088253328293964) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214162190496) (lf 1022439174492110918) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3211535) (lf 1153035866970128452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3408215) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 9371765739143089799212) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 9372026979807314968678) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958059) (lf 1153009475469443092) (lf 1958059) (lf 1958059))) (node (node (lf 1187983) (lf 100064618266629) (lf 1187983) (lf 1187983)) (node (lf 132503030833297) (lf 1080962874669400116) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 1022420479572934678) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818463007429755056) (lf 1153049058291286042) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416393367) (lf 15301927012) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813353) (lf 16912449622) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690034767) (lf 1022435874480783408) (lf 53332690034767) (lf 53332690034767)) (node (lf 1153060609606975676) (lf 7969840213335401267248) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319057) (lf 131950455947350) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 1135020364117229646) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705812644037) (lf 1044959923018727518) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326231) (lf 1153043564356943952) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598041) (lf 3424613) (lf 598041) (lf 598041)) (node (lf 90673421238059478307602444) (lf 94566053756972) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609573945543) (lf 846753702403866636) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980517101) (lf 1153024868632461332) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456911) (lf 1080958477629521964) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 981884780365398070) (lf 31339638464533) (lf 31339638464533)) (node (lf 958533) (lf 1044959918455324698) (lf 958533) (lf 958533)) (node (lf 1728691) (lf 8191183119025716002848) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 17046741118) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 131956697071716) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 140752723574840) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099197104318) (lf 7969840217733447778360) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 1080983766396960858) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 9372081009808703979598) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 7969786150348663422988) (lf 128108608413863) (lf 128108608413863)) (lf 3211559))) (node (node (node (lf 1646761) (lf 3375473) (lf 1646761) (lf 1646761)) (node (lf 11879669927) (lf 8486322028001467220020) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412365) (lf 846754801915494414) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 1153018271696814102) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 1035926879268028468) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1035927977907241014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 1022408385884373028) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543))) (node (node (lf 103364831690892) (lf 1080976069815566412) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228358201) (lf 8486430127586663841868) (lf 4228358201) (lf 4228358201)) (node (lf 53332287299617) (lf 140750105829436) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 1153043562746331192) (lf 3416479) (lf 3416479))) (node (node (lf 10847144904496058220550) (lf 1080989263820882020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638077641) (lf 8412724223781565628506) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 1153006176531857422) (lf 66528037642341) (lf 66528037642341)) (lf 3178809))))) (node (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 12282306727) (lf 1144039658134208517) (lf 12282306727) (lf 12282306727)) (node (lf 6107537483) (lf 8486529214475047567450) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642281) (lf 1153011674090078222) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812062219) (lf 3539313) (lf 1812062219) (lf 1812062219)) (node (lf 16040468647) (lf 12080300084) (lf 16040468647) (lf 16040468647)) (node (lf 62127843434513) (lf 1022435872199081998) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 8191183113528157863958) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 98964099989511) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 1144014369366933558) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034163400) (lf 1022424878559035428) (lf 15034163400) (lf 15034163400)) (node (lf 8523800679) (lf 8560118002699601379364) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819112091) (lf 113258623844430) (lf 12819112091) (lf 12819112091)) (node (lf 4228259873) (lf 112158239801420) (lf 4228259873) (lf 4228259873)) (node (lf 123710025113761) (lf 1022435875420307518) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227913) (lf 1153035866433257532) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3440975) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 1144052852743716988) (lf 7046897705) (lf 7046897705)) (node (lf 5167947789) (lf 1144037459111116896) (lf 5167947789) (lf 5167947789)) (node (lf 892971) (lf 1153043559927758862) (lf 892971) (lf 892971))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 3288702993) (lf 9371927873127721943092) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579145) (lf 1022431474555158548) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 6789194537325686030362) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214797335) (lf 1144014369970962486) (lf 2214797335) (lf 2214797335)) (node (lf 105015642742935) (lf 126457662455886) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510305357) (lf 1044959919260631078) (lf 6510305357) (lf 6510305357)) (node (lf 1040507) (lf 8191291208715307974694) (lf 1040507) (lf 1040507))) (node (node (lf 14966841495) (lf 1144027563976278094) (lf 14966841495) (lf 14966841495)) (node (lf 14161633475) (lf 1035940072535146572) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 1022435876628267088) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 8191291226307494019142) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3277145) (lf 581639) (lf 581639)) (node (lf 1400995) (lf 123156845821996) (lf 1400995) (lf 1400995)) (node (lf 52232238784583) (lf 1144052852273938552) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 7231916391796985692180) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 810742499986800684) (lf 2214731791) (lf 2214731791)) (node (lf 11289650596080848748562) (lf 113261912113206) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14698569923) (lf 1022439171270885398) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 6936768493214165762080) (lf 2056437) (lf 2056437))) (node (node (lf 12416458905) (lf 16107044871) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 131956025983066) (lf 8120639541) (lf 8120639541)) (node (lf 52232909938767) (lf 846777891659677752) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529118) (lf 1153029268558086192) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 138547525812310) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9298140911126400680014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 5903597691702104670220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178785))) (node (node (node (lf 1384583) (lf 3424615) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 9298167914032467279916) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439695047) (lf 1022435872064864268) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676909) (lf 8560262109091584475156) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 1135001673158066220) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 1144014369366655030) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317923927) (lf 846764697520144416) (lf 65427317923927) (lf 65427317923927)) (node (lf 991349) (lf 1153024869437767712) (lf 991349) (lf 991349))) (node (node (lf 10805797005) (lf 112159112216652) (lf 10805797005) (lf 10805797005)) (node (lf 12685058221) (lf 15436021862) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621479630) (lf 1022424880169648188) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 141304224686305) (lf 1153025970560024632) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125906229436579) (lf 1144034161046044762) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 1144034160575987798) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 8191237151226128269324) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 1080990363332509798) (lf 15503646887) (lf 15503646887)) (node (lf 14698520779) (lf 1035947769116541018) (lf 14698520779) (lf 14698520779)) (node (lf 128108608659657) (lf 1153018271159943182) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11476770955) (lf 3539315) (lf 11476770955) (lf 11476770955)) (node (lf 11476983951) (lf 126455917625396) (lf 11476983951) (lf 11476983951)) (node (lf 101553310987325458780586000) (lf 140754333843470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958095) (lf 1153025968278323222) (lf 1958095) (lf 1958095))) (node (node (lf 12147957909) (lf 12214902838) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 119860458373196) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866572952) (lf 1022439172210409508) (lf 123159866572952) (lf 123159866572952)) (node (lf 7986798647) (lf 1153030367264423972) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966595735) (lf 1008919575154917454) (lf 14966595735) (lf 14966595735)) (node (lf 3825606689) (lf 981896877006602316) (lf 3825606689) (lf 3825606689)) (node (lf 141302345441441) (lf 1022431477776384068) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178765) (lf 1153030369009254462) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3211601) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 7527082324569524437036) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 9371981942711529554020) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133264657432618) (lf 6789077440436839301140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758734477) (lf 3359103) (lf 13758734477) (lf 13758734477)) (node (lf 7583703057) (lf 8486529193584326639668) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353737) (lf 140752723279892) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 1153022670011826202) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410069) (lf 1089622) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 139651802185806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389353549) (lf 828759096714264624) (lf 8389353549) (lf 8389353549)) (node (lf 2056411) (lf 7010591507102250238000) (lf 2056411) (lf 2056411))) (node (node (lf 999903581619568790) (lf 123154228576342) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 125907840311491) (lf 1144026463994839116) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 140752723771472) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8560262136579375169606) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 138550008840236) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 1022399588180606988) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194605) (lf 1153018271562596372) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 927836090298646572) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (node (lf 5973368901) (lf 1022407285701640218) (lf 5973368901) (lf 5973368901)) (node (lf 2056439) (lf 8191147090228696973344) (lf 2056439) (lf 2056439))) (node (node (lf 155032951603210) (lf 983047) (lf 155032951603210) (lf 155032951603210)) (node (lf 101717107974297) (lf 125359358771296) (lf 101717107974297) (lf 101717107974297)) (node (lf 12913153249393756520526) (lf 1022424879901212728) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 115457101795695841518534718) (lf 8191327243009885143088) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476967587) (lf 1008926172224684122) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 8486529207877977800782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (lf 3326241))) (node (node (node (lf 1384581) (lf 3228009) (lf 1384581) (lf 1384581)) (node (lf 130303739076749) (lf 9372026947921477763116) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 1022399588314824718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 7674566193072293806102) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 12080685108) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 9298140897932261146678) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1022425977802244128) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 1153030366995988512) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684845197) (lf 1008918475643289676) (lf 12684845197) (lf 12684845197)) (node (lf 138551150149804) (lf 138554572243056) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510338081) (lf 972880880249536572) (lf 6510338081) (lf 6510338081)) (node (lf 141304291786976) (lf 8191246182614638837816) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 6641602578041397330052) (lf 1080987064931844192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 125352379449430) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 1153040261258608652) (lf 62129454243941) (lf 62129454243941)) (lf 3277107)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1144040758115811430) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 1144034160576233562) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 1153024868229808142) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583311) (lf 139650057355316) (lf 16040583311) (lf 16040583311)) (node (lf 114912858317001) (lf 1022407285298987028) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992432) (lf 7969930271034297679894) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256777027746147745798) (lf 1026920779524898870) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107957927) (lf 131955086458956) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 1022418281623388198) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781943) (lf 6789194543922755797030) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111055) (lf 1035941172919189582) (lf 10403111055) (lf 10403111055)) (node (lf 1441185969377509408) (lf 9298167931624653324364) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1153045214564909216) (lf 140752723673156) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293453) (lf 8560181070686570725444) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3391829) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 9371756731943835041836) (lf 12416589993) (lf 12416589993)) (node (lf 1062963875027697860) (lf 1144039658134372452) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941675) (lf 6789122476433113088020) (lf 1941675) (lf 1941675))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 8855473082258443518004) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 1022413882503069718) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 1153035864151556122) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5973155865) (lf 15033475168) (lf 5973155865) (lf 5973155865)) (node (lf 9076653868811560468630) (lf 15435874390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1024077) (lf 1022424879364341808) (lf 1024077) (lf 1024077)) (node (lf 141304224653501) (lf 8560118009296671146032) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1318945) (lf 125353386082390) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 1026933971449725006) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 140752723837016) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 8191327260602071187536) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335889) (lf 3342687) (lf 335889) (lf 335889)) (node (lf 90671650296583557193433100) (lf 9371864818334892130348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858300615) (lf 1022408384273760268) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 1153022669609173012) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 1008900883591462956) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (node (lf 729157) (lf 1022424877887946778) (lf 729157) (lf 729157)) (node (lf 2056419) (lf 7305739403486046912544) (lf 2056419) (lf 2056419))) (node (node (lf 1269907) (lf 16912449543) (lf 1269907) (lf 1269907)) (node (lf 833265998702641304) (lf 138553498501216) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321435) (lf 972878682836893752) (lf 15101321435) (lf 15101321435)) (node (lf 9445881521099734106334) (lf 1153049059767681072) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 1035947769988956250) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9298194954321929224270) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 1153009474932572172) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260709))) (node (node (node (lf 1646737) (lf 3391851) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 100067638165556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 1022408384407977998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735143) (lf 1153012774138593302) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 98964972683316) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1026920778652483638) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1044959918857977888) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 1153043561135718432) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684796045) (lf 1035940073407561804) (lf 12684796045) (lf 12684796045)) (node (lf 17114325175) (lf 139654889193596) (lf 17114325175) (lf 17114325175)) (node (lf 6510288977) (lf 1044959920737026108) (lf 6510288977) (lf 6510288977)) (node (lf 3195139) (lf 8191327247407931654200) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113757855876) (lf 1144037459715145824) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 138546787582038) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 6789077437138304417806) (lf 62129454243881) (lf 62129454243881)) (lf 3473717)))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 1144046255808168048) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 9298185957018279116896) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 8560226076996030562318) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176731369614) (lf 8043708256622689763380) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178595529) (lf 846758100450377748) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363561) (lf 1153040261929697302) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159251) (lf 1080963975187660854) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 13825130574) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331803290) (lf 1022424878693253158) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496543863466033208) (lf 8560118003799113007142) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14966546575) (lf 113258624122958) (lf 14966546575) (lf 14966546575)) (node (lf 13624713411) (lf 1026932873280389196) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1044959921408114758) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 8191327254005001420868) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 1342096881098178570) (lf 112161729380396) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1062962225558880396) (lf 1135033558257041510) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859787) (lf 6789140490831622602772) (lf 1859787) (lf 1859787))) (node (node (lf 1171595) (lf 125353386082309) (lf 1171595) (lf 1171595)) (node (lf 1080961228892078224) (lf 9372026952319524274228) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728595) (lf 1022424877619511318) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 7305649331493499338784) (lf 974965) (lf 974965))) (node (node (lf 14563877015) (lf 15436128358) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136309) (lf 17046683734) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701915) (lf 1022439173015715888) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153060609606910140) (lf 8191201142220318539824) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1843361) (lf 8053768197) (lf 1843361) (lf 1843361)) (node (lf 56630151028807) (lf 1144027563506188366) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705812644005) (lf 140752387334238) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162395) (lf 1153049061915164752) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598057) (lf 3457381) (lf 598057) (lf 598057)) (node (lf 97318390292645) (lf 1135001672419557420) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 1022420478901846028) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177933) (lf 8191237155624174780436) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940559) (lf 94566926450732) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 1008906378532274230) (lf 33538661720085) (lf 33538661720085)) (node (lf 565269) (lf 1022407286104293408) (lf 565269) (lf 565269)) (node (lf 9224480056518695862450) (lf 1153022670414479392) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111115) (lf 17046683655) (lf 14698111115) (lf 14698111115)) (node (lf 4094074925) (lf 15301804132) (lf 4094074925) (lf 4094074925)) (node (lf 140202699612367) (lf 140749837393976) (lf 140202699612367) (lf 140202699612367)) (node (lf 9408965512754617893054) (lf 8191201146618365050936) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 119855693889626) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 1008926169741606998) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 1153018271025725452) (lf 131407143297191) (lf 131407143297191)) (lf 3227943))) (node (node (node (lf 7379454317793767374980) (lf 3408241) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819243179) (lf 8855256909476329340980) (lf 12819243179) (lf 12819243179)) (node (lf 62127843434573) (lf 1022420479036063758) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 6936804516513626652694) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 1035926879402246196) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 9298194941127789690934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967257) (lf 1022418281489170468) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 8560081973902582349860) (lf 8523817079) (lf 8523817079))) (node (node (lf 103364428988556) (lf 112159246712908) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228358193) (lf 8855365009061525962828) (lf 4228358193) (lf 4228358193)) (node (lf 123710025179345) (lf 140754334220348) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 1153025970828460092) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120682653817520134) (lf 1080989263955099748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 8486511200076538052698) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 6493974567954688507918) (lf 62129454227529) (lf 62129454227529)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p34515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee601e83b89fb31c947ec45c98b4e17222e6c5a70b991d0639587408e7f1cac39f473b8e561cea39cc72b0e7143ce39290f2a1df00ec87750d98cc24362840c72f21013766129824f1bb11dce3b9800ea203160c28450ff87a216ac1d286dea1fb1b7c08290fb8c8218fc04b9042a1f33b9c7b1838f1e8110761d3841d003e132a87bc18102f602340584fc98cee1752415c7270cf611443a78fc91055115e22b83a3079d43d613f827d065d43ce3948727183143c67be838f1ded2fce383870917e52fa65f485450a862ef25f4cbcb0a9a2fa271dc14b06a138e6340840b08e537c671d8df1089238e2877c067003607ca876c68109361ae2875cfcb10b143a629b8928a1cf1bac32887338e4a1cca3f4c8850fd143967868e5d05ba3d8a871c037007a12a422050e18d02128423a50df8d02128435c50dd8cfa1ad2414c8851051436e2a48746a0a71c94829873290bf076432a859f0de60d7c161833b0b6a1fde170885f110a1fda86cc03700760ad41208274a1af0b0c19d8310a1ab085469350c380c2430c05250d38cfe1d62433c8671132209a868c88510bd166e2ad859a8eeb01043ba40b9808202e2867c6770ba51e1e448878700c11f3e41a81b910061f3a854c0612152076a866c85d113222a2865c13d00fd432642187b3913e1eca186c30d1117229c44586c2a18f13ac4c450c5837242ce85987b68f5322843d450c39b8a1e125f5c52f0a5225c25e6c53717112efe0778116976b2ed429d853d0a7e2efa5dacbb5179a151c5f54bb58a92152c5da4bc9978215345ef4b9797ce15045e44b918a8615145d947918f2214942958b968f23300c2988b9082ab05543c850c1896201fa85fc049009a0a7285ec0df053d42ee18988b50ff722643fd50b98de6223644c888d0d851fce45387f2908b224442250b78f8e1e6e44f879aa16b06e442290b391221f2a84ed0b3213a2f92859c5490a9a2f1a858c37315ad210638684f11082174a417c82f1b8b22843c84da58292039c03f4d2b9b8a34ac2e88da4a15f03a403f50ad8a92152c5db50ab80c20774854c7d30f09429e15e807ea14b012415147d591221f52851ca09141a01fa850c0df00fd20164028390a13f052c03f509d8a962ef284dc2b521331a0c14f5097874a0f3284ac72f0d1610543af86d30a354226397851f0a3a18ec8445093a102148432284c9098e0914848c2430055423e39687130d0a1d6241fc899107d4236075807e90d32214434508b8d2e0a9414d50898da61d7a843c0eb097a421603e82bea063168481850838e0e19dc3a350818c7e1b64290507f8786174a83ec61b20f708dc1ad5079893611c283bc40b086d41d61fc807ea0e71f1c3dfc89f0f7d1e263c48060a0e31314279506f8bba187a836c11d00fd41ae32f86b290f319cc3a3462f90f218ba834c67f0ead3f96341829a914b1c947f2477d8efa2292833c47f0d314196254843ca0c7412432250618816417e0608472a0bb1cc43b4505b8cda02bc13b484b9162212a3a6c7270e99416633d874ca0af19fc3ae5055914a229c403450b8e161d2a283c50700f6142a20bc417082600aa829c8af0e931c9c38386770e91414611c861e8baf16842eb504f8ec21d62826c3770eb1213e11782290b8d1dfe3bf884ea097229c42650498822103401544b989722132823c2a90d2d411681988b4a08716ac2d6802aa0831c242a68746904b2214412503f8cd21cfa81ec8a5114e21fa3bac7750f3602da81dcfcb10f940e633990378e4e1d2281ac2a90d31409e2d386f70cc6171a457d027115d40ce44c886686ab0d5431750318786175a420c869110a2102817c0af04f140b626084f08e8f1c9c3a3502b88f21a52814c14b06b5409e45888a2a04b1a24108502381ee04423c4c87b0f11408616886df02060cc280fc39d079d10be01e8091085e02c280ec03b045207340f94303863a0d4217cc2f90d9a0c0a0aac8a10f91054e0aa800702a503ee07e80fb0dbd3f1616483309c931c5c7e24e479c9210cc723501b8072050c03f500b8bba0fcc8055019839a07c40f786fb05f9405e0e681f0a02b013c1d1840b0799119e23383a30799404e0a583ff201d40462058644a00f0904803426f806e09bc21a80b0a0170134805500f809a08b403f500d848219b42078644a017084401483d0a0130fbc22e84baa00f1a2414e5005809e0fcc03f50039df240063498ef09fff09a415f4ffd82e205d418047d391421f4a7fdc229009a07341084819913e20627fcc4a500fd3fde0df855d0b2d3fd639586630dee1cea7f9c3fd00fd3f6e39785531fb53fc603985089fdf130427c84f082c71a3c23b416182c2058c01544b98efa22ca259c4b300ee12e27e3cfc70a453fb6060829e9faf167c37986551fad3fae2b48fe98e5619ac1b6876f0e7d17162d385c49fcf1edc448879e9fcb1bb43994fe38e5e103c2904fe18e5e056c20a851e9fbf1cac334840f0e821b2c290480b91760e543c0c78110153f761d7802a9fb7105428d4fd98dde19641b287329faf07642db4fd587f2188243bc79b113e20b21aac8a710ed0d4e1aa807906a53f4e37186570e653f4627e87031f9f1ba47e6c3470e3d20164028fcb916222ba7e4c77f11713f1e26384c900553f162d48689041e17aa7e1c7150ebd186e0398079057d186630c807d0c35) (ReplayFast.packedGroup 6 0xcb619a86d5065947ae3478472a3d31e340fe51b581b246d28ebc3b123ae14228f3c1d103e547962df81f2a3c7170431151e18212001c04e51df804e0f423cbc7d90f2d47762e083b4a3b711841e648538f42214a8ecc45d0799475e24c83cca3ab001c04f51d383be47460ff91cf8f1a1f423d7c7d90f5d473618581c703fd471e04191c6a39737143ce51c7816e471c3ce51c981ea054408b87b70f85471e6e2809ea38b05448e1c7bf0f1d470636d86d1066546fe11881f2a37b08cc0f851bb85860cec1705075807a41d28dcc5c1077146de1af8a4ea36b022c05851b3881644fa5ffc5330a5a2ffa41bc837112946c642a871ca35f291c1b18b56a35b1e2c44950cda19a16ca8d5c0f5022946a606480c71d95469e0a182ef06b5469604380b69bff03540658dfea3471edc08a4e41806200d40198e40a3430f9c6d5519f82860c028cecd9b1a4a17446d9519b8e021b8c38e889b112a21a43be85d30c4a1cca8ccc8030f79465e3838749208a21d28cac1050055464e03d8358914f0fb4453519190aa22d28c7c1c703b5463613281f0a3170d8c1b08a2ca31316ac1e8518782121ea43da51858d0e19128c1c2210f11460632985b6a2ff1bfc3a5517d841e0cda8bdcb2908fa2c5a8bcc66b0e7545de1ff8622a2eb076437985b491071c543468882a2e7090413b517184820a7a8b7c2410c8945b606680a4a2d7076417045b7875616da8b4c1ed0601459e1a1871ea21f1bec88751658df617128b1c08b0055458627d84f2a2bf07b42e3470f8b421c3c446515d90aa1c7a8adc7870f3d456603e915780f21442361c7f90d8545562f685c6a2a7051c1ac515180e612f2896c4c12259453e0f6914d8cce17328a5c40f227d4526335914786da1d028a2c40f0a35450e1d083b0a2831c4c3428756a27f19b4057843ca27b19641b18732a277203441845e38bda0eec2f148af915e1cca89cc6890bc544de0e881eea26b0e741e6513383861672898cef11dde1124702512f90361f6c1d6512d89f613c2895c6630dee1ce2894c8890e36218e4318892a24f3bd477784eb1ce5449619c82faa19f198c86751238efa2252890c14b0a21447e11d861ca23b1b942f8871ca23708ec3105119846e0d4288bc785222b1f8c0fd4ef3853e0a8412382109d873b0c2e88ef2a1e343c47aa51138be23f263298fc8a22312642cc510f83da0bea886ce8f09d63e4a885c22704322212884c7770f39441e08c91058f661de2867c6f70b89430e31a8738a1271264205846ca0ff1a343ae504f8cd21ce2826c68b0ab21d5a817c23103ed406611c861c9fff1b9c27f871a9f930eac2d94fc7847218825dfc68b0ead209e41388b1907e13c2237c63b08dd229e1ce83d0914313ec38d489f805e430a44cc72f2125225e11983569083168442048918e5e3f1a447c03b20312226386907e910b16847e448838e5a413243dc043177d21d62d090ce860704f418148738cda40ba438c72d209d142e393850a90df038c7ff45b38b3e16ca084c0310211174e2d085d283bb00cc0ee41df8066077a0edc03303b50eb601a83ac814300bc05040a3805e028a04ec02f0139027e017809e814b00bc05241198086046208bc043022d046e021811a822b010c08a40b5808202d205bc041016d02ee02080ba83fb01140fe41ff808a07fa0fdc04503f5080e02282028403011410043c7808e0f1a1e4c04707910f1602383c48e971c9c3a545d58b42175241bc8a7106d216e453885a8f1722c43c548639162218a41dc8b11075003e43d800e8fc321ec3f047d790f61f5a3cac87b0f29217643d88708f4321ec3d0483390f620ca40fc87b103d2076448886e9027224440947df91221f7a3dbc8910f6d1eae44887aa901b224440e47f9901a1fe23f5c80d0fd518be442862e90af221444148559132225a3fac8990fe920e644c88389093226442e48039006215a40bc803102d20d640188749047200c4244811900620d23f7c80310451fb642a88728fcf21543f647e390aa1f8a3ecc8550fb11dde45087768fb7228440847c191421f023b9c89f0ee51e3644f87da8d87223c361478b91121b0a163c7ef058d08fe3f3823e80c31e3403047858f1601823c1c78500c11de63c18060801f1de4007477b8ef6003a3bbc777001d440e0eb85b6909b22cc453884d0a2d416639390589fa71c947e9474f8e4e1d3a28bc7290a2d16d62cf85b48b6f167c2db4457809e115a869c72d21a538e624d8e38a1db197c87650e38cbe438a84bc04f212d426e120909aa0af1cb482b50698e5a41a284ac55f212940960269024909f169c42750238072408a80fc04f203d40fe395903ea08319ec8204467809e119a80bc229202d402e117900a84df03941374211809a08421e8c04f07a10f5602783d4879f013c1e743cd809e0f321e9c04f07a51d6e396875a8eb31cb43ac475d8e5a1d723abc72d0ead1d7e396875e9f871cb47e141f1807607c228fc72f0a3d1476397851c8a471cbc291451b8e5e146a290c72f0a411cf6395873c83ab16b40ea45eb8b5217aa090c04b024102c601b80b0822300e408845c78b4e171a2e5c5a70b9517a62d485e88bcf16a42f345e58b5217922f1c5a90bc507be01d81ee83ef00ec0fb41f3807607ca0fac03b03e90ece01e83b2876300f41d843b7807a0eda1dac03d0769)) (q (ReplayFast.packedGroup 6 0x32869728ca105b2325a972c2db05ba340a8cfc353233e0d62971c221043633f2970c0350066341a96fc3e907ca363a854c1c721514b7606680d518c947863d491e0a5b700c401a8ca2a5b30bc461152d7a4a61a5a96ac6930561345668a8d41042e349a68ac22504363452969c3f123114b461f88510a59f1ee408b52cd8d5e447a965cca509d63242964c07500e60d6a963c07b00fa0d6a962c5910e712af62f78abca58703143c452c1819a021495fc09d257b05540dc4a7b868629ea948c5a70b5208ec30f807b06b5308e2d385ad2521307660e8c1b0bfa308a60ec5f10be6307295dccd3199e0b7464952b98b6233b295bc127022d4ad66e18db70e323572959c3ff0c3d4a8e95892a319e54ac62bd85791b4d4abe2d385ad046a07ca956cd9709b636da955c5a70b560ed28c4c5a923114aa66db8daf0afa33e2953c3f507650aee15d823b0d694a961858cb0a54715dc678528980724a22950c6d10db60dd4198529f9a2232b416e8d58a53b0fd41da529b87ea039421984bca53335641c78d40a52f33fc2d88d4ea52b039425a52938f1a1de2948c23303e52f263a18bb517914a3e6728cdf05ba3252946ccf91aba0e3c6a14cc79b3a36c42758cc6a5170ad435a528981f20234821528787fa1abc942c0eb09754a0e1b692818dee1d028afc68b0aca3f0a837c6730dfe40da500c6fb22bd241e2a4853f1665170e5988543168109f6021827d1bf516f63188637053d0bde09f812084fb011470580471c3a09f4483831f1c2a16f437d85e11c4a170c1f983ed1c520bdc70d45c38df6011470580471c3a26c470d906f1c520bde5008e0709b60bdc6f945bd808e38742de85e11c4916f68118df3008e387426d8e1b07da408c6f9827d008e38741ce89b10b7a170c714506f845e41ba500c7190b6228024d8c39d0769241e0238e1d13623894483807b07da048470d80f709b637ca483c9b11c4a011c70e80451c16402c7148907024204e426c8df2920f09f401380f71be6170c37d83b509b6386a2e1c27d008a382c9098e150e32241c26d82dd1c36381c2e183b49363011c2f08e1c84fb011c70e827d0bc304fc233c3f10a1909f613e8e050276011470580471c3a323c64684671362178408049b1808a382c0238e1d0b36009c012821100fa0f422cdc13b0241119e13e8e05008a382c0238e1d0096323c646832706560c9418f8e1920421b7c70a83a509960e0c0c78e0f08ce43fc1ea83ef082a0a1c2394467808a083c705427d9c4a011470581b704fa119c2cd89b1064e0c7c70c83851c2926c60238e1d191a323c0228e0b0bc226c470a838f070a383c1418e18a4ff383c1c78e1493e31f244dac7a9021126c609e921302420b3408186de8b3738940228e0b008e38746478c8d114e386c2cd8ffb2016381c2e58e290b6226d427d8a008b37012c19583250dbe43fc1d283ef0b360f522efc22d0421119e71289b109f627c213ec0451c16011c70e8c8f191a15a42be85731c42389c1f7845d23b2119c1e98027074a17742ef85e10dbe0c940908073201212d432f86b504fa49d2811c139204549f60e681eea4f7173411a85c4a4f319941d785cca4ef19b413c52338dca48ca93ac6a90d4a1912939c04b009206d2938c40f0a3d45761b9850b0686457445a526f8e1640da914d229112549b611981f6a4d700940f948b98f421f123bfc5170efe22e482046bd915e1d1a35dc6bd0c621aea934c65f09521aca444c5a11111499e891871a8e230b0c388878aa25319d42d085f32251436e38490daa4cb1df439952638bfa1c6a930c8b510aa1c6a91ac655068e076491a525f86e640da92ec5ef0ce2411a92dd2310e35496638d88630ba5495e3fa8855111a0b8c268871ea4ab1c74929c855110109661548258a08f193c82352518c1a19f4359524fa32240da361d1bb05861b0a926c3b91e8d1d5e2aa8756a49708d40fb524987f20ee2923c2c30f1549163b3904ea4870f0c820854d116e20a4227524185921b7a91fc2a9072141de24c9076a24b22dc45a90d110aa16d438e81d7224948961529224a45748ac45b523d83da199c139523b90b621fa91cd1b1116948de2fe92358b6a48c438e52338bfa16ca918c85b112948be3f58886a45b0b3408682fca457215c34b4fc582263f12914cfcb0e8d489e81d8746a44b075c13951038752440a8afc66722bd488e81d8694a4434884292853314c54886530852d14cd487e16e81daa30b0f441e6901523090406090810302021b7a90ec40b0d1e47ea90dc3c50f4b1fbc3d252198d120a6a220c5b90ef110e6220863508711f3e06a87cf091d485e2e881fca42b1f2c0dc5213827a08b418f8356a0230ed41d88665202116e63d98114886316e421883b2a42318dc321843ca41f0bc4088520d87fe187c2e686210cb6187a855c6fb0b9911d63f787bc88df11bc23a47e78d0a1d7a158c7850fce0ac22ffc21b008a00cc0e390ab03fa1e343e887790bfe0772905d1e90fa1482603e9192a40f039425d5205822a480e00681faa40315a428351ff87e60f4a8fec6310c7610f252ec4ff09f229728fdc66d22dd47e60a4850ea0ff0dec83f50ab806617d42f790aaa3ef01f403a84ba8eeb021c3ba51f587be1e1a8f9c64b0dde0d8439951f18e2e1a2410785e4a3df19ac8f6c6f90e810cd621684350c89) (ReplayFast.packedGroup 6 0x11961f28464a64f04ac99340a181960282979c21525e54b0609392c08577198415d531186724c428e3c0c5238d485e10d9216a43f087c90f511d8e024472941c66525054ff607193fca6f308d49bc53df846a4f7a218c3fd0861117e1f9845ea3db0dac8f651e5846a4792a0cc14926954cf6119933ca82f15fc99b51e3846a478aa0ac23b1c754cce1fc9332a6ef08bc9bb53418b1a4d02146c4150519463e10a918ea467192491954138cc64a0a981c6332605483e0a1920e911319e444452518cb649428c6c231231946a606591a89bff035c6ff510b8e0e442a442c707110921ee092887a90eb1c1c43a48718cfe21c2437c23710dd09f6020827c93630fb44d8515f86f2457aa08c3f725551f9e38987e6a29f1bec8a7513587da44d222bc3ef08ad407e1f6901ea02f00ec80b540f8d1e030415153cf8c1a1dba166c2cd279d4246457926e82bf0d0c38e415d815e169c2078899087e19140ae815f075e42428b9c2b522e550361b687610e7d502e1b6873ea81306f40dd807e848b1bec0f6887324f20914121802b059a501e0868300a80b1c5c2f5540387fe144284fc237213d500634485e6a7ff0ecc01180b0a7fb08c413282bea7f708c40f753f987fa1abc11c8622a7ef0c7c090539d87624e741da53f587ce035c3bc53f387f614329f8c6690e814fbe1f7845d07a54de61fc9378a7db139422383c4a7d7010c0958786a2cb07bc8b281f0a7d3086c2d893e7838e07729f2c3c5001602da9f1c63508e54f863478470a3730fe48dc53df8b8207ca9eec227026e1e1a9edc6610d6d4f6631e864308ed4f5e000800302a14f5621391c6a7a700f4072843300fe00741d953a781ca4e9a7f9c2391fe5176620f936888bf176422f83cea7a310cc9b453cf859600aa9e6c4632797037c25a50af827642ba9e4c68d06f61d629e3c361068e439c891911ca78b0aa489e903d0d314f0e1f783cea02340441d8537ba34a03d49bd42a18f361ecc05b800702290a66150863d05314f0656c8e4916d54a063319280a023484480853bf8e1a13ec89453bd8dc61af29ddce231f6e11247d64841878617bc42053b98a42062428d53b79f9641029dac1510f7e1e9a9d9c187032a147a9d8c3e10736111c9a853af908e14129d6c46f114e4da480a868708e54eae89a839d20214ea66e29362a74f10cc05853a58f0e1e7c05a53a3884a4e8604180c5013d4e7e03e8510a22b44543dd539d8cca171a2b6c56d0a2a153a9cdc1c703f54e6601a83e10f11004e00c8013028a0fec03f539787e201fa9cac57d03714cbe043932ea727021401780d5024e010c3bc87890f061efc3e68dc502a206e4293809ea72310948e3538fa57a027a8edc3ef23b54e361698352a7170fd421983b0a713107c04f53878f124e163e681b8a7071744100510187e205248805347883e0ec213dc3fb268d09c6138863704f54e0601383cca68f05240749346a6ff046423a83c8a6fb1c5c30f537b9fce04529bcc5c10c3d21de43b8492a6ef177410849f193e206e28ecc3ef23b14d360a5934ca6eb10dc3c8537387f20ed29b8c3f70a194db60a5936ca6df006400983f5215d4db61ff850ca6d7020c05a5369873a0fb41d85367886612d2429c3f70a111546065844b0ada145405b88530aa14d963df8150a6c7021404f5361824e431408b535f847601fa9aec0c50846112c8e3535b81064d6606280b6a6af196c35a535582960d629a9c3f107994d4627783c4a00b08d4802534f8e2a1d6a3aec68b0eb94d3611d835aa6970fec9a4c58d0a1d47d602391f4a68f004c00c807e8023004400b807ea68b0f6c223848ea3c337148f05343884e027a9a0c3fb01d212d299fc39f07654cf617381f2a67708ec30f42f382220ba417986dea67310cc8dc4091811e0244322533787f64cd609f8508a66717041d95331889602da8eec3f923b949f6114927ca65f112405b532d80ea01f40588023076111961cd85d1078d028604184230141116e22d84650c894cae345875e89eb1c0c26086e70e3e224c41d84f4a6531b8c39951ef8e160dcc19d8805206d2f361b491ee8f234ca43c8853317994ca62968790851b158428d428185020a34322532789d6045a3cbc0e5085a024405840a381461e5c8c7462781e20b74084425d84a2028212bc2570c4e09728f1c3f923c516fe2df901ca64b1f8c0ff5323824e03d486281149fe301dc7f85321842a071c0ef531f847608cc2e3531d897612d498dc65f087d4c661f6846b22693fce0758ff2a62f00d41f18788a62b021c05a53138df21bdc0f95311a6160e146b1530f89d6332242dc85b10c94c369868d33071e3522986c38b071a34b2985c38b07023532984c09320854c0e32093029943012c02691c0993b328467f8d4905be3272983c0c719094c167e5874aa60709e49728276a6031a4c67852ff851243ea8a3c66b0d92451a97ec06900ca144297dc2db025e042297cc12501de045297bc6d10db606440c58336a5eb0a2464052e382962eae1fd8510956316a455883ab17562e9e2f78ba6956317f42f883ab17492abe2d385a9155e2acc2f98ab0a5bf4b7c6ca83e11b55435697190d51a214bce16f918ea5e31ab430c52ef826a04b465452ed863e0842975c03b006e09e2974c0cd25cf021404e52e58b4e16b48df4abd83260a8a55ccabd1571))) (q (q (ReplayFast.packedGroup 6 0x3f6c5979421163a103c8a28b3f0b0a10dc89a93bf2781508633a85fd0c920eac23f9233247748ec34a4fc7a9263f1c54b83470d221da4373852b25022c745b194270c9217f4597867529560a9496bc24120b5201ea49880715b1355e2ab8d2f82b649c261dd4a905c5201e69794930d221da4a45835325ae0d7439a87370e0a0d0c373949314a22a5ca1082a90586201c1b881bf1aae52fc61d94670bda171c0eb91bb0ff22274a418b3ea97f2c74a5f815b0a562d32a5fc1af0362408ca31d1b502f1201e40381d728c54b5ea458d2f29261a443b492d70dee50865288a9728422d8aa45d4930d221da437c836b25ad30ee3378675165e156c0608c3aa8c70d0ca45839116c620242e3885528c5515630d948ca5af4fc458e944b29853f1ea498691179a1da2697d4930d221da456c8343179a2a5c1a982c31aae0904a2a8d2f16d61a247e382b306da4b5aa31c5ed02bd4b5e5e6869128264b5c5b1901d289621cc58e4fc7a9261a44a5f87689a5f524c3488769298a09045e68a9705861c141a186e70b4217cc4318fc702be07e4697889511260a6c3c594630c7612fc28d8b4ca98b090415294bea8ab1a44a6282b305060a2c7e38b6b06da4b5e33594130e821b142f294550bd53f1e1528bcd152e1a442e7867125ae2d8c37b8fc72501531612094bf86da1b9c1a187050cd652faa61d28116c552fe13981d7282648dc5b14d578dce16046ab8b3ea9271d8c3b2949316e62dbc2ae94b50dce15745278ad706f61f9c5b486710be6519aa49c7650ec6524ca5f54c18e1a2232a5fc55d16e62dbc54a83470dce09041bd87e716d2218c59e81f9277e503c59652d78c9217f496b9424a97b07e419c832ea967056ca595277815e529493b543f8b421c04a3142cb859650faa49c55d0eca1d8c3968b7316de52f4346824106f6524c3af87e70da22da48fd8b3d08164efc59654bd86f2457c3f38b2d16d24efc59e52578dce495aa5dc3f7076152961b381c1021e528a72ad4a51ca949de336863d23fa49dc97581e9095550fe121943ea96715548444c3b881630eaa49d4bb0b4e199c8a79493296552ee5b98b6f15ae2c6ca258b60a973091c10581d4a96f00ec01b8270a8971b9c1d5944b246248caa5ac68d1f870ddc7e154b1a15652c42e351618e064582a59d14f140252c61fc83b0974319343248ba0a95f102c21e51698df645a2a56c3ab293552aea4d869709ae220442a8722a953136438f54a781c602c2a52c4d909be3da272ace5309ae3952a51c0af03013d167a784d71e8952862048516a0cf19d4833549f8be61a5a622cea70a2a3cd261dc49908e530c66228c310be230ea61fc5fd187d48de3249236a93b3ccc26c8e449e5f16047ae4ed59eb23cbc1c68ed4a93719242fe9233293348ec34b54978f162162a4ac40b20bd524e1cf8644a92318c4a47c63b086d201e19d91bb100e0e42a46c23706b1522e1a1944b07221e0444e548989ae3cca7eec6650b8a3f742e341e783ce00aaa43c39f07615216381948389f61c7aa40c5ed03ae171a403c7f3100d51cea398ac106762c1aa3fc145022151f680b829b28bf0a8c118945ea8f719242f7925d247645d2a3cc479087151de1079218a8eb08e415f517d8e2e45f2a1ed43d0a353db67bb8e8509de3db28d6c5f3185d421603b90849aaf130438184fb0e3e355c6a991aca8e70d1c1a18a80a8e3012c02481b2906f20dc38d546f81d60afa265c6110462171a1d3c3a709952f6e60b8bdb0a8e2fe2852c04d214951b631085c6a8d70ec493dd27b0c421712a34d45b00fa0fe40f785c690c71c0433885f30baa218c38e5467a08e494c0af5465912a518e39484c311153f1e33382630b8e17341fc8fc6a8c3494c38d545f81ba0afa9dfc6e7277d51762ad80c103613f760f38fdca8b7173493d81eea0bf1a3c82f545986e649baa2bc23b28ab0fcc31154538cc21ae2a28c20f0e2e47c419785ed06721c72a27c0af037e05f2a26c24704120752a25c5fd02bd51262ab944683c7198425480af10e610f40f19048a88f510c0b0851d0a3e132420d802aa88b08340ea5443898e106428d5441881e02bc336843e82bf1c140af543f83c60752a1ec6d90c89440e27b81b70b293fe625480af242210e48818872895712ac7fc543b8c9217f486888572466108434a54398832106c0b0802b021a05eaa1bd22b0dfe0e24a1ac5fd286748e4837522b8ce6192483785fd245550c6339835f055247ba845c68923e2083c2f6908aa85f1a0c12082b50cc20a6c80e8272a85b09043308644a85739248f8942987e60f32a13c4992365509637985fd283946fe3369277237e09da92ad2550d2d508e2ab851aa843195437985fd283a48c48ba541fa32241ba457c8af206d430625790c0a83b0cfc382871ca123192c848533987f64ce29d5c3ed2755028e10a80a285e7050c179515d8dfe45728ebc3ef23ad44a63869128a46b1bcc91a50ff809e43fa122c36704894f761f593dca7ab03149ea53c58c964f129b0c0f526c115460438550a77b1bfc9de539381ea4e4a9c8c0cb272113d627d84f4920f049c0dc45c3920e170a921c67b2485483611d920c911f08a4447526f8ce649baa06c65d2819506e09f93f6a7db0f749f653d387ea4f4a857c04b215d189e0978626a65f032c997425d819e0972998c0cb2661) (ReplayFast.packedGroup 6 0x26c39880950ed1530e31f86dea9830d9ca27548b8ab6522a887c367221d52fe16686dea4f31bb439284c124f152ee20a851ea95711e42ca44e789ce2232a54c5b10759527e01b803902f152761f48786a9331b2c29054958bda0ea42e2549387d2123aa45c499292952262a387cea90b032c24787758eea20b21cac391072a0fa4113948381aa04cc9c3547986f652caa1ec71b099e48ca9e2c5ed23e14eae1c186969fbb013402785ea9293190c13a41e58ce2527a04ac09516da025404d81e514962524569852d168e0de4a5949498dda44f41a18fdc83cb44e44a2894903ca48fe29b8b16905f2b4c1a1882ea27314b45a34fdd91522154417c95f16711d4e3e0814e897f0d0c4af44a5868e257a1cfc7050586495a04ac09b0dda0254189855506f61f9c5b38671073e29349e285550d1a1d7c3699145163211fc84a8b2a873f0c4c4a8894d0a6e079458c43138a5a2d220f6c82f091d025604d944d06260ce41a383430ea650f42aa914524e21b2c36986d9099207b4a5a872d0dda24444878a7714722b2489e88a910aa07842f685fd0be62b3c56886651fba17143429139012a4eaa0f6c555228a1b7425f86cb288619b42079441227e48fc01e84a50e0613ec0f283b511e207b41cf543d95961574a5a53fb8ce217cc38085d48ea70d0c43185550a6e4fea189d44d01360c4c3a9943d0aaa34baa1ec6ed148a44f4454885527fb257c598523f926224bc0f247538aba1bb491f895f287a2cc459b87530fcd48fe325889b112a434442b877d23e648fc8a286d30ea61a343af4753a28a1b64207872d0ea647ea91fc93512662a241229427015e2d0c59085fd0b6619d434a83a928f143a689e9055247d218e29b8b0e862751342ae809b0dda0c4c43188a9115a21543c0895f287a4ff491f8a4290c71bb489e83158a6e28fa189c09b0626257c29b8b0c86271bb444a877d23e614dc8748b0f12562a0ca2382cb03f2218c1058b14858b0c4c18a82c5008a4a4c0fe5461a16e06e2a2bc7c703715136296809aa71f0214066938ea88b461c08a543f81e204224f8c0f1025a27c23f0c83110260eb2163c1fb0fc20b1aa1ec5f30e021c729fec3710fce2cda91fc363247d4feea5a8ac4a4f7257c59a424386f61d7a0f2c40f0e5e19b40579441227e16142529145288e510c1da86dd048607940ae8275050e075293cc5a12981026ea49809b16e948be3f1877aa3c70b3ca26511b882a154c28f51058492091c015506d882a417a808c6f10c9a52647e44fc7841251227a8c37522f93cc6057913f242210e413a840d23b93aa632a85b283c7055c0f14ea7801e1ee271ac1b1035e02f4836409ba926026c71a4c3b8dce1fd442a8c3a9cf31b2c726c15b0aae1472723c5a10cf218ba722c1bf0b2902ae1b386fb229e28040f69169221e4c7c1fc82710156406a71acb770ece2dc21d7c029075e516a719d07d263e0d6c88d9477027a0924123917d05a30b4401541e18dce0782716d461208d377634784150aa63736a2382472879311638b85e892bf1b9ca42495b8dce50fa450c6751fb5221e34784150c8920de1d59232900f083c197439fa1560ea41cf4607849200aa302d1f128ae3922255c66923d90e7e37385c705fe17b4083883683c31c0c450409ba9261b9c7e38a51288a2a5c0f0835d068e50845b186910ed21cdc39a82a912c22574403872b01360e7c302861b0c0e49f411893fd27f612ac15f81cf23fa0374360c3750545181e3738a5128422d8c32786910b8e181c11c80ad057d18163738a51152e0d74a108b630c9e1a4430286070d82478c79b85f323e22daa360c4391e62162ca4446078b8e17341fc86c08c0b05dc0b7949d0b0249c46228b4c873f1a444038fc72926294415481e1288a2a5c1a386e706ba50845b1809b0ed21cdc39a864f12c2256c4af83050e5615a496392c920fa4c7c80d835b0246070409e814b073e0264360927d03de0b3c44391e30c0a38d47258e4d019a140430393868c0b136473d8ecd1ea24be406686050c0e4412443c6910b8a49eca418717110e0cdc3c0837107211b062d386e724f2171c2e685ed202222043fa88550e461c7426c86c105c50e7e1ae864f0ad237341cf85cd0b8a075ca41922f04ad37366ee84d91b990e7e1d4816f08660e7c27d84d91c8e38d47168e331bb703549b0439f9cf63b347548f4b01aa4c8a04dd4930ed21cdc39a8a51060a2c742958b4d073e026c30d8ddb24fa08c40f782bf00520094167807728d604441d887171c9239542f083329bb7171c2e6823926d239247ea409b8ad239140b9816d204605dc7628ea71cf2376c04d93229c8b3914a4e84df0b023cc4a2194ba873f2c742958b4d12c24b1c964931f20360d6c0e0839f03de0084058942382b605e21cfc5cd0762450c1cf9422a0231a7434b84790cde19d48088b2ea90717b42e0869720ee19d45975445a9261a443b4836b03c120de41b84e083c3524c7e38a510d221da437381e1152e0d1c1af94c32843193c0ec85fd246e16d436087f683c3524c7e38a510552201c34887690df24fc458e82c912c2257418286910a564a043a08b4d16c618dca1094ad165e19c42a98b6b2782511c8f883f3288a07843114fc7a9261a443b4836d1f8d3f6e23f86949f8f524c34887690cd6201c1828fc7169a4a043a08b630d96)) (q (ReplayFast.packedGroup 6 0x1b0e49b8743235e1dac28386c3166524de982927116b224dc1cf8b11148e0d7c54586f90e7a4a043b0910e926f0e7c5888acd068624dc940910e926f1d8449b938d1ec549c69388b58a95f1be46e649378cfe1d8449b5305a60a14dc5ab54978cfe1dc2982c39f162149c68b38563296937366e6873ca2cf0e7c79850eba46a17b42f891f116a12aa683790eb106d24de7fa865d126e1cec7c186f907562aa28a9c0c1053137363b7865d0e81194e1ba942e8b6f194ca4b85b69877049c9c74937a4920ee41fa86b28e8b2a2c1b08b5689e708dc8a9439f873e4c1420786690e5613cc3a28a7b22ce0d74a6b86ff24e20dcc49c893715160b0c61d88b50a1640dc29c866f1b99459e1cf9305081e19a437387410d96146c29c94d724e2459c8ae544da48e53443f884d905c54c163a294d724e20dcc982527189e62b321cfc4f30e8a0d4c53d839f0ed62ccc27d8e398a0e3de23a2d4d709e61b9c59984fb295e2b348ae85391a5d13ce2798507073e1b9c93894d70dfe2ccc26084fb094a226c44a889310ae1df47e5883b20822c8c20580c10d1e5134395916f148e535429c87450b8638e48368b5308f240d63279034a9ab420c2788b5107763922a26c76b16ae36dc6dd913d23f6291a938d44d29ae13cc37f815b24e214e43a588b510aa1292a26d4d709e64c1637f84a50b864c1444944f389562ccca6b94d506e2513426086ff02b63f8c93886d30a7215842798b23116a4102a6ac39f0ed62ccc27d850729a93d2e8408f4b0a4153661ba9450a9af0e7c5ac54d586ea3e4aa69c6730c9622baa32c5fd246650b626b871aa4af0db472551f39f123e0c26d8e5ca01b19641b188ae98070fe49554c018d0650b2578c0af02f92ba654594d115991b0e27d8f88873f4c7c1cf44cb8e5a1a34806439f8e861b0c1d794af18060e7c5a084cb16ae44aca32439f94f60d4c3a183af1ab60e7c296872514f62ba45518705058647cc1b08aada4ae22a21cfc72514f62ab45788361073e22a460044cb8d86132aa57c4ab289b46cc5ab4c038e861b0c1d7888298034ca4296864b18011b0e98f944d1806197c37390d316821ca426194af16ae1cfc895940d06ba2d3c5238b33159a2a2c2cf81d90e061b0aa57d1ed16ad1d6636293c88e2b0de438a8758a1a71c541bc90d2a8cf183435b544da63e46ca252cb33094a2a2a601d31f180513ce42a883f09f613caa22c3671c954c7e2b18d2ea20b103c7f190811e97131c26491050c89300e3b091b31e96300a8d9c52d1681461626084fb0e0613ce279895e9f8b197c24d94ae89e70ce47e284f2a0c319fc2b2849b20c13d2e3b0852d16ad39ee24d840b0875392e15a92d69c67126c8d94aab87ea0ee2550c57b1e9528ce44e8781072523ee07781252889181e1bd856526550ebe04a944d075e132e5a98525168d0ebe3b8866923da534c37b928325020d741d784ff28ce508437394d5068e13d41548e2d0c0e186c34683770a4a24d45a284cb23e2083c15f8ff301ba02b490882a28c0f181c2838f328c0f4c7c96492c721c60d6c0a38ecd0af63d2c8af84ba89eb149452243af8ee219a48f694d30dee4a0c9409167148e24e4303834706ba519ca1083af0dce38b45a8837723e2083c724860f1c660cb41dd811309ea2cca303c35d28ce1b9c7258339154228cc47d871528420ebc2d3872d1c5a2aac1bb91f1041e3924810860f065e0b3c30391849c97392c550c4fb1541392e51982a906ba519c18286e71c5a2aac7258377041e392419683bb022613d45504e4ba63e438c83e835b234e048c09e8e4b1cf603bca225467a9ae53541a384ff0dce14945658a45058645841548e2d112a22745a287f30f020b841c881d706e2171c3f385ed0aca519c33a8b20a9a353448b054d786a629ec5458b4109861ca43738acd0a0e2ccc27d895f1aa65342a69c77129a6535c2928b42a9af13fc37385fd0c92535c1a392790e46226c29290d10b6a075ca6c836d148953664398a44a9af19a48f694d58a4a2a22a69c7710cd247b45458b4f0dce17f4a69889b03c22cca93cc34724f1534e32490d122ea16d40eb94d306da291aa69ca4710e7090443954658dce2a2c5a78acd284a0b0c2cf870528c9534644992478e0a491aa66c113067213d28b7c66b228e45baa58c3f707713a9e75381169c5b19c42f987011c59527e2b287e6a89b02547985421807a00ec2e6527986be50820f3c1e7296129ee1a38a7aa2cf13ec59942438d1a090a8b0c70522cd443e5a98acd28962d3a871d2c722413cc67988fc78a6214ac5a04f3196221494587450189fe140204ac0950eca026e04d8b748baf155c8a242c78aae147436986dd037e527c1ba92731f8e0cba0e5c4c122c103ce164910e8137513404a876501361bb479894d10952197c20790e3086e03cc5288a97167e44f41a394cd115103ce1d4872f0dda0b4c5288961167e44f46ee84c109f61c0c45588a9226a2cbc434883910aa13844af834306924f0493c86790786175c07981cb058d534604d94d10129533e0a181109e6302543b2809b29a63cc4a6754d3895253463b294cf8a6e2c72a66c85512bd532e1b18a509e631a0c32f82b51e621ada2d9c71b09ae16caa64c60d23e1531e2f88ba8a89b02543b2944d1699140e09e907a8a0314042819386a98b14dc2968b92812b) (q (ReplayFast.packedGroup 6 0x3f3658a889316d22cdc27c8525168a12ac98f8a8f16d61bd43848fcd16cd51362558a8e96d351345b4554382b63f8aa26d44d0a662d42a9fd06d168953d6369828ca9034c7c5a2534f86f24d3aa26d44d0a5a2d12a26cd570a6e2c529e7c6ff0e8d491e24c92472221497e0a4807f07e20fec237524796ce1b9c37f876716ca165427b852b162a12ac54783470e3e224c7e594db0a96491a92bc70b24bd491ea7a948b164d19be33b867b164e19cc5b2866f0a4e2c52337c66f0816197c24d9247114e10da923c0c108e148160f0919121b542a610a90a8a3771edc3ef9204a20b031c48390b72629357e7a98e4f09b63d1a6a5c6e90fea21548dd94812839256e1c38f668fe7038c15f45cd8cbe1adc35a84a90ed50b8e1718a96899b02541cf42e39a960b8c18283530b9a17b4161835d0dce0d0c382836d14a21fcc8dd87f10ff222748b09519073e02546af8d5b099a1e2a3f9c1d703b2409c5b145cd85861cac1ae86e702be22543f991bb03ae0db44b0895d14a2217c5b186630dee171c2e683f9225602543b793cf0d3e2dac4ad8b4d02b63d2c88294869a97134c18283530686352c6ad8b3f0e4a1b9c27d84c129a22a5a6a5c4d305c60c141a98ac31a960b0c1ae86e70686357c6ad944c9a9713045fd42e385c6134c182835306863d8c41bca9706c22dda269c0950ed50b8e54b84d305c614c41cf44d385c602547fa873f0cba2dc441b8b6285c70c141a98a9705c60e7ca9f8b1c85c72c74a8c8569068619a439f876f0a4a0b8c1af8fdf24ad0b8e44a87f311260b0c3738d4b05c6134c9234fdf82b63f7a92bd25714c95506205849b086d54fe04a903ea48f351c923506b89361a0483555358cbe54d2a9ece4d18315416813927d0bc9482e10a920aa92b169ca4a44a58db61292a54c3e52951221e3978886a8cf196ca33541b8e1254128c0c6f1230139ee32f8e7aa2df1cac8b74fc98de23f225d0c64b174141b62b0906ca2eb19548ba533d8206506a2aac7630aa907460e8933c8883011422051258dca4492a73c07509791fde32a917503b21fda918c65f0d691d5e32a85f122ea48c488e45558aaa54f439c94e70d8a18ec3ab553d8aaa18c431a87570da6146a5eacbd50a8e2fc2861c15b0aae430aa9dc3fb0969502e335940aaa7312a421e843923fa10349b99268aa6f1a0c934553589521ae2a99c23505f154c632e91ecaa5301eca94551386d6544aa97c763225552de331942082bb52dc397815c9cc3135c730552d80e612d2a95c0c102c554a603984b6aa4f021c8e4477b8fda1deaa92c15b0359415e1bd9056aa47157483f50678c9a419a578c15b15e154860ad911aaa3f0ad49ed551d8cba1d9c39f551b873a0ecaa80c1bf2a012af60ca8abca5171984341928aaa3313fc3739160aa2f1a042385515890a1a6234ac6730d2929562988a54a8cf19f4a3355138df21cf2a0ec6e928393a9e0958ea6a4c71b9493155118942156c2cc548f8cbe12a41ff83f7291e49a2a84c68f2a11543e7f39314aa1b0fac3c346298c52145aa85c6430539482e0e3920b03bd5426060829caa0f13fc1cf474f8cf6152c3a750c38a3a147c36590c2aa0b19ec2a6874eaa07090414e55018aae056c1338597028a05eaa7fc2670296165aa7ec6350c761ad2133c59727e6166212fc25f04ce1912a7dc0f928fd53e633e85e6a9ef12a42cc54f58a562c52a55c71b0d2a13dca5554258152104421e4837906e48c4a1254f3827204820f3c6fb03cd539ea738738a8cb1b9ca3254ed803253b2a78c6610d694e3633e938ca4b7044403c81f296b31b9c1d5925a82bb2d640ae50918ce6424249bc67d126d53be31891fd087e0fd425d54ed80ca0442a75c237203553a602580490355539e365851a90e31b1443845e3880a1a542f1844ea9cb056c57454e3827a04829c6c65b271953861fe84b4a47b090491e525b8bfa496c91951138dce444aa6fc5f30ba5537633d8746a9b71bfc43c54d78972436aa6ac67321b552562d486191b8550f627d84c10dce20e442a84e1292a078216ac5fd0c921bfc37388b7116a50f486888550b6a0b5438e543d8bfa167c37f87270dce22dc45a90d110aa50f444654bb81821a3c82f94978c860a7aa36c0b3054551a637c836b0e754e3630686b4a60b1a0c397865f220922c645888b4a4e318f413b45c58cb617128ccc66104e9459e2f8888496b318f482d49378e0613ec260883f10aa13c42f181e08c5f192431746c383de51a4a3644a58d92169c80b82fa873f466436191670e5e2ccc1cf8b570cd6451c49b8b59094a224c7e590411646090444342d181924c52167c2cf05a146be06381b8a3331b0c5e69304a1d7190c20c841b25d600aa6a9c56320fd153e8cc854e95d310548754a7b8cba1d8439c46c38d864c141b591af1aa61c9c53d83530dce141c59984c109f62ba28d7d16702b6354c37f86c3260a0dac8b38b33094a130427d88931f9620ec82094d5164614e4a5d50eb8ac2147a1cfc39f0a6e2c426a9c93716b12ba66a98ae8926f24dc8b3908986f6056c84441e7a842079a3adc75b292e1d7a49bc56322cd1b0e37389370e4e1d0c3618a47235e43ac2838b33098213ec6b794af15d146be1af94af151543ae52386c3126e1bfc3a192811b9a2d3c37c90eb15153cf679e838f1eb9443e01d80390601) (ReplayFast.packedGroup 6 0xbda86bc70b06e6435aa9fc99d133600aa8cdc5f1233554f688480b6a12b42545b8953d16a6150c59c553da12a2dc4a9094b39652153459c509586f652cc5a98b390a8242545944ea189ca13ac75054c3884a112c8e354bf871a0e1c7bf54bd861607fa9cbc04f272d52063358740a8db15a4221854108fa12cc7db545183f251b29d9c55d012a41fa8f5c40b23d522163a49045110949661f783d0a2ab17b44444c278e1a309a8a0c3790e5e18fc20d94be8a471cbca618522a0d30834a0241e7898e132431a81e68c5f167c317504d8aca41fa818c5a90b4e187a7c0c37906d6373273cc64b0e650e8e2f585e5074650a2425c23503e118a67e5884b098a152431490da9cb709446294c278cf240c25fcc73722aa1a5a5cbc08d0055218e348876e8eb7103c9d94759aa0e309c27c8bf88df70de401d803905fd1be65da8b9683cf106c20781e68157199c05546e18eca41a22ebce5b09be3e021bcc5d70d8a181c82685d71cf214cc1cf855d06f21bec73c8759209a14dc32894510bae218c37086c5290202548a0953d11362254868877d0a5a439c89e835d0cde52f49df8b2086f3175c43186f90d8a0de492c875b012a4d3a92cc5d7209a39e42ae8db8a09b1b1437c8e7910c6175ca9f839f209a15743ac86fb0dc202548a09258a09b52045b4904caa9b14945a5525989f619bc92c8b2caa7f1494a2886f9169554f638184fb03c2498c8b085f115f551462eb8b038d8a54fa3acc75910c60254a288b028eb31d642eb54ad808a42a292cc703078619e492c49378cea24da8b9c3f3079d459e33091729727197c254840f086d175e43186f916ee1b2c37c8e7910c6459c5c985330a5a0e7c2eb8b4ca2cf218c37c86cb0a6214dc8b38c28a957190c21b54519b7239e2919cf470b623c02896c7032259459e295953ca22704fc9f94b93976214b4aa78b9290b7444c42d887490c739e48b388630d9652aca288e792aa2459a81bc3ab0dfe19cc2fe9233295a21648688fcb113640dc1c1871ca8a3459c365828d28a21be45de53fd8dfe4ff2a28d1670d9639e4a288862a9571514aa654518a865532a0fc53715b521d62f88874a05740ac82f53fda83e498a61ac375186949662f89258a2cf1be48b38b4b22ce218c2a48b02a2cf14b473c86fb0dc25144454885522ce2b2c1a193fca8a33f6c5a3913d0a6e439c5228b0f06ba392a8b3c3751cf21bfc42a91672aa619ba7edc6510dfe19cc2fe8fdb21ce2d641bf94369fb719cc37f88ab1152228c42b88551f961a5c38e838320dd2cde44d94aa926f17f47ed48639cf224dc6dc88631cf21bfc49b8b370e8e19ec29686cb0bae522c5904b378d96218c73c86fb126e22cc3be8533073e175c59b88b721a214b4370841f21ce0d74328913d297924de73c86e1126e457427d8b038df22cf249bce790dfe1bec37c86c528a25554aab954b160624dc45a90b10e9555660df81b0aaaf13ec5725555a8a239e437d86f90be2420c45a885503c22b92a28ce790df61be4a28866f0be2420c45a885503c22cf2a28ce790dfe51448bf88b510aa554e37086cd29b1514673c86ff0df21b84366837128a2392444983bb107644b459e493795fe24dc572486390c61be4aa98b1b0a562d2aaa9c8630df21b2c58d8e4d0a622d5a431ce790d96553c2968862aaa31b2caa7c5332a9b39341cf4b37966e536a2d9c6510dfe17c484188b7116a434442a85b2a97b2c3c5a38ff91489459e42a90331cf21bec36686c522ce52f488e554b8dfe536c8c89262a5274a4c10054ffa3e22b92923c3730a1539e692394ff169239e45aa44698c8611a41515549854a0a7aaa3c5eb0c3d55161468b48a48f14cc923553f8ac6090aa7fc52d248d53463628606a93712a42ce54818eca1574834546b8c3e1aea0f1c0af0952513c90881e2a30f03bc0929186a89b156c23753b78a9641629afc4a120d9491e37c8b7297c715345f14bf789f22fda91cc6730e9944462f78888977f0dd4302c605100d2d9e2b28bbe8df71bec5b38b5e96d302543b845d59152215445588690e021b8436686c50baa52f438e4b6796ce2da46dcc533073d2da65b386fb16d1201e36686c5100d30d68be85e11c912dae057866d2a712da629686cb1c9a2d0a5b3c6fb0df22d8259bc8b7116a434442a8b3696b319242fe8b5896cb4edc4494b5b8dfe48e4a6d4b598d2e526c44084d710aa498a5a8c74301292d162f985ef18690b5616a94da966f1bfca324b2787e20f422afc4150abe146a58ac0e7057d2a3e2248e9892830ff49af493f868e1ba438e466f8cde2d4449f8b151282355c5a24941966e2da43378b51127e2c545b384fb0e0606fc2558a8f1f9e0d1c4498fcb12822d645939111248e02525acd0410a8e0254a7f8f7c928319bc5a88b370aba156c5b59041164d24fe5b3893f0a562d1249fcb3709f61c0c20f866f16a22da449f89410aae510c6dc876716ca2d645ad86630dee51ac03b807b289206fc0ad91ed2826008401280b1022205e27e6c4152a5536e63378b5121862da26dac4fd1f9d2b4615490668cdf14c458a8fcd0cde2d9459b8fcb10f22dac292948090f3150c38488788cdf3f347e58b150ad22cdc5b385070e062b445b5854320821d1c593866f093654fa568cb670dce2cdc27c84c1162a2da43b090d31b6a36e456894d12899))))) (q (q (q (ReplayFast.packedGroup 6 0x2a74621cdb3282210da5d7cbb1069d2ea62d48c4707562ebc52b8ba9153a1c0491a4c218ece18e431986c918424b1435c4c2f87fe455c8184c218c7218cc35a86b9251a2e8e11d95609577169c2d48c2f14d528261a791471a66396cac085a70c6616a43648a092b162ec43b386b10e8247b40b7817715762e8c947955d0a0e4ac25d1c0370db21b6c2d685ab20f64b1c09e806502960414015955d255602a49588ba319e210846764bb18c661b2439c4a09869e34ccac086330d92282435887389413169c2d58a0917620eda5d1c5a70b522e8a5d8c63f0c6610f2504c63f0b4e18cc2d4843b14122e8e6218ba294130d3cac085ed0c6618e43598767228e34cc72d85a7176228245068ca11841396e2d385ad2ad534ce5ba8d330be2566a699c5a7069e56042f686330c721ad43b38c210b4e2834504957f0a4a3032650c5272b192ec653285b10842342a532cc61084a363a425cce3049e33a21a7c4d310960d3c6e1484b94ca212cac085a70b5216b411d92910c3e55841ff8bb1231a4bc436d86c91ffa32825d8c23b2ac218e43198bb098bf00dca6580a7021a410a5d8c4d30d7129962d685a7109629941a68bb103e20bb48b395809763212c532834d069e169c2d48bb11cb6469c832861f2ac20fe45bb863f0c6610ec2d385a92996340c62f8d671ada108c52b82511a664bc46bd506598d634446bb825514a1396e425834f1cb6134c2d486c920ca48346e150658b4e16a41fb933b1b85396e72d95672555396e2698ac299434aa42ce955c97632994320863306ce09e2561d2ad195d2996425834f0c8218cc6119291258e299413c8275046e41ec8d3814b195a36cc26d957c94cb0dbc5bb918b1aed28de6298ce304a2337a425d5692b26212cab78ca1069e560436d86c914ca0bfc5d880372afe396c8328ac3146e2a9c057852f153941961a7884b2ad2564cab786db0d9256046508a6505fe2ec472d80370b5a16ac8329195014e047c01550658b4e16a45358a6d14ea29cc38093c69cb7092c1b74bb190961b6c3649581069e3284ab4959314ca0bfcab786410c6609d41b74a65aade18fc3208633007205dcabf8275176229d4ace8a650a5e419452b4bb1a51a18fc31992991cb6350462c86ab087a34ec21294c51761396e1c78e5b19bd465636c86410db618cc2d685ab04ea05dc053816f2329564eab4834f2b025654ac98cf70d5a33e2ac9d593071635643568d5cab2b560415a884b19421b6c364836f0df60bfc0b6810d02ee5652ab4c84b2b0255a415a959f2b431b6c364836f02e60bfaacfd5812ad20ad4425834f0db61b2417d8b772316564e6bb86ad1af555c68c58b76a53334b467f825118b5212e1a7958110964b9495786390c664a62425d5810b4e16b4ac986db0d92567c17e834f0c82169c31985ad2b4255c442555a19ab235041c48d76ab3f0d3cac086390b4e18cc2d6956d06ce212c94cc6b50ed64a6467b86390c661ad42c886b683d300ec320863304ee07a4072807eab3b29a42948a64a98f10cc1d950a78b4e16b401d8231214e07c26d1ccfd0b62347a1a7c5ed2b02281c1a78da30b4e30dc2f694c709a64ad2a63c5a71b4656042f6834f2b2e04fcace94c70572428aa63c6390c660feca63559d856e56026d1cda32b3716a433754c789a61aca6d1c5f116e930e661c95809887531c5d74c398bda281e3198639140d30be53985f114d90d3e2f686332b0218e41a78a0789a61ad21a7cc3909a6281c2d48c432b0217b431986390d6603ac11b8c2f069e35ea617d56d1a2616c46cb8a0b87ea4aaa1a7d5810bda18cc31c86b30db6169c2d486c906ba0d8455d834f221e01fc86083fb0eb236da503d5810bda18cc31c84d30d6608dc1528c39060a169c2d48a07141630bc61b85f90bf61b8cacc8da30ba234a418f828519964a2c6468a6b227a22b43c08363067235ec8d38caf01de049408a87b90f12031c1cc55998da21b6c36b85a90d920fbc87f4c478b4e2d8a621ca190be2289261cc5a70b5230e462185f1188d565e36886db06620a0c8e05595aaea43ea95cd2b919bd564e11882b503e156460b8816521f5563e235901eab1b3034abfc5ad0b5655faac0d58d16e20254ac0558d8ede5622ac5c6330d9205d43a055898b4e16a430c9587aaf22dc2ac2c6d10db21b6c36b86c9031a061c87e55838b4e16a403b80750c3945ce2d485ab22e55606a4a85a9188155fe0b09080aafb4aac6ca557ba53233daabcc5a91b8631068d685fd0bde31028d6c5a70b5246b461b55778bde4042abac6d10db60a24142832eaae703dc87d557184ee05c4ab7d30d19d233941c48ce2aadb169c2d682632ad708c40f855698c7219041ba92a103160a7a980ccf72602338a537c1d914dd559e31f85a70c6616ac1fa9565887a0eda984c0ff2611558e04a876caac30ff48184abb95822ad42f88abaaabf18dc31e86b4a1430fec85051b1a36222a2aaec39f16a94ca632c9328a7c718c49f1555b8af615e47dc5557aa0e1c7a82bc2ef06a13ef6710844d1f553eee3b290569f4f3ef47d984491c4d3c9e7d38f270ba218847dd55558d16102c23b5553a10619ba83cc681009e01242059078aaa314cc49c53cf8cf64f3aaa7c6850e263f72a95c06500d2143222cc6810c6a11643595259a0be4964a955005807640129c0c3f12702) (ReplayFast.packedGroup 6 0x32040658d8f15f606341974d639ac634dc6c5c0d3019e0e246768c611af705d46b34d638b4e16b4ab6918d1ace31841c5837d018a33b46c081911901357619c81f9022647041a183471a0e2b0c8c7824b054e34dc57d8d8f01a231846a480cb1901352631f86331a8310dc8da4afb8b4e16a49fc8d950be217f46cb86b115f533fe11c86ad0c3932f672d824b013932de60b8a6b1a9e317e1c78d369873020c2d485ab26624d646c78443089a4f0c6c64b09809643ea583c255231d2c0610c830b03f52be640587489577031c0698c78947b4c2c9888d48921700e4ac848378be217bc5b644a5996e03dc64d434f8c721904852409b906e0dc431c8641214a20dc485895d06e22aec252809b069e18e432085a9152e2ddc1b0833b1a9228f457c829b053e34b47fd8387232a062c6724abb894a20dc1b8834f0c7219042d48abb1ff60a6c72d82b50ed2562257cc5a716c612945bb86eb0ca216a433782a5056a2dc42f786710d2e40f473c4abb81361b6c36482ff0df620dc1b8834f0c72190457c804d14d62aec14f4af981361b6c36482ff0df620dc1b886390c820a8c0248abb821a02fe05f904294e70c3c65c4a3d94a2169c5b1809b0b5a07d48ab8a96894b451c252836b152e16b48a385a703ea242c04d85a716c6464c52844a5921620dc1b8809b0b4e16b45b18a51094a07d48c98a96894b18e432086db0d92129417d8e5b0535281e6ac83071a4d242e503890b09a5281e1a7890b161220dc539809b2b120ad451e8e5b06c635746bd83852b4233e2485ca73228e242c5198bb09217281c53991471cb60d3c51e88370b4e2be404d8d591a220df40ec890b1aed281e1a785a91602169c5038af894e70d3c2d48b010b4e2be441b809b14e6281c6ac83831a8129ce41b8371069e18e43208c5f053528ce3568d62940f17c4583490b86d62a0241bc34f15b220dc519890b140e562415a956d01361b6c364836f05fe05b40bb810d0df6362c4b092fe94d716a42d6822b042129a69068ce4940f0254519876a921728cc41b809b069e18e432086db217e281c4858a6914d629cc14e819109a64a32539c34f013616a47fd8c5f2af656840c6919494df456c98a4a69946630e2485c6fb1215281e5348a3314de281c3b44a6f8c7218cc35a958694d317b45344a6d807216b42d5809301f200aa535c6390c820a6c62f8d8894d30b4c519883706de0cec3208639217e026c1a786331a9a35649578c5f04ea0a7401b81a3232928ce41b836b228e20dc1ae809b0b4e32f4560906514d61bcc5368abb0bda2ec43b386ab14e629a46a8815f0af628ca536d1470b4e29ac2d48a6d013616b40fa8cff14de17bc30c8d589577451c04d8abb1ab141962d39147013616b40fa8ac123262d8a560c2e31581358eac19474997b0d3ca394c5f8b5216b41178210906f20dc6b19065235a32f404d8d4918be06640c681a32ade2a5c36d85a70b5a1b2437d82fb05fa4634ab951ada0ca026c6a4834f0db616a4364830b1a363fec17d8a96a0cb026c19d8d4898bf012c0269064906f317c41b9147152e0d7c5284cb5996a33242e88cc098bf0d3c2d486c901361b6c17d8ffb0c7219042d385ad18be01a4033804903e20a748a382b52032287c3b4957898bf026c36d86c905fa1bec3208633235a4a3c39894cb18be459c13b922d21f60a24ab18d8aa51f1b6c320834f0b521b2404d82fb1ff618e45bb91471cb655bc14e8191053548369528ce0a35b026c36d86fb0d920bf407c91a182b2410a8c9c33b22af076467f5065997a0c2c68d4d3380f601f41a84d138b4e16ac25583b6988f311c6cc4ca9988633ba04dc09b069e48249554ca199420fac1f48da6994346846d94c479b5617446914c4399c2174467b4c21883e0eda55ac0692555026e04d834f18422ad2620c4d709be32a261ec4d91b212b0e68393211a3d2ad655a8ac309a530be0a1905698430bbc1a94c178b5216b42ef4ac3869e18cc8f68352956b30845614a579b1a16c4684409b956a295c1a786390c66305c04d8c2e986f343426d8c968137026c3b586330d921d0204dc09b182e2ad452b834f0c7218cc617c6b5291a050c5614c17956a295c1a786390c66052c6178c17029618e4319858b291a1ada617c14b069e4e7c1ac4c2182962ad452b834f0c7218cc60bd48d0d690af62c5851083d318cc32092eb0c7201fc15e93db03d209ca5d7c5792ab92ad62d685a7156a08cc0f8914714ae2ebc3b48dc2975f16a462085a70b5230f461985f116d92ad65d786330d921d043b48ab4975f2ad43b4834f06d60d4a5d4c23728dd2afe95c8cf6956b295c2d38dc31b2e344c2d891ad186529be6198a6f157d2a762d385a907fa4b3252bc5a9069e08ec2d391930c3d28261f38494869f0d3c31986c90e7256041a78a571842282454e8c2f1412295c54e95810d560d3c8a385a70b564dccac08a5718425574504863f0c6647b421b8ab51b1e135c6d34ab58aee2ea46c84a9d8c7218ccac086b7069e3084aae8a9d1b66541c5128a232afe149460b4a9d87f614440a581492af5295e504834f228e560431f86331cb62ebc3b386ad0d62557454e8a730a6213fc6218a56953b34442d38c47153a30dc0ec8ac0953b55742d38a9d156a13fc1a38db321c6356254ec1d91539311e31991ec953b18fc319853109fe)) (q (ReplayFast.packedGroup 6 0x49645da48c5945e341c1008cd701e207a46a7812f060604243d687951a6e2314630825109e5231669b81e91a9e05d44624a2f8402335c07881e91a9e04bc18181090f5a1e5408385a70b5a35740fa8d37049613cc630826d118b0e246b344f3810a033c04e43038402335c0f48d4f060604bc08380310b4e16b416e82db1a0e359c6ae92af03ea40741368d371b2a092c68f8c61019e011497387931af61e1a100c1e91a9e13cc676820105b605a46b3420183d2041c31f86db0c6616b42d586c91466318457d8d0705fe08046b3930304aa231c4628161087e28c42958a2e95f713cc6768a3303d2041c32085a70c6616b46ae8afb03ea05a413b4afb83d21b6c08386c905fa08062798200946713cc0b38cec89e707a46a78385071e360469b82830ffa347a181c5a70b52084c11382231b2a34dc35783fd0c3907a618181e909b24b8c6c843039b2e07a42c58c3c856316446cb420182d233b20f4c1e90fa600c41008d1f008a2b0c1818d37042e28cc676812d1b1e362c27987870f3e0ac41c6824b08fa359c630863f0c6610dc0b791b519ae4c546404a33860634dc0f487d30402347c5618dc50c7e18cc5198c6102ce562c21b908109b22bec3c84a33813211f453280a488fb169c2d6824b04a246f4683430383d21f4c1008d1f158637145198c8106063184041847d19da02741258e5b1746341a23eca3319020c0c630808303d21f4c1008d1f158601142798d8f1b8a00c40968cbd1a0e4e8410a87870f961e7c05b847d03710c0e5198c8103d21f4c1008d1f1586011427980310b4e16b48c68d07042a0c0c0b78cd7010e05d4676812d27490c0e2d685a7231a341c51982370402347c0f487d30f52041c31c86410db61b246b3830105be4bcc1258d41011a335c0788109024a32fc18182a29a8318fc3198437294d308e31f863304d23502519c2011a3e07a43e98ac3184613cc5198ced025a341c10a82891b0240f4182830f197e352609e948c9847012411b81e91b8a169c2d6803b184607c48c682d3049631848f092e7024a335c9848cbe946707a43e982011a3e341c5198c6117472e8c6b3825525e52e8e63081e90fa6080468f8ac31b8a05a466b8a6526c528ce0ba8d491466359a561cd8f0b4e16b406b80cb01a2035469b8c8118c233b40ba918d1a92359c6838a3384964bca100c4f31b1e080406b80cb1a6e0a1464044f387ae429a100c201182e0c7c65f812514660c1401887890f724be2100c5a70b5a08043dc87a109e634dc1428c8126d602e46308443089246346c68d0722e608846ca44f3982e0c6c6c085a7043a341c80e82ed06fe359a0f4c7b503d208068328c1683d300c468f804503d2080465f812515862e8c3c1915b09e6363a8adc201197e03bc8ad87b507f60fbc8c48d9089e7035c06a8d3709e633b28adc201197e1ed407786d10db61b5c2d486c922b6364487f9189a64e36328adc201197e1ed40a5887b2152364c8abc57f0a112e8e2d485ab07ae429c5d18d9507be44061e88d8ca14f169c2d491008403429c1008d36a23f03149b550a7a14e360431c8641054a068c14e5101a6764b7a853c3710c721904100829a9b17169c2d486910d2618646ca4201827a52340f4cd1f008a1f7401886d10c72169c31985ad060a362c025831d027a429c3af8d97220236546bd821b040217446c681fb038e341c01d8c23046607c417691470ed21dac0f490c107e2363c35b8d91231a04c463080d10f05445e06a81b8a20318e46cb86410b4e16a4978829aa14f0c143ee85a70b52429c02d812d026233b46c891011b1a4e0c6ca83ff2675429e18287dd0062169c2d68ac3214e36546bd8cff03f6071c683911719020324062911ea22f16a42d5866f0ba2363423583d4a14f429c09e804b060a01143ee91170476169c2d6803b00fe55841eb8d8f0f06034406b911f98c2463469b4ac3842e086c69b8ac31b29429e09e804b0b4e16a403b9157042a085c10d8d071a6e3654853911ea2af030c03b80450b4e16a43c18d7b2676365288bd39b1a0d362e18287b51b1542a62d485ab09d213bc6c88b271b19419618f83051b174be465f4cff808a086c3c14a33808a010c68f831f197d1ff651987fd026604a46768cbf009603dc0c5890a8ffb1ff46c58cff043201142d385ad207a396c8c6824b18c200bc3c187791b8a1e340fd8009013940f60228d0725c2071c88b4d8b99fe28cc01c8219008a18fc32085a70b5a0c2c1838cbf1b02012c07b904320ca068c0cc809719da320466b918d0266362c98a92e122b533fe67f8d969b17031c97a4a33867235746518d0705ba071c09792db043201143fe8d9719fe1de4854878d049607f45198d950ba236348c483f1187933fe2d385a907ae35ec67f8d949af70f5c1ef8d63a31236326aec6db0d9255b417e92e495f736442c78d969587169c2d492f11b2d1ff610c8d631a0e071c6c58d37207a1ff4676878d20ca07ea3fec7d115861ff481e8ced15f632040628c611aba35ea832c30b060e32fc0c68d809abb40f46768d631a0e015410c82d906fa0d2c6c0830b031a32fa57dd03d19da1f4456187fd1ac6341c02a821905123604183837d0696359c16e817319452b0e6b18d0703f20d1c1a18ac31aba463c65f82a71a6e2bec676903d870a031c97a8d8095f70ce436886db0316) (q (ReplayFast.packedGroup 6 0x26c248ac30b122929b62d385ab07ea531a532cb911791094e6d484491b3907a66d78dc10ae236da05fccc7017e13942748cc0817f366c2778cc4812f112c2268d98800b0014651809719ae02fc0b28cec817f02fc6c9809719ae094c64080051946031c0b6816b1ace31840f480831872042e8e5809c817f0014651809719ae05ac5324097817e025c53680bf012e042c1298c811b2614540438d8f26621e743e0815294cb31841298c81017e025c2bf92d31b1e29946c68449238d094e04b80bf04a6364c536c5811b2d094e1298d8f14da035456f4a6d958632fc8548049000a328c5368cd7012e15a49b08adf95be33b2561c2531b1e01240028ca3017e025c2b4803901ee06948218d930102022c6308a6501a2027c3cc8811268a4b4c6c64253817e025c085c58b1b2d02fe0028ca3007216b42d58adf19da02fc0bb8d6704a632fc56180d3018e34dc6408049011600ac1c5810b021a41ec6a74253800a328c05f809715f600e402580f72086022c6408ba315be33b40638bff19ae025c2b48d91026a06e43e3879b234a2bec6c9844d04a502fe5ff8adf19da0014651803918c203345618cbf01ee2c240028ca315be33b463080cd158632fc07b8039009202fa561cbff19ae2bec56f8ced1b22025c2b48ac326c12ffe6c88adf19da04d404b8569000a328c158816d02d632046b38c61018e07a404192be974716146cb4afb9b222b7c6768135012e15a40028ca31b1e035457d8cd7056205ac6408c6114ca4af49d04afb95be33b46c780d5012e16546c881350ad216a42d581b90f8e1e6c2ad83d51b1a4cbc64081a5197e13ac9b04adf837e025a561c4eb04a51ff6066936089e7019c034903088fb18fc31986c909e50d3e5ff8c250a4a30420acca6116a9025e3fe8005194600e431f864102b2012c07b818f0336069c0d2904319da360404b81770702359a0acc005194616a42d685ab197e056466b847d00f601e40a18141028a0f446a792a119da36446c6821109d6347c185857915bd05663fe8005194600e407c815903420d3c821447d95860014651863f0c661b2423e84f382e205cc21f84f288fb2b0c3fe8005194618fc31986c919da11f40bb874117462bec9ba4c3d8092458a57dc7fd000a328c2d493ef1b1a30f49b084eb15f530f60028ca30af22bea5d1c005194600e42d480d501a6031c6c78d3719024fbc0248d8d1fe60a146ca8d1f172f1744337447d99da049c07a814d18c205f404280cd172e11f408a93230f6a37143e0809f0a4e054223ec30508fa353c1858cb71a3d11f60028ca308fa34dc11b9056972f31840028ca3258215ec2bc8d8f15f708046c84ac382b64202551c66f16760f0c5954a618b4e16a460e4a3381ee410a517c6ab0c311ff66c987fd19ae145431f86d90a36001465185a70c6616b43648a2f228e47b43a081f502e6341c676856f146528be31f8633145e10fc36c851b0f2128ce5fe8aa303b22982517cd930ffa335c28a863f0db2146c0028ca302e233b42b78b408ffb001465187fd02d631823fec005194618fc36c851b0c661b2404c843f02da13ce3a08790860715bc48342b1809229b2129d5991b1908060a28baa83d3092c12a82531a0e396c69b41dbaa0e1412002c00503d2353c0838223043e34dc6ae8d06800b08046c781e91a9e04bc0028cbf01de076c630830302121eb415887d701ae2b0c69b8d1f2b2e29aa181c1e91a9e169c2d682d305ba0b6c6838d6704da07d20edc005197e03bc02182011b1e07a46a7812f020e00c42d385ad01a20ac408482d305ba341c6ae92af03ea34dc6ca92df03b50ac60218d8f03d2353c09780310b5216ac3d6878907ae0f6c88040058402363c0f48d4f025e00c402582b106061eb43fe8005190201043c18dc509e6341c16e86270212335c0768a2f146316b42d58037172d13ce1008d8f0ffa00c415881e91a9e04bc0028c8100821e0c6e283030f5a012c2d685ab007613cc169810901da03c40158cd7011a28be6308a65274113ce0f481071aba34dc0208d4f025e00c42d385ad255e07d46ca81db84964b52002c2011b1e1ff418187ad0562012c0f48d4f025e00c42d385ad145e34dc0028d0700764c2466b80f102120b4c16d901d255e07d46b38d1f1b2a092c1368cff18c23714279400586061eb45178d370402363c3fe82b1009607a46a7812f00620b74313810919ae001400693090f0600dc3e98c6104a2076a517c1e91a9e041c6ae8d070c4e065c66b47fd83d2353c06b80cb1a6e32043fe8a2e860708046c787d70606035c0658ac31a6e3204517c2851a3d0c0e1008d8f056207a46a7812f006218e43198789008e01140208d8d1a3e320418183f107e636446ca82850e3234dc35b869316d90c0e01882011b1e0ac40f48d4f025e1e240238d6285630f5c1ed8d62840307a46a7812f020e1b6c364820119ae03c415882d305fe04246ae87a71a6e1e6c18182d119010c0e0f481070db61b2415882ff1aba34dc6a7838f070633b40c88d80856307a46a782b119da317c1588ced03d2353c5178303190128be1c282891b010c0e1588ced0402335c07881e91a9e04bc18181090f4e1e6c462c0c726290ac61008cd701e207a46a7812f060604243d387bf0c7218fc2d485ab118a1ff468f8a6b2b2e0ac4aba8c81031e3f0c04381511b26) (ReplayFast.packedGroup 6 0x17cc4fd43b7809628ca04bc0050b4e16ac9b980051416025a129c0d3019a31620b0c135024e331204bc097000a4ac46508a73113e058451b8ab704a6321c63a8a3d026a00cc1108061102232145398ab90b4e16ac955807707da0edc20f8495091e1a4415f8ab484a7025c002803d0b4e18cc2d685ab04a604d49778127198a03dc025802b284a0eda129cab7012e0014539889f02c228dc65092b1007a26d412990d5044201342488cce84a70014539889f04a6010404b92b1270d094e0198253146205ac6674ab7812e058451b80052562322c6d9813503721f1c3cd92ab01720fb454f4ab58d2631e42248d38955f011c0228d208ebf1b6c364835d280e462a0b0c09702c200143af92ab00f629cc958955d036e165431986d10c721b6c55786b7050a523414481a5066d2abe319835b23da29865a887688ebf4ac40db86390c6616745aa86b314c2370a0b0c00514e6227c0b0875e94e701f4955489f8c7e169c2d685ab03e244fc1db475f812e28dc44f8ca1256200143af8c8b18f631d41138033270e28f60238ac319051d7e04b875f113f04d40998d548ebf1d7c04b8a3719424ac4002863f0b4e18cc2d589b5113e05acab24a31806600bc62a49b594da025a44fc04119ba334c667822700664e1a3afc097146e328495880050c7e169c31985ad15be4bbc21e913f255626c4034807d03e228f40208a6d14e61d7c5188c928ebf094c36d86c905fe18cc0028adf284a00f482180ed0c7e10f404b8a3702de227c4da875e94e732740b792ba94db518498a4a3d990e13646364a3781aa4c1a44fc78321aa28f4141930c8ebf18fc31c847118da329465384491509094e0188033192d058604b825302c24ac40db955d034a16520b0c049000a00f43198adf284a410c36d86c90b5a169c955807d0c7e44fc0f882ff2ace1b64082816f193a1d7c0b08db309b232b23afc0970c7218cc35b82891479094e0028ac3012e4ac40db86390c7e169c31985ab05620edc21e913f02ee094c811875f147a0a2435b81a90b2a05623afccdd1b5633246ed84419b664c3c6cf41e99a2e29cc6a64097800a110404b92ab03d205c4ab346d78b221ac43b842538db6169c2d686c905f64aac03e81f083d300f495581e92acd05862d48aaf04a620dc2fe8ab6812f11040b08097000a227c63686d70b1e136464346d7913e28dc2d389b1156a00f436886390db21b6c36b86c9092229b40ba958521fa063c644875f0b86026a536cc7119062b7c01e86390c7e1b6436d817f14da02a46428471208604140c78c890a2a111c5904a378c7e1b649dc489f94162e42220c097000a169c2d58c7326e6282c67b889f19be08840198049007a16a42d68cf107d22e8ca088cf30882338c9808b0901ae2ffc3ea93eb196203dc821808b146e305c11692ec982f33848c78c0385a6408a5ffc0d71062504467985a70b5615dc610849488832e8ca088cf319e233dc024803d0b5216b42d5828519c211040688c53011600ac2bb80f719622ffc67295970e320c2c5aa8afd0b2a563c6544bff9746012414280dd0b5208dc80d83ed179332a43374441913e337c1428ce11746504467982b119ee33c41f482210066012401e85ad0b562f24629808b005603b407b8cb1025611025e4cce1008a333467b8cf107d2337c11080330b4e16ac0428bc90f0637149c483b6979333340428ce1282233cc09b812b19ca32c456f841f20460b4c17780a304aa33a2220c44117870c3c1448cea9747504464a84d919e52c266728cf70e322e8a44fccf7161233941138a0b19e20fa42d385ad0b56504467981370e322e8c8c68e5b18a6092c1db89b101a2107c6778047113d2e8e31c863326021adc5b64b099416169c2d6823303e22ae631f913f15bd058604b816119f10ece11d901a83d316b42d58049011607a20b0c005282205820f4c02b0db21b6c0c58185020905860028c0302c232340c981e884a716a455c8aae83d306fc31986390d66370c0f4815882c3282c0024097800a05841d9800525560fd42d48443203e025c12985ab0b4e01a41db80b3000a2e4401e86d10db21b6c36b86c90922063c87e81050152410a54fcdab0892367a3bac4430a8a2f221d9c5a90886407c6778449153d058600285a702c20ecc4d88cee8767001450583b28923055c8d043b3800a169c2d59373161202cc31c863f0b4e16a456184711b3e0ecc56f841f02ce3364592866f07d2032c2f7877509212c262d389b11b3105860028161153e282c5848b9182e20eca584ca0b194e504426c8da68f471f8c3d14afb8a2a13bc8e44a598b4e16a452c4a9f941633c252cc6af203120b618f8c1682c30eec23c83db000a20b40b083b302ce05c464992ab14630fdc26c8cda876718fc2d386330b5655920b0cccd02c2032c23c863f0b4e18cc2d5843d18a60ecc0418425013e0fdc3cc8cf3102215dc24741618c7e18e4059847908e200f431986c902de1d040b089a502ae28c20b0c63f0c7202cc23c84710b5a16ac52c81610a5a2c8252cc63f0c7202cc23885a70b5201a4033804d1332187c654482d905a14cc41685770db218fc0a68521077618e4059847908e2169c2d68afb17862f1c8a38d1314b22a7c0fa81d92822343257dc52510592b7e2d385ab076d20b62d385ab18420f6c065848f105a1e6c9974ac38b4e)))) (q (q (ReplayFast.packedGroup 6 0x169c2d48d512b2e0c2c57a83ab15b50dde1428d230092052466180050b4e16a42d583cf06ee427c03f8d512b2e08c411c830b1a1636ac62385238b622bd21bbcd9919861b4431c86d90c821b6c3648abd048606146d4809b0a4613bc3ba898684f70ac413d83768b1f00141d485b11b464a5c1858cb286ef0fec1588211019e031400980c318e6338c1bb846309761ac467c4377940e004c2a78285195233dc677804919620fec06180050752169c2d48cf509de2fb44dc92b9213e08c46ae814521410ac610880cf018a004c00283a90c7e18cc2d482b106ee1634acc857f196231cc6718cef19ea153c14284ef084e32a421f8b8486ef03440098cf10b1e36ba158c211019e0314009800506ee0ac440d84d7000a16a46798c871a7a161c2a78285017e46742138b84903700141d486e18c7e18cc21f449d89ae0012158c21101a2004c1584377842203440099599056306fc67842118422318c0098c530562064c62580cb2b323192158c2110562318a05dc08701750ac631f85a90b56566482f83d48423084455c8c4c84f705245d54211989e004c6298141042213bc2758c6918ce160c13d8c4b01962eac6324211800a0e6c627821118ca032c62582b118a203d41bb8c69088e094a1bbc0cb189609ee009819318a508460098c53007200141cd8c4f00aa01641088c4b019231642a78c6b06ee31a42c3816518a203d408b87b50f721ef43ed881f10460f242e88c57009a29ac11590fb2b2e09ec19c8c671416076c29894a886ef153c6358c4b077618e431f85a70b5214e42268477176e2ee42f88bba8423004c62980050736313c1588c5101ea094c2218005075218fc319843f2682135c6334013819a004c10880c718960a1462b92dd0a9e31ac5038c630ba2566a009c0d5002608440028a370752308c6b68289070236120acc4e9022d004e2d682110b4e463406380050a9e004c6458c750b6256646418159093a321c1bb804d0506206c4168c7b0dc21c645e883c317dd206e64381b7000a136c636928903550dde0638013093a566464180050422153c64585ad0b4e463463a85b118ee174437082370b5a169c8c686390c821b6c3648c8d0d6221bc5d4919f228e0a8c1bb87688dc3321c64585a70b5231ec24fc7191855127606380132b32320c00282110a9e322c2d685a7231a31d42d88037018616a41fd849d18de296463b85d113f6427cacb8c7b06162bd224ec3fb02b2001406380132b32320c1cd82110a9e322c2d685a7231a31d42d8803700b2030c36885a9009604fc84f807f18f608ac63b85d1179e124440a94a9083e4a5425b94170dc22084644809b0a9a0f22248c1c700b2015c3f187d90fda07fc990833f0c15056606380132b3208442d685a7231a31d401b86390c7e11dc2489417006e004c2d682110b4e46340638c752b3212440258443190600142a78c8b0186321c0ac849d18ee08ac03f813909b631b224ec0050b62119440d87d326420b4c26d902318d9056624e849f018e004c64382110a9e322c2bc81588923110c0638c83000a08442a78c8b0b6206dc2d385a918de2a7403483fb190e13ac5f685d118ee0a0c24881aa953b031c63780050422153c64585b10186169c2d48a9d190e13ac5f689b70ba231dc535822b09b6565c03f814318d92a760638c6f000a16c410880570186169c2d48a5918ee11942e8882113f61f8c84f91cd18f529660268a6b213e565a129c05500b2094a503c46114b1004e0098049006e022c0ab9042876f00141d48a570ba2368a009c211050a153c2d685a7231a16a400980c1140e296454e83b719fa2e5c6844a9d8b5232d43374a598b5216ac9e143b7800a281c2d8808b0182084401b82850da21b6436d85a70b521b241db81a50a46090cacc809b157232ac64c8ca5215a17446034a078422022c1448013009200dc82180ed050a153c2d685a7231a015402b8cc91a4e34446c483b7195a370c3588a5902121e9c3d6878d0fae4e6c8c78a0704962ea252cccad0b5a169c8c68d1105be4a7c4378d768a9f0ff452c425384a6045a1e2c39b0789004e108808b009200dc82186d90db6044c08282890a9e03b410882850092015406181152b32004c187830b1b0635349938237028642846c3401381da34746908309264e345c69282370025153e108828902ee012414285ad0b4e463402b87bb0fc6153c54e8d1d0702346a54ec5ad0b4e463401b805701860c3c1858d051a9a071c11b8a9d028607f403f8d8907de17446c1454f8fc6153c1c08d05273634722a7cd1b2736340a252d1150229094e3dc881f078908460698abb04a6035469d84a5009200dc045904301da015400284df19364a2466882110886118c2308d3f1a7215bc28a84ef0a9e045a108c0d301aa34ec00284d71a7a0fec26f8c9b028a094c55d80492512129401b86390c8216a42d583cf158634fc0d48d35053608441c28d2c958734e436c863f0a4233442b7851509de2f7c2c58d42894b012401b808b2086129455cc4df000928be2d385a9145d2ade1ed8788812f0f7c3c44005800a504404b4ab58b4e16b468a918d21a929ce7f392f8947b4ea43c14a338d220afa518c00903f50c6e11d9074842318e432085a90b5a08b4108900f063603ac85e4a0b98aa4b6462d49b5844e08846a892d91a15227e2d385a90bfa) (ReplayFast.packedGroup 6 0x127c00a8539296a0f344c185490a9a25ac4b18fcd0baa0f421e6c27b00fe11a424e849f002a14e4a5a854f28560f34291861d0c4e1904360854d132e17bc4cd46c1943a17bc50b4641807200f432089a7142e0f0c73184df1f2d190629c854d1a5e262a313d0a30a9a264a2a7c37504f601fc00a85390182102c92c820f0c81127e29c94b512ce127c2a785d58c4647c22a7c0150a72153c20592588a9f14e42918d2f1355127e4e48037007a39ec2918987135615145c989ae893b11a41ba827b00fe00ec01e8539296a10ec24e89c912ce271433294210b9242ac2f688f71382127c4dc86210cee43642ea8fd911a1127e3329421007600f4855837506b6201a24ec27b00fe11a41ba80150a72127c2a185490a9a12748f8820f28561834a0780c10c4d12762a7803b007a5574310849d0b9219944b1454f8cb65084aae86cb093a262c8a28962893f00dc01d803d0a7252d44c18665284217243658a23093e188473d8523228a279a24fc6cd06ea3924403917d07765332234c37504f601fc00a853908d2127c2a780c1082a49648f8820f0c1a1906a0786278532163e12082be8a9f10ec2a785371389153e21d8539296a153c29b8a268a9f10ec2a685371345148e29185490a8e269a291c54f1391127e2c7843b0a7252d424f8a270a5a279a24fc43b0a9214dc4f1449d8182005401d803d07a2496487086350c421722234c37504f601fc00a8539296a11a41e8849d0a46127c34780c127b20a7c152858f0a8615244e789d513ae438433b957713b5163e29589aa893f148c29c94b504f601fc234849d093e26ac2a7c54b130d148e29c827b00fe11a400a83d11f9a24bc24fc539296a09ec03f8469093a15344c983ab132e00f424f84e50a1a267c30f85f11f41127e42d899e893b00541e88039006e14e44e4852b13ce3f344d3854113ea06fca11446986ea005429c91f10d123924107942b08d20304a07905f0532090435782be88771bdca5b43b786da0cda1bbc3790592443a19bc2410cd64baa13dc539296a0124027827b066e26a40b1837505610cde29c94b504f6012402583750366272c2a081bf13ed0ac602680490c8618ec151427b8092012c29c827b06ea06cc93982b1131215240ad898c856315142a681bf136509ee027804d009214e434793d90d8107b69d0844903d909e603e807b075a16bc935811083eb037c0fa421187da546a0fac3ef08c212da086c02f00824b0a05fd21f014f1ebc313405788c244d2006c013000a003402b8cb102e2137c6484057801a004c00283a90c7e1b6431986c9017e05c40b581770e8214840538cf1086e032c2108c7300ae043458d8ce906c214b454c40a78026003405f81710b5a169c0fa918d02d605dc31986c90e8200141d485a90a9e2afc108959904f609e467c8bc90d6200dc2d685ab009a29ac0159597014e2ea213dc5a70b5230b40d58283195109e600680bf02e2004c0bb8ce919f205ac66681f5042231cc04385ad0b4e463436c863f0a4218cc364874100aa33bc57d8cf50b0a1e44057875e842305c42a785a9050a281c5e441f5801a02fc0b5801302e21b6c32081770db218fc29086330d921d0400286d10b4e16a42d68ce30192035c6398cf100ae281c0868cef09ae33cc10892d9203a07d4957833314d2416c621941f15fd084631986c90e8219041398cdf109648842c58cf8817f00340098005017e059c26f8c94817f02fc0098ab9192902fe0f4800d0292562c9a580be83d3310400240bf8db218fc2908005075218cc21b81bf0f21015e01b85ad0b5630f2006c211019e09ec006849d1a7900361bb82b10422031400981e9001a0c145358337196231cc5e18ce0801b07a41bb827b2b320ac410880c50026015402c8005075218fc32086330d920034026828518e631bc6438c8309d6046c3de882303b6136c63692d902e6242c63a827918fe10fc3a0875f04aa2952006c1e906ee153c13d959905620844062801300aa016402b8005017e0cdc6798ce1195233bc1cd84eb07924dfc410800d26490cde0a38337291a4bdc64643378da218e432086b11752451c55e82430ed902fe1bb854f04f6566410880c500261b4436d85a9196231bc65a8191066e064c05f8ae083d30ddc2a7827b2b320ac410880c5002616a4acb8a6b03d210ec1db8cc5199232e465a85228877163c67243b7ab2e29ac2a786c92b3218cc24f843b076e4ad436b81730e810ede2d385a915ee2bf457183b70881163e2d48cf319ee32a4291c71915f9127e72d91472b2e29ac2a795990b521b5c95a8afd15c6467427580bf0326320a0f4d59714d6153cacc8a6903d2127c72d91470dae332c1858d28893f169c2d48523198a332465a858f093d148e3ba852283d3565c5358c7b032207a23bac0050752169c1858d211a4e368c275871917dd148e6aa830b1a4910ee00285a70b5230dc21d919d0a4636ca21dc00509b6541c9658ae286ef09ec10880cf018a03440098cf1190a34ec1428d231b4e330c36886db0322361419b8193061e36a42748ac884f74b4c1bb8211018a034413d8c85002633c431c863f032611b21bbc27b042203440678d3b018a3214142801319e20ac406186d10db60ddc03e83ff07e2311c21d8191066e4d5221dc21101a2033c69d80c5190a0a146918cc3000a0ea431f86330876)) (q (ReplayFast.packedGroup 6 0x8549cd49738ac23f3217dc37905f50c061bc830085fb0de417e496f86f24792363c6c70d921b2c36282f28ccb0de4892415d8cca05724b5c65f2a71259e31d94ee92c70de47fe47f78de61fda4aec63521d5256e3749278858f056c16342598c9e09624aac6e5246d25361b39276928b1b94a1b49418dfe50ca49dc6ff286924ce5588004925f0e748eb4929805a0ffc11c8da492434cc42ba9460821303bc084491d87424dca48bc5bf121f177487f45bf86f216fa485c0d5156d023e07294a70f2e0afc0479274920b108c30e4901824a03bc277882d259d0ede2b883b691fb3b9c1c28f6291ef10549f048ef8a4a14cc4f248eb88164f8246fc6310c6a11c246cc04f0092012c6fa84491cd92346813941303dd232e33191ec919304fc96840bf838e02fa17fc37905fd22be85a81da915700b481090628c27184c86e4867805a250242dc4ef26c10976128825d00120772429c02f1479212e0638a6c905b1e8440f93e485d308b40a182e906a1206e01780d10f091ebe0e393210be207fa3c5c14526e11dd60a288528e9b01dc03a86208df7174c433844e8d8300b47f986af0c3509d690891fd087209d42e093da8d7b1bfc3838c0e8c830954051461d819a4d8a2f1c3e107d23e5a2eac54d2a9516ce33a8857105211fc2f144d185860cfc03844cf899e3ba41c18ede899f0e3c4ad449d8066460a234d5072aba13e459d443b8256045a208c48908fe2c8a13bc66b03e709c413b81cf03e50f3676c8e0108923b5a1dbc13109d2076c864887a86ef00b402590ca86d3032c22480b886cb477c17b433786124be217cc0230822509494e843e85af0bdc9c0846101fe11740d842c59e82377c12a8f0080e31bcc8b5406f8e12150c35e406d86c222ba035c2c30d8100f61b982a9100a516201dc8050e9900e63398696806f19cc823402d805a11a417c894d0dc601b40358037007a01bc0388039002a00ec2d988a31f96536c9e782c50bda47c450789971cf614dc4bb42c588d20be44a680390dfe00ec45488551156434401686e305ae50b47544039921e0b5c17c8363129a0d0c4a6802d05f211a487388a910aa1c9c37f82d70b3e0b14371871f12be00e444682c1066e1bec47b433780da01bc1ac403980da00e401e806f09a2133c1ac8e52858b3f641b2833f05862ab201dc2f905ae19644a686e30e660d741bb8774805b0b5c125846905f2253437186ff0e621d0c036806b007200f40378071227a22a445188551f9600b400a94db210645fc16285ed0e3a1c6c1a3838309ee24ec01d8769057e357a01dc65b007600f4a6490ab11f90b1601d803d23e2283c4fc865b0b9100b623482f9129a0b5c371913d115a1e0445488550ff60d8c32c86ff005a0cdc1b4834306e6057c8b086db20a60e4c1f58135044a0a9c30482c5106a010c0304369807600f448b891d0cb6172485585ed0baa1c7219bc46905f2253416b86e3227a228c7e59459121d0b5e46582f921b20da416b866d0a6e25ea16bd0d906d211a43a182f90e621da4120894d0dc61bfc393806d00d600dc01d806f00e209d497582a506ba0b5c19b862321ce228c4568fcb0f021b6c48e801523e2420c50742d780da00e401d803d00de17248a785ed06b624041a38e570e3a356c7b58f0905ae0f321b4c24108d20be44a686e30dfe01b40358037007600f403780710ce6192c1b4827525d60a941ae8e79115e4ef4455801510ae1a5c2f685fd0b920dcc48b436988d20be44a686e30cda199c7ed82f90a6e25ca19bc64111b10be64aa82f9076e232a17cc95505f20cdc4a6806f00da0da4169835b03b200e401d803d068e1eba1b4c929095623ba19bc43b12750be64aa849d103611a401b803b0f16248417c88df048243645b683370cd609d41b4867306ba0a948f7890485f31e2c40d83ab00de01b41ac803b007a0be430e890503b23c0a17cc03900760be23c5c81b08d21e2c41686f1206e2472416d44b12891e2e1d5806f00da206c1ac803d00e243643c588c906863dac3b385112a0e3da23c5c06f00da206c1ac803900761e2c17cc36b05f11e2e1d5806f00da0d6401e882d11d60d0c7b587670f1520b601d803d03b21754781481b903614ac499481b8f1601bc036806b00e200542ab882d006e00f442584df1bce3e7c212881b1f49212e01c8037007a397c2138dce905b00e401e84d709b2397a40dc58b0b023e6a3d7ce3f09be3c0a3c5c5312ab91dd67ec88ee8ebf010c88346db86e60d0c1c846d78a8a4f3a2a7c54f087d1b062cf90b88c8343644fe462788464e8230ec5d5120a0cec49045d586860d1c475454f881612ea234c46912b9148e1a38e5489ab03049ec940e88d311a426a85232a462d52291c4d52a460e7a26ac06d00e215a428884d509fe220c036806f121e0d641a18f7889ab14946a989de88d311a44a644cd89f2127e1e1902c88d311a43b287611b722552234c945099a01bc0388533093e11a4311449f8a6601b403885690a2213fc01c803d093a17f473384df1f41127649d8469887625521e6c89309aa1e2a13dc5332ab9042e04180c502164daa00ac27b00fe00dc01e8539296a11a424e849f002a0f3473d85230a9e269c4f38541172627d22a7c037007a39ec2a1854d13162e4c4c743cd9306150c2a4854d12de25ac9af8962802b09ec03f8469093a) (q (ReplayFast.packedGroup 6 0x4e1a689c55d0a0d344672784df1e8d342e18788fa9a1348cc7ab4d07a0e60542682ce3d071e395a681d0031da100260948008811b02340584cfd8c6618fc21b4ced87063b1a675c0f729e500261858008985b178c616938699cb01f46704ce396a2141a03bc07700e61432670c0790a19337e09f8c7099bb08e45f74c9b8c6249c25cdc5fd0be62e6a391cc9b19b90f4e1f883d28e4319b421e46bf8e421afc3914417882e11c251ac68d1de528ae1548a35068628aa61fce7f1eb20c3c78e49498c6a2522616c3e507be3e52134c17904d205ea5a2cb45187e30b266eccb51c5604a471b4cdba3ee51ba66cc40b08e1335ea538c632299334e31b94aa99a30354021812727324e12667c68b199b11cc237841307a1178e06a81b90f961f343c3890b0bc5324e0698c928fcf1f9c34694b51de5332e6408c92998f03540638e12993704b464d4c8181ae3202662c21f044e3bfa5cac42117292106338884099871f4c0ef4cc1809a08ac03f4cbfa6b646946e94cbd891212144b24cb98c6e091c1209164996f3dd41c28f90992b035464a4cb5825e04b40928e6a97df01245f749059d56377c4828f46802300440584cb3809a01fa655ced11e820e2c79c4ca59eaa13a473e4ca399463efc1ef8faa99470fa41ed8fb49943328465180d10196371a651cdd5018a380a650c0cd01aa031c6e44c9d824e2af264dc133024e38ba64cc37b0365325e02480d900fd32560638e20992746a46ff8e0c954315e45504c73846208dc17f469d87ea31ca0e1c1c1038601fa34dc69d0c4a1a6a648c57b1e99323679c8ed1070a3d0a639c0e518e5153e2a784bc8dd7439c37590cc990f0a946434c898d123f72643d0f9071a0e2476f4c859eea0e3c7784c818192380a63fc6212a9e01fa63dc433266531e609e93f6803f007c0584c7781de046263ac5791cd131ce00893a6812f011c04b4c7181fe0482637c65f2a810ca619482f68f4b112499787a5078931b676e8ecf07123b92634c37905d61b7a631c265294d31866308c63044a085c78f4c6398c23c5c10d8f3698c3086411382231e31317e18e94e298b7089ca4e4c599c9250ac89a802928b524061ed84471201315e62b8425084237a262bcf9d084e37b262ace0f08923d22629cfa70896111c70e4c519b9611246f5499b9be6112473242c5858a37644cd444f868600f21dec3bd089d313e1fa84bc8de71bcc4594c4d86f216a438b9240828f051c07488669897169c3338644805b01240164c4787b64d420e7c1cf03dd141607a83e72a0e1412621c227006204bc8fa4c418c7e18e423840b780860a8405b80010ef130f607283f526cd07462e081d1123a1b7a61cc3e10fc2123a61bc0df0092052c4334c2b81d61abc1fe84b6984b0734143804d07f2170480b825f134e4cfa611c0ef256d30869218693144d16de2cf81d90b6d2f3e3478bce982f09440854c058e161c1c3848ae097ff2cfc29d8b4c97df037403f4bed88161a1c2384bdf809601341964bd1809a08bc03f4bcf81823bca23bc6350c6201240278476979309542d88a48882310448bd8b5288231044588848516152f0e7558eb70d263af25dac0c10b79299631b863121490c4638583108df32ed453286f918092ee654482c315952ede56c82c3152d2ea637f893e97471a3c7f649fd883227f25cbc6e72aad2e4e372884910aa16d438e81d706720bea19fc33f0e0a1c7a5c8c07b22a1166e0d8859b03692e1692c83750c86105c104940e8a7f3f7450942498a8614fc5f2420f841e0922559c6f10dea2aca584c3a1076903f629080fd02212bfe11b823304e12bf632e867f0ec21aca57bc02f019e1e2257ac12b07ba13ac0ed450582561414864843a95c719cc86d943b116d2b7e07a8150894b0b2417d4009842e46ec3cf80b5000e00242524ac38612046a0acc0f502b12afe22580b8957b0314a30911e879703040d642498d0e50141e580c106ea0a8c1248247059e00ac08f8f50957708c417d4ab987de11849e54ab78ea61e72558c11b1fce4d6a556c09101612a761fe84bc9533176c7fd4a6d9e2a3c3c2e88efa94d719dc86d4a6981ca12da52ccdd11bde13ac6f54a5587ea12da258c4b1226528f634186b285cb00cc018833b05861bd41724a37880a193423f8428944f222482290409447542c9f04a1d81f651fa50bc3611505283e07a814e94174bcc16f87d70f5a0422413c70d078619e42a38409098a209c227402d805a4282503c02d2afd27f6016914093f300b4a0449f5805a4e5a0f1c02d03c5279e016925e859f00b416749e3805a3d2a4efc02d2609276e0168e3493af00b46ee49d5805a511a4e7c02d289127260169438938b00b486049c1805a42ba122c02d04890b3601682cc937300b484f49b3805a3fca4d7c02d21ed26ae0168da4913300b444c4417805a105a4d3c02d209122460168890934700b4807499f805a404a015c02d005501fe016807e9337378c1288f0c8de7167c37982c311151cee989873a932f00b41fd908c932704a408a41eb80fa10cc99681eb0771263e20f946c875f1d0c1d7490b808e242a1dbc3e7076d097610e825c86070334181498b806652b249bc649126d1be62b486f8930f19cc90243a38c760e8a49dc6e5127504260928108930703c497d43c587b20f124bdc36326510d961f8836492ef) (ReplayFast.packedGroup 6 0x2f61ba82b5017a353a71fd0e70e661964524484d881221326cbcd970d7138de34182b528a537461c38ef098db37446364cc58df23e2a004c0c9001118d631a863b0d65116622c951698c333146308f07043a3cda60ecc1d16a937466e88f5f071e3cfa71ac0c526f538ae77a8e139f260e147bc4e0d9a4a03147024c61844a31825fbc4ff17ed380e11981ee970f14c427c8b8680e701ec03984ba970f13fc5c3461785e20d6a30ac6170c2a01fa700c3f5228537fe1fa94869beb02140438dca9bdf44d480a931a9bcf14cc298898097231a3c5c84ddd8cba1cfa6edc49b0d024d5c9534b9180f203ac15f91fb172137661fc8bd085fb0b2417e4dd1871a0e2c79a424f849e1db231ecc010c791abe07586af153933b607893b5287d0dfe1bf8ee119da3b4a6e7d4bf1e820e047a14dcd818a22e656f88b92349371e1848992941320cc50446658bfa19926e1d0b72349175e2eb84d709b23962150c4df1cd102de0958dc280070a8405b87790f3e000c8d14dc3826e39aa6dcc133024e3a125ffc5c317fd1dfe26284090efd073e93e81cf281d36d67618eec95432a8476585771d9936361bc92409a5b04a47384cf98cb2363214ec20b053933a63728be2990f1ba45f1c6ff24521c72124c6e50e39023eaae808f0d9218cc3a08ce9190e15ac5f18005075214cc67c824919fa31bc35885671e8a0e3467a4cf9811e1b243198741190e1e42674c76d0ad5321e503808e97c735c42bc8ce88ad736dc2bc8cf88a3319cca6b8516811f5574047856b0a322d962928b4c8a33149428c46539e1649b47ae45198b864a045a18b310de213e4a57928116862a243298a4503b20d7c7858ee324da40bc28c4653a50219ac1278b4922ba194c565456b8ad63f7c578c531163915ae7ef8dcd0d960de4146856a8f2f056c290456b8ad614c4586456b8ad614c4541456b8a621c2458c8b0b16ca36d2127c76f0e7d023eaae808f0eda36e46e9856b1b861cbc3cb856102b612cc66d817d02f63f8c2078c87086a13249078af1049e371a3cbc08f0eda374c2b587971b852bc66ec838d04fe371a3cbc56115e212ca047c08f2ab912b67fd8298811f023c5f14321895a129c03f408f8ed6374c1908dc30e5e15840ad817d02f61e5c29086cb13be374c61e8db9252a01f41fe808f0b8a321c6e38d2d071a093e7608ef5049e29726e0c07b2a59272645c8ade8c7b1a8c6e745198af23cf2190cdc11ba22f8c3b58dc302b605ec6e9856102fa4a5403d851907fa01f461e83208a33198431e863b0d4a03f464382f104e50c8633088990d6a14646ed907b06b227244fe83210595376e6ed8ef509ae3baa6edc57907163de21bfcddb06fe0df47624ddb9daa0e247644dd98af237561c08f929ba7556c77a85771de137465788dc297c71dac2b5c56b17c52ade07a8ab69b9f1a9c6e4c0e515591d3e204884d0e9d371e76885791ea52f8e77b85791f8109261248be317f5370e13d954d2ab92f8e29d8be28ad715ac2b78ef49b831dac6dccf890af23b9a6d7c0c728c246926d2c6350c761ae26c8c681093636448764d978cfa365ca354c65800a109c2108c649b4714945c7c531171d366e00283a9015e1b82196c3750659366674a8ea30ba239da6a7c24125161a0c6a7420585321a0c10582051de5365e1ff83fb0d7534d61fb8d349b2b00141f283d91b3d364e4f583ab12e107b621181ec9b230a042384c078092013c23742b9856e0ae403f40bd8d0602f48b84b8d971a0eac6034d8f8d0648c26c6c6511491362e32492549b134e848e5911e996f32dc778428b84d2518a13fc27f051619126c3c087124136168598c229b0715d40dc4d8190320f22416c87b105a1ee2630c221044e318480e8efc9af71f1c3e487b31b8a475408b4d779b8a18726b6c0f5256d358e5d88d629acf02148e44bdb97b610e26b1ca070f21248606a892085f302a417c41ed87b607b25cdc2a517351bae32886ea957f032c55f4159826a0562561c1271585357610a91cc98ef049463b4cc584463312640c0d31901356e10a93e697f3173c79348ab97be22aa4edc6f717f11ebe1ba89da8ccf086c3d742758cce09d237dc6790df5214e066885283db03440f649d78e5e275a477c8ef13e614b44e94d5181d212ea6a7cbd10535353631886370539350e7a18e7d06123ce2646c199099f133c64643cf87e20f3a2a7c16f0a9d2b7e0438ade981b15ec88b4be3849230625edd12b07ee10f4a584bc58d1e525c9f049e3a92e278a2dad23b0b692e6e31d8643217d2e0e5cd8b8297772f6c5e2854b0a922eea5e2cbe317892f565ea90ad16852f565ea8c0c9a8340e481d8038865f49f489b832e9a7f489c34c4ba78c92193c5244b9f82ee321a5c1cba7173d2de65bc852d170534ee9a78cea9a6f0fec69b4c5398a63ef47d34d138196035c7074ce399c6344c83f4d39837e141a69bc0df096d348e6918f24988f111c6234d3587f610e2696c2f124d90bae175823523cd34a62bf85069a4b031c0668dca9a470c2c74a4d219d56212c7074a35a11e220c51a4d1fa16e4cba21ec4390cd244ac21e840d0769347668e8f569997332c0bd4d1d9e3617447a44ccb82f202bc1b74c939926332a00fd5132816007c0884d1b8f82054268bccab1302149c4f24cab92e227cc29789d2990f321c6554d158af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fc1e784df1959004e0018013029200345d58a07001a00141d48cfd0f210586001801302920034a01401383d2281c0068003000a0ea423e400d837e000e00283a90b4e16a42d6801302c2019c026804f09e6000c6548cf713da27ec95c81f1228e285429a8d9b12f1000e0b084f300ca019c0348013000a0ea42d386330b5216b400189eb0af200346cd91650a2213cc027804d000a169c2d48d0d233a026e2d889fa801b05842d480130b4e000c4f585310801000e0b084f3009e3654025800d00ca018c026803f00d2004c0028035075218fc664809b024e000c221931d156a4e1c2888ec4800713cc0258cc90092322c093804d1a4e013c6ca800d00ca00fc033800527aa31ac55a8003060a0c2c1ac8d58869f36043bc416182c2004c2834161802600141d486330d920584aae84410dc214cc29281e9251242041a781770e810d3e2d385a9182a0d3c2f88c0a8883004c0b083cfaaba14c400285a70b5214941e78a0709250f3e5038da282c33b5c00980050752058467e8a2f0ad655720b0c01302c228bc6b1416180264a8caae401380260584a9580050b4e1b2422084a9079e14dc1d58c3114091106279804f009a0014368863908823b5c44f84d7233a14fa0b0c0132a560582200c5a70b5225fc4bc85f112e9058600283a919fa05841e7c04f09e626dc02685a912fe25e427d919c813701240278c41000a0ea467e84f31b56322c2108a9f12c9004e00283a90b4e18cc2d486c900261d045d88c310c320f3c2c58ed703d21004763809a880307a400284d7084e05dc63343cf80262ec43648c310c661d048a384010b020f3c00283a919fa026c2108c6509be05dc65343cf8b52169c30c8005075233f431c863f1b560f3c969846c879f13dc2d485ab079e001421085a90b4e18646de8d9f088e13745c08b7f16fa38b45294401800a004c2d485a70d9230c430c8db3000a0ea467e809b02c3135c6d34013802605842c5800509be32bc0a293f2802705842d485ab164e100400283a919fa058431c863f0b4e18cc2d4801319ee33c4677842101361acc2c0846d19ea111c5be8b7b0be22e0204dc5a90b4e2e0c5ce88371749004e31f8639136a11b436c851b0b32100400283a919fa298449987650136004c2108da90a6e4272009c639080218fc36c89b50a3600141d48cfd14c224cc2cc876508da004c6d4809b000a169c2d48bbb213a14b4249cb8d0be22e2a009c005075233f420089b514c218cc31c863f0db2146c49986b70b321d94348846d00264b7c2b484951062204c34885a70b5a124cab68e5b231a459a249c09b0c7e1b6428d80050752169c2498d9d14ae42b45c544938c7e1b6428d800507361f84a548d0f1776111c2f8849294c318fc31c846d0db2146c00283a919fa36ac6cf8dbd0842111c5bc49b5880218e431981610b021acc00283a919fa281c4999494880305841ff8ce1206105860028db714c21d940b08585095212843588cf30c7e1b6428d809b000a169c2d484dd09ae34f46d88387071e2eec84e8e8b0a5a19dc5c6416182c216542d485ab168905860028cf3000a0ea42b48db714c21a440f48d55080218cc31c86b702c204e415c4161955e3af40b08ed70026001401a83a9037230b43e689b51066125621084949aab00142d385a925e23554679c4d719e5355600284d71a7a0e341c78d711a2e35526d3c4211b4d2d162ad83d49267169c2d48b45126614dc2968b8a9daf00146d9c4d71b6529865308db79b6e0012220c4f3009e012c2d385a9137a27fc508883708813b3e03e94e69d9b03ac1fd89b89a2f08ec8d34cab846e469a5f5ccab1a2e2fac29a896c9d97092c0854ec9800a169c6f38d929b6f135c6db4ec782ee1b82641c54d0a922632557cc83050a2aba762c5791b6526de00285a712d20eac4db4ec385de53b2658d18b236e2a520b0c1611961320e023804119053af600283e107c6369a658ccf3025632c2511c68f14453aa6034806309793a8e283808e93d72d544f585f113d921c64388a7a89270f6c1e3913b092515de7c485771f0d34b6a4c8738816f02dc6dc8d2d1db530765c1848918393a2e37f924f0e3d1f861f087e1092939d6aaf91989ca3086c04b4c3f834e133a183c307187e3a2c1858f208f4b3d347a48e0f1e8e1e9475543098aee15ec76d4307987e0c241838e749c8746449e74e2f9c5e390c1878e50816f04d405b4e8586e61c2c85d92569cf708b48124d518afa14123b8c3f51aa107ce33681f28cab0d1c7bb44e78ac61dc483f44e389c6139a12dc1d90caa096a662c567198939de42a8fd097bf019c032835b17bd127e386849e9ce3338c7dc433f8dd20cfa734c53929b53086371926688e7063c23945b58c9216d228cc4c50a312a962048c20909b13144264473831611ca53cce6914f20d0c55246798cf20f0c414886908aa51446134e6d86a63d9c734c3471cd112e628b84b920b139ae107866e9cd32a9419d8aec986319743b38738853b091c14e4b45968a30c20d8c1b318e206c2733c6e30e35399609e81009cc70dcc5654e5f8dfe1c2459d420f8e2e083a644c7010ba719c42f993fb0ba607e41dd84d4841f32241074e599c9219ba72bc3c32259083610683a284171a2410585ea9ca717f48ba4d4f9f123a342748f8a8b6719342d946fb87861bea5c2c20f1709) (ReplayFast.packedGroup 6 0x3d24518c45d2269211609a81b90f8e1e6c0d280b51c1d08467a9821102d62b02108cf530af204d40db8ddf019a06e43e387c90f3637145718a311eaa165c4228e0f01064d6c9d093430886113420f8f4709663d24108938d203d28c66ef8f53026a15e406681b90f9237143e387b30f36066c0cf81a11cfa383c7a18a3101064d6c79c934308862b0c7a384eb226a3d22518cddf1ea604d42bc80cd03721f243d48dc514620b4c593819b033e39f470781090106393c04e816d05e20b12593cae31ea604d42bc80cd037206dc7aa8597108a2bd655e8e0e908b1f2c42281971cfa2bd42748f491af6107c55c4ae39ea604d42bc80cd03721f246e281b71e9a16741f393a302c2383c0cf8197194928c67a981b7146205b4560c4d91c9d28c60ab94cf03010b5e0a583fb05ae030c06680c7156a268c6ef8e0f04663c6c0b5816f032e06747808e4f1e8239f47a182df1a150b5e1fd81b7158239f40cc819b032e3d54707856f15c61f1c3cd92131e3602d404180b91bbe11340728f4906ee0b5c109830514612b8e0dc812d1b9e05b47274ac18296055c08881271c9e2abc7aa856f037234443e387b3184613bc4978f48956b03540638f4d005a383a557c3fb22ad2a761498f1a940f031c14b8e0e8c7f10cc1fa94871a8a039421983f50b5218fc32d93fe8b7315bc8d743b9847208ec0db83b91e8e109c6ef8b9f1a210ee620f807d140e16e42d783b8940f01e403a806700fa1f641dc8615140e01e49b84a07847208ec79c8133046a3c04019822f1e3601141098075036e3d4c5038a9d1e9a0f9c06a87848b7308e411d8f39046a3c041178f1b038e084c03c8075036e07740ef824b05a60b748da8e4f1bbe2abc1288dd907f202640248cdd06360b147688f1b1e7205b40998eab2046044473e802701da0c2c1d885b9083e1e3c30e4aaf9d822abc7808ab51c0e012418d838f1e112ad65578f011b121094788838f1e1253b44334aaf847253b483a489f913e3db2540c2db11f527165608a808d731a0c4e282b90d712ab64c2852b13d12a7e212938e80b301640dc4a73a12e1472530c4ef09ca3a72518c79b0f1a28c405a4a5781ea0c3c08a4a53861e29cc05a4a2f87fe01fc11d95329457382c1858dfa943b17cc2f78b5e877f0efc2fc9196857b0fec15e4a078b3a165c1fe8463096d27b6610897a93d7193c15482598fd2215c12c49e3818e035422849178ec6548a314c3471455093e47d943c807b093c3148b19122e2a0c3748347007a19bc33b87591d15245e58c8379119630c43ac8b1327fa2c5a01ec24f0c522c640df86e9068e00f458b87670eb25444745867b161500f61a386e9128224ec2f68b1323e24a04a098ac506ba00f451f46299622093c58686291506194e3a18f808c531c242a186530e95093e5868373158a093c1b5836d0c52245c585854d15061c243ac8b191c863f3a48bc36d147e0dac541820f0cde245c58881bf22565444589947b162d245e33b836b15061c242a187470ca722d442a8fd1163118a651f8a8306e62b1438486291622150c58c8fd111263f2c9e790831cd62c2a0e7c1cf24fa08c48a946298ece2c6458b86e9068e19cc32782a924aa17562f685f309b9093e586824f029a056c58785490baa18a443e86530ece4a0458c8b17162617f433986e50c924eac5ad45d5849e056c58787430baa194e2928b10849f093c7fa8b132816544c6ee8a3f15062c644ad8b168bab3fd458995012a26502c6ee8b19122e2c5a127c371161a093c3b381bf25022c6458b945d16262c2c3ac85d4849f0dcc5628371161a093c3299531162d194e1b98a8316222b141b88b0d25022c4c1278b17285e2c6451f84fd068e141c1af81d90ca5093e9408b1316221d0c34888790ce6192412788b70c6e19ac42b908b147e497433749b78dc61bfca6949b58dfe45fc8c88ffe8e671e8c88f46598cb21cca458c70921b6152426288b0926717b426e8ad2922f24cc4ad8a51148a245c51f4975a78a19ba499ca8315122a5c5718a86922f2b8c52148af868e3a2a12cc25903ae276a1e8d49f07a122ae1bd81ae913f13ac2748f6e912337447c848878d02333241bc74327650d06a2c8aca86230d0410d83108fc3083c62c44138ab6104c5c245b7858616da3accb1909f62c32001c0031cc91b860018b908c7b000c31e46df800631a236cc0031b211b460018dc88d93000c6c6427f800609fa080c003020119160018c2483a3000c0e8463f80062ab231cc003143918ce00188aa84bf000c12f44cb8006132a2d6c003243916ae00188868b53000c60040918006024222dc00308b50a06001828085e7000c17945a7800647ea19ac003066903ee00180fa8ad7000c322453f80061b7a28dc6832a3d146642e93ae8833008c014841911210d2638083490bf61c72279c7010ce2537a26ed1f10cdd124e595847f163111f637f871c88db1bfc8d844598a921462220c45908dd10ae7e28dee8803376c35d43cf8ad21d6218bc0991c190a76344829c85d304d46dc4279862e0ba20f4c42b1bfd078e2de89e282c304d4457401387e6245a006c3d704f100161b381e28007004c0348065001a144400186330d9200143a0817303d10016009800d000600141d48ec911de1b840b390808027000c00283a90c7e18cc364800d02c2004c3a0958b02e6)) (q (ReplayFast.packedGroup 6 0x23679c8233047607ec31f8d091e8e100416b8ed11eae01d403e807913463c6c0058443011a12f420f83b91e920e6c897846487733ce411d81fb0c7e08cc03e807500160b5c768808d097a10d42e48d0908023c04019807913463c6c0228213201211847aa8e0f0ade031c9c38d2f025a2ff47278515057705ac755408d888608cc11d8f4708023c04019807500fa01e44d18f1b008a3d5c109800b21da1a0415d808d077246d47558e0f234a1e7c406878708ca049c09a8f4910a739f44648f528c7f002c61e929b0d0218fa200cf5700160fa41f283df1e9a3d1c7a48c3d25360e7420041fb9e720b5c76882331e0200cc03a807d00f2268c78d804504763d5c6ef81fb14a62bd47aa81a7034206a473e8eab1c1e214c1f483e507be3d345618f4690a70334109807500fa002c3bc939310a61e6c7a6841f26b62c9e22184b495eb3ce416b8ed11bbe03341198f01006601d403e807913463c6c022823b1eae084c3dd8f5314af002c8ac4a539da2049c0968e7d1c9e0c7467547bb826a0fac2b9938686cb13a4755819f1ea907ee7a182d71da2377c06682331e0200cc03a807d00f2268c78d81c7008a08ec7ab821300160d9473e8127061e07ec3c687e30ef21eec1f583e525f23d4c7a387a78eea393a1b2c21300ea01f403c89a3047608cc7808f1b038e00cc16b8ed11bbe3d0c3d38e0f0016065c7558365026a04b47a98e4f0eea03dc7a38a530f261f7c0fd830505ed294e6ef8085019a4d0a1b2c21300ea01f403c89a3047608cc7808f1b038e00cc16b8ed11e861e9c70781971d5606947aa80cd1eae002c1b287cb0f2606e430e85730aea107c7a98f4d018254ea1b2c0450fbe1e1c8fa81fb03fa0fac7a483050b9e0d947a947a7819a3c6c0228f57010602d43cf87df03f607f4182830f0b9e347473e83651ea604d4a8642d784660b5c0c2816702d2383c6ef82c502150b5e50380bb1cfa01d403e807913463c6c75587a702e605d47278ddf024a02145298f5505ae1454707815103221f0c7a187b714ad294e05d8e7d032606547078f43018a294a3d3ceab017639f41198f0100ea01f403c89a31e363d0457a8e4f05be23ec084830f0f4e3d0c3df819503223d54707851515bd2bd67a08eab0016281c1198f0100ea01f403c89a31e3608ec7ab81711bbe2bfc162808515ea32c4169918f24421f44289936495eb3d04895903f17924932534cafb1ea9281e05d8e7d01ea03bc0f48eaa908b0fec1fa8d5e8f2b3aac7aa82678a2a054205dc18d0316383c1338e4f0276060c0c78eab1eaa03c404381bd05ae3d040a787c30f8a1eac3d089831e7202ec225844d1e9a3d241f789a305310b5e755808701e2002c0de81751bbe0314a6185151e9a05443e287a10f2a136465f93a11ea6110c20f953a84cf0594755818b031e383c7aa81711bbe145406281530f8a1e8498a40b99cc62d32005c0b9037e3b440998f39001639f40968e4f01ee317c81182ef1b9d02e60058e7d0ad235144228f53027e06fc76882671d56066c7aa8599032e383c06391af0f8e1e6c0cc8c710172110c2268f4907a64d4c38b83a50d920b5c2674267801639f44228f53037e281c2bf813f04cd281e0df8ed1001639f47a6859901aa30343e3879b034a4c547074845837e3b442b4800b1cfa13dc2cb819b034a3482309c3fd17a10ee606680c71bbe46d47074291825a361a005c1bf0015094e9b48f4683d3059472740bf82ce377a049c1651d55002e768800b017e15fc0498f531e8e211456040bf817e1672049c00b0afe135c7a9405782ee373a005ced1024e010c2b48f550b2e166400582531c1e037c02b8f47006a137c727814502d605b40168ddf042603341818427270e1f241f283d91b8a3d5c7a4916d200a0b1202bc2531c1e015c2b483b901263614727405789de015c7a4409383d2024c0938d4503720c0c6ef816f08664e9c6e794b10522281c62543b984a6383c093814502d600b46ef8213005e033418187cd00ae3d2427780971af60ee47ab4253824e031c2dc87c70f921e6c6e282531bbe020c9d0935b2686107c22682979e8e4da47a44253824e16e43e387b302d6393c43d8d1109de4f447a440bf9da2049c7a68599181a1f1c3e487b31b8a1ea405f8eab033e383c9d18ddf02d605bc7278f4101de042497c92fb05a60b7c1828f391e02052c44b40bf9da215a47a680d52646441470783050b32044c0d48f431a860c3c0a58f1b045a0d62005ceab01ea3b442bf8f550a2a002c6ef8303010a341a005c57f022635140058081835e06b414882970669002e7688eab0afe3d5407283fb024e15a400584a1017e02c4011808126a62bec7a440bf8ad23b4475583fb0afe3d5400584a101ca044c12980bf10b63d244fa9135028a344205fc24b1d563b440638ab51c1e05140a58e4f02f63ce40d7829304da3c6c05f8f0084a715fc7558ed10226184c0d7400b8a2a29a4221800b10b622e47a484611c1d002e07a8127018e383c0fa8f4909de2bec00582528c2715fc7aa85690942198430983d31e92216c27780c7140e2c3470783b929e12b8e21291c5013d21161fa88451bbe10cc0b58a311e9213ac58685370a56450ca438aab0a4244ac5f248458af204d44228eab033e2bd2422c1350af203340dc84d71e8e1f1c3d98085108a39f407a93271587) (ReplayFast.packedGroup 6 0x1ee43d081931c1e447c0408dde80fb02347aa8189032a064c03a8149030e045c074807c822f02347aa81890326061c03a8117009e27e208bc08d1eaa064c7a68d13017639f40c48e0f00163d243d281fb07b620b43d3408d817639f403a808d1ea6052408b8eab02ce383c02480db005a27d403f8f4d1e920fdc2778f472762203442883b882cf02347a980bb1cfa01d40b384ef1e92013c1f889f882cf02cc08b808d1ea6059c0c3c3fb07ee0fc43d2416780ea27e408b80bb1cfa3aac07a808d1ea6002c0278f49089a059c3dc82d722423ce20b3c7a1103e4d6c99783c51bbe3d3431f8f46822f07a40c28e0f022e3d34689808d1ea6052405d8e7d00ea002c4808f491fe227d208bc187030a02347a9814900ea03a41fd807c811b045c75581650376023208bc0bb1cfa13a429c80f508761ed43e0808102ce377a049c4e90ae21412046c187030a02ec73e80750016393c1db8f4d01d2211403eccb3053101d603a80bb00f901d640180931c9e023452b8f53026e01d47558187033206840ce8ed11cfa3d5470784e90ae6031c086d0c51845024e52b80751d56024c05fc2111da1024e03a809280fb39f403a8eab011a0ce40c3816502d2350c7278a811e8101d652b8075083e023419c8f53026e01f473e80bb021a02ec768938f0ae6214a03ec08d1ea601d420f833900fa3b4405f8dc50c3a04366ef84d9173e393a05fc08d00ea107c03e8ed101ea010c09b82130f6a05646e389931eaa3d0c18581a91e36383c1178229018e3d5c78083eb00661e0a03ec0f5026e02fc3da81171b8e13a403e40bf9b8a1f040408ddf2742383c0c98166810305c4560407d817e3d0a03ac081011a01d403e800b021a3b4409981911bbe10047aa845d15723d342ba938f0846094a22eced1010a002c70789211e9a12d4221856f1b5d10060c88ddf011a04347688133010201d403e800b080212d47a68c91153d06460c8808d021a3b4409980810672084c03e800b08024a547a680d5181a1f34232827d2732094a200ced1088611742358f4d1c1e324c6e18c0c832302340868ed102660534040807d1eaa15bc28a81910802110c6d780c11c1d100600589cd13a22e24109807d252a2f047a6848108f64e1a0c8cae914e5043604680bb140e39f40868e0f032606447a18dc70f6a1ea43e081671bbe05d40b88f411306393a0b3ca07029a1002086c08d017639f40948a070672084c03a807d0016021c0b38ddf097a3d540ca8f431a86371c71a87b50f72110c6e2810d096a4e8423d8f4c897b02ec73e807500fa002ca6185151e9a2c9c6e64167817639f4094833902ea05c47a08e4f05b623ec6768d430a2a02fa040c08d1e92059c75580811da202ec73e80f505ae1ed43e084bd0326383c0438a0e897b3d240b38eab01023b4404680bb1cfa03d416b87b50f823d54230c51502a50b5e05d8e7d0252371c08b8f4309de02fe0ca8f5481030b5c6ef80cd005e059c04681331d5602047a4821300f201d4033807d001602fc70785cb1e9a12d425e8443234a4f543cf8f4723ea3d5c30a9248817f0b5c6ef81671d56021404681331e9202fc73e8afb070a3d540d48f42817f02340db8339017d0b5e0db808d06720b5c73e85c905ae39f4046813302ce3aac7a480c70b963d3431f84611e8d172e68f8c0c88c3023409981b70672084c464879485af023409981671d5602047a485cb05ae11822e5c08d0266059c75580811e92011c109807d0016144c57492951e9a32441ed80d5181a4e1c3e387bf27ad0b5e089940b236a0b5c707446180161e420b3c08d06723d242e58e7d0252118473e8167030a061c0c48ddf1c1e350c7aa844d09de2ac2401c08d0672133a2e5c08d067202ec64640819e92023419c80810176172c6468eaa8b9702ec768808d0266107c19c82130b96200c464c56f10a730fc7aa480381763b449c781b91bbe1f1c3e6879b10661e547a3863f1e9a4cbc9a28e0f034a3d523cac047006a0f649c345cb81763b4406385c99c1e02fe0d184ce8103107c7a4808d1a8a39f409480bf1da2118475585c91eaa15bc9c7885b1bbe03540408f4c8b93023419c8e7d02523b442308eab05ae383c232c1a9099d0b5e73e80c705ae549c292936085af39f400584eb05ad11867688a57042102fe0468e7d02523d2419c84611c1e119475581870312350c7aa84ef089a046c3dc87a126b602fa232c4611c1e39f47a4808d01ea021c23281951e86371c2b6c7b50f82283a232ce0f010e023473e812914d111860468e7d02523d2419c8193032206147aa8d431d5613bc07a811b0f6a1ef43e0880307723d342008ddf0c7e3d1c26f81711c9d100675580850f290ee60fd856c85af45647a941fb9e92315422381931ea90236109807900ea01f479c89a3046608ec16b8ed103f6100404683b908c234747a680d51e0200cc78d8045001632449c38127026a04b473e8f531c9e03dc3ba86c71a1252442e585e7183511867a680d5047610041198f01006601d403e807913463c6c0228213001632449c38127026a04b473e8f531c9e03dc3ba86c71e8e34242e58b9487733ce411d81fb080208cc780803300ea01f403c89a31e36011416b8ed1011a3d3406a82130772002c9c3857d22423d4a1dcc00b024e04d4429408d9e7208ec0fd807d0016023494a8d8f240d))) (q (q (ReplayFast.packedGroup 6 0x37f46fa93611ada47243da85271aed04360258dfb009e3874275952b1c4902fea768df28177013470581c7009637ec51580bb1be653b416993210fa21e3458040bb85ba024e8c38c76811b0864185875e80fb0b7c084407585e249f202cd08f07a5015e69a8510805b486c8d2400d8f7a1ecc41187c700b2076a005c07d1da200b400582111d55002e05d8e0f011a3d3406f807d1da201d46ef80cd005e015c6e2802d1ea6003473e81270086002c07a861d083e2ae47a483dd09d64c9c3fe87b90ae61e247aa81a908c64f346e794e107ea3d5c7a384db093a086c7278f0102ce3c6a046c07500ae37140168f53001a39f405d8e0f00fa3b44005808d1d5624146a8809309d63d5498c8f48811b00b47a983e700fa3b442be80751bbe03340068e7d0176383c005819f1eaa13a40b040758176383c03a802d1ea6003473e84e91eaa13ac7a49319030d01d603a87bd104600b47a9807d1da2003473e8127001602347558d511e9a18fc7a383e30af2076a046c02d017d01d60068e7d00fa02347684057801a39f403e8ed10f6a015c03a808d90f635b415d8e4e80eb1ed403a8f43001a39f4046830f1e36015c3e4802d1ea601f476881270176383c0058d4509d63d241478295021a3d3406a9394821b0cd455c408d805a3d4c03e8ed1001a39f409380bb1c1e02341b2811a80eb00b47a9800d1cfa02ec707807d1da206740d48eab02b23d5202bc7c900fa3b446ef80cd00ae00b47a9807d1da2003473e81270176383c0dc84cf0ae606a47aa405780fa3b446ef80cd0f6a1f240168f53001a39f409380bb1c1e01d40dc85731eaa067c0d48eab1b9e02340428305185e0432016c07d1da2015c0168c90821b283c0a787c2805b015c03e80bb1c1e01d4016814b099e02ec707807d1da206a42b78f5480af003473e80bb1c1e01d402b8f4d005a05140a58e4f1e72043419b92f91e860c2c54e410d80fa3b443d987c7021a03346ef863f1a2104360068e7d00fa241c768405780fa3b440068e7d024e035402b8e4f021a003473e807d1da202ec7078191033a3d0c1c28f39029605547aa800b09de4b447a4419182aa3d540068e7d00ae393c03e8ed101aa002c75589f12646216c7a483f122420cec79c4155801a39f402b8e4f00fa3b4406a80bb1c1e01d40cf81a91d563d0c4f8838526460b4c79c83051c75015e03e8ed101aa003473e81270176383c00581551eaa067c0d4877503721f246e280571209055605d8e0f00fa3b440c88eab033a05520c8c14500fa3b440068e7d024e002c0c88ddf271e108c3ba8f468323003473e80bb1c1e01f4768807501b2325c4fa83f71e923d1c27793b1022b11d46b6400d8176383c03e8ed100ea06947aa81151c9e04e40c88ab5005a3d342ba81c501b2325c4fa83d707ee0ffc7a48f47088e0e6c2108c39091e1f3c68488310266204c79c82f10019071605d8e0f034a3d540cb8eab00fa045472781911da204e403a802d1e9a14546ef84250c3a1e3c3df8152832302ec70781a51eaa065c755807d1da2002c7a981350ae606440e28f4d07ce07a46ef938f02c2107c21184e5052d07a605d8e0f034a01f408a8e4f0092002c69d8177011d07160c880bb1c1e06947aa807d1da215cc08a8e4f0272012403a800b01be01fc1eb83ef1e9213940b041918176383c03e8ed1022a393c09c804900ea030c06a807f1e9a0fd40c3c4d71e8d045608a84d91ea5045605d8e0f00fa3b440d28f5500ea002c09f802d1e9a15d4aae40bb822a3aac03e8ed1001602ec0d08f550ade557205dc1151d5601f476880bb02ab05b46e740bb9c9e02ec3e3879b022a3aac03e8ed11b9e05bc88f8dde817701f4768812d022a3aac0aa8e7d033602ea0aac187022a3aac03e8ed10166044c09381b3099e373c0a5816f155e377c7a693a302aa30320c3c1151d5602fe03e80be829f01f47688e4f025a002c3d587b7287e35b404684f905a60cec1828f531e72052c6998508822b01f476888c50f3a045473e80f50f82021c0a7416785ea49f4125826d25d2377a08ac11500fa3b44462879b0f8e35140b38187034e3d540e28f3904f207a47a98135032107a607b86c7267a0ca429f41c58f361f1c03e8ed1026616e20c8c573235d061e0b3811500fa133c07b8c7882cf045403e8ed1118a1e7c3d58e4f025a50fc16981672426133a0b3c07d1da2393c096884b0016069c7aa82910ae63d3499b8f52822b01f476888c5010e0454727879d0f8203c40a7411581660a641ba8075022a3ce40a18358822b3c6c059829900fa3b44462879b0f8e1e7c3db8133022e045473e41178616023208ac1a7017716e47aa408d824e46aa03ec08d1eaa064c0ca829900fa02ec73e808d1eaa062475580f5032a064c707804300ea002c08a8029038a0a7410481cd179e3c041ea80331e9213ac7a9811723f10456026807513f201f405d8e7d011a3d540c48eab01ea064c7078195008601d41eb81671ea604ac2758f4907de0fcc1f68f4d1eae3d1c6898035262a1e7c3db93dd27d6045479c8221060a39ec7808cb9053d059e0468f55032a064c03a8a3503123aac7078087017639f407a800b07f60fc47a68f49178a4cbc2b3879d0a26346a08bc08707f60fdc7a68f47265e0e6c8844081809a0a6203ec0bb1cfa02347aa81891d5603d403e8f530876) (ReplayFast.packedGroup 6 0x9446f04279862a0d8c2b2837b04a61d743b282a504f2527c337856526561b140c8868b1676030414f85bd05321f9c1a193d9109e0eec8cd8b3484f3159499586d30d8a527c0c8915f04f22d54294954484f319bc1a186e312f622a442a815f223a45842f684fd169e03042de84ad0b8d098e1b18a3f0a6a291a12ac2530ec24132129c56520fe05641528763042315941bd80c10fce3b3ca5d420b81ca02c20fdc0c106f61594a5d9085199d07ce013816f0b3507a62558a92832307a40c8869102b2245c67185650c0e1c4c37e86c506f6457c345872d1fc2452456a8acb14721ca47f086910182193c0a98ae115d60aa427e85270a762b6c7a791eb081612ac370948d0caa29f20f4c1910d22056448b955c838b53d430341918322457c56b856520fe457c3b08ad283231594398815922be181c83f86d30eca071439881590aca41fc3b2839f0e6205641bd86070e261bf40c8915f1592030484d837909fa19bc51c89ed0a5217b42f88acb159e25cc45385c483231594398815922be181c1bd907f0182418436987652136462c0e2819111522b2453b8e77159907165aa828d0a522bb20c8c6e30cb23f4c51d41878e862da20b3c379059a14fa0aec049009e301caaa8ea882b315943a18b6920fd054e2e99033110203040a981e5047a55220a9c5a10ce217cc2e9886520660d5444084032055053e0ad8ae9021a054c3a2815b12b232c41ae814f0a622c6a0a7c40f0cda02bc8a580bf029e2262086c1530e8a14d41b0815311e232c41ae810d150602fc0aac5611a5d054e658835d0aae06fc726815b288605ec36984c92236147ca769023022251fc4ae8403035e06b445581430b2e16541b880b323b611e4163820b09a630140a98155105615341b08b3c82ab0d84596415382b6446c2ab81bf1c9a13241ae817b28fe165c81188ab09a62a14478835d02b6054c2a68a8682a7155c0df89cf02f600948118111035e06b40a1828918d90436658866111e20d740a98a9b081e02bc8a5814f0219054e658835d1c96285a0a7c6a5193504360ad8898819f16fc29f40bfa29651041fa80af23ee4a140ae81f2817753449f840a596920d1c54440a3880e1162049c5c1123a1b7a046c0f7024101f603e8e17011a38540498ec31be5024e0258dfb011a3854032806701260c1447d82d306b5024e0468e1500ca019c1ac407d80fa024c05180af0a6e24aa051c07d06c6233203ec07d2a26256203ec07d1c0a024c0b88df3009a382c0258dfb0036019c0518a0b1c0e07bca05895900fa381404981711be60134705804b1bf6028c5058e0700ce006c0f7940b015e0d84484853711e5028e03e8e05012605c46f9835d011a385403280630036019c034824b1c060044703903f05be0d8c4844093812653b46e5807d1c0a024c0518e1b084e05946fe8df5011a38540268e0b05a60bc43208e06814701f4702809302ca37f46fa8dcb011a38540268e0b003a01a405282d305e2381c1d88255083e028a052d4ed0127372c1ae808d1c2a013c70e804d1c16012c6fd8065003637cc0498e070176029487793df1fea38a42e88897188a23fc1b08a14814b007403483b51be6012c6fd82d302121eb442e804d1c16024c703808d1c2a0b9c092807d1c0a0d740278e1d00ce09f42d791690b8238a410d85d107be2bdc304800b0d222c52049c255141501f61ae81b7012601f4a76818080fb024c03e8e0700ce006c0f78265071a002a03ec093009637ec093804f1c3a0134705806500ce00cc10a80a51c3602fca768df3141601f412587ad0d3a242c71040bf809a382c049804b1bf6372c12a8a0b017d029626f8df329da024e0268e0b009637ec0328067012637cc0528d2501a63254005810d1c0e282c12580ce821b01940338265019f1a7405d40a585a6012c6fd80931be604243d68031024e013c70e804d1c1600747288e29014a381c8ee80bb89be386a052c2d3009637ec0498df302121eb43eb8031024e013c70e804d1c160194033827d042a071c58381df12161e246e585af1c420f649e98e1a81270b4c0258dfb024e023470a804f1c3a0134705801d00d20bc470380930176372c12a8b0713161f541ec87931c364d1c05240bb81260134705808d1c2a0bc470382150066012c6fd8127009e387400e827d02d637f404b8e212716386c1ec87950f0e14943e18152812f0f6c68a4093811a38541788e0706f20b4c0db804f1c3a0134705804b1bf601940318017003a019c0348c8f1a4a034c64a816b00164e2ca898dfd1c3603d4049801119ae379c6c9824b231e1f443d98d6d264e13bc712857f1c4d024e216843504fe53a2046c04d009637ec515810d012e02340498df2811b033c6e5802f021a013c70e801d029e381418b808d07be0f647148e1b23ba4dcc70385af01750236086804d0096382c6fd8129011a03d41c58dfd02da385a0a7c10d009a012c5158dfb025205946fe8df501ea15b408c40cf82e205dc0aa8e04812f006c03382d3029e381c0f7809704da099470b83890015025e03382d30036053c70381ef021a01340258a2b1c1608646fd8129009e387413e8dcb005e05646f98c7705b61ee470b82630016033c57b809707b238a49ef8e1a82b30b4ca7641558716385a0a7c10d009637ec09482dd05b237cc70b817302ee05b47028dcb1a4a)) (q (ReplayFast.packedGroup 6 0x13c026803f0092019c2f685fb0bf20aec1ac830505ae07ec6da82cd025623ec3c287891be21f8c3ec87b905e2046c1e18c270cce3afa0fdc03f270e049c09a81fa85af00ec0e28539012a420c45d8781116e20a433b8589009a012416b80d5018e114c2e88e0885af01246408ca1060a0b4c027839706e20b3447d8df102d653a2166c04b11b239ba15dc04f007e012402583cd05d2331c9c3429591861d9c4604279853e0a340e2803b012a14e484188b510aa22dc41486770e0e16242b48065009e00fc0248067052a230c4d289090dd20d6c1a48347127e09e47e783cd0bf204ac9c3855713c610244f242958b9e006c033876712060d1c88e829513fd0a7e14681c50076025429c9083116a215445b885710d21c1c14f82bb0be60b3416b8a27127e23d216bc93f11f10b3616689a5277e271a166c69100c601340248067179a47b415f8d4c8577268451082bb179a232c470925d14050aee34885cf0036019c15d8a03052b198c14a42bba222270a14fc55b03890a768f6801b00ce0a5637b8294851f154c4de89ad20f214bc4b4428d851a013c024944d12590a360e2803b012a14b429c908311661df414689c3135a25ec469914b0a6e25a2146c28d0aae2782146c3c30a72420c45a883f2259098e29689dc82bf1bb489e403b838a00ec13180950ece14e4027804d051a06dca7c85ed0ab626844d289130dc6491c8c8815e851b266450a855320f22764297897884c700ec0e282632a9e25840e2828d12a2006400b801b003a0a3c2ad953e851f1bfc29c804f009a0124a6d88b510aa0a3c5f689a50cd212ac47a893f0bda17f462285e9132a244c362928106ba352a147c53929b622dc42b801b00ce0a3c4d289650c9a0a742f685fd132a232c468429d809a012401c8037054a401c467428f8a72536c45b8857009e013402486870bce11c42f6828f052f00f44c0428f8c9a2e6c01c428daa9e4172131c539009e01244cc8a111426156446f8a190dfe536c45a885504c6417450a4263852e47b449f88fe8077071401d8b511426286429c93cf116e22cc868877d051e0a3414b8769142a1b8c89e88db04c623fc500836713f6194429b8ff912f1098e29c93cf116a215437f82631f9d0a5e00d80670ece28442fe89fb0cc61bdc4658295a8261b0a146c539279e22d442a88b710ae1bfc49f88ff051a28543b384ab23da28444bc864711410a3629c93cf116a215437f828c851f14e49e788b510aa1bfc03380690bda18843b38a15051b098c733403b838a14e4027804d2a9e254414685ed00761d9c0db867d0c1a17ac36a828f0dfa0254371867b279e2f8c45a88b3068e0d0c3be891911da439c328835d17250a3e5148925140a19ec1a18ce88077071429c8951051a17b4aa78063009e0134024806700d21da431188cb2502504c1ae82bf0d1250142f586fd05320dc4147890d11da084433d834300750a3e49f88931f964f3c4b0428d809e0134a00427980ca013c024804b00ce0b4c1a3835b1d063a042248df684c713ec4dd42559452094e29689e883f7013c024804b1d2e37e42248e9283e717e42fa8b6c838b07145a88049009e11bc0fd899103e626940e28065009601a44c482530a52263498f815b0a12259427c8fb71c463ae474d848b1171094e29d898d263e379a0fdc1c504aa098c0fd854104a626b20fdc049009e071412a826325fa07ea131c9d304a7056c129425583e6144c477425386f649ca0e2c1f304a614b40e28a290a960952129c1f304a6279410289f31a5e379a12ac9c700ca013c02480691442143427d93ba84a714ccaae8935040b012402581bf2a490716024804f08de01940348205038a2642102c049009e11bc29989a483e707cc10282530ec22582129c049009e11bc03280630096019c0348253135226444ce954f18fe26644d085f304aa4bf44c484fd14c23eba12ac049009e11bc4d0899d2a9e26642f9806500c6019c0348c7f009a2fe465e84ab11ea0d6c1a38f7a84a71dbcaae825300ca01a402780490a2207ea129c06500c6019c0348c7f0a8209544de89c3090a17cc1294255aa9e26ea129c04f00923ea42268e1e840b07cc1024211918e0aa448142058e860124027846f040a1dbc4c88065009e0134034851113421bfc27f86e71312150c7958fad22ba244c0db8999210617449304205aaba013c03280690a2201242a281fba776541c27c89c283e7019403481c58a1a39120dbc04f009a19f4a0241b18cea545205dc17d29f6060203dc07b20c202ea0b1c34306762a4a05dc159017601ec33485650816457c303837b018247ac0b18713092e229c1e881f3087d02ee0ac80bb00f701ec2b2860720fe245c38987610422421c0fd419186d62a4a03dc56502b2064412981c500f6290c12a8fbb148d01ee8af85650322056412981c504f20d0c102868b06c625ec13188ad06e21e043ae949f073206dc06081b100f601e444386b11de509e658682551f762c42131c39120aa3f4a0e2c1c504a62d242b281590a523eec5aa42558ad21b8c13184fd22c222543be897b1fa628fa129c56502b22c6c826876516ae0dec99586d3051a149c5a5420584aa09e4527827904a615941bd875d0eca527c12a82a50322457c345872d16ae2cf45b984fd01820a7c8a987e729760d0c1028643095a177c8ac863d1e0a) (q (ReplayFast.packedGroup 6 0x26e04d899d180e154c131409b809e0124629855704c501ae027804905624f8201fc03b0022026c035803f20fe07ec671804f009606542b28e8f1f1e431c7c941fb99c6374c0fd409b802200ec01f804f009201f41bd809a83f726442b28c06807f0dc43968063009a0124033829905622994346858f0ad500ee01d803f009e0124146892c807f07ec01f89588493012403e804f009609220fdc01103f509265478e9483f701240278c532aa206fc2ab89352a5614bca4d892a823314cc4fb409b9f2211247c7406b80ca01a42ae809a8077004401d853900d60194034809b8a1a164a035c04f009214e4629846f13420194027804b00d21444a838e9f1f6213bc4c4403b8022019c034803b013604640fd954f00d6269457e912b0c3d01ae01d809b023207ec008803f1442434c035892483f728a401f89a8836f012403e804f009a3c942248f288233013c00880490076026c1bd89a918a606540d08049002226a40279131192a314c51286e30e4a013402589cb0e0604644f485670a5e13142b48985293613dc0db8da11d2a3c9475a84f126460c3441e41b78092004403e804b08923a648828eb68233013c02489a918a60194034855713ee143c6e9406b809201f4032804f00ce0c141ac834300d5026e01d8011009e01246039517082a026c2b29079130a14bc4f4409b8092013ca8b84150882301c83c806700d2026c8958aad2a9e187a04dc565145100ee008803b0d220dc460390790092013c22085ed2a2e105404d811913c214ac4bf4119a2fe1bfc37388b510aa1c6c07988b510aa541c0f0828e81e7260429589e48137012402784410d02237c026806700d244ac30f85eb0d8a1ce201dc03b125a00fe008865d28d244ac034801d076a00640328111009201f4027803f0892266c26f8f98807f026c00e8069076a43bc7ce803f1e21026e024807d00ca013c0338069036e0d5c286806b053e3ee201fc04f1f56012403e804d00ce01a430f8fbf053a026a01dc011009201f41b8804d0096019c034803b20b222dc45a88b310d22154079811903f600fc502824908923a64794830b124a06dc30f829514290926027804d0096348c43a8925036e285201fc6ff0efa0044024807d06e2013c026804b00ce01a4124824d0bda187c73381b7053e11241f38f251a46086445e803e853f013c026804b1f563a6479484eb12290936027804d29f219ba01fc04900fa013c026803f0096032c2248e951e4a348c094929284931b8c43487270022012403e804f009a00fc025806700d2173c1df910b0c3e36640948295117e092414e8fab0196111462d87850f3e1f6414f824d1c7d0a7e008804900fa013c0268f250d76006c1258d5b14da463488f8dea849b013c026801b00ce33e40f88a491c8e0934536429d8892174479442498492465a14ac5f110ea09262248fbe83f70a54510411986e2416445a88550cf62544027804d0dfe04643718be30bda53e4337911d12790466027804d140a092488e85ed29f22852079c37120b222dc43480f30022494450a865b03f645544e340f3802249441b8905911661df408c8a130dc60a7419c834312f60d1c48d88db01e623fa14ec65b0cf62f8c2f68a3c8233046414ac37120b222cc3be80111c6e057c47041198cb60dc482c88b510aa22dc43480110dc6046433d8be30bda07ea08cc01122160dc41df87070cb649442d7804900fa012c0fd85ed144e465c733888508920f0409b8e99127e0c2c13c8f1126f23e7408c880f0a6e0eb208cc7b30f1a480c08c4279a642473c4bb41fb809e013435d8d2b0c6a09fa035cf7508923dc201dc371134226948bf88b30efa25ec71b88ce802300ec008873100d61daa0e2c5330a6e25c2035c1c50ac600ec00889390a5224d2008c03b038a01ac008876b0ac623ba008c03b038a09e432e801103f647b45ef428d8562545a0fdc76100d2557432e804f009a006c00e804900ce0a6484d82b1051a1ab4a8b856702b614848f686cb03de07ec9ce8cd30a6200f2146c04d00921a0c15141fb85c6249a008c2790cba47b413c81c50076004400c8065022206540d0817a80230dc43b0865d0a720194031801900360074033806906d61cd41b6811103de06540d08179002241e42b3840f086e4e742f681fb2ab909e60e282790ac60eba13cc03b0edd07ee4da896083d30ed4291406b80d607a40e2803b0ede013c024875116aa2db40fd84850912268466c897e83f72db45aa954f142614e42b1856513c2270c4d085270e1a10244bf86fb0cd217bc14e8a0283d301ac01d81c5143627cc0f4954f0ea228542b189e503f605644d289c709f2209a0fdc04f0092121424489a519b226020f4c03b0ed901ae510803b038a14e4027804d0ec22d54512872703f6284c0db94f90c1a248c501870b248e270c45a8531098200f403581e883f71d84512803b16aa071429c8707210622d441f81fb134213344e141fb809e012483c951712fe105429589e080770a3414f803b16da1d9c510403b838a156c146829f052a09e401d81c50a72025484188b5107e006c03381fb06720d0c15d876706d62f34465891f03e2129215dce57138d0a564d28767133907ee01d81c50a72025484188b510aa1c1c0fd86e70e3907ee01d81c50a72025484182d3051a0a7c14a88b710d216242c0856900ca) (ReplayFast.packedGroup 6 0x444eb4065802202aa031c0111299013e00889d4809b00444e7404b80220912024c011137100fe00889b28073004483a402b802226aa00ec011134d006e008901a803300440154017802201fa00ac6731a7d0046026801b00d6013400a8011138e155c29689ac8023013400a801b0022005c024804b0b2216140d6401780d2019428689c30032007403395132256044401c88f8802b013404d8557002e0054079852d0101005604d8017009a155c00884a9002a098c50d40158136005c0268557002a018c82088b710ae00442c2804900fa15fc33d8479009e012c81a810b14b202bc473852d11a9005e008804d0b0e1614a89940b002e12a401f409b8036012402581ad002a018c2a6804d002216342c8804f00963f047508fb280c70134031801b00d706fc024804b0359018e026855b1259005e00d801100ca006400b9513281604441058178807f018c03382bf0016006c032835b042200fc1a38950807f012403e804b1d5e00fc744404d823224440ae809b11e20cec026801b02ba0464033806501360d4400c81110022007403489392a56149472a8935076210cc3ad8178809b057408c806b00ce019404d835100320444026804b02d223c4a95833b1eca1364717416982322442035c06b002904660ae809b00ce01941ad804d00960cb2035c373122100fe0438ab705a1006e00d806b007e026e04d801080d723c400d806b02d224e408c85311255046600d80150e8641e408c416980360054496893912a21bfc36b834702bf22d442a8b9682bb55444ac41198ede19a40088063003a01a4895903f076a153a04dd513095647b43538ea880d7006c01fc15b11dd006e00d815b1269006e01f8011002a006c24c803b8a5600f200dc513007e01ac01d80110b22053400a947106e2026c00d8930813715242a5898880770044a95806300d2165c0b4873f1bba40fc01d403f80d600fc4e3852d040a26b201fc06b040a0054384814d002206fca388371007e126404d8549098a1d2c459904b0a2e101c495409b93ca020629b896c807f320c01f406b829a005429c855b02b624c401fc9350efe24b200dc935125a2134a0d4015802a025401f80150022006c50c876f009e013435594f8803700fc51289f7002a004402680490ed61dbc35886a30d56540c00d801d00ce01a4474806b141a409c86781ef09560ec2035c7010be214c491a89850956243201fc01500220124025803f0b0a164464c403f807e0044031806909760574345875500d500fe00886b106f601240404015802a548c01f40899e460c2c7b1406b809a0124033829905460904a37403f8022019400c801d00ce01a401f95132256243408883b5144a0d6c9f98522807f005401f855704a900fe5148015040a094a01dc477096d00e61ad81e8802b0054826827b0022018c03484bb00722694aa78a15009e013402590d3124a271c1e18f251d2a0c3c1bd8f8e80730044031806909760dec4384015802a27a429289f6802b27dc00880150072126c2988984807304641478a1e802b00440318069097612d432f840f13ee056c696853314510046008803b007e026c0af801513ee00e44d48485009e3eac124806500d2272c275850f1f7100e601f80110076026c00a828d0482057c4fb8049009e237c47585ab130a149c4f4401582be013c02481b7002a23ac01c806b131a14a44c8406b802a004401d803f0136057c0db803900d602bc024841f052a01f2035c06300ce0afc00582a911ae14a446a40398092013c00a88eb036e057c008803b007e026c01c80af049a159c62940398092013c00a88eb083e004403e8069087a0a7200ac1b702be004401d803f01360a7c0e281c90072005404482968073301c035853906e248e445b8857052e19341528673009e013434c80390bda50045f5912b183907260db815f0e622faa00ac01512c9071614f8241036e057c008804d0092540c3188beb0036019c1b6873b04e506de008803b007e013c024809b036e0724629815f00c6013403381c522960afc005829925fa0aa40ca8dd311ad071600881b702be0a7ca0581c5130107260278049039223dc4b241c9a29609320dbc15f002200ec01f809b009e012420f829f011223dc00ac64d0ce60194031804f009a019c034899109123ca47d581b7054a1a6443e8fcb28b2244c00a8e49210626620dbc673009a0124803829913320dc43a485d12445022620f829f0496004401d803f01361934024807d009e314c0db840508fe14e46d6808903f6419a044c6730e4e21fc43e83551f9602240e494592106080c3ef823e83f7004401d803f009e01246298539013611fc0db8249083e0a7c125864d00fa013415282af05320dc40ca9239226222dc0858127071a215c0fd8f87114209b42ff8f10853f004401d803f0136012403e8063009e013400b8067057e02c400582a91446233c08581fa853b269414acd8903f50a3e146940b14510a360318067057e23a4154800a849b018c027804900ce0afc00582a911d6233a0fdc04f009231446f6415f802206fca95859c8137026c50d8063009e013400d804900ce01f4a89940b2256240c15f88dd03de27fc0ec8f0f1e221124511899c8137287c00c80170036007404d89ef03f654fc29489dd137a4104459877d0a6225f48a5815f11b907ee603856104c5))))) (q (q (q (ReplayFast.packedGroup 6 0x327c6a38cbb00a20c1418f90231a3247441684051801e339c0938cbb025a327c091808c801f003c0c18cbb024a059464f400f826e003c6a3812f0252327c6758cba801f335404f8c9f024a32ec0988d6f01e20154029805100ba016c09185a50b4616842cf812b031e062c0de81bf1ae631f412280871aea1ddc007879d10da1f148d2860b02a214f41cf412b826e0d4a04fc13700aa014c02881230b4a168c0b88c5d010a0b5c1748cbb025603d46b787730f1e4d0c04f8d65084a1dd42c68d6a85d305c462e818b18fa446444b8d31182e340216bc17118ba021409b805500b6048c17882d11a021f543c9809d04a2523469842d18b4a167c16b413780aa016c2d285a1060a0b446b78131025604dc64f8cbb1a8e059407b831f0646335468c81ff0fba371417442d785a60bc416b42e9989205c462e8085013e4d0c20f84251aca35ac70082f285a30b4465d8125193e015402980510b4a168c0b2817119aa317407a80850ee61e3c9a1878b1ac90b9e04282df82e2317216dc08705b3059466a42d783be3402168c30500aa016c2d285a10306062c66a8c7d010e0b4468c81ff0f4602d2168c18b18fa063c6b9831f1a8e04bc64f8171037e31748fc94c307f635aa167c5a50b4207f2166cc73057d0aee39c912b0cd6292215cd387026a049c83842b7989a47c4724820f074a50a2158c67124a90a7604280d115c500662648018851f0d8449f91231fa5096e5b1912b16ed02b62d782950562197c14b80ad20ee26c404a84a90cbe102ca8b868121be41ac36c8285056e0fe43679546815b0ae414a829705620aec05680950b5e12a432f84372922096c2068da50c6a08e41b7828f293605c4ab885d6851f17b42d792b328562edc4e2947314a255c43fb425b881a197c17c84a90ece491481f828f1b4a1b2c366817502ee05bc11c924b0b3a523c95981e3297204fc0828018815b16bc14b82b1052a0ae415d80ad075226c4217829d0ece12a481f81750b3a523c04c825b059a271212dc767207e0d7432f825b14a10b363418e4924d24144a9a425b8e563f5c43087eb04b608f4341856a85770a5414b82b10b5e02544b542b9852a0ac42d78297017e134c5b542b1853a2a5c5b880bf14a2256c5ba429d8a5a2dda14bc5252ab90a562958b1c851f025432e86b284871d841d741578a62055a0e0c88110aa541c35f4157aaba2d4420f81570486548c83f93c9209a158c36281c12aba13f453d8411096639c2146c5f10be62d72121d5231aa6090a0e0c1c12a4614bc2938b5684872d242938b54838314dc5a5415782ae14c4599415782ae2cf459d888315921c1437385551662130c39495132a5e02fc5438b350b6e290a0abd5230a6a2cca05fc66b23da070414a955d02ae502c05f828d0d220ebc6d140bf86da520436586c52826502c0e082952aba0ac40ab86910e5602fc43985ad0d1a40748b78243051e2cc41d18b210a72302427c84c11082303a0e0c1c1053a0a5c0ab42b18a4a0704aae829d812a502a14ac763281509de1078be083830a5413b8b490382152459d41c184ee0a545a481c10a562c620e0c277052a2d2414e955d02ae504c5af84c30ce6509c59584090382397c3a341c182ae19cc39388b7116618bc825823d0382145a14ec1570e861a447f542978d223fa213bc277052b452436581570e861a447268fe884ef055c1b6866b28260a5413b8297130e2cd214bc66b06da055c13b94130bda17cc337829706e647c45674297852e055c335836d04ee504c3738673115e13ec59a42978cd60db40ab827728262a3213bc5fd130e2a1c2fe86490dce1bfc3398276852b1b9c37f8673168619242fe8a8904ef0d1c1208955244a49520abc295052e0db414e94810d9639345a38157052a0a5c14e940b012a098e2a48b3882af0a5414b836d053a2db45e6941328160254a4086cb1c9a1bfc3938157168e2a442618ad316ba0dcc379850a82af0a5414b836d053a2f34a0594810d9639343b181bf02ae408ca51826282af0a74a05876306da520414a829702ae02bc3658e4d04c5055e158815706da0a74a4086cd0d961b14a098bcd037e1cac0c082f302220cc41998079050609da158c295052e0db414e940b2902513c3658e4d0ec6098e131852b168d0a7614a955c852f0db4a8e955c852b0a5414b829d281a2d9214fc6ff02be45fa14ec29506da14c4725803c853315a42344297852a50342b4836d2292056c36581ef0a3a064c0ca909a852b15a41b68feb16da541c283828f22f240fc3628b67096610447dc428f875e0a36581914884c700f45d640bf8abe02fa07dc0fb022107060a680af25060db48df817d02fe00940e0811084ab54a42ce425386d62e4a126c375037e12842ad945d20be055c108406d8dde195c036411b824e431408d4249827e06da0b3c4791f9639a42c940118022059a05fc011017d09160088a2e847f004435c42118022104a102c0110831080e0088ecc828f00440a341fb8022105a0f7c0111d4507a600894ea811f004404741e780220c820f1c0110571072600881e2838700440e141c580220c6a0dbc011132d05a6008892882bb004436041198022219a085c011076503ce00889fc815700444fc409b8022079a002c0110009020600889e680ff0044167407d80222572035c01113bd01a600887ae80cf) (ReplayFast.packedGroup 6 0x35cc02987c70ee6011c01c405b800235ac0158d3105220712020c0011ad6004c2d285a30306063c0c58cd51ae631f40208087157e0bdc3ce80ed01ee1ddc0188c9e800300ac698801307ea000467389c10306084c66a818b18fa032404380b50f3e1f543ef82cf1a3208b41148d471a0205a40674001800235bc1fa805b0ad24cd202dc01300b6033e6758c9e80b7016c6b48047005634c406980011ade04fc009800f006204846388131004e33549c5808518b9016e0008d6f027e24ba000c3f5019e016c00040938b4616841ee834e80b700c40178c9f18ba04e40728016800300046ba83eb005634c4112805b19ce034c0e98d69073a47646b98573001e476c63e8041270d000602d8ce7005634c40098c49026e000468c80ff1ad2024c0e98223043a351c68081cd12de2a640e840939892168401880330cde04f464f8d010bb600a404993de83a7011c069800f0b4616843bc8819079213940e2cd73034e011209ec033005e340463d8c5c81ff0e7422f843101fd000610b8000826f00ac698805b19ce034c009800f1892017c1ee8d69073a476422f84311ae615cc07f8d19059e1e34a2b40ffa6ee17740e984570ad5033e0158d3100b6339c0678d750476029a067c21307d6000468c822d014f0e3c6a3400181a6003c000807d98fa068c022c3871ac1000602285a50b4207f43c687df0ef21e7c00080b480bb021c3b9405b87ea2704074818319aa084c09d802b1a6216942d0818b18fa032498a879f0fbe20740fe8d19045a37646a3809b1ae900ae015805b1a8e004c6758c9f00ba35bc1248cdf042608c466a807d1a0101760098ceb00b9016e11b81fa80a31c641f58519013500ae0158ce71ad6029c6b7857d01aa004c00785a50b4633ac64f803100b631f4020805101da03fc66a8087019d014602d8c7d0082004c6758c9f006200ac6738d6b014e35bc2be83e701aa01446a3800f242a003c62493dd0f0e35d410f82191a02191468c405b8056339c0288d470512016a098c5a50b46048407680cf8ee6515a053c13f26e101f60538168805701446a380130b42167c03e8d6f07ee00ac06782311a3234046758c9f05ba482a03ec0e7027601446a38d6b0b4a168403e8cc1002e346410982391aea026c8f4886a80fb168c1fc83ed1aea35a404d886b10324fb40c78d7280a3004c6a440398bc235a2009c00f00a235bc0098d19026e04f40988d6500fa084c10d82171aea34c401c803f01ce03740718d6b19ce31f462e857d157901f60ef8c9f006204c46b281370026346402280511ade0c1400785a50b4207fc3f181c5046607c469881fb1ad60f9c03e878483f70fd4075837683e304dc0e28233060a16942d080131a3207fc3c681df193e00c40988d65063a358402280511ade003c9fa8d6b07ea27041c38ce6838b0c142d285a1002634640ff87dd0fa604c46b28137027a01446b7859f1a02356c12581c507ce0fac6b58d75007e08ec698869d04a231720f6c7d31b8a167c9e8936918ba107c12e41c5860a16942d080131a3207fc3ee87d30b3e34046ad81370632077c18087e5106a1f8c64f80310262359409e8045001e1e1406181c51aea182415585031a61077e09b80131a320c142d285a10b3e03dc811920f05a6340410a91d2826f01446b78137193e077c26d8d6483bf351c0098d1904320c142d285a103fe1f743e98137193e05a468082fd00a235bc3f28835013635d41fc85c127be00a41da41698b4a167c16e81de826f01446b78d47060a16942d080131a3208640ff87e5106a026c6ba8c4902623594811813387f2129404982350b824df2098c0510253135c6b7409b8b42167c38c822707d6182a009c3271ac20c7c6a3832500a235bc182800f0b42167c0098d750e32089c1f5860b106a1fb4400834b070a0e0c1698ce71a62408c09d80e70456327c00b82dd1a02223c1328c5d09b635941f683f51ad235ac023881a80270c9c6b0831f1a8e04a419580511ade312400986c92046017626c8c9e80270cac1928c490d96040c02e80131ad20fcc487405d80ba35ac03ec0d50196339c0c58c7c80bb08bc1fe89c119ce031c1428c7c802701446b783dd008e004c18f8d47001e31242d2859f00ba359432284a51a02408c0198c9f0f060b74661405d80a235bc1ee8047060a003c2d185a1006a4c5c03087ff0fde0f2427d84db0696300c64f4013845e0c7c6a3832b064e0c94624805d043e088c36581031a0234c40e68287002601f4447832f03e204e42dd803f050a43d40fd86330ad6026c20e407d84be01f41d3412f9a8e4db46ba405180a2327c09f84df02574dc46b24129870634c2067c22b0055027e06a80d31ad634c411581b680bb312410c8227043e34646ba8d01064a0cac0674055842e086c69881691ae9014602880551a72339a028c0511a8e04fc624821304460864113821f1a6234646ba8d01036e0c94195902301260ffc6b58d65002e2fbc0718ff118fa004c62e856903da35a202ad02300a2351c18285a50b4201543c681ff1a320c9c02dc3851ac1015602884a51a8e04fc00787c7071e0e146988d61046206dc0d38d6b1ae6014e06a8d8280a304fc007831f204634643c5834d05e2011403b8d6513ea34049b6850727e600d410a8569037e35ac2f18ce6801f16942d0805b001e339c0968133024e)) (q (ReplayFast.packedGroup 6 0x496c4b78d690a7e04cc1ee802d1532208468c87e32979003e017801b001e014404d857910d600ac6734027803600246b280011976010c2d285a3004e03b407c91dd19aa35d4042877b0135010600980091aca312410980351a8e089c11182191aea34c468c91dd004e191201ac143241e03e49b7817c806700246b2801307ea00cc10e821f1a62351c07581e8806700d42bc8ce702ca00cc66a4035805e004c0008cbb001e00d46ba83eb00a2351c02087cd108e076c6bc85910b0a339c1818d728083006c0048d6500260fd40008cbb0086003c3c48af7018607a469840358036004c0048d65000232ec02185a50b46168401a8d470082339c074814102ca376466a8d1901ea02149178d5c808300bc00d8013001235940008cbb0086003c62480cd0126046c6b48305061603fc68c4035805e006c0048d6500260fd40008cbb0086003c0a18147021600fc67380c31a62024c0dc8d6903da1f22019c02f0036000465d80430b4a168c07a80851d4d00be00980091aca000465d84e909d635cc5188d68803700246b280130062327c0198d01005e317401a8d6f01ca10cc1fa800119764f440f591b91ad2006c6ba84eb1a8e1c644df403581ca0fd40a281eb002d004e0048d65006a35bc1fb80130062011464f40139ad6014c67380d5006a35bc0048d65000232ec00785a3008235cc2ba8049193e06e43e387c90f9a20643e98833188e004a024c0091aca00d43c58d6e808b05142864041808a067c02040139ad20e7489a93690886107c3e7949300be35d48ee936d002501160298ce718fa35ac0048d65006a35bc1fb800f181a1f1c40c80451ad244d49d685070b0235e2022c3db009101066b580011976335407a804518fa021c020404580a6339c0008cbb19aa35ac06a80091aca016c0428c5d00aa1f042bd9323008a35a498c84611ae501166b5805319ce003c06a80091aca00d46b783f7000232ec02180970426011464b8d3102960a24142830680b7000465d80f5008616942d1877700ab1f240298ce71ad6003c6064053806a35bc023c149007300240954035806a339c26c8c9f000232ec01c80f505b100e601a8ce709b2327c0238c7d0072014c0b282e719a900e60008cbb09d200e46b94053800232ec02185a50b4610ec3da80530eed011e6b5803519ce136464f80470082014e01782de8083032c0048d65000232ec02180410886112489a8d68808f136416d8c9e808316942d1953c807300246b28001197613ac98c8d68806b35ac2be80d507ce00246b280011976003c0dc87c7103200b46b49369083e1f3c2219134805b168c2d084eb0791002600481288027351c0b48d008013002426f8c9e8013004c2d1859f028a00246ba83e5075a00e40164009828a0ffc01a8d6b007e34c40048d47071e4d246734009806a35ac2d1859f002600241d68145023203942138c5c80730af46bc40358b3e168c009800908420eb2016c4211ad500260a285a50b3e017c1f083d91ad635a401f8d310012339c01680e90fba40143e98d0103ba094416f4009828a00fc698800918fa30dc0534009828a00fc69883ff000232ec01a810b17a2351c0048d18806b16942d080e518ba00d468c873303f900d62ee803509461d3201ac5dd07a5004e40a880f102e1f8c3cd87b100260f5c02f83e307c20f946b78d6b1aea00d464f803901be039463e911f18b900d63d980348073000465d85a50b4205140858bd11a8e52f468c4035800232ec97c8109060a0b4c19d94151a8d004e0098ce7101e1ecc0008cbb09ae35bc26f8c9f028a00d406980d5013e01046988d6b1a32335410181171a8d00d626f8c9f006a205c26b8d6f000232ec021800f00c2084c01c8d31044608746a38d0105e240a201cc0011976010c0078817006a018410984d71ade137c64f81450fb606dc6b5803918fa2fbc1ff8d7519fe011a01cc4d71ade137c64f814510261e4c4078819006a01246b4803901c6189c62e40498b46168422483c6808f0a1468c4045844608940974041819a05ac62e4013901e00d40098d6f09b600ac64f4013902a1f8c01688130f26205c4078035000232ec021800f0b4a168ca0c8d6b0026030c07380db01c201846988c7d18ba0154111821d0142020c68c8d471a02092c3b9807501de327a009d4191ad6052440a87e3005a203c40c8035000232ec01c8d692762004c6b94039902e20540008cbb0086003c2d0859f07e227d410980610196035c63e8d3119ba330402482311aea34646a384911a0100b60008cbb0b420f8c1f083e507b235bc6b58d751ad205240748613028e401468c8d471aba3402015c0011976010c2d285a302e2059462e8cd5010a03d43b94013800232ec02185a50b4606240c98cd518fa03d402e4001802633ac64f800109be3592000c02b1a6200040c18199005900060158d31000235cc0c781a7005b0114673400199aa00046b580391ade0f9c2b8802d1ad201040c58c7d08961764a42404199aa00046b5802b0026339c02081a318fa0a440674041808a34c2016c0011ad600e46b785710a720f9c0158d3101ae003c2d193ed088e139440c802d108631f40ed818b0b2900e6009813f0082335401c808d193d01060098cde80730104673802b1a6200e4043807c807303c40208ce7006200046b5800f0b4a168c02d8c7d034a) (q (ReplayFast.packedGroup 6 0xd4c1b394a50065017e19c835d07160dfa015c02b1eda3a1c2728e8080bb0dfc76a8381070e3cb202dc16d011d0166925902f0d6901562fe86730dd2394c0ec885902ce16d2029c5ed143a1372028c76f000d012689f80af1291011e6e9955c808b08dc55d40418bfa362a01cc69100e500d660980ad186500ce57f835880631364730402f86de32c4003402d8c323be2015c113113d00a61b98310804f1cc4086401b8d22056200bc6e71565004e39781c8801b42c45bb400982f20bbc0be400780123e24003802a8013005c74680071cba04946be80010a0e15a469c8ee7002600240dc87c70f921ecc3d4887b25f2042426086f505860cf43888f630fe24db417082211f1900262838d391dce004c2b480171d1a001c72e81250062010c0dc93870f8e00243d98f8710f615fc7c584ef09be3e147c19369093244d2004c5071a723b9c0098569002e3a340038e5d024a0f6c1f48f851f1a06e43e387b300364be2003c007001a005c74680f5004e00240148f82801300247c38007002e3a340168f8908764c9c6a78a311f0900b62c687748053001c0048f8709ae50647c440278f6a1f040138e17002e3a3407a800702e2378c04281510a2a064c7c54027800e543c0628028801300bc70b80cb004e3ac400b8e8d00123e2c28a844b117100260178e170196009c7588087005a001c00b8e8d0b061dd47c180330012378c9a191c315bd00ce003802f1c2e144c0199391005100ce003802d0b0600bc70b84430892159c7c2819500b100be0038193002e3a340138eb101ea001c7c5851502e20a746f1402d80123e241f38de301a2109423c8577004e3ac49b187991022123c22180171d1a1e4c3db80f5264e3e1489a802c804f0594003400d82ca3ac2004c171000f001c00b8e8d1dce00247c4800d1d62009c2b4801326c213ac7c2859d146200b626b8f82804f3b9c0048baf1f1100360048f891dce2ebc7738569000e005c746819f1c2e05ac64e8de28013003400385070afe3e1c21083e11dce004c2b48145002e3a34093800903721f3c66887c90f9a084c3ed8833004e12547c2839b08920eb470b86010059002600385070afe3e1c77380130ad2378c0be80171d1a049c0dc87c91b8a4e8c0cf8e16800f3b9c7c5856f0012001c7c580171d1a13bc7c28027828a119a00dc305002e3a349b6900b0111001e00b8e8d1dce049c00981b90f9237143e387b300124d8495b8eb1000e05ac6f19343001b1e2c7c140098b2e005c6a78f891dce3e2c00b8e8d024e00bc0068f87087635b40038eb102d6378c18180cd0f9235ec0b08dc5083e109c1f58009013a3e0c7c693330d5e0b1200bc0171dce009c7c5856f2aba005c013801b0b3100b664b83ff1f19006e00d91131f11004e06a80131f0d006e00b802709ee00b2009cd7f01a603340638f411bc6385c009801a805f03541f38160805b165caae402982e2378a00bc0291f12005c015c4d91cb9005e0c6818b1c2e04ec0138f8b19d606fc0b881bd1bc6530c7c38d89083e109c7c183f5189e005c25a81e3040e454a014c1bf0276009c7c58183005204840c5934f1c2e00ac72e87751f0600b46f193d526ba110c2268f87198a3e141fd8a72805b00a40138183027604840c5802b02e23972015ce171d6203c401680e100564d3c7588cc5040a4d4c7c280e1010e3e2c69782672a761f147c387a1265d00b6083817e8057456404040298206060c75880271f16062c0c6811f1c2e3dfc28e85151cc61544a0c8f86804f063c7738027005215e47c44029a402009e0138f850bc200a2013c02d1ec600a40cd8eb100563974773812d027e009c4f881b921ca1f1c3e5879b1886505c7c68f8707fe08d49978017071e385c06e8f40805b00a40cd8eb100563974773812d0062009c0dc87c70f9a1e6ca0b936d1f0e3e34997890b1ca2089470b8f23050a3d02015c0f7034e33ac7bf830511fa31e4811878b1e460b4c1788f8326da3c347c685b104f100a677380271f1204d40cd8eb103721f1c3cd81a5118a385a013c0c7034a385a00dc027018246d433081f51f0a006c005808b04de3c3410e80d914aa34dc259802b1f05009e8da82410036002c06c8d7f04e6116c0138f8300523e34945822503ea34dc2598f8500573e242b481bf1dce034c09a87948053006c00583fd046a02ac64b8ee7071e3d8c0a5814323e5009e1fa8a55251616a42e0933e803746d4125808b01b235fc631826104d63c3422d8c2b056a0a147c68a5503ea3c8c7c18f85038e4fa48e79216802710b421a8280801f057435785ad250d00261ee83e31f0a0e747c14001801e327c00084d91add000600780470302003c64f80011976006c3f787bd10f6004c0048d6527a235a40008cbb09de34a46b9401b8012359400993d11ad24e2c011801b1aea0f7c0008cbb0b4616841e483c709de110c6b9857f1879006e00980091aca4e9c12580e5001e327c0008cbb2672340400d87d70f5a042416e8d470296046200dc00f193e16942cf8d5b243e34644cf8d46801f003c0a28038801f35bc00d800f18b9006e0178013001235940008cbb27a205c40b58d6919ce33541ee81150059003e00980091aca02640198d01001e08cc01a400f813200cc6808041001235940008cbb189216942d08d47004e003c6ba91dd0b8200a41d0839d05d6) (ReplayFast.packedGroup 6 0x523c15f405585060a140d54017806e413c36686cb0cd200d40df859d017e0114029801700761cac03b8ce503ee40a402a84cf057e25aca479537047e05dc30f813f297205bc00ec1050356007414040558b3a166467280770a7213dc8ae86ff06e245fc45a88551f9e1c7c38d85ed2a6e0afc005838f20020dd453f403b8102014c056804516c500d605f80350952020414a8035095200ec040403580a600dc022808100aa40fc2898087006a2db437f8a9116ba019c1a3923501061d5c49940878102014c01b80450112015424c84790e622e9c043808b0dfe02845248b250552152c00a40a18dfe17f434a888110922154a32408b952629345af947b286219bc0458ad4810f02b412d40558a560a545898b17174e021c2c68b191506015451f408980a6020402280370ad2413c61887390e7a191c3358aab0112408c0b6817302ee0284051852b010f005c14a80871625028e5ae83ab162d02867488de91dd63acc2958c3a8113020401b904f052a020401b904f186202242958b168113011402980a10b1a13dc00b80370e7219ac323904f00a6020402280890a56021e5418a3f010e2c62044c67316be2a3415d806101122b3a050c045006e413c555803180620a847d1409f8cba365a04dc09b169102760a28254810300dc86180811699022e36681bf06ea47c461a8f51100e18142ce84b1023a0462040c045006e014c0408a89168602fc522808b0cba30c45a486c50dfe0d1c91a87570bda19bc34186b50bca13741418e631cd9022e040808b01372a245a18b4712b602fc522408b9692020601b90c280a700dca894045806e44aa020c5f3056100de04a808b08861d9c0208b6d008a193c154808106ba19cc1b58a9328622b5404d88b70fd220a442b9035006e2b4424985ed00a6355c8f889eb13b62d2431681d70a96095c6c48aa308a9026e8208b3a81270aa433988b71176215c3c09035072a00da045c041165601044a7894b008a02041ae876716da15a4a45855b29ca2c645a4808b0cde024c1b98ad5013605340518b3a81271c1c32782a90ce61d2457c8d41116e22ec0f985f710ae1e0481a94830721022e02280810ece01045b6820f15aa50c40c8408181161d9c0208b6d008a4a045af8093152651ec337808116322efc9f840818a560202049c76700822db4022928116be022c154867309562c64029901081171d9c0208b6d008a19cc0458a9323da12ac56a9459116e215c81a84790926156c06093e2811750c456a40818ece01045b68045055202fc9408ba71692355ca72849316562cec384854d0029011605f8a4d008302fc02287670082292a022c0bf01024a0402086ff0e4e1cac5248ba70bfa01141bc93f10e8218c404582c90cca2e4c51f94db11020adc1ba8539126e19bc0a98a40811728e41a1837312750116040928100822924045804506e6024a040c36b00821d9c0338081017e022e02086ff145a0d1c37485d5127e25045ad889b11260dc429c88691f960274337820f01150276644808b9482410452140818e6e1cd41ae80410126022ca2c88b506e60d1c49d8d4b0101024e05f8a38811702fc5164067817e292a022d22b0c5224ea020c767008a01040338ad306e645fc45a8855105d020e1ae83730686251c4a18a9110be134430187f10fea1fe47e58809113a491c36d8393067e0a9c3dd4067a12a098c5a3404180820d0ca2c844f06e624ec45a835d10aa4a0493d4041814219cc022804114ee0d7c4ad8acf0cc64a044f588b700cd0106050864f055219cc0228379008218dc3a08067116e215c04186970bfa2b3a020c08b008a0dc4154867304961bfc39387670126027444d88b7159e536c033859f0dca17f402092630c621cdc01b8339159251f417d809f1101028632780450dfe1c9c11e862b0126226c45b94db013a2b3c4ad86e50bfa498c01b888100ce29dc39b8b931592027e16084e2813b024c45b80450cc6019e564904129aa2b1c03383408127022c1b8864f055219cc022824b0ece215c34b81e50bda17f45678663204e19bc04991ed24f9024e344945f2431022e154804520de48ac45d8acf0f02198c940835d07220d1c8f68a76808b024c164808b04961d9c1ba809d0ab603048f6836b176a4f8c022946e813b1cac15b866f165252cc84188b710d22ce444488cb0519026e1ba868f018251740da8591023e0844239409381161d9c54880930116092c1a387570ece2d7404e85ed0135027637483470cee1bfc49f8be3112642547e58b4714d62ce204dc3750ece409c0e78b292966420c45a8b39107e395a049c08b0ece2a441a386e90cde47c410785ed165252cc33d8be2811b0d1c643408b8c9e0aa437f808b0baa3502045c08b0dee198c32782a904960dc40468093012f1f8433740938dfe17cc0f2888110fa40cc42a8fcb127e536c29c8c89150a289c543408d9196022e32786ff01160b2404685fd006e094c440408d81161cac0468371056e014c3378037110221f48198fcb09e64feca6d83bb03f214e426a8b2520822cd2046c64f05521bfc0298d4081170aa433986ff01122d6454640898dce193c15486730dfe0d1c0299254810f1bfc33985fd1ca60b5442490d10a72220459b40838c9e0d7412c4081817e292203ec35f151101d6402874a80e7061c3b4406186e60d0c7454033815e)))) (q (q (ReplayFast.packedGroup 6 0x9e13d806306260424013802d00e60014086402d80ee009c016806302120434296804b16d62d1c4a28b4280ef018c03b80338a5a2d32016c115037e0df41c08063021201dc013835d0482045c15a80731dbe0acc18981bf00e633ec016866f056e02e401981198a56006a016c5cf005a28047ea914e805b173c146802c822f416c086411580ee0384aae80630212141c14c8bff1b763f042b385ad1e61043629b801a80c71cbc08480270a6614dcaae801b00c6103c2d3410b9aae0c52084c3630a5a29142998a470a6e355c00d407780ee0d8c2998837148d01de0ab801b099614cc41b91b2804f0d8429680271511018624f866e803701dc299852d161e006ca908b10803701dc2968b0f0a662c4400d8ac51616155c0278e4d02b61b4c030851f041a19ba030cb0d02122c7482088b5107e15343ac849e8037006c03b80612a4214b4587406182122c74585867b00ee1bb40848b1d0eb2018458c410980360424a3c8b0e821301dc671852916222d447fb401b962214cc03b400781c2001a00ccaf1173214dc053400982b60022008c72f0032004200bc0170035041600b814e8207005c5fb4101802e32c207fc0170e8903e600b8cca81ef005ca7f40f1802e1732077c01709a503b600b8ba081d7005c5f940e9802e43ca073c0172161039600b909c81c3005c3b54073802e01ca06fc017183d037600b8ad681b7005c57740d9802e2b9206bc0171659034e00b8bbc81a3005c53840cf802e2f62066c01716e5032600b8b3c818f005c54a40c5802e255a061c01712a5030600b8c14817f005c5a540bb802e2f9205ac017182102c600b8af2814f005c61440a3802e2d5a050c0171609027e00b8bca813b005c5eb409b802e2fea04bc01716ed024600b8bdc8117005c53a4089802e2392043c01711c5020e00b8b6e8103005c5e3407d802e306203dc01706dd01de00b8b1a80e3005c531406d802e297a033c01714b5017e00b8a6680bb005c5274059802e302a029c01717a5011600b8b608083005c2734035802e2fa45fd402f80562c32011c017152a14b454480230a662a2a011c017152a355c29b8a82803f19ec036400d802e003200ec02f002f005caae8525003a00d4598401d8046014c2928035003e00742558a890956010200ec01f006a00740228059006a2e3c00b876f006a090a02cc035002e1d847c08aa6808b016402280351106544c549835314f213f46718f78808b007c022401d85a6007202cc01f006a544c00e8aa6803f016400f8663006a2d34544824328d1014e01180530a4a016601a8b4880a7016402986f70cc6008c2a1801f00ba22d441f885503965464127405d803e1bdc33180bf248e420c04b8a7680a7014c02cc0170ca5014e0298059006a2a2202cc52500450156405874a80a7008c292804585a6010601a801c80770dfc02e805f070a0e3c79d4035802e55740ad803500d6056c01a8669081e34b401e803a806b00f429880348077005c3b74037827e040200fc037017e01ec01d801f1652011400b8b3909fa14945a38563263e141c4c78b16803f00dc05f807b008a1ba400f8a4114ba290c8948fd10a8219bc44d86850e2616cc51f931f09e9007e01b80bf00f60114154864f12b6007c59a8b251fa2494c0d8401f806e0d1c37482a90c9e007c33787130d0a02fc16995050082183c30880aa808300dc37482a9068e193c00f866f0d0a0b4c38995050bda01ec022803b002e338c0298b1f09fa0102029c2a9068e193c0e081b0808b0d1c01d803705a61ba400b8b53017e01ec5238b230552193c4ad8675003e2d3c33786850e2654142f692550e062cca01dc34705a600ec01b4041802e010496392c920fa12ec5504041802e3ccc1848cdb1ee500ee00b9507007500f62b190888077005c3b0867f0e2a0d4c71c4037817e00dc00b803b148a1494523403b807600dc00b85c3007a00ec1a3801700820dcc14f4041802e00dc5658525159900f601d86ff008200f491a4041802e00dc01d85c3068e1ba40208be316b619dc33d866f041e47c4592860d1651010600b80370076170c1a386ff0bda47c4337815f210500f62f685f109b900ee00b955d0a4a2d3401bc023068e0b4c00b94e5006e0f3c5978b3f05c6257c2a08893107644b424f83bb278100de37f86e92a0e3f3c4498fcb10761b5c58f85431fde457484183bb1cb22b1a01ac03d1639008e00b955c803f1c04020401d96922d0c00e8b4d002e0d1c04d80bf0cba1d8433f8a4500b20764784950721c63c4a00ec01716820d1c37f80bf148a01f43ab92350cde17b48f88e6317722b2c03887f10fea1fe47e58809113a491c1c985731f9d005e48b80172a3a00dc81f80bf006a014c0df859d0b3202ec2ad8077135e027400f4017817e00ec01a8053008a00dc2b481bf0b3a166400b94b10ab601dc672803d03ee40a462b8177236a00740588e4122ee1fcc011827d18c2324c00584cf26a6321468281a7194632d43bc93870f3638141b48eee803b1cac32e809f294e1a0c0484017806e00d40df859d002e2f6c0b78177006e413c36686cb0d8a19a401a85990b3a02fc02980450ad21cac2ad8ce503ee40a40338723003a027c267917716da06a46818bc3109649fa00ecce500ee0afca4795370c3e0154a5c83a304fe0072033cce500ee069c09f84cf0a1a) (ReplayFast.packedGroup 6 0xfe0258011007e028a022c011012d00fe00b8011012e007c00a8241054a0dd4a3b8ba3002200fc05f80d7154a19ba01fc011019100ae0088015054a0d9c0158045116a516402580510162007c01f40518022012c051801504820a941ba8ba300220d9c0158045116a19cc00f80510e1203943a3402ba5ae00aa022c04b0022028c00a82a5008a21540258011003e06fc164806506ce090496b8375003600eca3b852b0672016405a911d0181014600f8015054a0d9c00892d7023202ea022c84900a200541b382a5002248f40228011002a0d9c15292d70056039c00d8aa907563f248c0869303ae09c404c8011002a0d9c96b802b247a03b400d804b2aba007c0509459116e20940e680ba80a300541b382a500224b5c015801101ce1c2481c88b7104a1c9c2608839109200541b3804b247a4b5c00d852b00b2167c37883ab230222340eb82c104e20c044b1816b020e33ac04c84e1146e13dc028815f0795016606f801f00b1014604f801f010100560398014807f19cca2c80db21b60362017c0bf21b6032200ac04b00220174017955d037e165c02f8539009e0054068806d09f6014200ac4790552193c0058015007e1c2c38480f701d5017e0df859c805f017402580170022048c0dd813d00160abc15682a90116017c04480870ce6007c2ce859700e211e403685390ab6535403388b7081220a422c802f14de114202ec4f7009e014633980110096005c0518093003e02fc064852b0a92436c458801b116a0eeca45883f1c92018406b404f8022005c04b404b809e012c008804c809f005c008809700ba013c43e8fcb10f20322027c64f055219cc81a81b108f2035c836804d8a4a02fa025c037008f14c400d4039890600ba00bc011002e4c7c0ef403381ca024404d8547169900460ee8039002200ca01cc01100721bb429680271cf2228c7e58041a0822cc201cc6ed002207742968b4d004e39e44518fcb008200e4023804b041e170caa9404b83ba004429680b8808f009c73c88a31f965164325903902561c2413b8adc808300e400881dd0a5a2d3433980270c961bb45e0806f176500e6008852d1642522c0864011808200e400f802710c601441b3801108f2011c00582a90a66291a023c15b00960d9c00f804d02e6013c5199159008d013e00f8ff1008d01360e081bd01c5012e36a86dd01e61482008c15b15d2007c4318039004e01441b381c9021a550c69786dd0022064c0de817302ea05a40e080128023550c26386d302b62ba41b381c9003e012c00482ed0152055c008800b112206548f192088097133c0c88cb6807300e401b810c807301cc00e4037a29651041fa80af081e1cbc0ad801f2a86055436586d31612049401c804b01f500be20483bc8057005c57880170036029c00f852b00f9005e41b955d0056338c00d80c9002e158c06b84f9030500ae41b8f30804b397ca6e4021829a04b200fc557000706fc0278247004a510c00195210e5e34bca3c815b1c9a147c0d781ad0d961b74369837106ea0a4c1d181d507aa0084907802b022218e400f859680570b2c17a8162803f043c097802301de00bc0158c05163e007c064402182b605e40bd826d0215000e3978d2f1c9a1b2c36981e50006165403180368007393436986dd0d960134010815b0e5e38042c5806319d6000c0f182ff025e3952031c07300c507962cc91130b2d078e0bc817b04da082a0efc837052e02fc0eec5330059076e29b81d98a5602fa08fd1b5023d074e0bc8269294d011e2ce804683a315e471241cf8dc61ba406341cd880e10a20afc5650ab6023a049c5690392025c02e80c3018a037433980e70552495c0df809300e6002c774838b02be3d9a0e4c1c906f60dc41ba81cd0dda009c4db909115a907365288ad90dda43a41a18b74839303241bd809706e20dd406e926f116a215425f80cc838f27244624163837e056c2ab8d57035a46d40be40fb81f605e2014c64d0e160dcc81c88b50ff622dc42b8673071a049c34c8d4107d212340149386825f008c1a3816315a9020e0978082824b1a44092406380c6020a0e2c51b01050146348805083831a4416641b9849a020a0dbce37010501063488040836b39d404140bd817a020a0d5c42b0105068e84c80828333079c04141958d22481a0c8c69119b5063e6378082831b09d4041418ba9fa020a0c3d55f0105060e348898e83034a2c0414005800a020a078c0f1010505c6a88808282df519c04141698d22259a0b3d4f7010501ae035808282cb392c0414161a88a020a0afc69128a90576934808282b3426c04141578d2221ba0a9c60d010501ce348807282a31ab4041414f8d56020a0a5c6a9010505263528082828f1a8404141458d3e020a0a1c683010505063408082827f197c041413d8d22186a09dc4a9010504de2508082826b129c0414133895e020a098c6b7010504be719801c825b152c3a7412b804e414a020c8370081045e0a1811682531c947ec87111145020e04185332aba04a46ab923f010504a689c808281c7038c0bc41258cda1c843b8843e824344347c7411f80f605f208bc2330c2d045609a81b914121f32085cd5728c504264bd807680b7059402d4077821614b4522406382b6155c28f863b0c863934264804d1a5e06fc163820923c60dd47f282a3241e0a2a016c8372ab9)) (q (ReplayFast.packedGroup 6 0x1dc7ec88a9114621547e58ba920822caa00ac011002a006c169804c802b00a42978015005217b40039521009e1c24019c28f169100a60088029000d00560218015000e5484019401585a60054008801b009b020c0a88011000e04fc83b83f9026e05042ad9093114e0e740b783b4802b010c2f68b3b004e0b4c0978657114a011c4548855283a0052021c0110372001a01fc569000d003e01f800e80831b8c23e8be3112a18949324007aaba010ca728006804300cc00280c7019a073c01080bf023200441a3803d0dfe031406180bf027e04ec0a181b901ae19ec2a58409279e2f8c45b88b5117617b441488550f0204c426e8fcf054a17ec1cc89e30a010086008800506ba04040b280208067001405f8033019a00f406380dd248e22d442a833f09f60322019c03d0a920322012c01101aa0452002c005017e001401e80410066009406b93b7116a215406680dd097e0322012c0330082001401284c3009900960088005008200cc08c8515060a04fc01e837905a6397c3a588b5107e215401280cf00a2034c38b81cb03c2027447d85f1287a014a012c515000a0b240124051807a033c8bf88b5107e21541ba918501a5013601e80d70a96102425c4033800a00ca020c005006600b400682c901ae0034012c03d004a22d442a883f1cbe033406486e709f653640304033802200a60df81370ab600a42ca4005802214b401986ed000a01dc89e88a31f9606e402040058022001408640338a5a1bb40278e630066076c03b8b4900361bfca45900d0cf62c82020c04f00822c82023c6e308da3f4a021c533009900ce008803302c2006a019c04300663f1a021c0330086076c00d404380220012019c01f02b60d9c019955d02fe02bc0234033800e141c0218ae8805b00b4019404f805a2d32006c02d0019011601680b8808700b402d403f805a02b201ec02d012d00de0168bba806b00b45ea4031805a03c2017c02d01dd00660168bf4802b00b45734013805a2f9a007c02d17e1001eaae85330a0e00b4003800f01c255740818fc080130d4c004400f805a557400785330069003e01680070df234bcaae8543003100260978f7c800f00b42b3802d000e00f4070955d02b605e42838dd3187a00c2003c02d007a001c0bb81ee800f5574292802d0022038401e800f0226004c003802f1bae043c2b3801502b6002405b8d671d4900beaae80151dea449c00b8b86800f00b407080071bae00bc0b680431d4a3b7c07a8085025e0c144c987530f6900be01680e1002205f40d0819f02b20072003c02d02ee001c082802d01c2557400e80af005e006a009c02d002605dc01e81ee802700b40708013007a05f402180372aba00fc0e881a90af238aa021c01105de345c08b8cab036a007201fc02d01c2005201bc02d0026003c070955d0ace144c00a81c70af23aea00ac2010eea0052009c02d01c2056c0d0819f02da05ac0038381006e3794009802d2aba15e4070810f007e3752009cecb0039003e016803d01c2003c009819b1ce6010c7184013805a003c07080131c6200f47398043aaba15ec2bc8e9904023a7a009c02d007a0384aae81a70a0e004c02181790272159c00485791c2500260be81790022002468b8cab031603f2021c02d01c200f428384691de9004e01680e1007a141c0218e3d02ee004a021c02d01c200f4283955d002605dc63a4013805a023a007c02d007a0384aae800f00260694702850703a1004e01680e1001e004c083803d0085004e0cd819f1bf5003e016803d01c2003c0d0819b1ce63a3c1c3800b005a038401e8e732aba15ec2bc8e991d3e080c1c28e88801f00b4083803d008a013c2838567005a55740708dd30022003c0358dc0801f00b4397955d01c2374c059801100a2003c0a3801280a300b4397955d01c2374c059801100a21e5c36e8055030e068a02ac01104d205240a586d1003a31cc0cc40518836103c0e9818a809f041c01e817880970b4c00e4045805a041c01e80e1034e010e73981792aba15ec74c8c3d09be3a4201ec02d007a159a01fc0571e6100f60c480112aba01ac0234039815601a201bc02d01c23862017c5350a4e02fa016c02d03ba00f4026402b820201ec7af401588720052014c0110a0e339401483f7038600ac0b8840b0022141c09b858120bd00ae2839521004100a628395210022063c010c1d90035005e89a81ab026a10e200acc570035004600b80450042004406380150096004433980a30192007c26080bf005e152429588b30036412ca609427029a528406b402180960044010801f0145008600880bf002200a40258021002a028c07281bf05a619cc01580c50186032406b802f0a56102445b88b5003611644148857107e19b4057814d01f2513c811835d007200dc23c8487227e47f49089425081a01fc01f83710cf245f4337403f8e12015403a8345057100de92189750d3500a6025801101460054a1381188043008400880dc80430b4c339802b002a012c00894590e160dcc19d82c323de22d445d8e8506ba1fd43c0804305ca0e5c014801b006e03fc05f9427289e130c01080d68057013c00b8051003e03a401f8015048200ac152801101ba02fc06394590e160b0c26186f5116a22cc445870f0ff619bc86b868903f2540c14d95090352035c039854b1b7d014602580110145) (q (ReplayFast.packedGroup 5 0x41698105002d000600880070002000c004813b0389000e003800b0006003a005c011000e0004004800b0b0a0712005c011000200240c04001800e007c00080070a5a0082000c007004201dc0868011000e013c000800923e21af40a18fd9115a1e044518fcb11522154169813b00620a9426e80a51692420c7e783990a72440a000c03f0022001c005800100260b4c09783530012050c0e2810100f63d647ad800d037e007c76980450a5e006c0128f2f02b9002e0088013001207141698101000206a41698353025e00040d08027000e00fc7568e11037e069c00a8ed28003006400e819d0022004c169812f06a60024014800b2046009c0e28101007e001c00180210dde3ab47698e7f1ebe00047ad80d526c24c8c276812900ed00a600381bf02f6009e008801300120b4c0e2807a803b004401f801305a604bc1a98009038a040403d802b1c223d847ad844b01962afc1f488768033001c00c81bf0022004c16983530012071403d803a80330044003803f0006004c169812f06a6002400c801d030a065c0e2828500f6040401580211eb23b4c7b08f5b060e39fc02280d507d2046c093852f29110076008800705a6004c00c8009037e06bc0e2811f19d603e200cc01d000e06fc00c81b2803b5564003401999be165200bc0270041005642581271cfd004e0088007003e04ec007c01b0a6e0082005c1bf000d0026003801f001200542f6800b007a00b4069867b011a2cea005c0091676001c00581bf0a720024007800700220d1c01385ed1752011c44a801b0efa04ec0b3810921ce0544057818d1669003e00381bf0a7200241698013001e004400385ed02a60064380828f003602540b3400b804e00242f68b3b068e010429680128013004400b8009036e00ba004c0070012005400e8c2b037e007c00d80170bda002c26781a1005243c2005c011000e005c0df801d005e00546158009028e0b4c9a68597033e06848b84009800e00fc0058015003a30ac0df801705a600d41a9812f0012133c76f8eaf0afe06a40d3927f016e212a01ac007002a007400f801b0bda00a60168029006d002e00b8015003a00bc00880071856002c09981bf017a09041ba8079023a51dc01c91ff0afe449c1c38120805f005c025401d802e0b4c017801c8067007c003402f800e004409d81b7002f005c00385ed0036007c010802f0e1214bc01940298e060a3a00bc02f000e0044021801f004205440a78145002a17b41698029009202bc82d8439002e06341ae83a927be4de43759069025e00d40208b5e8053001c014802080870044003801f0042053c321913f005e00a600380150bda) (ReplayFast.packedGroup 0 0x3800100660012000c023000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34515 : (runProg 6 (evenMask 217) (s34515,get4 s34515 0) p34515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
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
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h42 h46 h64 h78 h79 h87 h93 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34515 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3587,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u23 23),(R Z4683 u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1865,Z5819,Z1865,Z1865⟩,⟨Z2679,Z6935,Z2679,Z2679⟩⟩,⟨⟨Z175,Z3828,Z175,Z175⟩,⟨(R u87 Z1158 87),Z5326,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2034,Z6070,Z2034,Z2034⟩,⟨(R u117 Z2835 117),Z7241,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,Z5502,Z1339,Z1339⟩,⟨(R u42 Z2256 42),Z6361,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3001 57),(R Z7511 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4508,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1609 32),(R Z5660 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2486,Z6570,Z2486,Z2486⟩,⟨Z3339,Z7743,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z4724 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u46 Z1935 46),Z5842,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2717 u124 124),(R Z7026 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z251,Z3868,Z251,Z251⟩,⟨(R u87 Z1180 87),(R Z5383 u107 107),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2064,Z6130,Z2064,Z2064⟩,⟨Z2891,(R Z7291 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R Z543 u107 107),(R Z4358 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1376,(R (R Z5534 u29 29) u93 93),Z1376,Z1376⟩,⟨(R Z2346 u110 110),Z6422,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3077 u64 64),Z7588,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4544 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1694 65),Z5696,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6649 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,Z7810,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5104 u29 29) u93 93),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z1976 u110 110),(R Z5867 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2748 117),Z7087,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3958,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1235,(R Z5416 u124 124),Z1235,Z1235⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6206,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2922 57),(R Z7410 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4404 u29 29) u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1399 32),(R (R Z5559 u29 29) u93 93),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2406,Z6486,Z2406,Z2406⟩,⟨(R Z3209 u110 110),(R Z7651 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4610 u107 107) u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1777,Z5725,Z1777,Z1777⟩,⟨Z2602,(R Z6706 u64 64),Z2602,Z2602⟩,⟨Z3443,(R Z7847 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3783,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,Z5165,Z1105,Z1105⟩,⟨Z2010,Z5998,Z2010,Z2010⟩,⟨(R u117 Z2783 117),(R Z7151 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4180 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R Z5476 u107 107),Z1310,Z1310⟩,⟨(R u42 Z2160 42),Z6298,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2946,Z7444,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4420 u29 29) u93 93),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1513 32),(R (R Z5575 u29 29) u93 93),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u79 Z2442 79),Z6533,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3292,Z7695,Z3292,Z3292⟩⟩,⟨⟨Z892,(R Z4640 u124 124),Z892,Z892⟩,⟨(R u4 Z1831 4),(R Z5791 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,Z6834,Z2659,Z2659⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z954 87),Z4690,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u53 Z1885 53),(R Z5825 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2689,Z6965,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z187 1),Z3833,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1163 87),(R (R Z5332 u29 29) u93 93),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2044,Z6090,Z2044,Z2044⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7247 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4308,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1347,Z5508,Z1347,Z1347⟩,⟨(R (R Z2290 u106 106) u107 107),Z6374,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R u57 Z3011 57),(R Z7521 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4520 u107 107),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1617 32),Z5680,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2490,Z6594,Z2490,Z2490⟩,⟨Z3355,(R Z7762 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4732,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1947,Z5852,Z1947,Z1947⟩,⟨(R u53 Z2728 53),(R Z7036 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3876,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1197 32),Z5397,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2070,Z6150,Z2070,Z2070⟩,⟨Z2901,Z7338,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4374 u29 29) u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1386,(R (R Z5538 u29 29) u93 93),Z1386,Z1386⟩,⟨(R u46 Z2351 46),(R Z6446 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7622 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z751 79),Z4552,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6662,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,Z7821,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3732,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5109 u29 29) u93 93),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1984,Z5914,Z1984,Z1984⟩,⟨(R u53 Z2754 53),Z7112,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4130,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1265 121),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6226,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),Z7425,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4408 u29 29) u93 93),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1412 32),(R (R (R Z5563 u29 29) u93 93) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2413,Z6494,Z2413,Z2413⟩,⟨(R Z3233 u64 64),(R Z7672 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4618 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,Z5731,Z1789,Z1789⟩,⟨Z2609,Z6725,Z2609,Z2609⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,Z5177,Z1116,Z1116⟩,⟨Z2016,Z6018,Z2016,Z2016⟩,⟨(R u117 Z2787 117),(R Z7166 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4188,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1317,Z5481,Z1317,Z1317⟩,⟨Z2196,Z6310,Z2196,Z2196⟩,⟨(R u57 Z2950 57),(R Z7460 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4480 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1544,(R (R Z5579 u29 29) u93 93),Z1544,Z1544⟩,⟨Z2454,Z6541,Z2454,Z2454⟩,⟨(R (R Z3312 u96 96) u124 124),Z7707,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z901,Z4648,Z901,Z901⟩,⟨(R u4 Z1837 4),(R Z5800 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,(R Z6862 u64 64),Z2663,Z2663⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z4696,Z967,Z967⟩,⟨(R u117 Z1907 117),Z5830,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2696,Z6982,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z208 65),Z3854,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1169 87),(R (R Z5336 u29 29) u93 93),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2053,Z6102,Z2053,Z2053⟩,⟨Z2859,(R Z7271 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4316 u29 29) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1363,(R (R Z5525 u29 29) u93 93),Z1363,Z1363⟩,⟨(R (R Z2294 u106 106) u124 124),Z6394,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3015 57),(R Z7556 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4528,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5685,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2500,Z6610,Z2500,Z2500⟩,⟨Z3373,(R Z7786 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z5080,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1962,Z5858,Z1962,Z1962⟩,⟨(R u117 Z2737 117),(R Z7052 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨(R Z1205 u23 23),Z5404,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2076,Z6174,Z2076,Z2076⟩,⟨Z2905,(R Z7361 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4388 u29 29) u93 93) u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1390,(R (R (R Z5551 u29 29) u93 93) u107 107),Z1390,Z1390⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6453,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨Z3158,Z7635,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z755 79),(R Z4595 u107 107),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1760 u106 106),Z5707,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,Z6678,Z2576,Z2576⟩,⟨Z3420,(R Z7826 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3753,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1088,(R (R Z5114 u29 29) u93 93),Z1088,Z1088⟩,⟨Z2001,Z5966,Z2001,Z2001⟩,⟨(R u53 Z2758 53),Z7119,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4154 u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1277 121),(R (R Z5426 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2140 42),Z6246,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2936 121),(R Z7433 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4412 u29 29) u93 93) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),(R (R Z5567 u29 29) u93 93),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2425 u15 15),Z6510,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3245,Z7680,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z845 65),Z4623,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R Z5740 u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2623,(R Z6763 u64 64),Z2623,Z2623⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3797,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,(R Z5190 u124 124),Z1123,Z1123⟩,⟨Z2026,Z6038,Z2026,Z2026⟩,⟨(R u53 Z2807 53),Z7197,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4260 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z5490,Z1328,Z1328⟩,⟨Z2210,Z6326,Z2210,Z2210⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7478 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4488,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,(R (R Z5583 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2459,Z6550,Z2459,Z2459⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7717 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z913,(R Z4663 u124 124),Z913,Z913⟩,⟨(R u68 Z1853 68),(R Z5806 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z6886,Z2668,Z2668⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z4708,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z5837,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2713 u124 124),(R Z7008 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨(R u87 Z1176 87),Z5355,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2058,Z6118,Z2058,Z2058⟩,⟨(R Z2883 u64 64),(R Z7282 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z517,Z4348,Z517,Z517⟩,⟨Z1370,(R (R (R Z5529 u29 29) u93 93) u124 124),Z1370,Z1370⟩,⟨Z2332,Z6409,Z2332,Z2332⟩,⟨Z3072,Z7576,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z743 79),Z4536,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5692,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2504 u110 110),Z6630,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3380,(R Z7802 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5088 u29 29) u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1972 u110 110),Z5862,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2742 117),Z7075,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3885,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1218 87),(R Z5409 u124 124),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2080,Z6190,Z2080,Z2080⟩,⟨Z2909,Z7389,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4396 u29 29) u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R (R (R Z5555 u29 29) u93 93) u107 107),Z1394,Z1394⟩,⟨Z2401,Z6466,Z2401,Z2401⟩,⟨(R Z3205 u110 110),(R Z7642 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4602 u107 107),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1764 u106 106),(R Z5720 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2598,(R Z6687 u64 64),Z2598,Z2598⟩,⟨Z3427,(R Z7836 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,Z5140,Z1098,Z1098⟩,⟨Z2005,Z5982,Z2005,Z2005⟩,⟨(R u53 Z2762 53),Z7129,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4166,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1299,(R (R Z5430 u29 29) u93 93),Z1299,Z1299⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6266,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u121 Z2942 121),Z7438,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4416 u29 29) u93 93),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5571 u29 29) u93 93),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2435,Z6526,Z2435,Z2435⟩,⟨Z3259,Z7688,Z3259,Z3259⟩⟩,⟨⟨Z882,Z4632,Z882,Z882⟩,⟨(R u4 Z1822 4),(R Z5750 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R Z6805 u64 64),Z2645,Z2645⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,Z5319,Z1127,Z1127⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨(R u53 Z2818 53),Z7227,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4280 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,Z5498,Z1335,Z1335⟩,⟨(R u42 Z2243 42),(R Z6346 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2979 121),(R Z7488 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4496,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u79 Z1598 79),Z5655,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u46 Z2467 46),(R Z6565 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3323,(R Z7726 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z917,Z4674,Z917,Z917⟩,⟨(R u68 Z1860 68),(R (R Z5815 u107 107) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2674,Z6912,Z2674,Z2674⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z943 u23 23),(R Z4684 u124 124),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨Z2681,Z6940,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z176 1),Z3829,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1160 87),(R (R Z5328 u29 29) u93 93),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2036,Z6074,Z2036,Z2036⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7242,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4300,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,Z5504,Z1340,Z1340⟩,⟨(R u42 Z2258 42),Z6362,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3002 57),Z7514,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4510,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1611 32),Z5661,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2487,Z6574,Z2487,Z2487⟩,⟨Z3351,(R Z7747 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z4726 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,Z5843,Z1937,Z1937⟩,⟨(R Z2718 u124 124),Z7028,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3873,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1181 87),Z5390,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2066,Z6138,Z2066,Z2066⟩,⟨Z2893,(R Z7292 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z546,(R Z4360 u124 124),Z546,Z546⟩,⟨Z1377,(R (R Z5535 u29 29) u93 93),Z1377,Z1377⟩,⟨Z2347,Z6426,Z2347,Z2347⟩,⟨(R Z3078 u64 64),(R Z7596 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4546,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1698 65),Z5697,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6650 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3388,(R Z7811 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5106 u29 29) u93 93) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z5868,Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z7096,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,⟨(R u57 Z1239 57),Z5417,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6210,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2929 57),Z7418,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4405 u29 29) u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1401 32),(R (R Z5560 u29 29) u93 93),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2407,(R Z6490 u64 64),Z2407,Z2407⟩,⟨Z3211,(R Z7659 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4612 u107 107) u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1782,Z5726,Z1782,Z1782⟩,⟨Z2606,(R Z6710 u64 64),Z2606,Z2606⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,Z5170,Z1113,Z1113⟩,⟨Z2012,Z6002,Z2012,Z2012⟩,⟨(R u117 Z2784 117),Z7156,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4181,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1311,(R (R Z5478 u107 107) u124 124),Z1311,Z1311⟩,⟨Z2190,Z6302,Z2190,Z2190⟩,⟨(R u57 Z2947 57),Z7448,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4470,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1515 32),(R (R Z5576 u29 29) u93 93),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u79 Z2443 79),Z6534,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3293,(R Z7696 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z895,Z4642,Z895,Z895⟩,⟨(R u4 Z1833 4),(R (R Z5793 u107 107) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R Z6847 u64 64),Z2660,Z2660⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z956 87),Z4691,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1900 117),Z5826,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2690,(R Z6970 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z202 65),Z3835,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1164 87),(R (R Z5333 u29 29) u93 93),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2045,Z6094,Z2045,Z2045⟩,⟨(R u117 Z2846 117),Z7248,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z467 78),Z4310,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1349,(R (R Z5521 u29 29) u93 93),Z1349,Z1349⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),Z6378,(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨(R u57 Z3012 57),Z7526,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4522,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1618 32),Z5681,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2497,(R Z6598 u64 64),Z2497,Z2497⟩,⟨Z3357,(R Z7767 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z5073,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1951,(R Z5854 u124 124),Z1951,Z1951⟩,⟨(R u53 Z2732 53),Z7038,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3877,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1198,Z5398,Z1198,Z1198⟩,⟨Z2071,Z6158,Z2071,Z2071⟩,⟨Z2902,(R Z7342 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4376 u29 29) u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1387,(R (R (R Z5539 u29 29) u93 93) u124 124),Z1387,Z1387⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z6448 u64 64),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7624,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4590 u107 107),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z1729 42),(R Z5702 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6666,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,(R Z7822 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R (R Z5111 u29 29) u93 93),Z1076,Z1076⟩,⟨Z1986,Z5954,Z1986,Z1986⟩,⟨(R u53 Z2755 53),Z7113,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4134 u29 29) u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R (R Z5423 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6230 u64 64),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2933 121),Z7428,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4409 u29 29) u93 93) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1418,(R (R Z5564 u29 29) u93 93),Z1418,Z1418⟩,⟨Z2415,Z6495,Z2415,Z2415⟩,⟨(R Z3234 u64 64),Z7673,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4620 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1803,Z5736,Z1803,Z1803⟩,⟨Z2610,(R Z6730 u64 64),Z2610,Z2610⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3793,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1118,Z5182,Z1118,Z1118⟩,⟨Z2021,Z6022,Z2021,Z2021⟩,⟨(R u117 Z2788 117),Z7191,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4254,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,Z5483,Z1322,Z1322⟩,⟨Z2198,Z6314,Z2198,Z2198⟩,⟨(R u57 Z2951 57),(R Z7467 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4482,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1545 78),(R (R Z5580 u29 29) u93 93),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2455 46),Z6545,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7711 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z903,Z4652,Z903,Z903⟩,⟨(R u4 Z1838 4),(R Z5801 u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R Z6868 u64 64),Z2665,Z2665⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z4700 u124 124),Z970,Z970⟩,⟨(R u117 Z1909 117),Z5834,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2699,Z6986,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z212 65),Z3858,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1172 87),(R (R (R Z5337 u29 29) u93 93) u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2055,Z6106,Z2055,Z2055⟩,⟨Z2878,Z7273,Z2878,Z2878⟩⟩,⟨⟨Z493,Z4328,Z493,Z493⟩,⟨Z1364,(R (R Z5526 u29 29) u93 93),Z1364,Z1364⟩,⟨Z2295,(R Z6398 u64 64),Z2295,Z2295⟩,⟨(R u121 Z3036 121),(R Z7560 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4530,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5686,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2501 u110 110),Z6618,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3375,(R Z7790 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z5081,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,Z5859,Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z7056,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨(R u87 Z1209 87),(R Z5405 u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2077,Z6178,Z2077,Z2077⟩,⟨Z2906,(R Z7376 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4390 u29 29) u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1391,(R (R (R Z5552 u29 29) u93 93) u107 107),Z1391,Z1391⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6454,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R Z3180 u64 64),Z7638,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4596 u107 107),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1761,(R Z5717 u107 107),Z1761,Z1761⟩,⟨Z2581,Z6682,Z2581,Z2581⟩,⟨Z3422,(R Z7831 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3754,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1090,Z5127,Z1090,Z1090⟩,⟨Z2002,Z5970,Z2002,Z2002⟩,⟨(R u53 Z2759 53),Z7120,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4156 u107 107),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R (R Z5427 u29 29) u93 93),Z1288,Z1288⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6250,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u121 Z2937 121),Z7434,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z622 u14 14) u15 15) u29 29),(R (R Z4413 u29 29) u93 93),(R (R (R Z622 u14 14) u15 15) u29 29),(R (R (R Z622 u14 14) u15 15) u29 29)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5568 u29 29) u93 93),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2429,Z6513,Z2429,Z2429⟩,⟨Z3246,(R Z7681 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z849 65),Z4624,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z5741,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2634,Z6767,Z2634,Z2634⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3799,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,(R Z5191 u124 124),Z1124,Z1124⟩,⟨Z2027,Z6042,Z2027,Z2027⟩,⟨(R u53 Z2808 53),(R Z7201 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4268,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1330,Z5492,Z1330,Z1330⟩,⟨Z2212,Z6330,Z2212,Z2212⟩,⟨(R u57 Z2955 57),Z7481,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4490,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1560 32),(R (R (R Z5584 u29 29) u93 93) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2461,Z6557,Z2461,Z2461⟩,⟨Z3317,Z7718,Z3317,Z3317⟩⟩,⟨⟨Z914,Z4668,Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z5809 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,(R Z6900 u64 64),Z2671,Z2671⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z4716,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),Z5838,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2714 u124 124),(R Z7015 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z244,Z3862,Z244,Z244⟩,⟨(R u87 Z1177 87),Z5361,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2059,Z6122,Z2059,Z2059⟩,⟨(R Z2884 u64 64),Z7284,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4352,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1372,(R (R Z5530 u29 29) u93 93),Z1372,Z1372⟩,⟨(R Z2342 u110 110),Z6410,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3073 u64 64),(R Z7577 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4538,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u1 Z1663 1),Z5693,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2505,Z6634,Z2505,Z2505⟩,⟨Z3382,Z7805,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3716,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z5090,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,Z5864,Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z7076,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3886,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨Z1221,Z5411,Z1221,Z1221⟩,⟨Z2081,Z6193,Z2081,Z2081⟩,⟨Z2910,(R Z7391 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4398 u29 29) u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1395 32),(R (R (R (R Z5556 u29 29) u93 93) u107 107) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2402,Z6470,Z2402,Z2402⟩,⟨Z3206,Z7643,Z3206,Z3206⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4604 u107 107),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1765,(R (R Z5722 u107 107) u124 124),Z1765,Z1765⟩,⟨Z2599,(R Z6688 u64 64),Z2599,Z2599⟩,⟨Z3428,Z7840,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3776,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1101,Z5146,Z1101,Z1101⟩,⟨Z2007,Z5986,Z2007,Z2007⟩,⟨(R u117 Z2780 117),Z7132,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4172,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1300,Z5449,Z1300,Z1300⟩,⟨(R u42 Z2151 42),Z6274,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2943 121),Z7439,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4417 u29 29) u93 93),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5572 u29 29) u93 93),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u79 Z2436 79),(R Z6529 u64 64),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3260,Z7691,Z3260,Z3260⟩⟩,⟨⟨Z885,Z4634,Z885,Z885⟩,⟨(R u4 Z1825 4),(R Z5751 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,Z6818,Z2648,Z2648⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3823,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,Z5320,Z1128,Z1128⟩,⟨Z2031,Z6058,Z2031,Z2031⟩,⟨(R u53 Z2820 53),Z7233,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4288,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,Z5499,Z1336,Z1336⟩,⟨(R u42 Z2245 42),(R Z6348 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2981 121),(R Z7500 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4498,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5657,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u46 Z2469 46),(R Z6566 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3325,Z7730,Z3325,Z3325⟩⟩,⟨⟨(R Z938 u23 23),Z4676,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1862 68),(R Z5816 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,(R Z6916 u64 64),Z2675,Z2675⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z944 87),Z4688,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u53 Z1874 53),Z5822,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2683,(R Z6945 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z180 1),Z3830,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1161 87),(R (R Z5329 u29 29) u93 93),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2038,Z6078,Z2038,Z2038⟩,⟨(R u117 Z2843 117),Z7243,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,(R Z4302 u124 124),Z436,Z436⟩,⟨Z1341,(R Z5506 u124 124),Z1341,Z1341⟩,⟨Z2267,Z6366,Z2267,Z2267⟩,⟨(R u57 Z3003 57),Z7517,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4512,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1612 32),(R Z5675 u107 107),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2488,Z6578,Z2488,Z2488⟩,⟨Z3352,(R Z7753 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R Z4728 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u46 Z1939 46),Z5845,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2721 53),(R Z7030 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3874,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,(R Z5394 u124 124),Z1182,Z1182⟩,⟨Z2067,Z6142,Z2067,Z2067⟩,⟨Z2895,(R Z7306 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),Z4364,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,(R (R Z5536 u29 29) u93 93),Z1381,Z1381⟩,⟨(R u46 (R u42 Z2349 42) 46),Z6430,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7617 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4548,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1700 65),Z5698,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6652 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3390,(R Z7816 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3727,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5107 u29 29) u93 93),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1981,(R Z5869 u124 124),Z1981,Z1981⟩,⟨(R u117 Z2752 117),Z7107,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4126,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),(R (R Z5419 u29 29) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),Z6214,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z7423,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4406 u29 29) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1405 32),(R (R Z5561 u29 29) u93 93),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2409,(R Z6492 u64 64),Z2409,Z2409⟩,⟨Z3231,Z7664,Z3231,Z3231⟩⟩,⟨⟨Z811,(R Z4614 u107 107),Z811,Z811⟩,⟨Z1787,(R Z5729 u124 124),Z1787,Z1787⟩,⟨Z2607,(R Z6712 u64 64),Z2607,Z2607⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,Z5171,Z1114,Z1114⟩,⟨Z2013,Z6006,Z2013,Z2013⟩,⟨(R u117 Z2785 117),(R Z7157 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4183,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1312,(R Z5479 u107 107),Z1312,Z1312⟩,⟨Z2194,Z6306,Z2194,Z2194⟩,⟨(R u57 Z2948 57),Z7450,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4472,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1518,(R (R Z5577 u29 29) u93 93),Z1518,Z1518⟩,⟨(R u79 Z2447 79),Z6537,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3298,Z7700,Z3298,Z3298⟩⟩,⟨⟨Z897,Z4644,Z897,Z897⟩,⟨(R u4 Z1834 4),(R Z5794 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R Z6855 u64 64),Z2661,Z2661⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z4692,Z958,Z958⟩,⟨(R u117 Z1903 117),Z5827,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2693,Z6976,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z206 65),Z3837,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1165 87),(R (R Z5334 u29 29) u93 93),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2046,(R Z6098 u64 64),Z2046,Z2046⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7256 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4312,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1355,(R (R (R Z5523 u29 29) u93 93) u107 107),Z1355,Z1355⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6382,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R u57 Z3013 57),(R Z7530 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4524,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1620 32),Z5682,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2498,Z6602,Z2498,Z2498⟩,⟨Z3359,(R Z7768 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R u68 Z1004 68),(R (R Z5074 u29 29) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,Z5855,Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z7041,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3879,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1200 32),Z5399,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2072,Z6162,Z2072,Z2072⟩,⟨Z2903,Z7343,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4380 u29 29) u93 93),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1388,(R (R Z5540 u29 29) u93 93),Z1388,Z1388⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6450,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7633,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4592 u107 107),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1735,Z5704,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6669 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,Z7824,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,(R (R (R Z5112 u29 29) u93 93) u124 124),Z1081,Z1081⟩,⟨Z1995,Z5958,Z1995,Z1995⟩,⟨(R u53 Z2756 53),Z7116,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4136 u29 29) u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R (R Z5424 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6234,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u121 Z2934 121),Z7429,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R (R (R Z4410 u29 29) u93 93) u124 124),Z599,Z599⟩,⟨Z1422,(R (R Z5565 u29 29) u93 93),Z1422,Z1422⟩,⟨Z2418,Z6498,Z2418,Z2418⟩,⟨(R Z3235 u64 64),(R Z7677 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4621,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),Z5737,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2611,Z6736,Z2611,Z2611⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3794,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,Z5186,Z1119,Z1119⟩,⟨Z2024,Z6030,Z2024,Z2024⟩,⟨(R u117 Z2789 117),Z7195,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,Z4256,Z387,Z387⟩,⟨Z1325,(R Z5485 u124 124),Z1325,Z1325⟩,⟨Z2202,Z6318,Z2202,Z2202⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7469,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4484,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1546 78),(R (R (R Z5581 u29 29) u93 93) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u46 Z2456 46),Z6546,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R Z3314 u96 96),Z7713,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z908,Z4656,Z908,Z908⟩,⟨(R u68 Z1848 68),(R Z5802 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R Z6873 u64 64),Z2666,Z2666⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z4704,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),(R Z5835 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2704,(R Z6991 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z218 65),Z3859,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1174 87),(R (R Z5338 u29 29) u93 93),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2056,Z6110,Z2056,Z2056⟩,⟨(R Z2880 u64 64),(R Z7277 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4336 u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1366,(R (R Z5527 u29 29) u93 93),Z1366,Z1366⟩,⟨(R u46 Z2299 46),Z6402,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3038 121),(R Z7566 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4532,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5687,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2502 u110 110),Z6622,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3376,Z7797,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5085 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,(R Z5860 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z7070,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3883,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1212 87),Z5407,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2078,Z6182,Z2078,Z2078⟩,⟨Z2907,(R Z7382 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4392 u29 29) u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1392,(R (R (R Z5553 u29 29) u93 93) u107 107),Z1392,Z1392⟩,⟨(R u46 Z2362 46),Z6458,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3197,Z7640,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z757 79),(R Z4599 u107 107),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1762 u106 106),(R Z5718 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2582,(R Z6685 u64 64),Z2582,Z2582⟩,⟨Z3424,(R Z7832 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1093,Z5136,Z1093,Z1093⟩,⟨Z2003,Z5974,Z2003,Z2003⟩,⟨(R u53 Z2760 53),Z7123,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4160,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1290,(R (R (R Z5428 u29 29) u93 93) u124 124),Z1290,Z1290⟩,⟨(R u42 Z2145 42),Z6253,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2938 121),Z7435,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u29 29),(R (R Z4414 u29 29) u93 93),(R (R (R Z623 u14 14) u15 15) u29 29),(R (R (R Z623 u14 14) u15 15) u29 29)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5569 u29 29) u93 93) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2430,Z6514,Z2430,Z2430⟩,⟨Z3247,(R Z7686 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z859,Z4626,Z859,Z859⟩,⟨(R Z1817 u107 107),Z5742,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2635,Z6787,Z2635,Z2635⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3800,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,Z5192,Z1125,Z1125⟩,⟨Z2028,Z6046,Z2028,Z2028⟩,⟨(R u53 Z2809 53),Z7217,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4272,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,Z5494,Z1331,Z1331⟩,⟨Z2213,Z6338,Z2213,Z2213⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7482 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4492,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R (R (R Z5585 u29 29) u93 93) u124 124),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2463,Z6561,Z2463,Z2463⟩,⟨Z3318,(R Z7722 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z915,Z4670,Z915,Z915⟩,⟨(R u68 Z1857 68),(R Z5810 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,Z6902,Z2672,Z2672⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z4718,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1919,Z5839,Z1919,Z1919⟩,⟨Z2715,(R Z7021 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R Z249 u14 14),Z3864,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1178 87),Z5362,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2061,Z6126,Z2061,Z2061⟩,⟨(R Z2885 u64 64),Z7285,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z525 79),Z4354,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1373,(R (R Z5531 u29 29) u93 93),Z1373,Z1373⟩,⟨(R Z2344 u110 110),Z6414,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3074 u64 64),Z7578,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4540,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1689 65),Z5694,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u110 110),Z6642,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3384,(R Z7807 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3718,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z5101,Z1023,Z1023⟩,⟨(R Z1974 u110 110),Z5865,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2745 117),(R Z7081 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3914,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1224,(R Z5412 u124 124),Z1224,Z1224⟩,⟨Z2082,Z6194,Z2082,Z2082⟩,⟨Z2911,(R Z7397 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4400 u29 29) u93 93),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1396,(R (R (R Z5557 u29 29) u93 93) u107 107),Z1396,Z1396⟩,⟨Z2403,Z6474,Z2403,Z2403⟩,⟨(R Z3207 u110 110),Z7647,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4608 u107 107),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1770,(R Z5723 u107 107),Z1770,Z1770⟩,⟨Z2600,Z6702,Z2600,Z2600⟩,⟨Z3430,(R Z7841 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1102,(R (R Z5162 u107 107) u124 124),Z1102,Z1102⟩,⟨Z2008,Z5989,Z2008,Z2008⟩,⟨(R u117 Z2781 117),(R Z7136 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4176,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,(R Z5473 u107 107),Z1302,Z1302⟩,⟨(R u46 (R u42 Z2153 42) 46),Z6286,(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨(R u121 Z2944 121),Z7441,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4418 u29 29) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1500,(R (R Z5573 u29 29) u93 93),Z1500,Z1500⟩,⟨(R u79 Z2437 79),(R Z6530 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3261,Z7692,Z3261,Z3261⟩⟩,⟨⟨Z887,Z4636,Z887,Z887⟩,⟨(R u4 Z1827 4),Z5752,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z6824,Z2649,Z2649⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3826,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1156 87),Z5322,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2032,Z6061,Z2032,Z2032⟩,⟨(R u117 Z2833 117),(R Z7237 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4294,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z5500 u124 124),Z1337,Z1337⟩,⟨Z2248,Z6350,Z2248,Z2248⟩,⟨Z2999,Z7501,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4500,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1607 32),Z5658,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2472,(R Z6567 u64 64),Z2472,Z2472⟩,⟨Z3331,(R Z7731 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z940 u23 23),Z4678,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1863 68),Z5817,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,(R Z6931 u64 64),Z2677,Z2677⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z948 87),Z4689,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u53 Z1879 53),Z5823,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2684,(R Z6958 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z186 1),Z3832,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1162 87),(R (R (R Z5331 u29 29) u93 93) u107 107),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2040,Z6082,Z2040,Z2040⟩,⟨(R u117 Z2844 117),Z7245,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,(R Z4303 u124 124),Z440,Z440⟩,⟨Z1346,(R Z5507 u124 124),Z1346,Z1346⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6370,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨(R u57 Z3010 57),Z7520,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4518 u107 107),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1614 32),(R (R Z5677 u107 107) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2489,Z6582,Z2489,Z2489⟩,⟨Z3353,(R Z7758 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z4730,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u46 Z1942 46),(R Z5851 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2725 53),(R Z7035 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3875,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u32 Z1196 32),Z5396,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2068,Z6146,Z2068,Z2068⟩,⟨Z2899,Z7332,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z551 4),Z4368,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1384,(R (R Z5537 u29 29) u93 93),Z1384,Z1384⟩,⟨(R u46 Z2350 46),Z6442,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7620,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4550,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1703 65),(R Z5699 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6654,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,Z7820,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3729,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5108 u29 29) u93 93),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1982,(R Z5872 u124 124),Z1982,Z1982⟩,⟨Z2753,Z7110,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),Z4128,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1256 u29 29),(R (R Z5420 u29 29) u93 93),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u121 Z2126 121),Z6222,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z7424,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4407 u29 29) u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1407 32),(R (R Z5562 u29 29) u93 93),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2412,Z6493,Z2412,Z2412⟩,⟨(R Z3232 u64 64),(R Z7666 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4616 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5730,Z1788,Z1788⟩,⟨Z2608,Z6716,Z2608,Z2608⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,Z5176,Z1115,Z1115⟩,⟨Z2014,Z6010,Z2014,Z2014⟩,⟨(R u117 Z2786 117),Z7165,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4184,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1316,(R Z5480 u107 107),Z1316,Z1316⟩,⟨Z2195,Z6309,Z2195,Z2195⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7452 u64 64),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4478 u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1543 78),(R (R (R Z5578 u29 29) u93 93) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2448 u107 107),Z6538,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3304,(R Z7704 u64 64),Z3304,Z3304⟩⟩,⟨⟨Z899,Z4646,Z899,Z899⟩,⟨(R u4 Z1836 4),(R Z5795 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,Z6860,Z2662,Z2662⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z961 87),Z4694,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1905 117),(R Z5829 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2695,(R Z6981 u64 64),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z207 65),Z3841,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1167 87),(R (R Z5335 u29 29) u93 93),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2052,(R Z6100 u64 64),Z2052,Z2052⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7264 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4314 u29 29) u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1358,(R (R Z5524 u29 29) u93 93),Z1358,Z1358⟩,⟨(R (R Z2293 u107 107) u124 124),Z6390,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R u57 Z3014 57),(R Z7551 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4526,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1623 32),(R Z5684 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2499,Z6606,Z2499,Z2499⟩,⟨Z3372,(R Z7781 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z5076,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1957,Z5856,Z1957,Z1957⟩,⟨(R u53 Z2736 53),Z7042,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3880,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u32 Z1202 32),Z5403,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2073,(R Z6166 u64 64),Z2073,Z2073⟩,⟨Z2904,(R Z7352 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4386 u29 29) u93 93) u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1389,(R (R Z5541 u29 29) u93 93),Z1389,Z1389⟩,⟨(R u46 Z2356 46),Z6451,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7634,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4594 u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1744,(R Z5706 u124 124),Z1744,Z1744⟩,⟨Z2560,(R Z6670 u64 64),Z2560,Z2560⟩,⟨Z3418,Z7825,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R (R Z5113 u29 29) u93 93),Z1087,Z1087⟩,⟨Z1998,Z5962,Z1998,Z1998⟩,⟨(R u53 Z2757 53),(R Z7117 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4148,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1276 121),(R (R Z5425 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2138 42),Z6238,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2935 121),Z7431,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z620 u14 14) u15 15) u29 29),(R (R (R Z4411 u29 29) u93 93) u124 124),(R (R (R Z620 u14 14) u15 15) u29 29),(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨Z1423,(R (R Z5566 u29 29) u93 93),Z1423,Z1423⟩,⟨(R Z2423 u15 15),Z6502,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3237,Z7679,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z843 65),Z4622,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z5738,Z1814,Z1814⟩,⟨Z2613,Z6745,Z2613,Z2613⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3795,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1121,Z5189,Z1121,Z1121⟩,⟨Z2025,Z6034,Z2025,Z2025⟩,⟨Z2806,Z7196,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4258 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,Z5486,Z1326,Z1326⟩,⟨Z2207,Z6322,Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R Z7473 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4486,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1548 u93 93) u96 96),(R (R Z5582 u29 29) u93 93),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R u46 Z2458 46),Z6549,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7715,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z911,Z4660,Z911,Z911⟩,⟨(R u68 Z1851 68),(R (R Z5804 u107 107) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,(R Z6877 u64 64),Z2667,Z2667⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z4706,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R Z5836 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2705,(R Z7000 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z225,Z3860,Z225,Z225⟩,⟨(R u87 Z1175 87),(R (R Z5339 u29 29) u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2057,Z6114,Z2057,Z2057⟩,⟨(R Z2881 u64 64),Z7278,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4346,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1369,(R (R Z5528 u29 29) u93 93),Z1369,Z1369⟩,⟨Z2321,Z6406,Z2321,Z2321⟩,⟨(R u121 Z3040 121),Z7567,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4534,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5691,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2503 u110 110),(R Z6626 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3378,Z7801,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z5087,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1971 u110 110),(R Z5861 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2741 117),Z7071,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3884,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u87 Z1215 87),Z5408,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2079,Z6186,Z2079,Z2079⟩,⟨Z2908,(R Z7387 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4394 u29 29) u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1393,(R (R (R Z5554 u29 29) u93 93) u107 107),Z1393,Z1393⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6462,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨Z3199,Z7641,Z3199,Z3199⟩⟩,⟨⟨Z758,(R Z4600 u107 107),Z758,Z758⟩,⟨(R Z1763 u106 106),(R Z5719 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,(R Z6686 u64 64),Z2585,Z2585⟩,⟨Z3425,Z7834,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3757,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1097,Z5137,Z1097,Z1097⟩,⟨Z2004,Z5978,Z2004,Z2004⟩,⟨(R u53 Z2761 53),(R Z7127 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4164,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,(R (R Z5429 u29 29) u93 93),Z1296,Z1296⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6262,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u121 Z2939 121),Z7437,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4415 u29 29) u93 93),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1444 u124 124),(R (R Z5570 u29 29) u93 93),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u79 Z2431 79),Z6515,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3258,(R Z7687 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z864,Z4630,Z864,Z864⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨Z2639,(R Z6792 u64 64),Z2639,Z2639⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,(R (R Z5313 u29 29) u93 93),Z1126,Z1126⟩,⟨Z2029,Z6050,Z2029,Z2029⟩,⟨(R u53 Z2817 53),(R Z7226 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4278 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1334,(R Z5496 u124 124),Z1334,Z1334⟩,⟨Z2242,Z6342,Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R Z7487 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4494,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u87 Z1597 87),(R (R Z5586 u29 29) u93 93),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u46 Z2465 46),Z6562,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3319,Z7724,Z3319,Z3319⟩⟩,⟨⟨Z916,Z4672,Z916,Z916⟩,⟨(R u68 Z1859 68),(R (R Z5814 u107 107) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,Z6906,Z2673,Z2673⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z4720,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z5841,Z1924,Z1924⟩,⟨(R Z2716 u124 124),Z7025,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3866,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1179 87),Z5365,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2062,Z6129,Z2062,Z2062⟩,⟨Z2890,(R Z7286 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u79 Z531 79),Z4356,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1375,(R (R (R Z5533 u29 29) u93 93) u107 107),Z1375,Z1375⟩,⟨(R Z2345 u110 110),Z6418,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3075 u64 64),Z7586,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4542 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1692 65),(R Z5695 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6646,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,Z7809,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z5103 u29 29) u93 93),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R Z1975 u110 110),(R Z5866 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2747 117),Z7084,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3950,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R Z1234 u96 96),Z5414,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z7404,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4402 u29 29) u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1398,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1398,Z1398⟩,⟨Z2404,Z6482,Z2404,Z2404⟩,⟨(R Z3208 u110 110),Z7649,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z4609 u107 107) u124 124),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1771,(R Z5724 u107 107),Z1771,Z1771⟩,⟨Z2601,(R Z6705 u64 64),Z2601,Z2601⟩,⟨Z3441,(R Z7842 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1103,(R Z5163 u107 107),Z1103,Z1103⟩,⟨Z2009,Z5990,Z2009,Z2009⟩,⟨(R u117 Z2782 117),Z7149,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4178 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R Z5474 u107 107),Z1305,Z1305⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6294,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z2945 121),(R Z7443 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4419 u29 29) u93 93),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1511 32),(R (R (R Z5574 u29 29) u93 93) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2441,(R Z6531 u64 64),Z2441,Z2441⟩,⟨Z3263,Z7694,Z3263,Z3263⟩⟩,⟨⟨Z888,(R Z4638 u124 124),Z888,Z888⟩,⟨(R u4 Z1828 4),(R Z5789 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,(R Z6828 u64 64),Z2658,Z2658⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3827,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1157 87),Z5323,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2033,Z6062,Z2033,Z2033⟩,⟨(R u117 Z2834 117),Z7238,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4296,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z5501,Z1338,Z1338⟩,⟨(R u42 Z2254 42),Z6358,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3000 57),Z7510,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4504 u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1608 32),Z5659,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2485,(R Z6568 u64 64),Z2485,Z2485⟩,⟨Z3337,(R Z7740 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z941,Z4680,Z941,Z941⟩,⟨(R u68 Z1864 68),Z5818,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z6934,Z2678,Z2678⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34515 ok34515)
