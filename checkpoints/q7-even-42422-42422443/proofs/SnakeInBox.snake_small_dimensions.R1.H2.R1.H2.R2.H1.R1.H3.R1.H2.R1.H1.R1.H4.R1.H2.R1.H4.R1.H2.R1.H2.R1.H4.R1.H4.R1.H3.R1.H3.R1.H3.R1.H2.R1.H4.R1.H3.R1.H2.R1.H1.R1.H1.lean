import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s24496 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8926298140) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 119858981978166) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 1022438072027676698) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 7674638256163890004000) (lf 974931) (lf 974931))) (node (node (lf 1812062219) (lf 17046757502) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994319) (lf 138552156323916) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 1130512370469748792) (lf 14430134467) (lf 14430134467)) (lf 1121530463204868280)) (node (node (lf 12013707411) (lf 1135009369000722460) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 8265123247394833252438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499295962) (lf 6789095450437302304780) (lf 138553499295962) (lf 138553499295962)) (lf 3375389)) (node (node (lf 51129237069837) (lf 11543543852) (lf 51129237069837) (lf 51129237069837)) (node (lf 516129) (lf 1022398488803180558) (lf 516129) (lf 516129)) (node (lf 66527500755045) (lf 7969714097152671875092) (lf 66527500755045) (lf 66527500755045)) (lf 3359067))) (node (node (node (lf 1335435) (lf 1135002771930857479) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 8486511180285328752694) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 1130517866417356832) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056403) (lf 7305793446681575456800) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 1144037459715145824) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 13825245262) (lf 1450033) (lf 1450033)) (node (lf 16577650887) (lf 124809335242844) (lf 16577650887) (lf 16577650887)) (lf 2089087)) (node (node (lf 10256777027746147745798) (lf 15033171996) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104751532957909018) (lf 9150593986731289870426) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114521807) (lf 7010501415318493364236) (lf 17114521807) (lf 17114521807)) (lf 3440943)) (node (node (lf 1564833) (lf 9372080991117006307372) (lf 1564833) (lf 1564833)) (node (lf 55530505150531) (lf 1022435872199081998) (lf 55530505150531) (lf 55530505150531)) (node (lf 909355) (lf 972880883537870868) (lf 909355) (lf 909355)) (lf 3457383))) (node (node (node (lf 319495) (lf 1144014369970962486) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 119859250413626) (lf 3959791659) (lf 3959791659)) (node (lf 990906280989720716) (lf 1044959919126413348) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147447) (lf 990895283121127460) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 11543085084) (lf 11745222795) (lf 11745222795)) (node (lf 417811) (lf 9298194954321929224270) (lf 417811) (lf 417811)) (node (lf 1117015867454570648) (lf 1130517868967493702) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3162371)) (node (node (lf 3825410069) (lf 1035951066443415580) (lf 3825410069) (lf 3825410069)) (node (lf 12685099180) (lf 9372063005305799114848) (lf 12685099180) (lf 12685099180)) (node (lf 15101305049) (lf 8117540246923703418892) (lf 15101305049) (lf 15101305049)) (lf 3506491)) (node (node (lf 6509830169) (lf 117659421818926) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 1022425976996937748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 6493974574551758274586) (lf 7315693645) (lf 7315693645)) (lf 3449251))) (node (node (node (lf 1384583) (lf 1144026464464650316) (lf 1384583) (lf 1384583)) (node (lf 11068532857727317475340) (lf 9371954898024021098554) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 124807187660848) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 7969876242132420296752) (lf 2039929) (lf 2039929))) (node (node (lf 11879456911) (lf 837769590141796380) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 138553095848026) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 8117206980551277395980) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 1269787) (lf 9297942734051098345516) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 1022405085738827788) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859747) (lf 5903633724897170210836) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 6778331173) (lf 1144009971320258606) (lf 6778331173) (lf 6778331173)) (node (lf 7047094345) (lf 1130512368188047382) (lf 7047094345) (lf 7047094345)) (node (lf 16040911023) (lf 8117504225823265783834) (lf 16040911023) (lf 16040911023)) (lf 3244417)))) (node (node (node (node (lf 548875) (lf 136348502523932) (lf 548875) (lf 548875)) (node (lf 6715398561535624495238) (lf 136351656640566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 1130494776672829472) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 7231952427191074488352) (lf 679987) (lf 679987))) (node (node (lf 11476770955) (lf 1008926172224684122) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 9298140910026889052236) (lf 97318524510375) (lf 97318524510375)) (node (lf 981902380672499858) (lf 1022438074040942648) (lf 981902380672499858) (lf 981902380672499858)) (lf 1007707)) (node (node (lf 14161240211) (lf 981896874993221660) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 9150593984532266614870) (lf 8120639543) (lf 8120639543)) (node (lf 17114603739) (lf 7969687071156861091852) (lf 17114603739) (lf 17114603739)) (lf 3244321)) (node (node (lf 51129237020685) (lf 963864884968865836) (lf 51129237020685) (lf 51129237020685)) (node (lf 401441) (lf 1130491476929937422) (lf 401441) (lf 401441)) (node (lf 13282196222757233557544) (lf 7231862348601457147924) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3490139))) (node (node (node (lf 1597603) (lf 837769595174993974) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 1135007169977810998) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301387) (lf 1130524463487221792) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 7674737335355692335136) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 138547525812324) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 8265105228598277226574) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769431) (lf 1022431477373730878) (lf 66526963769431) (lf 66526963769431)) (lf 1148555360443678910)) (node (node (lf 14429659287) (lf 16912449564) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559987) (lf 1117012562409193562) (lf 105016045559987) (lf 105016045559987)) (node (lf 1144037465285902542) (lf 8117360102938608271372) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3375413)) (node (node (lf 1269903) (lf 9297978763947629002798) (lf 1269903) (lf 1269903)) (node (lf 112713432342723) (lf 1022399588717477908) (lf 112713432342723) (lf 112713432342723)) (node (lf 109412288176133264657432618) (lf 8117423157731438084116) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359083))) (node (node (node (lf 1368199) (lf 1008908577555300359) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 136351925076026) (lf 11611234467) (lf 11611234467)) (node (lf 12322920481182758551566) (lf 138001327112230) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7986798679) (lf 7010591501604692099110) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973581) (lf 1135001672419213340) (lf 1140973581) (lf 1140973581)) (node (lf 12282388627) (lf 9372081009808703979598) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1044959921408114758) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 5973155865) (lf 126450683117596) (lf 5973155865) (lf 5973155865)) (node (lf 16912982188) (lf 1144040757645852772) (lf 16912982188) (lf 16912982188)) (node (lf 15101272225) (lf 8117234003248553295886) (lf 15101272225) (lf 15101272225)) (lf 3522881)) (node (node (lf 15100813457) (lf 138550143057966) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 1044959918052671508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 7674566195271317061658) (lf 7315497005) (lf 7315497005)) (lf 3391869))) (node (node (node (lf 1384581) (lf 14630821978) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 9298276008120105762874) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448521) (lf 1022424879364341808) (lf 14027448521) (lf 14027448521)) (node (lf 66527500640313) (lf 855787295641944120) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14026940557) (lf 981884780365135900) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 136354475212896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 6493920523659648335884) (lf 68725718605901) (lf 68725718605901)) (lf 3260687)) (node (node (lf 14698111123) (lf 9297978762848117375020) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866543) (lf 1022413881831981068) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 6493947549655459119124) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178833)) (node (node (lf 94569074278532) (lf 9372062977818008420398) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 1022438071759241238) (lf 14564270279) (lf 14564270279)) (node (lf 16040927409) (lf 6789140497428692369440) (lf 16040927409) (lf 16040927409)) (lf 100064484048924)))) (node (node (node (node (lf 1138821) (lf 94566926286892) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8486466144289054965814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 124807187529760) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 8117396142730743578656) (lf 2007267) (lf 2007267))) (node (node (lf 11476885643) (lf 1144034161180262490) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 9371954907919625748556) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788998) (lf 138001461510206) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056411)) (node (node (lf 1946361877) (lf 1144026463994478620) (lf 1946361877) (lf 1946361877)) (node (lf 136901614297241) (lf 1117010363385938006) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843415) (lf 6789122472035066576908) (lf 1843415) (lf 1843415)) (lf 3260711)) (node (node (lf 10805797007) (lf 9150566939844758159404) (lf 10805797007) (lf 10805797007)) (node (lf 5570650179) (lf 1022413881966198798) (lf 5570650179) (lf 5570650179)) (node (lf 16712016073) (lf 6789194534027151147028) (lf 16712016073) (lf 16712016073)) (lf 3514795))) (node (node (node (lf 303109) (lf 981884783385329718) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 9372080996614564446262) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 124807187562532) (lf 121510062301381) (lf 121510062301381)) (node (lf 991349) (lf 8117504229121800667168) (lf 991349) (lf 991349))) (node (node (lf 918828891648401540) (lf 1135033558995271782) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702673) (lf 9298140911126400680014) (lf 11879702673) (lf 11879702673)) (node (lf 12691900407449987383320) (lf 1044959920871243838) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 8523817057)) (node (node (lf 14429905047) (lf 1135024762163740700) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 9372063002007264231514) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800609) (lf 936852085981970444) (lf 53332555800609) (lf 53332555800609)) (lf 3522869)) (node (node (lf 1564823) (lf 9297996778346138517550) (lf 1564823) (lf 1564823)) (node (lf 112163408068740) (lf 1022408384810631188) (lf 112163408068740) (lf 112163408068740)) (node (lf 1958059) (lf 8560280123490093989908) (lf 1958059) (lf 1958059)) (lf 3285391))) (node (node (node (lf 335889) (lf 1116994971095728186) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 9371909862027747311674) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 1022425978204897318) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130791) (lf 8117423167627042734118) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 927837185984806940) (lf 2214731789) (lf 2214731789)) (node (lf 3422855189) (lf 126458199326806) (lf 3422855189) (lf 3422855189)) (node (lf 104576584816600607743361050) (lf 1044959922079203408) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178761)) (node (node (lf 14563877015) (lf 1117019159478976540) (lf 14563877015) (lf 14563877015)) (node (lf 8523341883) (lf 9372081023002843512934) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 6493974567954688507918) (lf 123709890896033) (lf 123709890896033)) (lf 3260741)) (node (node (lf 11208532131) (lf 9371909855430677545006) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 1022407285433204758) (lf 4899528773) (lf 4899528773)) (node (lf 8523735119) (lf 8117360110635189665818) (lf 8523735119) (lf 8523735119)) (lf 3506557))) (node (node (node (lf 1646737) (lf 15033491552) (lf 1646737) (lf 1646737)) (node (lf 846773498580123812) (lf 8043708269816829296716) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206733) (lf 1130524464560963632) (lf 15101206733) (lf 15101206733)) (node (lf 136905641238713) (lf 7969930289725995352120) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7674638256168252850316) (lf 1135007169977434140) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015777091735) (lf 16643981412) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555702301) (lf 7674512144379207122956) (lf 53332555702301) (lf 53332555702301)) (lf 3277077)) (node (node (lf 120409073868947) (lf 112161729380396) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325175) (lf 1022421578413490188) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798918) (lf 7674539170375017906196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673)) (node (node (lf 56628003282983) (lf 9150422830154240180278) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012101) (lf 1022408385213284378) (lf 15638012101) (lf 15638012101)) (node (lf 15973810352) (lf 6494001599448057430048) (lf 15973810352) (lf 15973810352)) (lf 112159246352412)))) (node (node (node (node (lf 1138823) (lf 1008901982968873006) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 8265123229802647207990) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921925) (lf 1022424878290599968) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 972880884343177248) (lf 2023651) (lf 2023651))) (node (node (lf 42333143932939) (lf 1035951068658057312) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959783715651750) (lf 9372081008709192351820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577667287) (lf 124808529936464) (lf 16577667287) (lf 16577667287)) (lf 139105000128732)) (node (node (lf 10000416900) (lf 1135020364117164060) (lf 10000416900) (lf 10000416900)) (node (lf 1116994424628641944) (lf 9298276023513268551766) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 17114554583) (lf 7969714092754625363980) (lf 17114554583) (lf 17114554583)) (lf 3440941)) (node (node (lf 12819112087) (lf 1144008871808630828) (lf 12819112087) (lf 12819112087)) (node (lf 14161600707) (lf 138001326915598) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 7969822183543728963604) (lf 893027) (lf 893027)) (lf 3539301))) (node (node (node (lf 1351813) (lf 1035927978913873974) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 8265069188806141919290) (lf 15637815465) (lf 15637815465)) (node (lf 990906280989769924) (lf 1022424878559035428) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16980582645) (lf 7010510435711887654948) (lf 16980582645) (lf 16980582645))) (node (node (lf 9961593089371192508422) (lf 1144050653720461432) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 9371954909019137376334) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 1130522266879852612) (lf 136904298930377) (lf 136904298930377)) (lf 1024121)) (node (node (lf 2214797335) (lf 1117012562409111580) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150619963546) (lf 9150621011627589025888) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287299617) (lf 7674701295563557027852) (lf 53332287299617) (lf 53332287299617)) (lf 3359035)) (node (node (lf 2214830105) (lf 9298077843139431333934) (lf 2214830105) (lf 2214830105)) (node (lf 56630687899719) (lf 138001326964756) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056363) (lf 7969714098252183502870) (lf 2056363) (lf 2056363)) (lf 3424627))) (node (node (node (lf 79791760605869320014184452) (lf 13691297868) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 1008908577824047162) (lf 1417261) (lf 1417261)) (node (lf 8781587041621250719886) (lf 1022435873809694758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114783927) (lf 8560118009296671146032) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436088337) (lf 95664222879772) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460663029780) (lf 123159932829786) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 14832853147) (lf 5903597691702104670220) (lf 14832853147) (lf 14832853147)) (lf 3293449)) (node (node (lf 12416458905) (lf 1144050653250650140) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148527) (lf 1022395190134030348) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 8117315068041846112270) (lf 827491) (lf 827491)) (lf 3260743)) (node (node (lf 12013854883) (lf 9150593962542034059310) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 124807187447830) (lf 5436416069) (lf 5436416069)) (node (lf 2089199) (lf 936852086921494554) (lf 2089199) (lf 2089199)) (lf 3441023))) (node (node (node (lf 7379454317793767374980) (lf 16912523388) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 846773498580074636) (lf 123158993305676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8265082710607389065360) (lf 1022421581366280248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1121531563521933496) (lf 8117540274411494113342) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570207763) (lf 1008908577555300380) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 139653412798566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766861) (lf 5903633720499123699724) (lf 139103053766861) (lf 139103053766861)) (lf 3227927)) (node (node (lf 18143888236557) (lf 9371873825534146887724) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228325409) (lf 1022431474018287628) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394310) (lf 6789122476433113088020) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211609)) (node (node (lf 88858040197222780681601030) (lf 9298077847537477845046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 138001327013914) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 7969741125347505913888) (lf 958563) (lf 958563)) (lf 1105948))))) (node (node (node (node (node (lf 155653) (lf 9060515868) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 123157516910646) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893214411) (lf 1044959918455324698) (lf 13893214411) (lf 13893214411)) (node (lf 974899) (lf 8117360113933724549152) (lf 974899) (lf 974899))) (node (node (lf 5033287691) (lf 1035945571099918422) (lf 5033287691) (lf 5033287691)) (node (lf 34637770711055) (lf 139651667968076) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1022431476971077688) (lf 14430134419) (lf 14430134419)) (lf 2056315)) (node (node (lf 14161191059) (lf 1144016568389681180) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9298140915524447191126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520908) (lf 846761401736445964) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3391773)) (node (node (lf 18143888187405) (lf 126455380754476) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825606689) (lf 1022399588314824718) (lf 3825606689) (lf 3825606689)) (node (lf 57731273498697) (lf 8117288049742616723476) (lf 57731273498697) (lf 57731273498697)) (lf 3391835))) (node (node (node (lf 1597579) (lf 1135002772669693998) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 9298167919530025418806) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 1022435873407041568) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056371) (lf 7674728328156437577760) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 126452763508836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 136353267253326) (lf 3288719405) (lf 3288719405)) (node (lf 16577650839) (lf 127558584074344) (lf 16577650839) (lf 16577650839)) (lf 14093884496544902529086)) (node (node (lf 84023517546404981246148614) (lf 819228) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104751532957843482) (lf 9298167939321234718810) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1761487) (lf 6789149493632830849036) (lf 1761487) (lf 1761487)) (lf 3457327)) (node (node (lf 12819062935) (lf 6863008546213539004462) (lf 12819062935) (lf 12819062935)) (node (lf 11953832472922519257092) (lf 1130522263255973902) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811083) (lf 990895282047385620) (lf 811083) (lf 811083)) (lf 3539303))) (node (node (node (lf 581639) (lf 12483338298) (lf 581639) (lf 581639)) (node (lf 3154468899) (lf 123157785346106) (lf 3154468899) (lf 3154468899)) (node (lf 1695823) (lf 1022413883576811558) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 8117423166527531106340) (lf 8523800679) (lf 8523800679))) (node (node (lf 13892968591) (lf 963864884028997660) (lf 13892968591) (lf 13892968591)) (node (lf 3959873587) (lf 9371981930616901648462) (lf 3959873587) (lf 3959873587)) (node (lf 1117012018962432152) (lf 1022435875957178438) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3195139)) (node (node (lf 5972893717) (lf 1117015860944044060) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198956) (lf 9372081019704308629600) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101305041) (lf 8560280119092047478796) (lf 15101305041) (lf 15101305041)) (lf 3522875)) (node (node (lf 6509830161) (lf 119858445107246) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 1130517865612050452) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693613) (lf 6789122479731647971354) (lf 7315693613) (lf 7315693613)) (lf 3187075))) (node (node (node (lf 1646727) (lf 1008919575289135182) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 1116994970223149114) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632368042000) (lf 138001327194160) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121032793) (lf 8117450194722365145136) (lf 8121032793) (lf 8121032793))) (node (node (lf 14026940559) (lf 927841584031383580) (lf 14026940559) (lf 14026940559)) (node (lf 30239992635415) (lf 139652607492186) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817037) (lf 5682263784414951669772) (lf 53332555817037) (lf 53332555817037)) (lf 3162383)) (node (node (lf 50031738724379) (lf 9371729710346070769708) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 1130491476795719692) (lf 12819325111) (lf 12819325111)) (node (lf 59930430971941) (lf 7969669061156398088212) (lf 59930430971941) (lf 59930430971941)) (lf 3440975)) (node (node (lf 6778363941) (lf 9298194936729743179822) (lf 6778363941) (lf 6778363941)) (node (lf 7047159881) (lf 1022431474689376278) (lf 7047159881) (lf 7047159881)) (node (lf 17114718383) (lf 8117540254620284813338) (lf 17114718383) (lf 17114718383)) (lf 139647037456389)))) (node (node (node (node (lf 286739) (lf 138547525812252) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 138550679928886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 1022413883174158368) (lf 13893198019) (lf 13893198019)) (node (lf 111830139851395718072385586) (lf 7305739403486046912544) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624254603) (lf 1008926172358901850) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 9371927886321861476428) (lf 105015240155307) (lf 105015240155307)) (node (lf 1761367) (lf 1130524465097834552) (lf 1761367) (lf 1761367)) (lf 1007675)) (node (node (lf 7748434236364146507923) (lf 112156897542172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466985) (lf 9298167937122211463254) (lf 466985) (lf 466985)) (node (lf 1843419) (lf 8117261023746805940236) (lf 1843419) (lf 1843419)) (lf 3522851)) (node (node (lf 10478164982626875818004) (lf 9150548925446248644652) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441185969377509408) (lf 1022407284896333838) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 16712016103) (lf 8117306064141126238228) (lf 16712016103) (lf 16712016103)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 927841587856785462) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1144014369366769718) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 1044959918857977888) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056518695862450) (lf 7969885240535582031904) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774698310208405636) (lf 139646903238756) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524526761) (lf 9298122896727891165262) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691792317210438467608) (lf 1130517868430622782) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 8523849849)) (node (node (lf 12282159251) (lf 17046683676) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559979) (lf 1135026961187111002) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 7010591487311040937996) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 1564827) (lf 9371765740242601426990) (lf 1564827) (lf 1564827)) (node (lf 918844288368394372) (lf 1022401787740766228) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958115) (lf 7969930269934786052116) (lf 1958115) (lf 1958115)) (lf 3391851))) (node (node (node (lf 1630343) (lf 1008908580172857402) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 138550948364346) (lf 12550774955) (lf 12550774955)) (node (lf 12322920480632667160590) (lf 1022421580158320678) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986798647) (lf 7231952430489609371686) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731791) (lf 1144008871808172060) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 119861129461846) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388745191374922) (lf 1022435876628267088) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3514795)) (node (node (lf 10268893333) (lf 136347495727132) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 1144050653250650212) (lf 1564735) (lf 1564735)) (node (lf 15101206689) (lf 5903633721598635327502) (lf 15101206689) (lf 15101206689)) (lf 3547567)) (node (node (lf 123156108083344) (lf 139649654702126) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466157489772093574) (lf 1022401787874983958) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735143) (lf 7969714100451206758426) (lf 8523735143) (lf 8523735143)) (lf 3416479))) (node (node (node (lf 1646725) (lf 15033171973) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 9372062984415078187066) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 1022431476434206768) (lf 15101206735) (lf 15101206735)) (node (lf 136905775456473) (lf 990895284463304760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879587985) (lf 1008906378532012060) (lf 11879587985) (lf 11879587985)) (node (lf 93696104703966975552176150) (lf 138553498501216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 51133398229021) (lf 6789068428839538032652) (lf 51133398229021) (lf 51133398229021)) (lf 3293455)) (node (node (lf 12550627467) (lf 9371765739143089799212) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 1022418279878557708) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 6789095454835348815892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211601)) (node (node (lf 94569275629700) (lf 9372080992216517935150) (lf 94569275629700) (lf 94569275629700)) (node (lf 15638012103) (lf 1044959918186889238) (lf 15638012103) (lf 15638012103)) (node (lf 16040730801) (lf 7010501426313609642016) (lf 16040730801) (lf 16040730801)) (lf 102263507337244)))) (node (node (node (node (lf 1204357) (lf 1144008872278605868) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 9150548930943806783542) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 138001327063072) (lf 14698504331) (lf 14698504331)) (node (lf 2007251) (lf 8560118000500578123808) (lf 2007251) (lf 2007251))) (node (node (lf 13624369291) (lf 123154228609120) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 1144026463994675276) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419007622332438) (lf 124807724630084) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2056379)) (node (node (lf 10182728842672787832836) (lf 13825064988) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717040758936) (lf 1144031961552814166) (lf 101717040758936) (lf 101717040758936)) (node (lf 1843407) (lf 846764700271378444) (lf 1843407) (lf 1843407)) (lf 3309863)) (node (node (lf 12819112091) (lf 9298140892434703007788) (lf 12819112091) (lf 12819112091)) (node (lf 13356277955) (lf 1022418280012775438) (lf 13356277955) (lf 13356277955)) (node (lf 16712016041) (lf 7674638249566820237332) (lf 16712016041) (lf 16712016041)) (lf 3375461))) (node (node (node (lf 565253) (lf 1008906381015384118) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 112162668904506) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 138001327095844) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566565) (lf 8117540257918819696672) (lf 8389566565) (lf 8389566565))) (node (node (lf 1171471) (lf 1144040758115811430) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 8486511193479468286030) (lf 11879686313) (lf 11879686313)) (node (lf 136904298930391) (lf 1022425980218163268) (lf 136904298930391) (lf 136904298930391)) (lf 1040505)) (node (node (lf 7896026202252887867526) (lf 1144031961552699420) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399583387) (lf 9372081016405773746266) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555735073) (lf 972880883000999948) (lf 53332555735073) (lf 53332555735073)) (lf 3424567)) (node (node (lf 1564815) (lf 9371783754641110941742) (lf 1564815) (lf 1564815)) (node (lf 112163609419908) (lf 1022413882368851988) (lf 112163609419908) (lf 112163609419908)) (node (lf 1859787) (lf 5903651740395191353366) (lf 1859787) (lf 1859787)) (lf 3482023))) (node (node (node (lf 598033) (lf 1135009369739460666) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 8265123232001670463546) (lf 11745452171) (lf 11745452171)) (node (lf 14027448463) (lf 1130512369261789222) (lf 14027448463) (lf 14027448463)) (node (lf 16712130775) (lf 846777896827027504) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 11677319196) (lf 3288473613) (lf 3288473613)) (node (lf 3825508373) (lf 136353804124246) (lf 3825508373) (lf 3825508373)) (node (lf 12765696388194831515674) (lf 1022438076188426328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211529)) (node (node (lf 10805780629) (lf 1135033558256893980) (lf 10805780629) (lf 10805780629)) (node (lf 4228309039) (lf 9372081032898448162936) (lf 4228309039) (lf 4228309039)) (node (lf 123709622460577) (lf 7674566188674247294990) (lf 123709622460577) (lf 123709622460577)) (lf 3342661)) (node (node (lf 11476967587) (lf 8265123225404600696878) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 1022408384944848918) (lf 5436416071) (lf 5436416071)) (node (lf 8523735087) (lf 7010591495007622332442) (lf 8523735087) (lf 8523735087)) (lf 3359103))) (node (node (node (lf 1384601) (lf 1089636) (lf 1384601) (lf 1384601)) (node (lf 792728653582860428) (lf 9298086866831360507980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432081) (lf 1044959919931719728) (lf 14027432081) (lf 14027432081)) (node (lf 136905641107641) (lf 990896384243367998) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1204243) (lf 1144014369366392860) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 16912449636) (lf 135802505339063) (lf 135802505339063)) (node (lf 68725987057693) (lf 7969660049559096819724) (lf 68725987057693) (lf 68725987057693)) (lf 3326229)) (node (node (lf 120409073868939) (lf 9298077842039919706156) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325167) (lf 1130507969470382092) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 7969687075554907602964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424599)) (node (node (lf 56628540153895) (lf 9297996782744185028662) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335817) (lf 1022413882771505178) (lf 14564335817) (lf 14564335817)) (node (lf 130857454665904) (lf 6789149504627947126816) (lf 130857454665904) (lf 130857454665904)) (lf 113258757996572)))) (node (node (node (node (lf 1204359) (lf 1008901983103090734) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 9150566945342316298294) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 1130511269347491872) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 990895282852692000) (lf 2023635) (lf 2023635))) (node (node (lf 42333143965709) (lf 1135030260326170720) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 117661569302606) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384919) (lf 138002669469776) (lf 14564384919) (lf 14564384919)) (lf 139105000128700)) (node (node (lf 10201768068) (lf 1144027563506122780) (lf 10201768068) (lf 10201768068)) (node (lf 136351858360472) (lf 9372062999808240975958) (lf 136351858360472) (lf 136351858360472)) (node (lf 1794263) (lf 8117288045344570212364) (lf 1794263) (lf 1794263)) (lf 3457325)) (node (node (lf 1319063) (lf 9150620983040286703660) (lf 1319063) (lf 1319063)) (node (lf 14161633475) (lf 1022424877082640398) (lf 14161633475) (lf 14161633475)) (node (lf 893003) (lf 8117396136133673811988) (lf 893003) (lf 893003)) (lf 3359079))) (node (node (node (lf 1613957) (lf 1116992772072472630) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 9298086856935755857978) (lf 15637881001) (lf 15637881001)) (node (lf 936861435992506508) (lf 1022425978070679588) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 8560036937906308562980) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723237347941498886) (lf 1144052852743716988) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 450611) (lf 1117005965339426894) (lf 450611) (lf 450611)) (node (lf 136904298930329) (lf 1022438074846249028) (lf 136904298930329) (lf 136904298930329)) (lf 1024097)) (node (node (lf 3825410071) (lf 1135026961187029020) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 9298194964217533874272) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288929) (lf 7969849200743446724620) (lf 6510288929) (lf 6510288929)) (lf 3391803)) (node (node (lf 2214830097) (lf 113261375242286) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 1022421578950361108) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 8117288050842128351254) (lf 1663147) (lf 1663147)) (lf 3506547))) (node (node (node (lf 1106053) (lf 13691314252) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 8486511182484352008250) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1022438072832983078) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 990895283926433840) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436219409) (lf 1035923578652311580) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460260261908) (lf 14630551642) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 14698569883) (lf 6493893502061884063756) (lf 14698569883) (lf 14698569883)) (lf 3326217)) (node (node (lf 14563942553) (lf 1144052852273938460) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 1022398488668962828) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 7674638246268285353998) (lf 843875) (lf 843875)) (lf 3293511)) (node (node (lf 8338730055520019054755) (lf 9298167915131978907694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 138001326981142) (lf 5973286981) (lf 5973286981)) (node (lf 1958095) (lf 972880883940524058) (lf 1958095) (lf 1958095)) (lf 3473791))) (node (node (node (lf 1138699) (lf 17046683653) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 13691027532) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1022424879901212728) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 8560280146579838173246) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127763) (lf 102261292744732) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 138555109113976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218701) (lf 8117243009348296425484) (lf 139103322218701) (lf 139103322218701)) (lf 3277079)) (node (node (lf 51129505521691) (lf 117659287601196) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 1022435872064864268) (lf 516153) (lf 516153)) (node (lf 9076870068535266394278) (lf 846764700808249364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993)) (node (node (lf 88859811084653856798556166) (lf 9298086854736732602422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 1022421579353014298) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 8117315077937450762272) (lf 958547) (lf 958547)) (lf 117656804573212))))) (node (node (node (node (node (lf 155659) (lf 126452763508764) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 12214632502) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 1022407286104293408) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 846777895753285664) (lf 811091) (lf 811091))) (node (node (lf 9597722763) (lf 1135024762902249558) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 9298122895628379537484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 1130517868027969592) (lf 14698569923) (lf 14698569923)) (lf 1024123)) (node (node (lf 10403111059) (lf 927853678659469340) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1008923970986836054) (lf 1515577) (lf 1515577)) (node (lf 138553297944780) (lf 7010456379322219577356) (lf 138553297944780) (lf 138553297944780)) (lf 3522845)) (node (node (lf 51129505521685) (lf 136350985551916) (lf 51129505521685) (lf 51129505521685)) (node (lf 466993) (lf 1130485979371716622) (lf 466993) (lf 466993)) (node (lf 57731273498665) (lf 8560009907512451268628) (lf 57731273498665) (lf 57731273498665)) (lf 3440987))) (node (node (node (lf 1335443) (lf 1144009971790233646) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9371954895824997842998) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947084) (lf 1130522264463933472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859795) (lf 7969876233336327274528) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098436) (lf 126452897726564) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288719401) (lf 138552290541646) (lf 3288719401) (lf 3288719401)) (node (lf 9076770979996205891734) (lf 1022424880303865918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783935)) (node (node (lf 10256777044238889312262) (lf 15435874332) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11585104749883086422042) (lf 9371954915616207143002) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2089175) (lf 8117315066942334484492) (lf 2089175) (lf 2089175)) (lf 3211569)) (node (node (lf 1269911) (lf 100067235512366) (lf 1269911) (lf 1269911)) (node (lf 11953940559313576148996) (lf 1022438071222370318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811051) (lf 7674701299961603538964) (lf 811051) (lf 811051)) (lf 3211625))) (node (node (node (lf 1171591) (lf 1008908577555300357) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 12483067962) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1022418281623388198) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800663) (lf 8117360117232259432486) (lf 8523800663) (lf 8523800663))) (node (node (lf 7600842263877932630150) (lf 981879282806915100) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 9298276019115222040654) (lf 12550856883) (lf 12550856883)) (node (lf 9150593986187843141784) (lf 1130522267014070342) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3260675)) (node (node (lf 3825475609) (lf 1135030259721961500) (lf 3825475609) (lf 3825475609)) (node (lf 16912982202) (lf 1117019159478976612) (lf 16912982202) (lf 16912982202)) (node (lf 15101304993) (lf 5903624714399380570126) (lf 15101304993) (lf 15101304993)) (lf 3350935)) (node (node (lf 10625756950164750401552) (lf 123156980039726) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7896134315035445444742) (lf 1022435872601735188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 846764701210902554) (lf 8389501005) (lf 8389501005)) (lf 3219847))) (node (node (node (lf 1187973) (lf 1135020364855738446) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 1135009369001066554) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448525) (lf 1022421580829409328) (lf 14027448525) (lf 14027448525)) (node (lf 8121032761) (lf 7969930285327948841008) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805715085) (lf 12214255644) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 15033204832) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725987057755) (lf 5903624713299868942348) (lf 68725987057755) (lf 68725987057755)) (lf 3211535)) (node (node (lf 50031738707979) (lf 100067101294636) (lf 50031738707979) (lf 50031738707979)) (node (lf 140200551866551) (lf 1022407284762116108) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 8117243013746342936596) (lf 57731139018789) (lf 57731139018789)) (lf 3457359)) (node (node (lf 774711505958748292) (lf 9371981913024715604014) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512069) (lf 1130517865746268182) (lf 13490512069) (lf 13490512069)) (node (lf 16040714415) (lf 6125057710773940551712) (lf 16040714415) (lf 16040714415)) (lf 95666437472284)))) (node (node (node (node (lf 548883) (lf 139646903238684) (lf 548883) (lf 548883)) (node (lf 8486322021408760414342) (lf 139650191573046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 1022418281220735008) (lf 14698537163) (lf 14698537163)) (node (lf 2023669) (lf 7674674284960909033504) (lf 2023669) (lf 2023669))) (node (node (lf 10403045515) (lf 1117012563415990362) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 8486511192379956658252) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106587159) (lf 1044959920468590648) (lf 48934106587159) (lf 48934106587159)) (lf 2072827)) (node (node (lf 1220629) (lf 1117004865827602460) (lf 1220629) (lf 1220629)) (node (lf 991289) (lf 9371954913417183887446) (lf 991289) (lf 991289)) (node (lf 15101255887) (lf 6051252709085342334988) (lf 15101255887) (lf 15101255887)) (lf 3211559)) (node (node (lf 10478164982626875817996) (lf 9298122878036193493036) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4765294659) (lf 1022408384407977998) (lf 4765294659) (lf 4765294659)) (node (lf 15638257865) (lf 6789149498030877360148) (lf 15638257865) (lf 15638257865)) (lf 3318163))) (node (node (node (lf 106501) (lf 12214902838) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 9150620988537844842550) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849541) (lf 1022408385884373028) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 8117459193125526880288) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 139647037456484) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524526737) (lf 9371909873022863589454) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691900403601495359512) (lf 1022435875420307518) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8523849825)) (node (node (lf 14429642899) (lf 1008923970718318620) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 9298194960918998990938) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555800657) (lf 8117396131735627300876) (lf 53332555800657) (lf 53332555800657)) (lf 3424565)) (node (node (lf 12819030159) (lf 102266258800686) (lf 12819030159) (lf 12819030159)) (node (lf 918844288368394372) (lf 1022405086275698708) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056431) (lf 8117504222524730900500) (lf 2056431) (lf 2056431)) (lf 3457387))) (node (node (node (lf 139271) (lf 102263507681338) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 139650460008506) (lf 11611234443) (lf 11611234443)) (node (lf 14027448523) (lf 1130507971215212582) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 8560118003799113007142) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473615) (lf 819750793317302300) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 123159664394326) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374874) (lf 1130522267685158992) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3547567)) (node (node (lf 10805780631) (lf 138546787418140) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 1144052852273938532) (lf 4228341815) (lf 4228341815)) (node (lf 123709890961617) (lf 6124994650483552600078) (lf 123709890961617) (lf 123709890961617)) (lf 3195205)) (node (node (lf 2617548835) (lf 8265105211006091182126) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 1022405086409916438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927759) (lf 8117288053041151606810) (lf 7449927759) (lf 7449927759)) (lf 3441021))) (node (node (node (lf 1253521) (lf 15033475168) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 9372080998813587701818) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448465) (lf 1022435874480783408) (lf 14027448465) (lf 14027448465)) (node (lf 136905775456441) (lf 7969849224932702535736) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027071633) (lf 100062269456412) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 139653010145376) (lf 105015777091763) (lf 105015777091763)) (node (lf 68725718605853) (lf 846758103201513484) (lf 68725718605853) (lf 68725718605853)) (lf 3326223)) (node (node (lf 14698111115) (lf 9297996777246626889772) (lf 14698111115) (lf 14698111115)) (node (lf 12819292335) (lf 1130504670935449612) (lf 12819292335) (lf 12819292335)) (node (lf 65427989127207) (lf 846761402273316884) (lf 65427989127207) (lf 65427989127207)) (lf 3244369)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1022405086678351898) (lf 14027399365) (lf 14027399365)) (node (lf 15638077617) (lf 7674584212968361459744) (lf 15638077617) (lf 15638077617)) (lf 102263641554972)))) (node (node (node (node (lf 1335429) (lf 1144008872412823596) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 9298122883533751631926) (lf 2751782949) (lf 2751782949)) (node (lf 8043708269824413548682) (lf 1022421579755667488) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 855787294031331360) (lf 2007219) (lf 2007219))) (node (node (lf 7453250302387237781643) (lf 123154362826848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 9298194953222417596492) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564384979) (lf 124807858847814) (lf 14564384979) (lf 14564384979)) (lf 14020088513050675347548)) (node (node (lf 83572884127876) (lf 1008919572671741980) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858475176) (lf 9298194958719975735382) (lf 136351858475176) (lf 136351858475176)) (node (lf 2089185) (lf 7010483400919983849484) (lf 2089185) (lf 2089185)) (lf 3457321)) (node (node (lf 1319067) (lf 9298167914032467279916) (lf 1319067) (lf 1319067)) (node (lf 14161584323) (lf 1130504671069667342) (lf 14161584323) (lf 14161584323)) (node (lf 1117020816129196200) (lf 8117360107336654782484) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3424613))) (node (node (node (lf 1155205) (lf 1008906381149601846) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 8265060181606887161914) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 1022421580024102948) (lf 121510062301325) (lf 121510062301325)) (node (lf 1024117) (lf 8560280130087163756576) (lf 1024117) (lf 1024117))) (node (node (lf 43433863553039) (lf 1144040758250029158) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 9150593980134220103758) (lf 11879686289) (lf 11879686289)) (node (lf 136903762043081) (lf 1022431477776384068) (lf 136903762043081) (lf 136903762043081)) (lf 1040481)) (node (node (lf 1253401) (lf 1008926169741606940) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 1135030259721994336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321697) (lf 990895281510514700) (lf 6510321697) (lf 6510321697)) (lf 3473719)) (node (node (lf 855771900466610318) (lf 112161863598126) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1630279) (lf 1022418280415428628) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 6789122477532624715798) (lf 1859755) (lf 1859755)) (lf 3359091))) (node (node (node (lf 335897) (lf 1144016568860000314) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 9298140900131284402234) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 1022431475763118118) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 7231952435987167510576) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 963865983540641820) (lf 5435957261) (lf 5435957261)) (node (lf 7852040213) (lf 138552827412566) (lf 7852040213) (lf 7852040213)) (node (lf 14832853203) (lf 1044959922616074328) (lf 14832853203) (lf 14832853203)) (lf 3227913)) (node (node (lf 12416393365) (lf 1144040757645852700) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 124805308178464) (lf 8523341879) (lf 8523341879)) (node (lf 1013430876934635680) (lf 7969714093854136991758) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162439)) (node (node (lf 12013838499) (lf 9298140893534214635566) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 1022413882503069718) (lf 5973286983) (lf 5973286983)) (node (lf 7449731119) (lf 8117396139432208695322) (lf 7449731119) (lf 7449731119)) (lf 3383707))) (node (node (node (lf 1646745) (lf 15435874311) (lf 1646745) (lf 1646745)) (node (lf 846773498580123788) (lf 117661435084876) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206729) (lf 124807187726392) (lf 15101206729) (lf 15101206729)) (node (lf 136904835801273) (lf 972891881338503248) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1543675923) (lf 12482723868) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 17046683748) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718491165) (lf 8117234002149041668108) (lf 68725718491165) (lf 68725718491165)) (lf 3162391)) (node (node (lf 981886983751221386) (lf 113261241024556) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1144019321196298414) (lf 1022424876948422668) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563297027211302) (lf 8117261028144852451348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473751)) (node (node (lf 56628003266595) (lf 112162400469046) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638077641) (lf 1022418280818081818) (lf 15638077641) (lf 15638077641)) (node (lf 15973613744) (lf 7305658338692754096160) (lf 15973613744) (lf 15973613744)) (lf 1089564)))) (node (node (node (node (lf 1335431) (lf 1116988374025961518) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 9298140897932261146678) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 1022425977802244128) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023603) (lf 7674701306558673305632) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 1135030260460388448) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 119860592590926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 124809066807384) (lf 119311441649815) (lf 119311441649815)) (lf 139104999932092)) (node (node (lf 1237015) (lf 14362001436) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9372081014206750490710) (lf 1531963) (lf 1531963)) (node (lf 1794255) (lf 8560009903114404757516) (lf 1794255) (lf 1794255)) (lf 3522861)) (node (node (lf 12819112079) (lf 9298194935630231552044) (lf 12819112079) (lf 12819112079)) (node (lf 8338874188302428700867) (lf 1022425976594284558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 855787293226024980) (lf 892971) (lf 892971)) (lf 3408231))) (node (node (node (lf 122887) (lf 1135007170716205110) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 9371873833230728282170) (lf 1400875) (lf 1400875)) (node (lf 990906280989769868) (lf 1022435873675477028) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147495) (lf 6789194542823244169252) (lf 8121147495) (lf 8121147495))) (node (node (lf 9961593105863934074886) (lf 1144052852877934716) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 483379) (lf 1135020364117344334) (lf 483379) (lf 483379)) (node (lf 1117015867454570696) (lf 1044959921273897028) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 991329)) (node (node (lf 5972893719) (lf 1144034160575987740) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 9371981940512506298464) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510223393) (lf 8117423153333391573004) (lf 6510223393) (lf 6510223393)) (lf 3440955)) (node (node (lf 53328528777233) (lf 8265069182209072152622) (lf 53328528777233) (lf 53328528777233)) (node (lf 98530627489893313900199942) (lf 1130507970007253012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030763894587562) (lf 7969786155846221561878) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 3539315))) (node (node (node (lf 1187975) (lf 1008918475643289676) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292772) (lf 9150593969139103825978) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412365) (lf 1044959919260631078) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 8117423173124600873008) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 1116988373152940060) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (node (lf 14698504347) (lf 7674485122781442850828) (lf 14698504347) (lf 14698504347)) (lf 3195149)) (node (node (lf 14564139161) (lf 95669054717996) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 1022399588180606988) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 8117360104038119899150) (lf 1892579) (lf 1892579)) (lf 3342663)) (node (node (lf 1351717) (lf 9371954891426951331886) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1022424877619511318) (lf 7047028805) (lf 7047028805)) (node (lf 1958063) (lf 990895282450038810) (lf 1958063) (lf 1958063)) (lf 3506559))) (node (node (node (lf 1006739467) (lf 17046741118) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 126457528238156) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 1130511270958104632) (lf 6107619411) (lf 6107619411)) (lf 9187586568371679461560)) (node (node (lf 10134659219) (lf 1035930175722176540) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 139654620758136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520908) (lf 5903651734897633214476) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3293463)) (node (node (lf 15944730714125) (lf 119858310889516) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228259873) (lf 1022438071088152588) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 7010483405318030360596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277145)) (node (node (lf 88859811120682653817520134) (lf 9371873831031705026614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996995) (lf 1022424877887946778) (lf 5167996995) (lf 5167996995)) (node (lf 958515) (lf 6789194540624220913696) (lf 958515) (lf 958515)) (lf 123154228576284))))) (node (node (node (node (node (lf 286731) (lf 126452897726492) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 126456051843126) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698520779) (lf 1022408385615937568) (lf 14698520779) (lf 14698520779)) (node (lf 811059) (lf 7010591498306157215776) (lf 811059) (lf 811059))) (node (node (lf 10403029131) (lf 1144031962157006934) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 8265123241897275113548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 1022435875017654328) (lf 14698569875) (lf 14698569875)) (lf 1040507)) (node (node (lf 12013756563) (lf 13690830876) (lf 12013756563) (lf 12013756563)) (node (lf 466999) (lf 8486511197877514797142) (lf 466999) (lf 466999)) (node (lf 138553499295948) (lf 7674539165976971395084) (lf 138553499295948) (lf 138553499295948)) (lf 3211553)) (node (node (lf 51129505521677) (lf 139649520484396) (lf 51129505521677) (lf 51129505521677)) (node (lf 466977) (lf 1022405085873045518) (lf 466977) (lf 466977)) (node (lf 13282196222757367775272) (lf 7010501419716539875348) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3473755))) (node (node (node (lf 1597587) (lf 1144009971924451374) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 1035927976699265078) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 100344827939107644646129676) (lf 1022438072430329888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 8117450185926272122912) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835723) (lf 138547391594596) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719377) (lf 139651802185806) (lf 3288719377) (lf 3288719377)) (node (lf 1777753) (lf 1022425979815510078) (lf 1777753) (lf 1777753)) (lf 17114718399)) (node (node (lf 12282175639) (lf 16643981340) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124557991190806554) (lf 1035947767908565082) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2089167) (lf 6789194529629104635916) (lf 2089167) (lf 2089167)) (lf 3309873)) (node (node (lf 12819062927) (lf 8264961095818015064110) (lf 12819062927) (lf 12819062927)) (node (lf 11953940561512800755716) (lf 1044959917650018318) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 614443) (lf 7969849205141493235732) (lf 614443) (lf 614443)) (lf 3309929))) (node (node (node (lf 1237127) (lf 1008908580038639674) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 126456320278586) (lf 11745468587) (lf 11745468587)) (node (lf 12322920481182758551622) (lf 124807187578918) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523800631) (lf 846777896155938854) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 1116987273641295900) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 9372062995410194464846) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454455960) (lf 1022438074980466758) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3326211)) (node (node (lf 5972959257) (lf 1144037459110920220) (lf 5972959257) (lf 5972959257)) (node (lf 138551150198956) (lf 1135033558256894052) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101272273) (lf 7969660050658608447502) (lf 15101272273) (lf 15101272273)) (lf 3375425)) (node (node (lf 15100813465) (lf 136351119769646) (lf 15100813465) (lf 15100813465)) (node (lf 8486430125394151096454) (lf 1022438071625023508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 7010483408616565243930) (lf 8389500973) (lf 8389500973)) (lf 3375485))) (node (node (node (lf 1253509) (lf 1144027564110495822) (lf 1253509) (lf 1253509)) (node (lf 103915460059277) (lf 1144016568390025274) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 1130507971886301232) (lf 123709085573321) (lf 123709085573321)) (node (lf 8120901689) (lf 8560280138883256778800) (lf 8120901689) (lf 8120901689))) (node (node (lf 11879456909) (lf 963870381587218460) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 126458870415456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 6051198665889813790732) (lf 53332555816989) (lf 53332555816989)) (lf 3244303)) (node (node (lf 12550627475) (lf 9150404810258172526636) (lf 12550627475) (lf 12550627475)) (node (lf 12819325103) (lf 1022408384273760268) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 5903651739295679725588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490127)) (node (node (lf 92370051022980) (lf 9298276001523035996206) (lf 92370051022980) (lf 92370051022980)) (node (lf 14027399367) (lf 1022435872735952918) (lf 14027399367) (lf 14027399367)) (node (lf 16040927441) (lf 6493992592248802672672) (lf 16040927441) (lf 16040927441)) (lf 95666571690012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543814188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447494) (lf 8265105215404137693238) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893197963) (lf 1130504672277626912) (lf 13893197963) (lf 13893197963)) (node (lf 2056437) (lf 7969822190140798730272) (lf 2056437) (lf 2056437))) (node (node (lf 11476787339) (lf 1135026961925505114) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 9298167931624653324364) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106488855) (lf 124807321976894) (lf 48934106488855) (lf 48934106488855)) (lf 2089211)) (node (node (lf 1946329107) (lf 1135019264605519900) (lf 1946329107) (lf 1946329107)) (node (lf 136901614297257) (lf 1035945568885309526) (lf 136901614297257) (lf 136901614297257)) (node (lf 17114603735) (lf 6493974566855176880140) (lf 17114603735) (lf 17114603735)) (lf 3227943)) (node (node (lf 10805797015) (lf 9371909854331165917228) (lf 10805797015) (lf 10805797015)) (node (lf 5570601027) (lf 1130494775464869902) (lf 5570601027) (lf 5570601027)) (node (lf 15638257833) (lf 8117315071340380995604) (lf 15638257833) (lf 15638257833)) (lf 3408225))) (node (node (node (lf 172037) (lf 963870384875814966) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 9298276005921082507318) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 1022418281489170468) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121131109) (lf 7969930276531855818784) (lf 8121131109) (lf 8121131109))) (node (node (lf 918828891447050372) (lf 1117019160351539302) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702701) (lf 8265123242996786741326) (lf 11879702701) (lf 11879702701)) (node (lf 103972048137830297584074776) (lf 1130522266477199422) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1040509)) (node (node (lf 118209782145171) (lf 117654455762972) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648939) (lf 9298276025712291807322) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321753) (lf 855787292689154060) (lf 6510321753) (lf 6510321753)) (lf 3473717)) (node (node (lf 1237135) (lf 8264979110216524578862) (lf 1237135) (lf 1237135)) (node (lf 109964384813188) (lf 1130491477332590612) (lf 109964384813188) (lf 109964384813188)) (node (lf 1958091) (lf 8117540251321749930004) (lf 1958091) (lf 1958091)) (lf 3506539))) (node (node (node (lf 204817) (lf 1035930177802911802) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 8265105217603160948794) (lf 11745452195) (lf 11745452195)) (node (lf 14027448519) (lf 1022424878693253158) (lf 14027448519) (lf 14027448519)) (node (lf 17114800375) (lf 7231979452087373643814) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957263) (lf 837765192095219740) (lf 5435957263) (lf 5435957263)) (node (lf 837769598262853778) (lf 14362116182) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696388745191309338) (lf 1022438075651555408) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3383707)) (node (node (lf 12416393367) (lf 139646433263644) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 9298276032309361573990) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961569) (lf 5903651735997144842254) (lf 123709890961569) (lf 123709890961569)) (lf 3227973)) (node (node (lf 87650737709102135901454371) (lf 9298122879135705120814) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1646665) (lf 1130491477466808342) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 7674638252865355120666) (lf 7449927727) (lf 7449927727)) (lf 3473789))) (node (node (node (lf 1384593) (lf 15033171975) (lf 1384593) (lf 1384593)) (node (lf 103915460010125) (lf 113263388508236) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 1022438073504071728) (lf 14027432137) (lf 14027432137)) (node (lf 136905641238745) (lf 8117423177522647384120) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14027202705) (lf 1116992771199516700) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 15435874404) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725987057741) (lf 7010429357724455305228) (lf 68725987057741) (lf 68725987057741)) (lf 3195157)) (node (node (lf 14698373275) (lf 9371783753541599313964) (lf 14698373275) (lf 14698373275)) (node (lf 140200551833775) (lf 124807187365900) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273252903) (lf 7010456383720266088468) (lf 57731273252903) (lf 57731273252903)) (lf 3293521)) (node (node (lf 30239724216359) (lf 8264979114614571089974) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270277) (lf 1022407285701640218) (lf 14564270277) (lf 14564270277)) (node (lf 15973810384) (lf 8117306070738196004896) (lf 15973810384) (lf 15973810384)) (lf 112159112134684)))) (node (node (node (node (lf 1597573) (lf 11678031918) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 9371909859828724056118) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1130507970812559392) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 936852087324147744) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 1035951068523839584) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 9298276018015710412876) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384967) (lf 138001998381126) (lf 14564384967) (lf 14564384967)) (lf 139104664395965)) (node (node (lf 83572884127876) (lf 1117005965339246620) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858475160) (lf 9371981935014948159574) (lf 136351858475160) (lf 136351858475160)) (node (lf 14698602703) (lf 7674566187574735667212) (lf 14698602703) (lf 14698602703)) (lf 3375405)) (node (node (lf 10805764239) (lf 9371954890327439704108) (lf 10805764239) (lf 10805764239)) (node (lf 13624729795) (lf 124807187382286) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 846777894947979284) (lf 909421) (lf 909421)) (lf 3457381))) (node (node (node (lf 1220741) (lf 1035927978779656246) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 113262180548666) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 1130507971080994852) (lf 121509793800333) (lf 121509793800333)) (node (lf 958565) (lf 6789149506826970382372) (lf 958565) (lf 958565))) (node (node (lf 9961448974183116652550) (lf 1135043454599921784) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 797232803100295312) (lf 9298167932724164952142) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136903762043033) (lf 1022435875822960708) (lf 136903762043033) (lf 136903762043033)) (lf 8389599329)) (node (node (lf 1677910037) (lf 1035947767908483100) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 1144037459110953056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288977) (lf 7305766414088694906892) (lf 6510288977) (lf 6510288977)) (lf 3522871)) (node (node (lf 1318945) (lf 8265060175009817395246) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 124807187431444) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056395) (lf 7674566193072293806102) (lf 2056395) (lf 2056395)) (lf 3391859))) (node (node (node (lf 598057) (lf 1144016568994218042) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 9371927876426256826426) (lf 12550758539) (lf 12550758539)) (node (lf 13893165199) (lf 1130517866820010022) (lf 13893165199) (lf 13893165199)) (node (lf 17114783975) (lf 8117396151526836600880) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288604689) (lf 1008901980485435420) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460663029796) (lf 139652339056726) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 14832853195) (lf 1044959922884509788) (lf 14832853195) (lf 14832853195)) (lf 3260681)) (node (node (lf 14563877013) (lf 1135043453861691420) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 124807858315334) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 8117288046444081840142) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 11476983971) (lf 8486511175887282241582) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 1022418280549646358) (lf 7047028807) (lf 7047028807)) (node (lf 1958119) (lf 855787293628678170) (lf 1958119) (lf 1958119)) (lf 3408255))) (node (node (node (lf 1646761) (lf 16644087928) (lf 1646761) (lf 1646761)) (node (lf 846771849111306380) (lf 119860458373196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206673) (lf 138001327259704) (lf 15101206673) (lf 15101206673)) (node (lf 1121531563521933528) (lf 990910677894529112) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812111379) (lf 981886979388424220) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 138553901154406) (lf 105015642742935) (lf 105015642742935)) (node (lf 139103322218715) (lf 8559955859918876213260) (lf 139103322218715) (lf 139103322218715)) (lf 3211543)) (node (node (lf 18143888236565) (lf 9298086849239174463532) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228325425) (lf 1022425976460066828) (lf 4228325425) (lf 4228325425)) (node (lf 128108608413863) (lf 6493974571253223391252) (lf 128108608413863) (lf 128108608413863)) (lf 3178841)) (node (node (lf 56628540203047) (lf 8265060179407863906358) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 124807187480602) (lf 15638143177) (lf 15638143177)) (node (lf 15570960560) (lf 7674593220167616217120) (lf 15570960560) (lf 15570960560)) (lf 229383)))) (node (node (node (node (lf 1204363) (lf 1135002771930857477) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 9371927874227233570870) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1022431475360464928) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 8117423164328507850784) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 1144037459580928096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 123159127523406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 138003206340696) (lf 14430134471) (lf 14430134471)) (lf 1139548161054572732)) (node (node (lf 10256632912558071889926) (lf 14630469660) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957909034) (lf 8486511200076538052698) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2089179) (lf 6789140486433576091660) (lf 2089179) (lf 2089179)) (lf 3408175)) (node (node (lf 1319055) (lf 9371981911925203976236) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 1022431474152505358) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 936852086518841364) (lf 909387) (lf 909387)) (lf 3424615))) (node (node (node (lf 188423) (lf 1144014369836744758) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 117660227125306) (lf 3154485291) (lf 3154485291)) (node (lf 990904631520952460) (lf 1022438072698765348) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147479) (lf 8117360116132747804708) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 918828887084204060) (lf 11745239183) (lf 11745239183)) (node (lf 417827) (lf 1144027563506303054) (lf 417827) (lf 417827)) (node (lf 1008925627905540248) (lf 1022431477910601798) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1729451534465302624)) (node (node (lf 2214797333) (lf 123152013983772) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021037) (lf 9298276029010826690656) (lf 139100906021037) (lf 139100906021037)) (node (lf 12986944727638820388896) (lf 7969930265536739541004) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473723)) (node (node (lf 6509830173) (lf 9298086850338686091310) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 1022424877485293588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 8117423158830949711894) (lf 8389501029) (lf 8389501029)) (lf 3252619))) (node (node (node (lf 1253511) (lf 1008918475777507404) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786292748) (lf 9298167921729048674362) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396644407632502292496) (lf 1022418282294476848) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577650871) (lf 7674728336952530599984) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715087) (lf 1144009971319816220) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 136354072559706) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 7969633027961332547596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260685)) (node (node (lf 7969822190145161576596) (lf 9150368781461153497132) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672815) (lf 1022401787203895308) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 8117423154432903200782) (lf 1859779) (lf 1859779)) (lf 3375437)) (node (node (lf 6778298403) (lf 1135002771931299886) (lf 6778298403) (lf 6778298403)) (node (lf 5973352521) (lf 1022425977131155478) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 7969930273233320935450) (lf 17114718439) (lf 17114718439)) (lf 3539327))) (node (node (node (lf 1812045835) (lf 17046683655) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 136353133035596) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 1022425979412856888) (lf 6107586579) (lf 6107586579)) (lf 1121531562716496056)) (node (node (lf 10403094675) (lf 1116994970222805020) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 139654889193596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160135155916) (lf 6493947545257412608012) (lf 123160135155916) (lf 123160135155916)) (lf 3326231)) (node (node (lf 51129237069845) (lf 123156845821996) (lf 51129237069845) (lf 51129237069845)) (node (lf 516145) (lf 1044959917515800588) (lf 516145) (lf 516145)) (node (lf 1908841) (lf 7674566191972782178324) (lf 1908841) (lf 1908841)) (lf 3342681)) (node (node (lf 100617059377319) (lf 117659958689846) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107537483) (lf 1022435873004388378) (lf 6107537483) (lf 6107537483)) (node (lf 974947) (lf 846773497706709024) (lf 974947) (lf 974947)) (lf 123154362794012))))))
set_option maxRecDepth 524288 in
private def p24496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ec2598f4d1372191434185b70b5a1a4c022804b10a622c41a884590b96306e3518f2f10c926e62db8f4d0ab2227c03c82b501ce0ac42a0843d0766322c4dc8af696db1f1436e49b98b96191434786230c2e1a4c5b68c0f18362d8c1bd8423182e25cc4dc8f3106e92db62e586450d060e1c1c08c7d16da1a8c21187db0a263cb45394c8b99160e1c6144f4d8c46185c4428b1500f2172c32182b5056226344e78ed103ee07b450a8f4985fe06c417d4f458d6a2baa793c07905620dd244fc15b113b03ac03c489b93be1a3c30b85ad0c1e17c42f786770cf23d2411b80ef113e226c03c88bd0a8e1ad444e489b8c1e185c33b868f11761ad42a3889a913f183c30b86770d1e3c9c35786bb0a8e227a793c0ef0c1e185c33c82371e9201e430b860f0cee1a3c35786bb0a8e2282626c1f718993b6635788b4914f277c2d68f57114e08dc5fcc5930be1277e30b85ad0c1e16442f788a987e619da453cbf90d1e16b44ef85f51e9a2d3445388a91e4d2996076807893bf3d5c5fc8f4b13be1a3c2d686af1e8a3d544568f350bde03ac2c586751826327c1c08c91036214442898bdb16260f2c2478c9693bf2fe4348868f0b5a1a4c5a68b2b14ca229c4548079056203bc4ef85ef0ba6162c5a386431db225327abcbf91e961a3c30b860f0cf2164c2c88c77070a0e1c6318c1301d63cd435788a7115201e27a9c80300f13d2630b860f0cee057433c4bf99e961a3c34185ad0d263d4c2fa8bf91eae05640ae83111eaa15542708f49055e1abc533899914560af431a82410b8e0d3418f8f130d293d26188868f0d260dd47a48c9097f31a4c532869116561a3c5a68f4b06a232440d5894d02c62fe27a9caf30d1e1abc7ad84bb1ea53d6e30b860f0cee19ec2f681591eb3318c1c48c129eaf185c307867b09761a3c7aac6af1ea71aec59b48959126225403c4f51856a0d0a7a7c69306853d363478f449e971a4c1a24f478d1e1a4c1ba8f469e931a3c34986af14ce0d3c4f04f47841e31327a2c6af1e6a1aec23b8b369d6b012474f820b0622005475a4f4389621b5e02c86d70ef93d0602c84631e773cec36a4f3f87be051c29c84b11e7b118c3bd8f3b8f7e1db279cc5b90b5a3ad403c8f37808a0a7a79ac8ab115a01e2799c0e300f13cc60d88ed103da0bfa793c07908ee3c9a797c7db1e5b3c54786479182ba01e23c4c64508fa13343c487910e821f7419185a10d453cae2e986451db13ca623285289e4f1ad459a4f25855e3c8e2ee829c890f0c8c78f84d2890b3c3c26f85bd090e1214126824900553c8616682cb1de13bee34785e31df53c7e3a1874b0f153c7634786570bbe1aa23b9c7c10ee51d9e3c887669e3703bc03c4f198e961d0a78bc7351e2b1ecc3d04ed78d160d6c76b4f139d2a1f1a788c68b069a3b5a785c6931e153b7e2ad8ede9e1f16cc31284de9e1b0eec2b84f0b866a185434d4f09846e0c6a77bc3f100f11eae3c187ab1ded3c1e23e84ca9e0b1b5c02c4e838d2616ec12a82571d053c0e2bb85948d9f1b3c38b4f018bba17d277fc7ad0b511f262ee82988d931b243e44ee7858a3b9a77ec2510b791e063ea87809db71a4c1628eda89831a4c1628363066d12f625e80750981103e32f81310605102e207840b005515d62ad85749df70da4354436f86de1aa277cc55d0ac2082a77bc4cb0c0a16a23d4c6cf0f5216a238fc5a9050a1eac3e5871e8d971b2c3c44ef58d260d9c19e4ef38f961e0a778c409080a00aa749ce930f053bbe049839b021200aa770cee10fb13bb62af856100551d863d987609dd713ec34e4ee982ce05ac0154ee78cbe04c417e4ee58ab616a43d586c90fae1a8a768c6871da13b8e34386a30fae1b2439d82451dad1c863908ee18f821e7a76fc3bb0ae91dd63d087b30ee93b4611f835705461a8c76882849dbb16a43c387b30f593b6e1b183349db31a24122835d02c63a4674886a29daf0b0c18f475f8996109621287810faa1d7a76ac15d06353b4e3c087d50f8d1c8e3d987229da31c8c3d987da8daf1ec436b4ecf807208a40e881e69d9b0bc41894ecb81d6072a764c04904560a3c10440ab806a09b40554ec78f8a1c1a080c103020218aa129c5dd0156022c12985bc823700dc08d4e818cba3a02762c54b0be9126624a84990c553b0e7618e2b07a638ba761c3d507be38a2760c03702aa01e275fc04b072e100c1e24ebd8abe0eb2710ce2107a60f447114e219c520f647104ebb87ca0f9c21c445588aa39fa75cc693049616f275bc4030b79000600480010745379610b821d1bc93ad6024822d00f1045607f81149d6703fc0aa81149d63091c757c4070b793ab6250849f0c553aae02583eb00f13aa61388ea7806a02aa752c7cb0f393a860248ea09d4708a402481d104193a86106801500f13a7e024822b041d1d563e187548bf71a1439c87410d9e1b2c3e38789099a133c2fd859b0d293a761fa80789d3703f408c4e999d1e1a8a74bc06d097d3a563ea87389d271b243eb4e8b8b923a2a748ce8f064515ae2ac86370b8615aa3a4c65f0c551b3636687489d1f1f5c746c7cb0e753a2e04e82609d130af418f456b83c615aa18bc6e30f861da218ac31700e60c52743c39307ca0eba3e9c7d50fa53a1604e818c9d07137c242848700553a062ae85e1040e15f273fc397079939f61fd83bb088d) (q (ReplayFast.packedGroup 6 0x16b42fa859313be185c30786610c42010c1ad867b0d061eac1e98445105e30945c4853701c201e476081af026a2ebc4158bce90731ddc37ac7c30de920be30b860f0cf61eac22283d30d2614f441782b501c220c61a38b98905f20bc5d181b3070232ba417c6170c1e19ec03c814f026a3b043498661105e12bc247834517b520be02186930eee1f0c37a834517722f6c24789b88f571a0c0218661199a30841ea81470a761eac03c8ec1029e2f0c5f2882b891e12bc3bb87c30dea26e23d5c2b50d261e6e1a38c9a86b7162c2c98675113e0d6c25b807901c220ac3cd8445070e2e221adc89f06b632143cdc38718410d6e44f84430d221a3c222835b171203842948775897601e21adc4430d1e14f43ba86af06b51dd625d807901c20e1c415468382b22272310cf4b192d16de2d686330b7e162c2bf85590d1e1a0c31086170b6e011c022804b08b21dd433a84a510623b642e687ab077633043248f0d0f361f543c987c70ace1a541cf84e1083a10e442d42e38b9a192c786879d05c61ede3e587b70c151eae35788868eeb16dc02285ad0096116402480470d221a3c31186170c1e19ec17f87750f562f945c28be1088a20ba3d5c5b7008a16b402584590f5620c6347882f8d5e219a3d5c7ab0092011441582e118ae11145c7482b990a11145ca47ab8096012464082e118a51dd62538841106220e441585cb0f5612cc417847d07761dd22dcc445105513f6453801d1136277c27e85b898e3071463e86f88b7316e42f685930d1e31c4357888098e3185c307867b00f2056434983451eb1319e545811318c71de4377c7c50ddd228635786bb114130a635d88918d5e2bb227ec89b003a17b434880ed08ee11cc27e889118e20e246144a8b87b612c2431cb6d0da516e634886750b7203b423b847309fa218a448c891107b139441e46eb8e4e1e3437545b98cea17b42c585930afe151c2dc47ab906a1ab442045b98b7e156434885b908f213f43d5807902b6218e4318c8b11231a4456c86910d1e13bc3568a8a90c71aec645883d89d229e23d5c05f0a4612fa2dcc6910d1e1a0c31186170b7216b43498465107a011c022804905fe0a6c3d5888b0d5a22423d5cc1b0f56228444c886310960d742e986430802091477247ab89ca1ab445a884110ae219c2e781f70c96091420085731d4a1eaa60dc8270d5a206a4dcc0f5024120f6348868f00f212dc294473b963e2abc1dd8b0086b72ae458683bb1679007644d858b0b2615fc45389df0d221a3c34186230c2e16e42d6860f0e7617d400e867b06b620f44428c1b00f212dc0ad8f291371306e076847313731a4427e8c8b13632b844cecaeb09c62a0236ecec70db9221625d885388ee01e241ec559008e011402488bd11620a6c17f85cb0c86208c41e81f71dae15ca1adc68f0c46185c349834b06b6221403c815105fa214a442c34b0b7216b44ce401d8b5a1cec2fa889b0b26277c2dc801d06960d6c442831100f22676071829d0d1e1a4c4478a6d06ae26c2447c351069e27aa442c68f0d26214e4f98a6d069a28c21adc34b0d1e188c30b8693008e012445e885306060d6c41e48658f821cca00ec89b0e76162c2c988a713be0074432888502b21a4c1a18f5890cb16b439d85f508da038c23b80ed00ba007444d86750b16164c2bf88a70ab2277c348868f0d06188430b85b910ca223c4dc82ef05e207ac14d899d0a52306c4f589a10546318a4dcc8650b7216b44dc829b041a00a41e386910d1e188430b81b11e5d223e7a7801d913619d42d6873b0bea162c2c988a713be16e4633888501d2007413948858cea1564348868f0d06188430b869300f23aac023888f117a214c45884a50b96190c442847d0d461f6415e8f318c6e1ee63e087b90c150076348868f0c42185c0f38029003a01e4076847708da21941e38ecd1e5f1294294472b8f961caa633c5b90d26017c0ac83111372319c10681d1068a09c23bdc7bf0ef53cb63e186e29d3307143bd8c7d8f7e1c22633c5b90b5a313614d81b3053126e6347869306ea21966338389182d1cee44d858b0b2615fc45389df0d1e185c349860f0bda26e433d8c4d10ca01b40a7831113e61cec1578a3b86ea1a4c1a28c908e771a4c4f982b703d61cec4ce49f386a20d544f9473b8d260d0c64882930e752676349834318fa267239dc5590d06188430b85b70b5a1a4c60d8e990e7628ea60dc6430b96306c2524ed79dc21a8a74cc6430b96116460dc3b50d463b842b84a3b8d260d0c63e898c8e77190c2e586a30fb61f5c3d987cb0f421cec7868a3b12ee27ec4b0c2411dad21962c9858b0c2e183c33d8c4d0bda15fc2ac86830c4216dc2d6886505623ce403c8eab06960a4c02388b1094a11642e5864318362212432c5930b16185c307867b189a17b42bf85590d06188430b85b70b5a1a4c4b080791d56011c02288531162208c25284590b96190c1ab8245057a2214432831f1e1a25b678a873e92c31a4c15a834303d6258463e896c92c31a4c1a1868306a231f44ce89610b96190c12282bd1d320c7a626c68f0d2622f47978c4d00f20ad47964c4d8d1e27ac5a8869314da01b41888eb514620dd41a78c4c9e5f1a3c34982af1e5b26841a181eb18fb078c61947758c9212443ba857093731a3c57f889b0cea17b42c585930afe229c2ac89df1e8a) (ReplayFast.packedGroup 6 0x3a414d8ea304e50e5e1cb83c69923184430c8676991709441b0829c990b0114024829a984315741038c209903170c0f1825c98fb0b141b1840e98ef15842da81e704e52f9615a846c962b190c3228b148d030c445f2467f8cfe18343404c579a7a36a40c18e1e98a7056c0e5477589721dd25b1cb63150131260bb81831a1530de0a8814f0cf530a625b84a4982f19dc33c815d0625303e5c28025020a082c1814be5861e01e25f0c6550b260c3c33c4bb99a2a35f40c48e1e972b06542aa4b85808e01241814b739a9e33640be8d4496c724a42758ae092db176c23285f488db176c23685f49137176c2c884690bdd1ce62ad85cf0c9607dc2b946cf8d9e1ce241fc55d18411fa632786168e673a845b1405b90f218d402d87950d0a007439986af107e193c45585bf0fd120fe357883f06e6185a41fc795115618d434285bf0d5e1fa642a88130fd20af40f1824106f60dfc16b825d106f1cbc38dc7b30e351fa642a8813057a078c120831f0e721f5438b872904ba0e1416b473380b61e5400e82510e660d9c3f4861d16e51fa602d88791df62f9402d8efb04a221e43ca801d0d5e019c0348313107e204c3d68b730afe185433c473380b609443ca801d1709016e02d87e90c32157443c801d11361abc41b861703421cca44dc8790fd2186400e889b0d5e2f84412489b8fd2016c1a285b500ca00d401c806904ee0adc63082a3101d16de0be8bec80b71fa443c801d00b61abc30c855d182e16da427cbb718620b4c63a405b8fd2007402d80691df218642da862706c6226c181483780b601a400a8209007200ec41f8825115622cc1ba885506a615642e7864b03ee393c71c82450aca3c444b68572901b37046bb817d1a1d1fa643c86af00b601a400a8bb90412308400e87e90b6e193c60745b780ce01a4189805b002a082441f8825115622cc1a982bb060e15642e7864b03ee16dc173857f0e6e15cc3a587a28fd3016c0348015177208246108067062621e400e880d0e6620fc1ba882511660d4c5ca47338c9e185c1a585150356016c034801504121ccc35d88188e67019c03483130c6a1a140328037006a01ac3998c29068a1fa41838d971c8e2e240fb88048fd31fa427988328e671f1c39987d5106e213c39c8c33848a3c42614c6850d2a1aec2df88948e671f343e387c10faa1ccc39c8c251052192c0fb89de984b0914744480d80b601a400a8bb9041230840338313003a20343278c1786d6185a406c05b00d20054104883f104a2034459830703ee305a610c58b0ca216b260bc037006a36346f981831a45304e3578878981f068430b4c0984c616f25f2c6af11552f861b8861697b7176c23585f4979f162c5e1c5d70be12ef61b28616977321e4357801d0caa2ee430b887c97730dc443e4b8f806e00d401c8b8e975f11f426647658f661d925c4cb891a2605f46e24b8982ee060c68147ad83c62e2238cc1e30e31106e01b803517762dc40c18c148833170431b85590d16091415e831f0e721cfc3ea87b30f261eb42b385a9083610645bc4ba3857a0b5a167c2cf0c552e662a78eca972b07dc1838e48971f361c6f581831a412e262e185590c6e0aec183856905ae1e5e3cb87b30e5d2e16162836116e70d2419a4b6383520a7a51dc6870b961a8a3cac03500720abc12382728e3318dc2ac85c3054608fc2b4825d0f2a1f0438c47a18f421ecc39a89df85760c1c17348a78b6217d244ec7230e7d226e0d2833c90c70d1413b48318aa6072a415c21518b91eae4318058851b0a34149833c8f3f016443180a48ee3176c23585ee8ec7019403482b68dc7176c23285ee8c2f1764354460f86c60d122dbc039007638dc72685651c9516b62eb857a89fb194c259867688bf195433c43ad8f3e1f043b1401d803a21e400e868f0d5e21f21adc7b30f2d007627e89df113616b42fa88a7003a16dc3b8835b0c1e185c2c986211842162c34786930d5e1aec1d6837b181e304c33a86e300f2053c1888bcf06860abc75a8c0905ca27f42898a24875b1aec30786170b2618843478693182e1eac33a86e300f2053c1888bcf08be0dd401f8b8904f6033c05e831707591b8e06380e701c20eb45b18b890ed201f401e87c30dc602e23d5c60f0c2e1884349867b18261eac7a880788f571aec3d54771914e226c00e84fd0b6e16b42fa89df0ee20e1c415479b8b9615c23b8c35b0c1e185c4ef889b0b2616b427e85f5114e00742db858b0ee219ea22fc68f0d260a4c1ba43ad88c2117c1ef83d307b2105c6628cb907260eb23b8c6930d760e043cd827b05620abc03c814f0686326c64f8bdb192203641ef803f052611845cc8771017a1d14376479b8d1e1a4c3cd80e100f23b0415b813506220dd47a38caf192232ac5de804107be09a406c802f08c230dc3b682150dab1efc36a80588f371a3c349879b00f20c4451d479b8d260ad4418889d0f3520c615a86931061227607380c7007a22746578b7307be01f423083170171227615a80c700da1a3c3498f2705de07ac1a18c49193e30cc10a83df028e00c4448c461105f3cec02c482b8b261a4c33a882b00f20ad41a38c769057321429e87ab8d1e12ec448428f851e082a1adc9df0886226c2c588a7003a13f42db835b07961a3c2888c288d070c4403c4621913e1a0c33d435b914e226c00e84fd0b6e))) (q (ReplayFast.packedGroup 6 0x1c5415446e187461d143704f8d80ee01d41894f79823e002c0fc4f6781023de47b34f8b82b2072a379c5af087910ae3a286f2860310ac2de42f98602187417c4f89828603d424781229f0f041c043833102e93e16083862a9f0703d40894f81800a027a7bccf7901453dfe04380ac9efb0b840e681fc9ef701f405c80a11ef32db437240bb80fa02ea7bbc6270c320bfa7bac23103cd3dce11981e49ee30aec18382d69edf195417d4ef780763bda7b6c3df0a7203644484f6b819a032c7004f6982aa0c6a7b3c08101713d9606c80cf1aa139861ef83d91cc11dbe017803300623622393c7270edd3d8e6618c590ade33527b0c6d30e4e16227afc47d15c53d76178814f06313d6e3188afc9373042c0154287848a0a1a1f2c3e5137109ae13581e49eb30a4c07082b6931316fc2e389889eaf00ec01a843a89270ed42494f4784963d1c7864f518d260b143a44f4f82ae046a7a6c24b06713d1e30a833a9e2f0b1478b4f3f81ca02c279dc6ef0ded3ce62e986a29e5f1cb416c4f29858a0bf2793c5d10c8a1a8a77dc36904a23bec30e833c8dbf1b7c3784f25857a0c8278bc36104a20cf2380c7810e013c3e66283349e1b0cfc34d4f07840e0c0a174c30705760ba277fc65906ca1aa277cc2c50c553bae0f186370ad13b9615d87b89dc7169c193436f8cb2178c1b74ed9858e082a76bc24704e90a76123829c9da7091c2de4ed183c60b5a766c4010baa112a763c3310c55102e20585bc8e63058c3984df38c6a37ca75ec08500551e260b187889bff18d434a45c58b8a37fa75ac1f705093ace78b82e6975f17545d746d98db21f1a752c07700e6131a750cf1f099d3a6e16183208e6317ec190460b8e62182a748c22d041d3a2603684c69d0f09041914e7f8bca16f273ec0891d4d39d60ea81e49ca713ec34c4e4f845e0822726c3a30e8a0162725c6cb0db5392611b83129c8f1b4c38981f8892312443b987849c73094419a4e378a7a14dc7154dff9da61a526f9c5c70d2937ae11282190f751dfe37a86c689c7138c1ff877e993f13e434c47bf88ba1efa64dc7650f0d325e23e84e918930ffc2654c298c7219e2612c4010995303e2df8694977b09141934baf847e1d4a4dcc39307910b8e2ad82e28f3f00b43cf44858d221212243c68b090d1d7e344875e910b0d7477142ad855a325a3eac2c9181d1f2e23a88848f131a2c3c44253806a094a3e2c0d91e7d1f0e3248f0c8f83174c76847bf8b9a39f23dec429193d1eee2ad8c9a8f6b1a3c5de436f8d1e0dba3d9c18518910a36349828c8f631a2c61247af807e26e23cdc55b0f350a3e024828e8f4f1a1c5d7478d8ca630a23bfc6891e0d1d660a78ecc80030f6c00043238d160c8a2b3c5590acd15c62ad8570874700cc1d143a580660e92051c02d0145027e016809e814300b405040a5805a0292091c03f0245048601f8120824b00fc092411f807e047a05bc03d016d02ee01e80ba817300f405c40bd807a02f20fdc04103f507f602081fc83f301040fc43a780660e9a089c02f02250efe02183be8783010c1e043bd80860ef22b9c55b0ae51c0e3e587028db31f5436c46c58f621b123a8c7b10ea11c463d887108dbf1ec436f46e98f621ba23a7c7b10eb11d2e3df874e8e1f1efc38746f98f7e1be20e7c74b039d1cde3a587368e631d2c398471d8e961c72382c74b0e091d4e3d98efe844f1ecc113472d8f821cb23a2c7450ea51d763a2877e8e9b1d143ae47278f1a1e9a38ac78d0e4d1c4e3c687128d871f14361470b8f8a1d32360c7c30d81182e3de860a8db71eec30546d98f6a182a2d4c7af0b51089e38a8226839f1c2c0e740598db60162369c6d900b11b4636980588d8f1b4402c400f8d8e003a362c6c5001d1b0e361800e9b670d742e9868702c6091474847438e861d2c3ef86a28f071f5c3e5878309a50c7e345831e864f1a2c19343218d160c82192c68b06491a5634286948d471a1c35144cf8d12133a269c68909a5132e34484ca899b1a2426644d18d1213422b4c5590ad10e5e02583968fd31a3c3f446178d1e185a2d6c55d0b590076346801c9b53091c79240ab81ce02aa6cbc68d1dd5115602584549b1b00dc7594115806e0452104c0490411082e024820a841b01241064211809208421e4c04b07910f3602583cc878f012c1e343c580960f121e5c04b0795361e0258e7e8d531a3c354420f8092083a19ec6930679137e34884de815f00d405740ad806a02b20edc56103b50e762af839c823300dc08c40c5808a03122bec55d0af9351601b8e9a8267011c09940b1806a02c208bc037022d15ee2ae857a8af315742bc41e5807207920f5c03903d5079e01c81e683d300e40f443ab80760eaa1d8c03b07610ebe01d83ae876700ec1d943358d260cd219bc693066d0ce6349833886771a4c19d469f8d1a1a7a34ec68d0d391a6e346869a8d331a3434c4d3d8d223c3a691c0491df1348601d8ebc9a1700ec74346c18d82003a1ccc3c90abe0e643154cf999f235840be8db2999b18ac0858cae9953305429e8ca8998b16d412b82550c5633062408483005532e665c8e170a6e386265cc53d0a7639d2657c5b5195d319e0a1803318cd32be2d980951dd932ae6558e05070a37fa655c3870712394a20ac39b082a007c2444c9f889a150c23c4c9b8b9615ca64bc24701c6) (q (ReplayFast.packedGroup 6 0x106a155c5b50ac2212c15f82ab11110afe42582bf108a06e4350833f0b5616cc2ae855f06ea222c0d9851d0a460c3c42383c918ee116407788490d01212e15f88450c221a64350833f0b5616cc2ae855f006a212c1ba888b0366148c1e4845901d210d405680190d01212e13682bf0b5616d42ae856106da030c14d8bf904190afe42286110d321a8430c85ab0c4a16d4313855d0abe0f1c42582bf0a5206c40d584a51e9e13fc085885d006a09b40538c851dd9217615f86110d321864422855f09fe0ebc425836d0b6616d42b0843b0556079c60b85ed04e50afe42586110d3213e442e8895055716d415f82ab146b08cc13948958b6a1584444c1e7055e09ca42ec8450b562222425c55d108a157c1e3834b0372184434c86a1067e18642d586250d1a0dd40d881b30356222c187884b06223244252852909f2046c42e888984da17d442fc0e908f121762bf856103ce186431285b50c4e157430882730bda0ad444a885f199a225c40c888910b9217e2ae88991036217c444c5cb0831212e19f86a1035606cc0d88375108a06e430886990c4a189c2ae88a9023612fc425810b0a3613fc21a8847109232ba423c8970ffa2064423888891170cfc35081b106ea1864313855d0ac20afc44548a98c32189c2ae856100e60574445c20b05fd212e0d581b1108a06e430886990b661894313855d0abe046c08584bf0a3613fc1d7843b1eae029c776884991321ffc40d888b108f190c6d948458b561eee3b085910bdd1d8630c861107ea22a20b6c16d02d23bb2360c23303cd0b061c48bb2857f184430c867b185201bc11c8c5303e1090e6068c0505a62eb20f8c1f1044f30341c28c0a83e30e1c1c48c5e839f109c60a838918ca09b45b8817903062fec6c68bba83730cfc52c863710922114423855d14b623e40f886c10fb61f643ef87611e2a1cb415f82430582089c63c8427182a06ec5848389057631944f78269186a06e40e781e10d8d109e5908f8a844f1b043ed8f150aba296c30c85ab0b6a189c1ab8355135e27bc113830f084e0c0c0d7829e8d83157452d85cb0c861a8c1ab838106fe26bc6d482af07fb067c60541cf909621244228a59108e157452d86110d32138430c85ab0b6a189c2ab8227061e109c18181a5025606bc7768caf053e01ec0538097135e28d40e783fd0d81109e2ae8a5b0c8616ac2b081ed04161eec2bf83b9855e17c2113c6430c32189c1138c288487157452d86430c32189c1828307185227bc113c57f1f663dba0f8c33f0aba296c2e586431092211452c88f90d421a341a581b1036606ac35187db0fb23c543968865157206e40dd8b0d06da26bc15f81f10d8e1bd41c382dd0fb21cb452c863711f20b0408f824283e33c54321858503e207846f58226857f190c2c1879b076e0ee451c8523149d089e1528226848723e45e58bd702ee0c4408d8ba8839f090c0fa81df057e073a160c10f05820b621fec5c107420ff42134b0d8696296431b884b108e18642d586250b6a189c30889ef06ea0aec18382e705b207b4086829b04da333255cc55d14b6190c2e5834b0d461f7c36687d910ca06cc35085ab0b6a2ae44f7837505760c1c17382af03da0a6a55cc1b303422e1c1a586190c4e15742b0861106da2f8410589af1e92301c182827f07151cee19f86190b561cec53086a90aba296c2b0855f06e20dcc293852513de08444d78a39079a293c0fb83bb18a11cee4908fd302c618642d5855d0ac2157c39d8aed0d520dc41b9851f0a4e149450c821113a62c7c1e681f718a11cee2ae873b167a2c9428d851d161a0eec55c473b8aba147c29385250e753f4e30c85ab0c4a189c308868d15da1aa40d881b306e206ac0d0852717da0e1c5fa8fd302aa01d4033805f00da042c6668eed04da17d405384789fa716ac1898fd1046e17c27e8c23b06253f3e6018cd7030a061c5e48b7f1f9b03fc59cc0871dd92c8603780eb01ca31da584c38707120b64632818304da2dc255ac6110d3129763c58f190641276619f86190b5618444a18a5d0d3213845848b410d5227643a086cb1672147c2938b21156a3f2e20084ce9673058c28f8b2093b30d2c3d8837313b12c262ae8b390b56190c1a885cb0d461f6c3eb8f151d1a3c943d8816313b22c84157851b0a3a17c45848ab50afe1f0a781c3eb1e051b5e36b84aa9e0708bc7814fc98ea21df27e3c22d04193f160e881e49f87039c7534fc18596095419a4e4f8afa393c2bc4fbf81ce03bc21d43a988de0ea421d4fbd8bd616f27ddc0eb18a53ee611981ea9f6f06ac19d4fad907e2f3c64b822b1f593c3631c8f0c992f175c2c585ee8b8b325c27485c48c17078c3054fb588e217ba3e1c55b0f853a0e31c869a89b718a426a84db1d060cf277cc6551df13ece0f687ba9f63021c19c4ef98d263be27d7c20b05f53eb607782b69f570c345d14fa9858a0cd27d3c7a90e2d182e7b882bb0c150ece1f883b29f4b1d942234fa384820c7a7d0c1d104113e7e0ab84be8cdf164c02d80788cd719bc335862a9f3b0a0c0fc46ed8e9a1bb22f0c5e105313e6e2d7843a9f3310bc2de442b87a20e34089842b07453e5e0a981169f2b15bc0fd4f938b7610f2052c18301493e4600080a080af03dc0bb811280ab1c2c377805700aa044c00681e107491bfe3a686fe9f1f0e341d147158da6) (ReplayFast.packedGroup 6 0x14b224bc179057d073e24b81cf01060cfc30c85610abe184433286991ca619e427b83b10dba046c08c807301fe079c1c38c0518322fb42b28a631296058c59446dd83e20e1c1348242892f073c1c38c2a857f034403f809f044f1b740e241cf839e020c2ae86110d32089c2ca823903e1089e30886190a8219ea0e7c0750722046c1c38242810715740418661039e0afc24b8745181a30ac113859507ee199c6114227839e020c15f84970e8a30ac11c82268e8b19842ae85610e8a2c840e5807500e6054c0f385950ff9125e15f81cf010615fc1868c0d0e8a2c84629852c87db0fb414342bf839e0afc04186610b06125c61545838aba08ec2ca80750635125e33085ab0cc6221476a8c22839f125c04187bb0fce160c0e7885d8b022b92402c5610d81073e2ae88970cc20c543598381167a0dc40e745838106125c3dd87e710ba160c7a7830d16d6060c5da47e78aba25042c0893e8f772174402849701062dfc3dd87e70cc208dc7b48bc9030624823ddc5b50ac209cc36087ba90bb201413688458b5617c2394ce950e51201624b80830cc216ac2d9855d0afe22242ca807507ea0fc418d85f504da0abc21d88450c3216ac354855d100a2a344db856306e227da422c8050d662a42402c3870fdf320c63d841f16d51fb62b28c188fd704e409047518ea21bea3f3c38719191f96021803f17bd1e86492858112451d1e2ae8ad10b022b3a350c6190c4a15742af84a50b0b113c1e3452d8a5a160e3318665190d14b6646866719a9125e35e8082886316ac2ae85ef0bea0acc1fb859488331064613852d1845106620c85390a66334a20ccccf0a62332a0e1c58503850e462b0823503cd06e615a85f48107217455a81b9067e1a3404142878abe0eba0fac06500de03a40778c768387307c29b8c22838315742af84970791020e30c85ab0c22020c0df81c10cf219dc2f785f1057e22140ae83f31e9e09b413482b5185630145d68b610d6a05f45f6884b1e6a159460c84311a4107062d585930382019415a8c7701d217d20e0c5610b26079c2c881bf0b5616d42ae855f04b207046028031038607c42fa8273181619d401a8435015a087461183ab0032021460c868100f22e1c1ed820d026a00f40668c0704fe1c520e1c1bf04da17b45b08c1f0a6e308c33a8c0d06f63d3c6548bad02fa06ac5f641c18e8a1a82041c0830afe16442c981c3050e0a8413682b5055e17b40e084190382186431286270aba157c30883910fca236c46687e703ea1a84183834d186e32a41ba852510960f2446a85270366234466683bb02aa31fa1c8c2bd0c321844122834f063e1cfc74a8f150e8e0e4433d83050f410e466298ca906ea14944258527036206cc1c885630b9e239c3e188e28723186431286270aba184440288070722055c66644198ac2157410586190c221fac20c8805100e160c1c847eb8c3218443f287e703ea160e3408c37115219ea20cc2bd0afe09141a785cf063e106474a87470b063ddc18286750f430e2c2c2c53b0a7a332a2c1c6190b6618440238c371dee01e421d87ee838315842ae820b0c3218443f688cf11fa1fac03c8c370ac6070447045638c960d4c39c81f70f410a1e2b0859303ce16442d585b50bea0a1c13941c38b2616442bf85ab100223ec15e81c30bea31dc143c43510be147427f41c3900615744a488010c32158430882b5055e01e410588d9186e09141a7831f0e7e3c5439c88ed03830c447bb40838c3216ac2da85570aba184412c86790cee17bc2f88305057e22140ae811b07e60a8413682b5055e305c0fa83910b9e158c1a787b10e7e1c8c14381c1010620047a941c185ba32c45bf8c2b17920bc40e181c117d603d408f807d0dee15b65b6809e8ac71fb43f5884481070d3c0414391900a201c03c41f58fca1f9c03c40838c6e0af42c285830d1609142e787b10e7e1cf474a87230e5a1d1c142828705b20b5c1c5804103ea15b4017813f0ac6070c3dc87530da203e41c880830d8521760dc833f0c3216ac2ae885d11fe254435a89590d520d2c44585f105420abc46e82450b9e1ec439f8723050a07dc1b888ee911715744a8894b0b5616cc2bf88890b2a0fd41f885f504da0abc21d88dd121a173c20c488980de01cc159823b039607c242ec33f037206fc42e86b515f92216159823b0be1217630c85ab0d52212c42e837103420c544f88307181921762ae856106e20dcc0d0851f03620c541088bed179a3034603816305c2286a425c6190b5606ac354484985c22f32296c52d183d20d601b8fcc90371864313855d0ac20bf417f836d04151ff66208bc905a632323a2c06500ce072a39dc15502350e9e02c8745074d06e64ec81b90e751eee646838318e5109e617856518f5106e6138c89070631ba15fc42702b201940e542ab99ae05ec7e741b983720aac15f841b04da0d446328385071231e42138c14883716ac3dd82ab03721864313855d083621243fe8899170a206c41a86430b962212424c2bf00de0ad463b47fd883606e415582bf0b6a1a843fe884506a2211e60a838718f121160ae8079046e28d23fec2bf0c3215742b08611192219ec11d868104160d443fe8c4b1282235c0fb88ea8ffb0d440e746a18c3218442138c530cf50afe032806703960afa20dc2ab055e16ac2da82731d9e0a6215fc7fd06a2)))) (q (q (ReplayFast.packedGroup 6 0x3dbc53c85c115c93dbe34c84e1193e3dbc56c4f7592fe170c5724f6f8b3616741a881631d420c8a7a9c6cb099d3bde28f8ad89dab3a4c3514ec9886a17d23c8c2370f213a7611881e4895b04f41c6848f074a3f2425646c787be036c3634e9781d202c2726c3e7089e0f2a091c48f01f6048a425c033008604f46f5884b0dce1bec05b8005119d37ae01f813d0da915de2bb83c69a4303dc0a1817f022532a60738b24990703b40e54c7181d210d47bf48758aa621d2631c4e5123d21d60768c52812708e443a4091812602442de4c158bb63ada532c2bd11b21ca416c4461829a29921d1c46107452ffe2f183730d512fee31c8e528db337fc15d86d897f3184c30d867a97530f9c1e34aa98a2a14945544b718d22021c69e808a822b0b1471c410382a6045c08a810309bd2c960438ea689cb2c9427384e512512d8e0538b55849a025259cc92109ea29e2594c19509bd1d1e07a8746964b24842768aea964304dc7c14b0d9e0a1df4257410982123e12050c07d01412c262a581ca95df01cc03781ca814303240504acf87ba3c1255cc1cd03f1004e00d801302ae0fcc03c4227844e0282548c3e900f1238e04088e2951b044c63184ac85ab03a416a4a8b8246298e37f83c08ea30e347c487510749296e26c850088c33f242554317862e118252cc17d136d29161f883ae946b0fac1e449f789b214124ecc0e5015926de03f80a0936304e46388120911708ec03c4747826e222c3a349498cb21aa24a1c3e907890bce04280dd01590bb617982ed0c5524fe1b38082915303fc45446e18026006c03c40118022006403c400d801a001421186e1014124361f980ed08f123f6021838d1c9923ee11d859480af04fc02b408b8112022c2de48ed87e6054424d84be91cf08a47e248e3888a02e217bc2f71d91238613f80b68b9700bc2e543bf871a15bc1df48db81ba3a9a46cc34f0f6123561b88373041113be46a89b115b213bc53b48d5907a26c2274cb6309d2247c27a8a7689d313b4274890691a303dc0bf842a919f123c09048cd8e2607f2454c157022d22560388e9691173cec0894889887e11e243ac0ef1d39212e01983db1e0920ae04080b680031844000869a8fef123c5f540a581a2029204cc09916711f9e02380491eed1de60658b9e8edf2eb40a18c228eb304dc3a3c0f5023d1c1e30c8627033a065c1814703857e32f41ec8cd085a30b444158c408d8b051c09f8bc48b973c1437881128acf2fdc0bc8b6e8aaf034424bc07f013d10c62b08f74884b055c26343b181b603345cf43a1833e0a7a1c7cbb705a630c216ac43501590b4610f821b18590b06019803118710afe1f083dd196907d65db817717ed077e06880d916f1073e3f3894283831d1c569409b805e00cc5df4099803201740564083810a031202ac3e90381000600080830c22150434c40018862073c041852b067e186430882590d32394c27b873b1112198433b800100aa2f140a380991756026c24b8b5a813709b41604099870206ac5dd405580aa04fc04c809b030605dc5bd8f7f17fd026e12c809b17fe0e24636826d057e2dea04dcf7f16f603440e283810e0e32b45b681a7013e01f45d04099827e157c1d8880504b2026404d8c3916ca2a2c068877903062db47c08c6681f305dc07b8c668137026412c80f88133157c1d8826d027e01547bf809b15161de43778057013103e62bf84e101f1043e3a9873f064903e609f88050e76157c1d8876f021e248c47a87f7120e247c16a81e10b8203e45ba856707021e4c74a84971e4903e61ff813f07b62a2c633877d01ee03e478284d101a20364212410f830605dc5af838103562dc204dc38918d102661c48bf280ab16ac0fa81b88003186430886770cc2201439d855f07621dbc2ae8c05184630645d683db028612c43bc877d0e160b4402a800110ea291c53e8add0742058c0f081df021e1b145f68f050132031c1c7405587b6050c258877d0ef2319c3fc87f50fee015407980f71dda3c145f68087011a2d840648b868003157c1d88c1907b6198439d8bad028612c43bc870b16da1df44028c0504761dbc0008bed02fa2d8413681e118160dfc60a8759179a00fc78280c7019a02b40428b86800330142af83b11832050c1ed84e110960004541887f03c2026a000c1610abe0ec460c8c050afe16d412c85570f3a1c0c0c6809704e6172c20f80d50002028a2e5c5ed183d155e2e5864302860f6c2b98571008208547c7809b9e0a031c04d838f9efe2d82168c55f076230645aa84e10aae15744918aef14f62b6c52283a507fe058c16a82d1071e13445f6878510961ee43218af49113073c2c180830c221a642d585430bdd20be037806d06351fbe0328b208f77249c56f816314911d160a9811a8dbb29fc53e858114f5073e0e78431810618442a28698839f020c29586190aba15842af8611039e303472983b118f600cc36e8391185e07c41368239055e17b42188b6b0416320c3f7867b01a231141ec84631e9e010410a876d176a04fc36a443198f600cc2ae856104da08e415785ed16d61654105843119061fbc06883cf188a321c2318041042a051c41746dd8c22020c729855f0762073c30c85ab0aba158464686790ee217bc2f886dd08ea09a415982af078e109c1058c7f168a15bc62246dd8b5618442f786990a9a) (q (ReplayFast.packedGroup 6 0x144456b44418bba091c1578441206340c414d50558cc23e82829c0f50b9540261ff875296871af45a141738d1205ca77ec6931df93f160c18fc49d5f1a4475748e1819a2382802c68d20113bae2da900490a7170c7754797867e214a0eac1d50d811b6631a86d88ad3166c3cb8568a0a31ca457a504f939e278c1dd89be8e73190461990330e7e199439c5033858640cc61947678ece1d02379c3f308f111062388d9709f617d41a0843d84da1016238843d08821bcc2028a451f691ee623885f48b4b1e143c587b91e3216941924e8980e23a2218fc245063d17ce15785f2a09b09241044ee39d1a3bcc77144a989522b521d0c1a107410ee62ee83b8a09717742f850498bb61162205c5db08153b8e77184d2a08f40ec39e503d8d1a40f280ed01d205115a631785c10ad1411612385dd055e0a622cfcf190fbe1d04365847d0d46167c2694e9b82c63a6a7eec1631fb941062e99040a087091c14d50418ba226fa81fc4710bed1ce678a87389faf100c7eb503d8bca402281cc01b20713c4e18f8f130d2940ee39682d6a073017c08b5037808e01140da4f2f9e5e1f3281ac60d0c2d40ce0fb873d10ca0b9a818c2f304e540be1fa84789f9b1a2c12083fb1f99276604389d8a05b078c775879705b53f5e2ed84651fae342c21c502b81660a7a814c5d10d45409e2d882748893116c2245025822a3f041054fe9858e3fa2811ce971f5617d275ac23f05463ad23e9c7d30e2d40860bb8da0a03f0274697500386aa0d5c4d34f7589fe1a7238fc55b0b9e07dc38f4e6d86da3dd26d3ce6d0e76369a32ec65d0b593f5e23290031fad405e2e990169d631a442ee8eb0a03b3a4c612501b9e3e134a80cc357135d405e2e889bc9dfb177477e4b438d661ae45a150158bba3b4a809c351069e27723d4c22b056d05ce2ad84010f5105c60b981711dd93c961a681631e4940460b18486a01f1ec44ed4fff9ffe0cf27ebc4651fad2aa62938aa8a01b100c21d4f6f867e3dba7edc68b0c820d341618fdb1fd53f8e0488fe2a0171c743c5500980023b4a803c1d104e504be09784830215401630c82c506c63e8c0b58b8502ce3bb2662c65f1989400e46d8458a00308fc151825e9fff092c1a4433986920ce272bce1f1cad3ff60be8d1a9ff705bc7d14ff984a20d9c19c4ff783ba09ca2bcc6510af10b6618382d88afb0124025857c9feb16ec1394ff183f21c4638886fa9c3f3fc472e422780fe03440bc822686ef0ddc1c18e1e8203040408c424f858e093a167c02700520b3a7f9c1631fdd3fc61bc8e029fdf0d3c12283229fdb3c543e14feb869a3a6a3d4c5cd0f513fa6164802a9fcf169c1914fe5810e05d27f1c10902e93f86735873b1b453f7e3c084d09bab05dc6ea4fdb9fb61cf47eec4d10b461ee2390c2850e4215ca7edc68b0f0a1e2c3dc8f190b4a0c9a7ecc401090d3f5e201843c9fab15643054ee58c823b9212fc09d0b92097a7e9c07300da0ada7e7cda31a6a060c70d4fcd8b921d4a7e4c237056d3f160c48e1a9f6710042694d2d9baa38440bc8d2c9f63022c0564fab81ce02c26e8c5af0871370611b831898af37447d5818518ad04561b0811498af3eac0bf8dc09773315c5dc8185030e33ba7d5cd6902f635da6e8ce031b2a05dc6e84fa994620d4c4f543c380960f0c0154f0781d22c922f0c2070bc1122632e8f0687370e6c24445759e2a15d27d1c2c506c60cf231dc63b0c8a2b4a77ac2511de91cd617382850e461cd27d0c6b90d5e2bf24f6c9ed06a20d3450649ed949a0d544f6424f849e080c0ed4f95924e29fc04e89849f13185c306869a821f1a2c087472983c63db4394859a9f030a8c11f8c809d1717042ac81e3047e1ea438b8e8a9cd30c1c1a68e689ef7160439c4f758bba091c15782991d9e09c27b7c24b1f513c2e34385d3048a0d743a9873f0f0e0c9c30484d0815f02bc0448fb090a7092c785447588ea214a7b6c2bd1f45212e1ea884a8cdf16443374f0f8d263c3a1d1c3db07452a360a18a8c91fb0f4447e4f6b828e3db2662c69319890e6602583988ebf0ffc3af44ad87aa12b24d8c0fb13611d461ea875091c302044704f6781923d9a398c4ed0e61048e09e812288c3011c2304b71886a2dc2471c0cf11c50efe1ee83be919f04f44674099806a02627a3c0c91ef52d8e10d8f948aef0fac2bb493f88122d8a06ec0dd127d23b62a388ec921b154c48643a9880a0ea22abc1790aad1f0e2e687c284d70cfc7a340bb819202ea118c23104d53d960678f6a9def036c7b247af826e1eba3cdc6430f350a3e115828e8f6b19643da48db810a236a76bc2291f41020e06e808287df0fbc143459d8bca030c14f459b8c623eaa242c2af1dad101e7b78aed1f02290c15e840715d624842ce8485064a147c56c84e50bf512160b18ef6880f3e0452182bd1eea24847b78aed0bb2166c2ce887110da3e2430686a915ca0d2c2e0831f14f21d043658fb31f8a05840b18ad9080e12127e2cf891f02290c7b78aed0b3a176430686a90696166c28f8ad9090e11f42928acc9f67138427c8ad91f1f058c2674f899f02290c15e89210b36167434c84e115ca170453c8c9f15b2058c75083249f0b17647c1c65906e21aa27c0cf8115d616fc5724f819eea092c7b78aed067e0dac7854f6f92423dd435986af15d22bac78686391486) (ReplayFast.packedGroup 6 0x8d412c8fc90d0620141888f51104a209c4f0907d18813d4611a8311061e1a0c1518f5118e6164479a4f518d061c62799c2350b6a3bac01c8067102609cc02d8f0897df2fbc7758bf38f2a204a5f7c25906920452307c3110cdd038e07185f4871f2d84605825b18090bde35c8958846b0bdc11a81f085f72fbc5f9825b16bd08d611a8f45071e08d430c8627069209b4799860f05f516de2db8bac991f0fdc83442ff8456348a17bc55d0ac20bfc7a28f510456082c15782f7068e063c78b42f785fe3d442b08f4505ee31d41bd8c8e9dcf3b9c6184f5185fe3d1430c862703320bea742c07100de41a217fc7e70c32189c7a882ff0b5617c42fa83f50c3215743088e85045e056c33d85949ea31f9c30c862705fa0bec0a68e858b5615742fa85f107ea03b4117866f0b29322e61a8c7905a62eea45dc5ab0be908d621888bb0b56211411a8c8a917722ec30c86110cf200e43f386190b56158430885910b263a140dc85f500f230dc7a248bb9ede3d4445d4f6f8c32184433d48bb8c32184433c85ed03e11a0e30c86110afe22ec33c86829ea300e41f987e70c32189c076815b00f208a4640449d8aba157c24e83c8985b30b42b28c4e871f31d46a2838e917715fc2d585f111761a0e7d0868291771a0c2bf88a100b622ea450c5ab114217bc2a38c90917715fc3b0c5ab0bde1d8407786808d0715fc30c85ab0aba18445a688bd11762d442c08b530bde17c45f086790ec203bc3414f458c32189c2ae856105fa0a3c7bb47ed8fda3012799c5b504e60abc1598d229e1f232c0f1894e9dcf2d340f189a09883078c6204ec98aba157c7644edb8ac209a474e4c8185f60bfe0cc82fe906f0af431b824103c6320441b82d6987f30fc2b28cba8ad330645ba8bfd01a204fc2b44e4185a63902662c6b315d111262ee8448991717d463ec3f520d1318e63186b916a1318e2c086b916992e162ee8c8a96871ac43558aea82e714940b985110883110459fc6b30d6a2ba2220c44115f91f0659f86b516861aec5a9471784ae05ac7d1448181d63f2212ac3f31e65080e63184e515c105ce10183631ede05cc28882058d5e3d12101c2030692420c32f82c506c62e14773813109823b6c78782550c2619cc252420398fa197c1628363170a420c77586391ea2120c6628fa302d612040158205040605cc0f686b50a2225fc57389c50c861f020b9c52521063bac1b18ee7058a31f4116865f170a146c34990870a222b8c57f8f6f0c72422c6628f511ffe1204241816b204a2bd401584ff0b86080c1028c1513962be4553823f1f0205cc38b508b8a4a261a812d02521160452812cfad204a422e74d83489fff3bd47d68ef50e3e082a1e1cfff066d09560b3816b210631f41b18ee7045a0ccc12a83c3204942263398498a10f144429286bb15d9420e2928511210542163ca8348912722ac35a8892a10721f4840c6b510d941fe45c86b911753cbe79786948e933fa43a4507d8b22164c03c507b8a4a12fa226c5db089a17ba2bcc58b0af111261578da90bea02cc224507982ba12fa83bc65f058e18aa548c04b152141d60fb8edf0f3a3a34619502b83da40aa417c82f1f1541ce3eb8e8d06b11b3e46c86cf1f010a162e782848b3f19142cf4ee38802299464d844a864f11f42cf8ee3064e1f5c2d0c5a10d453ece23e8fb2a0e30ab423c506f87ce0f22789c2bd0c6a3c4a836c57f0f853b7e3248edea067192c819506b9eda3a3c7934a3b8c8628ea7f3c3510c8a11f40b184d30b3e3f9a834c55d0b29227678e820a8bfb171c12087410fa213b40b186950bfa0c922d4c5590b820fec2d4435986a23db2142c359186607dc44e8284a08f0af43d88635208d3a1611a81e48e3f0b2c12a833c899f0ffc2674701847e0a8c38f44cf89d6133c3808e849dbf173476f4bbd810e00aa3a1c5d306ae1a8a300c6090c020d743a18bbca0cf17642f74c6389e6318a832c36b0c2d3b261f583c6975f15645d740898b6202240558ec8a0c717bc2f880ef08f11ea607082910f5141862c0879aa0bf0984069825ca0bb0a9c7824baf8b862eba82dc5dd20b30abc3dc50578a8a137a82ac92709ea29fa757c5dd1d5d07fe82282af03fe17c4828c5f507ea165281dc49b09793b5676a87a6a0630fa41e4488b87ea222a3afc4eb0b9202743af4ff789da29927edc021004a05d27bcc0c308b10a2611581d705120822387c6f90e1e3de25a0c07d016d2cfe5a18b3f0d5e2d0274dc6390d3139fe1368ca89cd3100c23284389c971a24271847d1c95381e77a86271e423bf26e9cdf303c640ec3e64d2b84a239fa532c47d18491cf603a81ca8e73058c2738fca8cb7177412382af206115a63d5855681231acc04884418d7a2bb2048c6b3069a0244828898681231acc495905515fe19847ad82dd062a1a34184834d05860c7432080010122138427b8ae31d36058c39e8fdb0e5a21947af82d713be2b5c0ee81ed08820dd44e58e691ba61ce434b8af90bae196c7f140918d6624ac82a8aff000219847ad82dd062a1a34184834d063a1a7457a905715c615a41ba89cb1cde299439c817f030a062457c8dd31c0e34ac2eb809101ca099c75780ac8ad3177412382af202a3ac42fa85f108262a0c23b857f015a3fdc2b450578d6624ac57a85590cc23d6c1a6868b09923a6c39e8ee51ebe))) (q (ReplayFast.packedGroup 6 0xc244f586bb13b90c2602d884481c7219c19682e30612272c04d86190c2219ec33c823900b608d443080e311021dd2184c86705c6221c83f8309108a27a2184c09b0aba318c1848c8c910f219c1718f51065a215c035884490c315742b0822b04192116422804910c11f163e28c0c90c316ac2da83671e6e211606e86271de90cb62da85ab065a313411a88611089023601b85610abe023407f802a865b0b8c19686eb92c6278404d856103d21f8a196c88705c6219c4f589e10b7e18cc2ae8561046a0844424809b04b2237c15d830718f2317c622832d042e2fd44568c0d033a2e4c06688e10dd60aa2456c17b02ee3cba443c23501360dd463c838518c9219e000809b0ac207a41838c2f05c6219c63c884900020d9c1a0486793c2078c4b148618aba1584117820c9093026c1838c7490832f4c5f5856f17bd1f865f88bcb05c22fd23e2c849180d0b8e11a827b05c60dd404d830718f10b8e04d85b50c4e15743e282e306761f840fb8b4912aa2104000826d16a218cc2df82bb060e2fd45b5818102fa3cba420c2e30f8a189c2da833b1db61f840fb855d1692026c4cf87e3860e078c61747e18c4e16d4171827b067a15742b082350422026c62281a1070e301a171c55d0ac208d413d821105c6312c1968c4685c709ec11a855d05c607dc45980dc8f8b09ec11a855d0f8a0b8c0fb88b301ba026c2da8627067a1f8462f82e117aa06640f847e18c4e16d419e809b04fe0c1c5c9819d03e11f162ae8561046a09ec1088c430aba158411a827b0422026c1c28c448d7f3074603856f185512c61ee83e3196d12362ae85611f8d11de4958aed09e62bfa1d5c3c719650e4665985651875026e04d82350b5617c411b82a485c7210445a81f7104d0a9630c8611182e0c520f9c7ed185503760b3816b1dd9030621d8504813703742958bab0cea19842ae82350ac208ec106857f013617b406082350c3216ac2d986250aba011c022804b0fc6210445688b508b21294433888707762d5c65f8c51173a330c5ef83df03e6033c2468deb05c61f8431986be8183026c2f68bab0b22037433a855d046a158411d820d0c3218440608c5918aa0e443108c07054a14ac330855f1762291462780f90f8a2fc420f8c471cfe2d9a1c8cc550b6600ec01a8f5710c2313c20f8b668563056418940c18182026c4e582af046a15fc4c38af50f5a2832152c1550625069e03683128183157411a839115f1026e5d5859101ba14ac33a86610aba08d42b0823b041a16ac2af85f50f722f6c23b83ab1d9203040d38ec101360a94158839183ee2832158c55d15f10a9606089ca85370e2460c409b813631646218c4f18a22ec41ed80430286272c25882a520ba1df20d3c2350aba011c42088b5104e1a840fb888718b22f4c2478c50818308ec11a83130abe2eac2c880dd0b56189411d85f508ee16d46428ec10aba08d42b0820d05320a6c30c86270c22019c61b81a7018226e206ec55d046a158411d820d0afe16ac2da8b3d18822cdc5128c7307221eb44cb8001055e09c4139829b05e60d144b680dc81c716ac2da82b101c60a6a639cb3d0aba08d42b0823b041a31045128b370afe41143d6899698832cf45d586750aba08d42b0823b041a31cc2d585b5053217b46204c73967a157411a8561047608342d585b518e617b40d9829a98e72eac33a81c3117631b60758f8a98830e840e149ab981614ec6364825846a16d431385610abe20944d58827069a26cc774833c967b2eac33a855d046a158411d820d0afe0c4c0ac8b3d17de318462089ca98c308d45064c418aba07dc57c4bef98b214ec6034b3d967a27742b18a249757157411d82350b2a01d418c4235846a0004308869b068221f4775401181ce004475342fb871e0bec1c48c6918da2ecc29d80f8972f0fdc42b49998d7a25622dbc5b712df060c0bc8baa914316ac2f885f503e2218e11d8c7c90af08e483443ed8b560fb414383f10bdd206e2d585ee8d07158474e414d9f16072c0a68073103510865ba84211969183e07388ba846b183c3418863046a2114073826d1cfe3f2478b83468d071a0c651460f90c600d47758345046a08ec4318035060a160c188859111420a84073860f0d023cd41578815106e215a450c235100a218c01a85ab0b6a09c42fa80e918c21a044cc82a3190a209a431cbef1142218a45ecb6f1926107c64c4863846a1a0c2da88050b06218c1a18ca291432fbc11a8683100a0c3c188896f114209641a18ca3186216440f18f3491431a0c11a8bef100a0c3c4b785b5133209cc157860f114222f43b0460f846a1a0c30c85ab0b6618942ae86750c1e17b40238045009622d4413885708b2129446c8867110e3fb439f48a197de08d42da88050d060c3c4b7899904e622843b0c05b0ec1266611a8683102a0d0c3078ca292df0c142d585b5172e25bc139834318c217d41c480ed182125be07582b1056a0d0c4b18999134225bc1a782450b7e3c4c8238b6f1822061c7874b97818e01c433086190c4e187c2ae861104b20d0c7738ca318622dbc33a803104b6327463086bb01d6038407782b118222e5c64c8d23028e00f41ef8c47042a2c347b5848b088a0e6464a4bef97de01947754bef97de08d43418f3304b23f246208c7305463d42639c5ab0aba31cc11d90509ea327ac35c89e89883) (q (ReplayFast.packedGroup 6 0xafc2468c4e8333028407480bb0dde3e2c2a98551196e348465d4193814203a4649829b18d208dc2f6826d01bf0adc1528f17068102860508c6901be0a6a099c82b1735037e06f80a118d2068c62781a1194a09f42d585b5053205642d981cb0a8a32ec21c88d302fe06245fe8f7f16e9037e0508c6901760b8c5b680e501be2dd45cd80a500fa027c0be819517f902962b0825904b63dcc61c40a18176068c62782e302662db401780a517360ac45ba807d038a30640ac82ef0326028404f842104b232ec3418481187209ec10a8ecb0332153c5a08bdd196e37ac373419382fa064c5fe42ef838a30640758159014a2e6c1588b7500fa02ec0d182e316da16ac2da829f0902096404f81890396151465d41c5814a2e6c1588b7500fa02ec0d18c4f05c601040998cb516da00bc09f8775030630e405082150daa1c2437380b908ba0712158c0a5173608dc0d18c4f05c60104099802f0b5616d42b086110462039c61c8215192609b473f82b717fa09ec14f80810562306409f86d50dce02da158c15903963cfc1b38e53068d0296158802f0346313c05d82e3100a30e410a813300820bbc60c813f16da16cc5ba843b05f609640008569014a10844fb8cba85f730e410a80e1046e0adc7ac827b194a211c16e82e517ba053c6e087e906aa0242177c1a302b208dc383831285c732d406d80cf01aa31a45cd8b7505631f8c64941a3826632d41168d230346036c0678c6905222e6a099c3cf0265068e0d1848d05ea2f7409b82ef194a0afc0178f050df6148418c41a3845a348c13d856103461bec37482b118d20a445cd8b41017a2dd42218445046232cc61c8ec9043e32f2158c21d1d9e30e205dc6f70176068e1e4848c817700bc627804105c602ec5ee81370c42068c36882fb056232d217dc0bb17ba03d417d86f707e60f9c1d58cb68563036c06c8c69183208dc15842fb81762f7437b80f50c32189c30f855d0c220bec65b86a107320eae4678cb285f7313c05d8bdd0c421bdc0d187a50c32189c30f855d0c2205741548cbd0f5e122c1cc8cb30a8e15bc26286610b0d068e2ae855f079e04cc0d182a9197a0f5c2c28cb2855308ec33a8c7c83470f3c30c86270c3e15743088cb707aa1a8437541338aba1c0c65a40bb8dc2329405d8b7505f6209205dc6e50dc2329409981a318d20aa41e7806b0176053c1718dc1008e313c020870d005e15841188c39039a08540fd907d197a15bc65983e907ce32dc65a81430da61b4217dc6e5026603245a042a9817608dc0a7804700f206640d6803518322e6c5ba8827168102ee2ae855f00e2038407780e7173632d45ba80bb088611141d541a38dc232940d180d70e21068e627821702661b8465280410e4a043401784610ee2068c3ac86d083471984150814f008e0f3c24e8cbd047619d403c8199034600e401a82fb05511dc63708ca5189e0104017855d0eb21b441e7849d11f632f23acc13f0e23066460c446180ca01bc03882a11176118414d41338dc23294627813318d209fc412470387be1c0c65b867511f51b86099831986fe31a2099c237029e0b8c62780410f4a00bc18c8133196a1b4c3708cb702860f7c31086d08dc3198402a8675196632f4381856f0436161a099c14f046e0c642f68f8d01de3244370849b02651b4e06c80cf1832065c5cd42e3989e0b8c1788ca505ba1c343108805187207347ce81af1735188610a821718721dd463442e385ba1bdc1714521846e15742b0820d07930bd416e82e38eb22f7215fc041007e313c17a8bdc83fb12c415f83d701de2a44659413b827607f416e82e105c62f720fec81303f90b8e0cc8197194a0b8c5cd41fd860a07b430c86270c2207f433c8c81197a16ac2ae855f145a15bc65985ef07ce0f241e387710a422ba42dcc6b5012107f611c86190c2207f403a806700be188483441fd860a16ac2d981fd109217b4022804b0fce32d45cd84590b7232ca0fec3050e221dd461c81cd058208641fa83eb07ee32d46598cb70a6e07f4067819f173507f602086d3161a224438983bb03f9212611c80eb0c321844834867b0cde2e6434c4711847218642ae855f0c220f3c834867b0bda056c65a83d3196628d42598eca82771c441c38c1902a604ea423c04118720b040e68e46904f032c412c1ad173512761e784b107ae1274659471188622efc1698c38827710c461c82d3177e07346a2811717ba03cc170813b03f21c4408f48139026198442b83f70cce32da40ac33d0681204e3328cbc8fc7021405547759db6324a375c399196507e610c82e103f10c261aa89a285c715742b0827b0506084462742358196035c5c8409b845e31f2048c09118c2026c17180910696209411a85b50c4e0cd4842884485c731841a98090846b3184048823501370d3404d4235800215840f482e30611026e048837b18c202441a5809b046a16ac2da835307020dfc4d98c0d18be218414f8c45032e0cb61728bd68613318404883530dd50b8e2da862701220d2c19e8c6101360b8c3f1881510260372171c8ab1089024611a80911419038e2d585f501da19ba048c32d1092219c07183090122219c19686190c22026c33c85910472016c07182e3046a209c1ba8621108d024607182e30eea26cc04889e88eeb038c433832d10920c26157834681c7219c17180e30f82) (ReplayFast.packedGroup 6 0xefa0dec44301962e74001810d0bda2e9c2b286190c4a2e0c14983f308ce2e84252848f160a06f4497429381962e0c001838d021a17b45d3856500a60a4c5d0848f077a0a6e3ab870b07490a4e0658b83000615940868051018e15741468b8d077e15bc3ad88a50e261e447be8b92851b012443087911e8908d6227825482cb114412a40138352004a042c003073e0e442b78c2c8027011401a80851dda043406f85ed0ac208c402680c70c4e004c22980c504f60a3411a8255035e03cc00185b30c4a15745e58bd117a62f7c42082d5039a0e345b18a4709be059438642558aba157c5d44235821a004c2f681af17d5059600180330aba07342b286c302ca2c9a009c085018e004c22980c4823f0e341de4013821a021402280351dda1894313811d02160a4c11a80f3021a037c022804f018e1fac08f848b0332004c17282e1194e31e4467823702aa0954656401381e6312c62882df119e311462c8237002508d6086829304f60214055804501be158411880510dfa1c4c11a8c470ac208c401a8051018e0b941708c3518f2073411b85ed02aa07ec03c8cb107ce15bc65342358e26311c55c8c3083773fc408f410d81ae08d414d83c90376011401a80851dda04340d98c64821b0de462f810d0e762eca086c11d0c4a189c086874702160d340b388f4879306bc5ea43ab80aa3322196c0d100ae1b7c0bc89b6862f0a5c05287e485f703dc2e542f5923a24941dd891285a330040bb8bc68583334c0c28bc481fb011c07e429b81ae03445b442978086010462842918142331a113c145190d084e1098d2305a107be06c877883d3217457341c58c32189c2ae85610416083414b82fc834733543fb8cc8832f31141968c78820b16d42b081e9020a09d20c9c05f039506463128627021604ce73f8c10824b08ec76041058ac2157c02280850056189431381970322042a081c1a10d5102ee09b9052814b0bd424640a199a6123c5f4400387da000a04fc09f155e13b455b409f89e6139c5584099813229cc2768a70813313ac27a8ab0811b16ac42b85f480b3011c082813a8007027c5df808d17fa03fc02c8003197602ec2d985490a8e306421c829b01320282046c08d1736016405d852b0a92151c02a8c19196a32cc06583d311c6111418b40a196ea02345cd8059000632ec05d854700aa32d42108cb3088a3d1a046c059000632ec05d852b013e2efc022808d17fa02840d78bdd0a92306409c80a516ea108411340a58142000c2d9843905e5028602c8547017501660018cbb013e2efc050801f01fe2ff402c818116ea324c39d80ab0149016665b809f177e35145ee8059024a028407f8bfd003e02ec081854b18310496245848f0389040e05d852b1362031c0688b7508e202b2050c09f02322efa02cc00300b2155405d4059800616cc21c8cbb013e2efc30881030d3213a2001c0bb0006151460c40038176027c5df855d0abe01645fe88a9196e000c1e783df07aa32d4659846b078d000e05d80030a8632d2001c09f177e01645fe88a90326116c04f8bbf03fa2e6c0658cb70b5606945ee80a1013e2efc0fe8b9b02661ddc09286f500060482099c09f177e04cc6c68c7a824b00f42ae85610eee1df479686f51e0a0494090821305ba001410680b703de313a02cc1930176150c2a08cb5196e0f7c06c8059026631ec04f873b177d04ce65b8cb507be02ec295809f177e16ac33384af1a8a2f74050c2fb0bdd016605087771e5a1d740d1880518720b0402c8213042a08746278c691a460a4413d81328327027c0c98bbe873318643128047009612921c3c0451d790a6e04f8bbf030e324c5ba8e7f1b1a31a41c18c7a8177027c5df829b1832054c7658c690e7602ea18cc5b30c4a2ca217dc55d0abe122c2478a3519650bc621a850685df055c1f984c485c70fcc21240fd81fa3bb215fc83d13390ac60a98c82854b10d474b429b813e2efc39d80a0853313c42798a8883fb011404641c5996606662ae855f20dd064e09c8d4517b904ee2b0855f006a2ef206fc22b0522348a052c0bb18d1027e04f80a51831027e04f8c7b0282037c09d8c4f10c2066c7a240df98d2027c05dc38518f5029604f80a1870e31ea04fc09f18d20a6c0ca80a4813f029404f80bb014a02840c1818516ea31c465d409f814a027c5ba8e7f192502ee0ca8c18813f029404f80d1019230640c88b9a813f029405d8b6d01be027c03e81a91735037e4028c39014217b465e821f034600bc0f180df026a057465b84b10cc63d8206fc8051872028407782370bda078c65e821f034600bc7848661192220c460c813f1ec220040fe40a5814202ec5b68bfd03262dd40be80a518d217b465e80bb16da2ff40c98b7502fa0294634823701be30640ac80a10b6a0664189804f028604dc52c8497196e2f7420b8259121a0bd4178859d0901029606980a5092d066606f8c19100a30e42bf819902b22ff40c98b7502fa068c05d8b6d005e08dc78483130cc207140648b9b008a0a64000876085331ea438341c5843e125c0f18f608333028406f8c1902b22ff40c98b7502fa02ec5b68053092e09640528c9318d23b6c11b85ed09023c2461c8313197a32440f181fd06de154c44940df97fa064c5ba80a101762db42ab8259014a324c634823701de17b406f419397fa06640c941a38082))))) (q (q (q (ReplayFast.packedGroup 6 0x41405241258b661894594810c820b16d4138803505620412091c0ff0002003c005826d0632043463780cd033e2e92086c20309ca2b6207fc00100160bc40264051801e031c0288f8a814b31bc0668ba480a301342a5800e809b003c00580a500a2031c02640a5818e000c1cf85b30c4a10e479f82f31efe000426f84e9199e033c5d24051801e002c06385b30c4a014479f8f7f0002141c82b850480a3003c2a28050810309b41a44051801e031c0e580511e8a21840058081001e014c2d585b507423f4a029c05f0c4e00d43128001014e1404776816902150146040800f00161894313805100a6236c08580010a8a296a040c745001d01461d88b91019e31aa026c5451f15003e0058013021a004c07f8bed01f6029400580c70c4a189c007801b003e042c753804d181606f402883f5024a0a9c009800b014a03fc5f680fb001e1894313810b018e007c753804d181603345c381bd180a006c0288081180e07340b28c1d181a1f140fc87130dfa048c7a78c2280a3004c001839f03e60142040c3f5045e3b040e240518026002c31285b3003e0b5426f8c27124613b456d404d803e02ac608400f80262fb4005856100a62e1c0668081181608c42f68c05009a08d4007404d8ac2014c2ae828f0369003e0018013183a0e34615804d00a200cc60386bf039a003c361874d0e1a0efc05a81fa81ff004c00581a9170e03340998c0a814b002c00980a501fe307c06780db170e302c02981fd032103fe00580c7014a2c94000801300060e7c09d80ff051a2bcc608826f03e60aa4121413b8026157409d80530092012c4588b870d7e03342f68c0a814b002c0098003073e1584308815b032e014c5c380cd181608c42f681f3014a000474b84350d3102962f682350149065e0ad80130016031c001839f0b66189400f8ea705aa000461384df03be0a340cb81f30bda0aa40f8428d984606dc0cc8ad5091e30720efc013003e031c75381bd84de30420cbc94d1656139c2a38b3482b7004c005810d983e033c06d8b8718161f8c60840a58aba15845a381b5051e1afa029c0350ac2157c1c3400b814a002c06980c91722004c1fe400b82b604340db8199037a004c0638003073e15742f6819700160b744308f8b179a308c61586bf183a123c58788050fd9002e0cb81bd014a032400980c70016037c7c58b868017065c0ad85ed021a06dc0cc81bd0026013c0298051018e000c0ef8f8b1846301c35f8c1d071a123c1e08a8b0eb6002c46641df814a03240098bcd033e2e0a0cbc15b0bda04340db8199014a032400986190aba18447a2867d10c2065c14981df17ce2fac5eb884105190a4e30c86110cfa30342ae8c2318561afc146c6691459077e7a288610c3217b4308867d036e06642ae852d145a284c7b1848f033e2e720cbcf4510c217b40db81990f8a065c0ef8edb17b20b8462341df8c32184433e855d033a2f9c5f58841051a0a4a0cec6190c2219f414d81de832f3d144308b93033a065a14dc003073e0b846288c5d185a123c3348b10836f186431281b70949077e64382e118b102162ae8a05140e02143fe415b814a032406a8013183e067c5cf410d82b6029406a8013183e06f4086415b818e06f462981de821b056c086428d80060e7c2b28c2d084e0b845e841df87e6029406980c90026031c001839f0aba2e1c605804502ca17b406f8c070d7e077c3c8803903e6228a0efcc2b179a18642ae8611181a3d1433c82e10cca28b20dec0a5037a151c06a80130a92307a0dec6190b5618940de84a50a1a095476485ee837b029400981bd03be0a6c146854b17990a6e2a58c22851b14ac06980c90026013c02980030a962e1c6058c1d0bda037c1c6848f0d7e0f043aa87770955077e0de80a501aa004c001839f0b6610ec60f8be3197e332c24785450006333c2118a74837b029406480d50aba157c0cc83cd08ae2e7a0dbc3e70d41043606381ca814b004c5b080a5033e2d62052c0a500262d8406380cf019a2de45b4854b03962d6c0ac828c814b02945bc80cf16b2004c0cf8b60814b004c5b08153018e2c22009c05300060344065810d0026077c5ac85ed01be2dfc5b3816516ee0e342b780a516ba06a45af80fb036e06f41e086ff0fd506f60b28b770916123c5bd854707e63e7a0dbc01301a202945ae805303be032c5ac810d01be2d9c2f68b7f02ca2ddc2b781b700060e3402280c716b606f42478b7b07e61e44146c43116d607be1698b64837b298c3d741b78006157401c88a30aca2d92052c01301a2032c0d78b588027043406c801303de1f8c64c40138ac2043411880cb000618642ae86110bda004c5d38b8b0aca08d45ce81bd051a2e8416f804910c20a3c16e81b7014a19f45c9829b0cd22aec1dd8131162106de5d08b9d036e000c5c18751170220d40da42df8196004c1468ba1046a2e74001810d0bda2e9c2b082311716159430c855d0c222e342b782df0cee2d1216fc5ed0cc62e9a14dcba1174e18642ae86110cfa2e4c149c66916890a360658013046a2e74001810d0bda2e9c2b082311716159401a80c70aba0fcc4768b83051a2e342b788a50f223d145c982e1144d06f601a80130ac2043411880cb171608d40de804708862e742f68ba700a6031c2348293171a08ac05280791726052c1698b808527000c1c685650536) (q (ReplayFast.packedGroup 6 0x3dc215fc2bf050a2c8a07ec13d0286359200ac01501f90f2600a884481bb005406e43c5802a41f21e0c0150e910efe00a8e06877b005420543b1802a3fa21d6c0151dd50e9600a847485570054155416d802a05b21c8c01509b50e1e00a8cc086f3005463b4377802a33321b4c015195d0d8600a8eee864f00543404319802a227a181c0150f950bee00a8f2085c3005477842df802a3bb216dc0151d5500ae00a802a80f3005403c428f8ba60a3a164c1f705910b5e3198c0e8597005431182cd0596092c20542c99dbe3b8479342a9841e3a44117867e854f156431b82bb0f6d082e2f185df04150a6e1b7889c853300541f98f1a839b073476b42938c8a0c9a147c6451da90a3631a8dd285131a4c695428589ce0a62140c56120ed09f62e98600823f0f4408f427981ca3e2a097c2c9025d09d60aa81570cfd09c634286d884c318c4772425d86ee387a12dc03311f9080e00a83f70472227a0fec38106f638120b8c01502e234f20fdc6390d3d079e07a81370855074e2718c9b0f7d0736751858b0772239a0e5ce990955071600a8fe9081d06de0cb883f0aba00745e78c9700760a2475f8fbc833b163c5e1415b802a222a091c217007e04f41f187148173223440484ed116d0026374874f017200241de41138cbe04c425241058ae20eb422340ff85f23b6417e40f7805e00b467240ef850209fc72840979aba356413e8d5e801b2bd40f186370b860af4120800d10a640b43c987991d2a1c74192826102fa24aa006c24115ea078c2e1857f001a1b3c4e580970e5e1c6c12e82a12095025e15e8af50c6e166c16b8f7115fa0c14506863908bd003612082bd15ea078c31b85c310fe2bfc07f8df3012e2e8c16d80f7044a0504192873f06b61c6c2b5905f04c20f740c4800c812f170c43f80ff1be613842bf824103c61cbc1ad871b0ad60974130839f0542025c2118a8301de17dc4b6903f08de16bc239888881ef170c57f887f01fe37cc12082bd03c618dc43d8ba305b608940a080f702fe044c37881050e7e0d6c38d856b20be2b3a082c37b1ed903fe12082bd03c618dc2e187cf0f9a1f1c1ad871b0e5a3a542b5825d20be09845d182db064a0f74110817d02820bea077c24103c6170c397871b04ba0a842f840bd8046009c0ba4093849a029c139406b827a0482034c27904ea074c0f34067802a01e43c882390cf1019600a80ef01261e4433c405b819e111405e403b8bae11bc2c685ee802b00540ce803b20fe048c01dc01500b5003600685ca807300e429b853b1afd00e66d5853d1b01005600a81c51d06041201ac34d2065005e0c1817719fd00560db8f85036e03fc00a801700d600d42ef86571c9e149c29283c4806b00d403481cd036e071403585950bb217c4150803b007221344288829148e16042b14039807220cc35e883a8077071407f88190d7a207201cc037115e1af444b4037848a0a1201ac06900ce073418d81b701fe005401a86591dfe0b141b285df1f5d00d60e2806700ca072c07f833f0ec601a40e6831b006a00e401d806b03f616540ad81fd006e37f46f48d111c12096c2b28810806f01a403381cd063603fc19f8763038a01940e5806b03f616540ad81fd071200dc01a8039007636446938e551c7a060c2b2880083fb384c1c48e5883f701a407f801504120cfc0db85df0cae15ec2bf80ff102e21cc38c880e83f30dac3f441cd836e3e140e641df8c6e3b420e6c1b70c9e18e40348067062619ec0e2806b20f507160ce851510f907062ec85f0836f21f40cec19d0382304c8408bfb10b1067635a886d01fe205c60981c11d3613dc43485d30382304c74d84e10d0e0ffc43987f50ab217040db880f1e1a067442141c18d6621da0dec35d048a40420dbc3ff1d1506760b18f0a832f175c2bc40ff81fe304c4398795101e0674416819701fe1ad44368bfb10b21fd404e8067006a00e403481e3060e0c4c68f419d81fe420443981970f2a203c0f1819d10f218e434d8e9b006a00e45fd88590fea02742a28d0d06820e041b08b8e833b1abc07f40bb807e02ea0ccc6510b1619da0cbc8770d6603fa0c8c5591e6105a66c08d1902fa372a0adc30d060e20ea07fc0ff02b621f20b2ca5d0999056e3278bfe8277360c7fe8dcc81ff03fc091885511720c344558bf30e520dfc41b413399da35ec0bc8d6c824b05146cc41238a2a041643686bd10ed03fe43e8efb10fa03fc1b482510bc6019c032806900d63c7439940ff8bc63bfa052c049008e18a430d83028143012402285bb0b5e0a7a042c4f71d35014e0b382cd1de901463468f4a809b0b24085400f8d7a23fa005c04d0026003c5e6800b018e000c1cf85b300a22f8c0678b8305e6236c21c81cb02a6014a028c04d0026003c5e6800b00a210d479f80010a0d01460078be9009a004c5e6804f8c221a64092404d8026003c5e6800b00060e7c2d9854b17c6033c5c182f30a8a10e2007c00f009a152c005804d01423a5c21a88db009e02940638ea70b562dc430886990219013e005804d01423a5c21a8417018e3a9c00f8b2500a2003c02780030ac208c42f68f4510c2314c0db8f97033202140ce87e118fe32244688bb48143003c0638c5301fe0004028804d001e186430881b70332049466380a1020a17b433e81c119ad0416007800101fe0494091804d0016) (ReplayFast.packedGroup 6 0x10ae3618aec853b1aec57f420587f63a2a0efc5af0be902de28d80b702e612dc0ef82051d3613fc4b6829d179e3a6c27f833f0d0e1ad4438840715b2280c4bf8ae7076210042ee86a113890f4e32383d283bf02dc0b984b711022bb45718a0d0d121aec57f8e9b067e13fc4c3896d07622bd415d8307154e17740ef840113962ebc39740b78a3602da14ec6b5153d02fe2ee80bf053902de1a28bcf1d36138405b86b514862b64573835108b210ac54f44598c8640a43eb8ef308b2248205bc3451d3613842538a4d15da2b8c27f892b016e25b455340b782c606fc39c80b70f161e3c78c853f1fde116c78089ca8d9f10a42fa46c38d5e2baa228cf9b0be90ec62f885f508e60f121b4ce8f08a107be5b581ef16b50a5633283290369038602280e08517102406241ad85160a542de412d808e04b40d6836882431ebc09080fb1ad10d963d7812101f6359a004c7af00121bea165c51b0a0108a61d882fc827f189c1654125827e04920e8c65906c904e609f8138824708a40e840318062048a032c3f300c907fe2ee81fe820b173408246a186a61c0234fc17b02f22df2320c08b0c811a0624d81b48cfb2ba43598aec8cd3139c2788a768ccb1a4c763465d8d260cc406e862a8c8319047534651967613b458f460992262a942768a9c8c0318046bd86091b4518063288e1b02ee377209dc2ab1855035e09d80d70c0233f40c48d668c0306040bf8ce48af7076c17045698af638d42b48d8481b31a641a2409381260d02069c0d301b1169e2d3817902ee33aa2bec57d1ae218046e4457d8afa18040bc8cf08afb15f46bf465780de0c4a301c6031c391946304817f1b89190613385bc802f005c406463d87ee19e22e5d07513b5159630886270c4a0dda06bc7b3027605ec0c38ce281a7035c0694249849209ca06dc56501b5114e2298ed704e503be07785ca8b3b167470d40e781ce019a2e1c4451ecd03fe1b780fe81df03bc2e18d7e8c4309b47d540ef81de172a070c0e100cd16de4e683bb137904ee2db813a8b9737846d681771c6103be0c2817b1ae1025e07780970b963972304c18502f635b2301cd39030636922f2c3470b090fbe1f785e28b5b102404a459d8b3a34d40bc8ddc8af715ec6d881831a8515b62b685e5030e061467440178b5a005c0bc8ce88c0305dc0c18d068af315e46a445e59a52060c6ca45e38b6610e22efc5b3087d174e12b802a8b970a0c72244f589b2140a15fc285057e13d42768a8685bf189c31282de8b8705fc6e445bb8c7e190431e8a108987018c02f84be86fb01c403684c284170df473741d183a2082a2dbc7b31aea05e467a45ad802e35a22d3cd01030635aa2d0c5b716c225bc5ad817716bd16760c3817b1a05166e67d81831ac903be07780968adb380c2b68d768b1f0f0c1a242778b6a09da132c2650b79163621c80ac8b0f367c0bb8dd88b0b16147e78185030e33b22c2cd131f8a35ea1f4c3e9079515f60be8d168af706140c38cf68af3060c0c28ce08adb0624687456983123472087c241021d0d961b28f28805b00bc018802d19cd0b3e16783c681ff196407f42df82160b7a167c55f059d010601f80408acb035c2b640db8ada036c2b443a7806215941ee83a68083010401e8d4c8ad700fc2b54571834a12922b5c03d1a95049628681248903011424040d98ad635440648d0e81a3034406c80d5019e336206ccd170192354a068c0d101b2032c66e456d9eca3bdc6ad456b81a2032c66d4137827e04da2b4c0cd1aa5034e06680d319b104de0a181371b7104e609c81471ac501ee03d856c8aaf1ebc79d8b2085a716cc21d411f888a238c376811e82672e24099400584fe001203fcce51a220b4c686407d80fe01f46a74551912a314a2a7c6b51279152628a8902873b0e74015440b88163eb2248c47d09222992144c3c90511110e32884428a430b8475c415b82b203b40ad450d8286051c0a48d7883ab07541ca862a81eb123c07a8a8c89c717947bc44df82c60a4a26dcd6f1b8e060c68244c59aa637dc13f8e008963191c3218645142112760da80c30a51125e69f853d1a3112360be81791af91206070807888eb11d470785371c1911d629e853b1ce111a6023804905f10c860b18f530641119e23e897a88c33a4c814400d930e0034526445f9d3e076a173c1ed0c8e0b9a22ec16308fa059222cc1631f950c962a686f280ef01dc03984be864715941ee8f60816f3a347798163016e13342d38324845b09141ae832284130824116822f0cf1115e35c8ae8875f0af40c8439587e20e541d74453848e41320ddc13d095e20e403540b789ce3e3a003c6430c8a05cc5684005842e1c3c37380b7000a001c0dd445186ba3ce2227c3ff09d6132a190c1630641110e31c858b179e325c2be8c290cee0fcc0ae80648843058c74343218fba1d041908609084110ae4b684fe881719442c58bcf1842102c60b4427867e1a4c2ed840308ca1b8c4b68239056e01c40708fbf07ca11641438c15065e3ab2210c1650646180c2d042018402163c32e440b847208ac2d643e588063efc07083e508b10ff635e8b1a87db1a2480443d7805a00c4019802f1b16339c21b8d8887ab193c33d423384660c4a1e9c35520390d7e1aa8f268393071c0e4807885930d7c16443258c120c921e7c35708fa191480e43cd8c6a))) (q (ReplayFast.packedGroup 6 0xaf4318839d8d1616921cdc9d3139a26f40fdc1631f6507360e68ff481b303640fd43478b2241c2192c1ed1dbd00a601484bc863f169c37b42ed84da190420d81de85873fac5104205932a2a3c55b89db040a2cd2149c5dd0105013618f86e48053129c026864f0a4e0a4c5ff87e91d363e14014836b09c20b0c28f852705da2aa45808a4f141e10040b18ea11e490bb61688a3914a627bc523864d0dd10a4e026851f0a4e129c3f48f8506960dac1b9802905260b0e496891511d623e446b9075128100a63f4883f032e250c014807711a90a4e04f8a4f147227bc5298a5f148e1934375409f813e2c0458582c3141d027e1688293013e194427685cb14450b46149847d02c613343c58f19058f3fbc7f589a6852728644e98b1f20ea2aba116c3ad09690136026892083eb0d04741404d809a2bb209fc6cb0fa20b5a026c13f0aa2013434986c30c723a0c74d8f0d08163d3c261889500ee07d427f80b10a3a135c26a85a1064a3bf415b80170bee19ac194822c83eb13e41df84270a5106b61f085890e4e118a02ac6af0d6e2c2a026c13f0aa2013429481f50d1a3a6c44d829309fe12fc4b6840308ca05447e984e3093a01540d642939d363a0c346800109fe25b41318c1483eb0134294850103ea3f5c2a8813f021a225405883470b3907d602685290a02176c09f8551112a043400e889b097e055c06b860104da25b47d880c785a2309a026c1f51d060d040fa851d112a18e464f8e9b064a325c14983e909aa135c74184c30d2204fc2a880011e9e40541cd80c7063e12340d881b306ea0bb40268655185218ac1638b5507660e7218fd0132031031e28e84d70d22405480b8895064a135413686d3018e17dc25f857f0cd6054415c81b506961a8c3ed87d71e2a3a343cd85b7063e290a1cdca4704a6275a0fac551027e07d47a7829d868a18020fac39b068e141c27088950a3a04fc2a88f4f026610d473e8c9705260a7475781f518210e6e28e813f0aa2141c2708f4f068a04cc21a8c9705260a741b4c5dd055e17d214ed017053a1abc8098a5e853b1a8c3eb8e8d0d921bc435842938c8a190c583425386ba0da43d8422d86fe12320b6c0c508b104fe09f89470ffe05b447c869302de037429486af128a3a0c74d8333182a13fa0b6c13f057a251c496816106a205b4149893482db136474d8498827f2bb42a884c3112a05b429485db115208b434980dd027e2c941298e831d3613fc1998eb684a7296c1a48584827f03740b386930bb604fc75c839b0cd61132116c16d0a52176c0d480bd045a3a6c22184ff2062100c2329048845b05b40b0822d08420a72116c1ab02da06a40b08da909b61bf20b6c8a9112a130c0d581610aa21a4426c851d02de13740b68e9b04a608b4530847720260d147394253a02a094c2f2422d853a1abc1a88b0b156e08b44ed46ff8e861f4c80044218d5e0d445858b23132a167c21046fd94a6297c52789af09da0a3a26dc6af16162c8c79589da845b08b4793428f86ae0a3a246c4db091a34540bb8cee8def35e4688817d1b8508b6747822c893312644a246f185ae3d52230c64508c23f9a376c7830e850b0e16187308b5f16bc2f746eb89da1ba61dd84908dcf375c6ce817d1a5d1b964ee834f14c11b8609c81371b0112a635d84a885a7000c1cf82d2895312a457d466d8ce219b431546df8a6e36da36cc5371aa51b4e34884d70a3a405404146b7956e288c4ed82c916751ac68078a5e8d5b2ce4575468181d23dfa2e9c6b3152d097612e89568b3714ec669457988fa2b3225bc6450c8e283a25ac6391df10ebe34583ae89331abc4a34495878a19da239c47308de01e222cc37503690c8e10f832288a3305429440f188e603c2211c59b1b75106e133830110bd0ec62bc8d5686870c042fa42879a4a363c0c18dfa84bb1acc4ad4223815211cc228421d8446087410b8e3a81c709740718e108417042c38f85d3067905c60b886b10d6e2bfa0b8cafd0d5a2bea096c003084610745bc411f8b5602342f740e384ba082c72b40e19b9a38b46ab8e27023e38c2063c3f707e617da05bc00307ba0f4466440678a36038405b80c70032017403380011d4e12d414385b309fe10ec02e8c53003612dc08b80191d4e018432985ab0a4a024407186750be20adc1e481750b421ad43ff40e38c2219e42f68680818f146c03380b7018e2ad2070c067156a02da063c4b5016e0a1c2d585b30c2212dc32984ff092a0ec2033c0e110e212d405b84b70ca61264033851702e20d0c14385ab08b2418c33a80e303e1019e086849901c212d405b85b50c4e184425b86530916106c7dd834300ce039c61380dd067a031c0968c0117d21a7c4d8441b821a16ac2fa85f110ea19d420d46818b5617c42dcc67503e1126628380b7096a0a1c25b865308b316cc3088459092b3efc03344598b5617c42fa84730cdd0a56667853d184d038605b85250b7102de05b80e1052a3eec349863908b21a02070c0e10a4a10aa14ec6af14bd0a560708871016e12dc25a853f0681038605b84b70ca612d414e863901c21b4c7dd8693092a126c14a84988dab14fc1a4432f859a0cbc1de429d8a4a1ad414e46818d2612dc32984b501c21a0419884988da7149435a80b7096e12d41a088810a7d0d0e1a1853f85660ad403c44598652126205bc525016d) (q (ReplayFast.packedGroup 6 0x2160428a40813f00d428a809e82c73e9c800409f80aa027c01a413f8d66264204fc1bd0a16058c09f809f15ad04fe0de850b02c609c40de850b02c60af409f81658d662b7a0b1c0d909c2081456b8205057a3d7c5718aa703f6058c20085dd1d06110c3c3816506822be43b2834b0b9a1122102c20515362b2c20083510641081610283510f123c9c83587db12fa17742218f15077241b456e4205840a2a72100d0450681027e57e8ae3013e2a9a06cc63901b106f628581bd0402272a102c3510f1108064dd89c3073627020dec50b037a2a9c56b8ae31ebe058c0fd86cb04022a0c5fd8e5315fa18b431f829c84032a9c2ea82450d1616a457a41bd837a2fec27d84711ca61a7430686150682101413687b90bee175c6e883f111f616541178f490962094a0dec50b037a0d741228200837b2a845378a9d0b8206f2100c20114ea2b2c1fd816304fa121a100c64504a506f60b183ff09d606f4785409f8c7e027a0dec5f9060504fe1a884de80ab00d4289805481330d5c1844055806a145401a850b037a015404c8b1d159229b459981fb0f163c6409f8f25146104fe53681fb0f0a058c23e813f16a618fc1d9411d9d020474244413f98422d4432483af1699026604c8a4a81670eec2ad847d184a3b8c1028787016608f478a8325053d043e12382af208a17840f68edf148d0266087813f13e602645558a150c8e3c947479028813327cc2308098827f043c09f8aab06a21acc58c8c21162a0d148148e6d20e6263209fc39b0133058c2ee83510f12167c743809920b225da087cb0315620d8452a83511e4e1f5c74687db1e2a043c50e896113260abc1dc8bcf068d043e52a83451cda0d644c940558a16080428586af038e043c56b816309da17ec7928054821f071c0b186af027e2ab420082d118422c5c1a2855b0b9a39b44c482bd021e263a09fc4ed027e3fdc36587d10bfa0b5c14142c78d722d2a141c3451cda260209fc2c709da30845618649157e18d415e813f05ad071e357850b15c506f60e381bd1495098623e864509d640741dd847d09d60a0c22741bd838e00d428581bd13d62c745648b3303f61e2c78c8ff2837b09840b183911556273c200827d03790e463228391073707ec36587dd06a23c9a1c8cdb3137d0986581864504c10d863598b2e868f15fc3e18b2c860718142ff8607073a13420e3c0350a16071c100c6af14ae294451e84ed1fee1b2c3e882d714cd071e28586af15ae2a9c57184ed02c607ec2fd86cb0fa20b5c7f989e0824f08042c58c97074a0c0c1888127038e09d40af42e78d662a8a168c6b916350b1e35c8ac685071e1c7718f1505063b7a138c6b315a5098612989d4827f1f1c3c087cd0d0a11f42768fdc813f11f40b183b303f5015650f89fd145613b409f8ff6806b2484014c055013e00a41b5851f0f6a1fa430b8f1d0f2e2ba430685270d3213841308efb02c2280c56c857915ce1a24266855b006909865018ad9153e2b9c4e2840712fe1a2420086a0806b09843c2402980aa149c5218acd0052015404f803515d20b9c28f8f8504e22ffc306869909c22b6423e8163099a1e2c78c8f2514050b0e1578da9208a40541798ea31fe909c62dd82c704e21cfc0b18f1505862b945018f7b138900d6173851f1f0a1fa431c8e9b06e60f54270830505a200d450742e79f0a3c741a583730a3e0b1c3a086cb0736091456c8579153e058c7ec42c388fa2acc161840120350a7615e839c813f2bac02a809f0c9e115a138cb1f14322abc17389d3077617340fb85750e7d027e02a906500aa0a7413886b915d21fa4293834b06e20dcc04f8a42806b293c583803513990a7614e8aea858f0b9c0b182c6853b00a402a84570fd2162c28f81ab03420dac1b881b70cfe140c39d829c867f19340fb83531d663b7a173c9d318662862138c51f00ab015449041df8c6a1a5413887c70b463f7a02acaed03be0cfc1b0805501430f241b38efd01420efa02ac0550d860cfc0ef82e7068d0d860ef80550d860cfc3598ae91d060b9c3498333068e0f2422843478d662ba42138528867f33143618055049f13fc74d41eb9dfa18e425a8be106c207ac12742e783be1b0c02a833f08423dd2102c4011dba299202ac1df02de015428e826b081a1acc5748639014a3a6c20582050792135c77e42058d0e0d1a02ac1df040a0b9c1a4816f16862ba41c882e71f5a1474260805485cf0e445a18ae9049614747fd81b700a908160ef816f0a3a1a1c3e082e706923fe480b86af04090b9e12584111ff612dc3578b0b156e276c51183570e860c1c15d82c90fb22cec43282e7107d109e31c8e831f5a109a210c40d0d260004125845080570f24029836700563bf2209c3c900a60d9c77e8fc101420b82208c16f0d260f240298367202a00ae38f802a823b0474249439187920944757402b8826104401540a586c60eb425a80a5072100ae050802a87c70f8c7a141df94862bb40ef842b159a0d446628e9b09c21e2456c41df95da10ac0ef840d89f23a6c66241df959a331421581df03e90d1e20389c514f22b9c501897f153e0fec35041df88561a34014800108424054206867d055e000434690150bba18e40cc80bf07720d1c0ef44218c8a094c4e2441b877604121f0c4cb02f6134a05fc5dd06da0abc6d480bf018617d481783b88767) (ReplayFast.packedGroup 6 0x2cc05f859120e217d20c8c6cf1d35063678f87388313139c56f41818a5e14d468c81891b0105ee2eb8442825736bc71981831a81045632483bb0b9a100453284910f0e14dc7d240c38dc6164c2328c970bb625b41f2840305120ada05cc5db08061a347418001181225b2059c0010bb61a345f28fb1018640f415780bf039a410a04ec0bd08d205d409582288077004404e8055006a043c08e8e9b016604540c086990c2a0b9c138847d0c761a1c0c6803b08e210140bd80b9067a0d2c81487d70d6628241538af0831b044427586b314fd05fe0bf897483031acc4c241158a160592059c03500aa0044087809d1d36142c08e8ae30d12027c4c38471080a05ec05c8f5b15fa2b5c57a8a0d0c7e3d7c7ea409f954e261c54184eb013d02760088055006a142c087811d09c213ec04e8115016605940bf8271022329943c2877308fa191480e835706961acc1e98a0914fe271c08881ac82ff119c0bf86b3131505fe61286cb0fba1e143b9878707a610042e886451e4e1d0c359834b12be259c12885dd022208144cd40b3822a2b8c4c3809f8d123d6c57e8a8315ae02cc31f8f5f14ca027c3c289cb0ee60d9c0888af51faa283208ac2e7154d02760088697006a13ec27080550a16043c08e840b02fe06040c8818d00aa004401a850b09c213ec0c08191013a29d442d864508fa0f4c80e89f506ae0eb416289b503d63bd204ec055002200d428584e109f606040c884010d0e198404e81ad15a2190c08a89c107920d9c77e85dd082a361c81184b513fe0d541e98a3b1a6e11fc3ec83b70a82219469d81bb05d106b620085d10c8a11f4532901d0dfe0f4c3c3834b06fe0e0438d825f099e08f40b08fa3140e06b44d2418d88ce0f4c0c641ad8bba08120c6c5d112e225ec4b2898304c20eb425a818d12b906464ba8a9b14de191423e86ff0ebe113c4dd845b0f0e0f2477e85af06b615fc4298aa083032a740c0897c831b105477e4181959629dc56e8645013a0eec37f89c307920d9c77e85dd082a361c81184b503f634da0bfcae3154e261c059c4010d122a0c56b8af90b92173408a89cb06ce1774059417b964a0df45ca41279a5a049c0c3817b1a01049e0938dc282c7058c0bf818502f635aa0bfcdd51b35058e6e18e1102fe35e2093c1811a2104763cb81ab04d504562e4855b047e173c0b140b58ab6173c1f64011806a144c00840af83ee0d4c15d83070e69004601a851500aa00d40e380b50022045458e8367079206f423e82510d262a64275844f0f161c140d689a106920ce404e80af02c234bc1c0818c822b02d40e3805500220d9c1e48693006a049c13e898d0692045420980af142a0474542412786ce0944264847d032213ac093840103920d2419c8115082605844fc84d31d260d7a0e4d05b09d10646322847d06ce1a2409384010ba229943c387850eca11241a481151c720ae40c883d31451049e1b383c90d2609f41a48977022a104c05789fb14e604761aa901e82230b1408e403b88e216c412b803a817311c438b8fa30b6200ee7c98fc30f71004605a8aff016a2b5405a81c700aa00d408889c903be0d5c1a484eb099211f4304812708023c9c3eb8ef309a60f840b081810982282c164821b048e02e42eb803b0f723ed47e982390392004468941df8992182412581df06ae092c27584c908fa1824093840109c23c9c3eb8ef309a6058450582c90436091c2ae85d71d721ee405c82fb087a0cea05cc6b30171091e3598b4e843711c464b8af683bf1004322847d1f460584376418b8d961f743a141278802191423e874306ae1f5c3ef8ef30d9a134c1f08161024e0d244b984c10546091c183838a824f11f420086450e861f5c77984d302c20f843ef86cd06ae092c7d189f9060e0b241c58a950ba60a845e741118c8a071c23e80b500aa00d40888349024e40741ab89c8824f19144df89770e860a3c35987db02c22b1439184c11f5a27ec0678ac08223191423e90410496077c532901d0f0e1e2c78a8705079e208c40f882107a60e0435989a913ce3e8c093816113c6413c0c5818d0f863b7c2488ee30222032410d83e283bf092c322847d0d1226fc3a1828f0fae05847d189fb054e2af205ac055016a0d9c12881c709da1abc14183390692058408a8e390572077c4c78a17060e0a3458941df9c720ae408a84ed0d1211f40ef8ff70d961f441298df30c9a25aa0efc47d09da25e44fe85c70c9a077a141c03500aa02d41b383c90d2609f682d81ada08a0abc6d4901505e63b3c7fa40cf86a6173c75a40b5838e1abc56b8035154e02d42768ff70d961f4416b82c6816b13b47fb86cb0fa237fc2cb86350b8a0b5c3c38f150eca10043308a9308e2325c05a89e507761f0c76f8ee3088e086c06781ac816b19842768ff70d961f446ff859705ae1e1c78a87650c6a17145a4840107761f0c76f8ecd088e086c05a81ac84a71f4431a8dff0b321b6a0e3c035038e142c570424792d226a437f89f8845f1734102c3bb0eca3c54225902b1dbd07ee1aa8a00838f071c01a41bda0b60d242094085861a021204fc09f089d043e289803480ab00d42898054813f402c8004085860e286a02ac0350a2a027c526803500aa027c04286b3149102160428a3f17f628dc23e864514663a0c275844f203a1e1c1a5835713da3c544d6810f0681)))) (q (q (ReplayFast.packedGroup 6 0x146c08685010ca619843008163024e031c62b8067068a0d2413382210cfe19ec09b85930c2a0f0c0d8815f020200bc07482da804f351408c8f4f0236009c33f810100ea162c1e3413785e625b414983428263005c29287c082570b2c30041278596035a07fc0ff02d104962fb85f10bb611e2091c53b0306125a080c65317f2129207dc0cb08a60674108406b9c0615ac6dd8e331c4e355c6e680fb00d60f6c066877e80db128424f806c81df14f429d81771bbd032e0eb9006814735747318e3f1c0600f4065821f074d00be0b1810b18ae005c24580ef005e04040514083a06e06d417983bf01050456577803b01ca41a47d8410b8272042a088cde51be208546f3402b9a6a00ac6ee410f85c210e207ec003178e309c60080f919a5001609580fd08460ec4002828680ef18a4241807680e704c40948312807f21ac4378072805f00bc01f8dba805f360c7198dbb005e1b1c37a83648147005c24583830145040629c8daf02ee378a051c0a301b638446c18e311c0638cc6ab8221005e0f7c080410b826e1b8409e8d60820300f458640ff81fe33cc0bc8d7281ff060c0bb8d0881ef38bc1d18e22818b031471783db1c4503161ef83d91c49028e092850d014502260448e1881674034145843a8147028c70740ab88be09ca051c141028a360204eccdf1aaa060c6a340999bb634cc0be8da0812739241198ea88117161c70b4089a042376a042c567182101fe6ec8d9f02fa34c203ec351013101de043833502e901ce1ef86d680e30f7c257406d87d60b3a01dc0710e7900ae0be8da2805314047f08d3502fa3772012c2b102a63b2c2fa4017802e0214015851f0a2a00a40df807f097a00940d581a501463c7407b803b00da36d470784751c9a1af4569848f1c1501b618680b280773c7432c80ff05f207447c181230456024c04e4025802e00ac28a84bd00fe00a4293851f010a1a3c051802506960dac1b886a703661a94039811b00ea01b403b8341068a000417681010d2e049c35e8189007501de0df8e051c321af4297803a80e712f403e80730682000449f80770156099c1a14077863e1af40c0803a80e706fc6088cab197204cc300808b1f8610a41324025814601fc0158515005206fc2938f1d01ee01dc6a2811b023206d4039806d004a007c07f820d018a3bec10040778056145401481bf00fe028c07b80850d1e01dc044831f06f6123203bc02b0a2a00a40df807f014603dc81b8077010903de0fe8e14814700ac00b8f85062901fe01585150a3e005c042868f105e06540cf819b0342064c577807f0e8a028c03b80f70113176430b860d0c321a640448f9881ef1d142ec86170c3a186c30c80f71df636a41a040f782163c745778193041e03dc1a081bd041607041d4859481ef1a3c07b826904c615ec60440f78bea0704237859480ef176403b40a39f121404086807d1cd6368c19b8f4d1cea390203fcaef105e196417c82fd03b20a6a03ec3450a0204346ee8e6b061a1eea037c06f034d01de1a2834907861c7c31382cd0a41005e015864f17fe021428a8029037e17643f4810306d606ac00b8345182201dc08d815502ae09d465585ed197101de2ec868f0c0204cc217843701160b5483385f50b263efc13282b6802f00ac28a8029037e1fa40d9864f0bb2040c0d881ab06d60d2c0428f85036e147c5ff8527082e1a3c7418e9b0c720d0412c8001020201dc1ea8677110a3e34189857f079601b409a82ed16e633e400b85ed0afa14dc71b8dcb0b86346200bcb73036e0aa474d84e1002e034c03f800500fa27fa03fc2bb00fe26b44e0845d138501fe2b1827f15a201f66fa848f1bf101de08082590ad606dc20b889500ee130c1f48c17078a164433a813505da03dc18f830b070a005c2f68c0904d20344216807f1c4201f43d580a28187043c24640858056021428a8028810b00ac28f808481670c1c504408580561764059852b010a040c30684ff0d31021606186bd037e02cc01580850d32183430b866906d606ac3dd8dcc810b14ac27f403b860e02144f882bd08ba00ea061c0c30165043e1bf8016818714ac12740b38056147c00886bb0d7a06fc01582850a4e14ac28180b31632030c3f440b38a56140c05980c386d60d140d08e1a81671fa478e8b2f158a2a5c0e98b4e814b3e2c0ac865680770c1c1868a12805700ac00886bb0075027e64b83e720c500ee01d802b15fd00ee01586b5002100ae01580290076365c02a850b021e04740528ae31d06027a052c02b005200ec6cb80550a16043c08e80a50d3a1384059827102ca044417340b382fe04fa052c02b00763a0a015c6b5022a0ff435a8115016614ac0158e9b1e1a030c27f402b9e1a263c0bd8b17005602944e88a17054608fc057c64b015d064e02e8192822b1ad40d680b30d6a14ac74d8115037613fa057c5cf015d06f67e98eca83771ad405981151e1a14ac061c0c30a5104560bd802b0a3a02944e58aa7141a2be415d8307067d02ce35a8115016614ac27f8e9b035902ce0dd81150d6a14ac0bd80b315ae293428e8aa715062be44e587bf0ece236208ac6b515ae06f435a81ad1d363a0c0bd84e1068202e457c8ae3022a2a9a0c8c5dd200a0abc0c841bd89f23a6c0ddc6b5035b1af457e40bf94d60d3c4f4402b82de00aa059c5dd1d0605ec1a083b9055e) (q (ReplayFast.packedGroup 6 0x341a080290ce600ac34d80308057008c00680290cea001400e8ca91e0e17da014c0050682003400e81ab032a008c6c680170a46144428d80291d0600c2014cfdb017a2c9465480871e0e01740378387038a044c2bb85f6801b001400b85110a4a19f435a800c803b005c28880230056007401481730e7600ec033802c8077005c011801d00521cec0b9865300560014288851b007602941a480d70c7219dc7e8805f09fe01141df8fd2808b00ac00b802300521cec0b98511014a030c01580170046007401486930e7605cc288851b000a00ec05280d70a460d2432986390cee08ec0398fd109fe017c0d9832906ce0cac02285ad070e01060bd82a91f72076a01dc017004600a439d817300561444016c0a5026500a600e802b002e144428d8023060a00b403386730d3600a2016c02b000a005c2888525004601b41a08133013206847c58c6d0dce03b403f85371e02013200ec0170a22008c417801c80530434014401d802e008c00e802b00da04cc00283408057005c288802304f201b400b8511004600ac01680670ce61a6c095402d802e00ac329866100da001446d8511004600b40b9803b0c7201bc33b8ea7016208ec7e88021082e3a6c03981351ee613841528437036a0f5c1b382091f92005c245804101b601440358069138901ae1c4806b1b9e364c72f80f91cc901ae73084630eda1be43bd812100e236f2034c0db018a04447a084c480a300e407780c502223c1437d87af0dbe36e2022c6530f1a3b24315403b802e01b400283490a2204aa016c02b000a07d403680828057005c2888023005a0074015402d82ba3a9418d402b800a0d0400b800500da14442928601054a022c33e8537011100760b98314800b005c288851b005600ec32980050d1a047400086391d063f8c03386770bd2005c28d8005023a00ec01580230002194c31c868d1fc616c47ed801d0d8209ca002c01d002e00ec01581a9034a06ac0ca80231b1a144428d803100a20d14033833102e605ac1258501021a2ee46d4800504d2392402f80dd005a184c1c38199015500b60168511032a06a428d810d0a020ec401e81ab1772069408586530cc215c43368d0b0ad20e047138def1a360324191400581a615b407d8004806314042c2401d802e00ec329802b0a360074346811d000218e40848fe4803b00ac043803b035206940d581950046363412c80170a22146c292801d02e6092c0378f7f082e01140338e7f1f0e09bc280810d179e36a474881db012e00c403583868063042c34986530ae2012c68580dd0cda00c41bf80a31ccd00c604b8e5d1ca2390c73d8dbf1abe39e40668030808b05cc0378f7f0496059c0438653034a06ac288851b004e3f0403b80930c2a189c02f815d0f1a19dc2908d0b0a02179c087401d807600ac0d481ab032a008c00b85110a3614947f28345020e00746d48501021a39cc6508e1b009a422429d8e76800b108c00282e5050d00ee01581a90356008c00b85230a22146c292831502e636a405f402b802e144428d8023007605cc022819f034200ac1878f8b18da064c07680e50fde01e434680690c7203643a2806709fe04bc49f808f0502044c1e082e1072610ea047c629070e032c207407981ca03b41a290270371011600b851b007605cc0368083005603642888e8300ce13fc32f86390cee008c188830f00021a342c8808f014e0114240807908e6229c11181d504e5029e00b802b0a2200ec0b9806d01063a0c033808f01fe197c31c86770b22146c06c852509fe008c188830f014e21c403c853f01e1029e29b857d08e61ad4440408f8056005c01d865f02e601b404186390a223a0c03386770b22146c06c852509fe008c054832711021ad4438402b802e00ec0b985230a22146c292867d00560db4822820703fd020e00b8511068a04aa036c73b004500ee00b85110046029401d406b9836208a01dc0170a22146c011803b023a0c5406c84ff062a194c31c85111d06019c33b823b00e63f440378001023a1a34291852502f60644036837502da1e340da8021011e102405383950d8216f413985eb016500ee00b8511004600ec0948d45093606c425183151fa219dc30a858f025500ee00b85230a22008c39d803b0256049c04183448077005c011873b0a2200ec095826d024d00ee0118315002e00740d9873b00de3e3429185110a36122c5e7812b0596049c086834500ce315c063826f06ce0ca417682a9007619c433685e71d5a0e541c480e08077042c62b85f7024a087421983d7071201aa011c023002e144401d86530c7219ec033869a817f19f4015c6bd0d6a02fc015403b802e14442928440805f0944791402b8d7a1ad456389e914d62cc40c687b08047008c00b85250a22069424d81b1094600ac1a280e90f8100ae00b8023033606942888d450255009e7db83348047005c288802f002e146c29181310ca6009c280810d01c603ac7dd803b032a068433f867b020217b42c586151a160f1c1cb83c300460d142c6802a81c7005c2918131004e00bc071834900ce0ad4159867f02be0b6c08040e38a3604342808e6b025606ac1bd8e72805f005c28880170262194c28d8501021a00bc0ca81a101c6019c1a280e98cf618541e140e39cd60e1472d402f802e146c0868501005e06ac071402f802e04c42918027003a) (ReplayFast.packedGroup 6 0xb4c4fb8031002a021428a8069012100c600a806b106a006c03e85b50c4e0cec018406b802a16ac2b088bb0462213c01dc5ef0036160a00ac52b002a06ac0d286190b561aa4048801b0c4a17bc08f83eb094a00440334015803600ec035852b0c3216ac31280150bde047c1f584a50a2a004403c407d8a2a01e60338090802b16cc2da801480e308dc7b4406b85a6141428484d901221684034c01b00cf1acc35789568037006c02ec0050ff1006e00d806710ea0172032c6190c3e0192033c81b00ba006c2d582030be90176648801b00ba1864308815b0cf501960cf819b0ac9017630c86110cf6006c45d80eb0c3218440ac8494804f143c048401b804e017c00d811700d210c4032805d109d009e03486190c22019433c85ed004e0fdc02e80050862213c0ab80e700e10196034805d004e001430c861102ba1a6c03c806500ce009c2a3807880cf1ffc35d880a80bb01a402e802700ce1864308806b07de17b433c83f308e241e2035c05d00d2009c03380050c32184403584c300fe19e40ae806500f901fe02e806b00d200142f6807d9242188414a812d120d01ae02e802700d212e425d8e9b000a1fe436a40698b5617c42dc802680bb009c03386190c2201740ab873b00d201aa033c4b300cd01ae31e84be80bb1864308807d00d6017403f406b80fa18643088679010201fc034806a8103009c034806700fe08e431383f70b6a02040008341067a3d6404186190c3e12fc26181510ac9020e00082390c1e0f2415b408180060e7c2d9834904da10ec283407f83e201f601380790a9a019c1f9907880f3009c33a881a80d31504013c0271edd00f601e80df052d014610c821718bd009e39d8026808b335c2988cd4804f0114013800500ae2482022c027000a01140348920808b01140138a5a808b0144022805780ae308c2978c2680af14d42cd40178026000c0198317002e1b443cf86ef16b6015c5af404580a20114034c001004e01a402a80050c3215843088f730cee17b44d58389071e2302022c0270a0e105c0348055008a01de6088bb717ee0cb45b74045804e01a402a86190c2219dc2f6823b008901ce55a84ee80d71364001839f0b66296c27f800105a63efc5924069838601460138039800a2482013c6190c2219ec01c806b004d00e6013854300a2001433086190c2219dc03480391d3617b411d814f008a2f6c12a8017192a32745db80f517b1014630c86110cf6009c028806b82aa01a622d80050c32157430886770afe17b411d8bdb08e20e9440383990ff61fcc3f8864907760fec0824051804e14ac33084710a863a6c0354017802e000a013c6190c2219ec2aa80691d06009c028407184ee000c1cf85b3087622f4618890b03c622fa028c003073e16cc21d850b0a09009e01381550c1e01a474186190c2219dc81c866e804f14ac01380691d061554001839f0b6610ec28284d90cc20142013cc910aaa01c445d8ca90a56000c26c823b000a198430c855d055e009c7f28515035603cc3ea809100fa2eec6338cac804f01a431385b5004d01c6330852b00d201460018c11193a2edc07c8bf6808701441138c22807b010c01e8b9c80df000c1ec83db199501b6362876e80d703f469e84e880d3184430c867b117619dc11d85550a1601a40008341075a0f2403782b680d3000c1cf85b30102030202ec5ed0cf1016e60e8bc1030a331a02ac2f100020a92028c149028e3032022c379069101061608c22807716ac04085f4807318642d586110cee15542f687b90d0100c6295851100a900be2d9862520ae13a46008b7d02fa2f1a016c1e915d100ae2b78882802b00ac00a4021829600540238003073e16cc2da853f004210ec27a802b835e0252010c46f035e13d45aa4009804201646a2800880430694010402984da0a92011c06300c241a2010c003073e16cc21f8d3d00420afc61340218d3e30040c38b5e801334f4004401fa06a1a6200cc0210032007c12683bc803b1f0428c84a915d21ae4575401787a20f6c661400d9d760f1a004c10d018d001601180170a2200340b98315005218e434d8067002e00340b98023062a00a474d8017001a05cc0118315005218e4349801d0ca619dc7e8805f01ba146c2888d8d032a00140378b250d360cc47568665034a042c0d481ab091613fc20b802b1f9217b413d8395001200b401783810c0500be00b848b0a22008c00e8d8d032a06a4002800d02e601bc59281a502160c5401486390d26194c33b8fd100be037428d869b06623ab427f8417005617b47e4827b0cca0e54004802d01a219840d58305005e0e046d381831a7500be1ef8f3d00e100b60688ec3005a388c07b838d1c5100b6231876d0ed21dec79684ab013a016c7154009802e00340b98023062a194c01486390cee00747e8805f01ba36340ca800500de2c9434d866500560e540d481ab0bd20ccc7e4829f11ce09ec2f6869306623ab433081a5091600e4091803901a23b0c01680091c4638bc6db8e291bda212c0f084ac801338dc29b8445001236e2015c017003a008c0068173062a001401486390d36194c33b8fd100be05ac06e8665070e0cc419981a9035600aa016c6d9013900ae18a802f008100a600e8005002e00340b9802300de2c940ca8d8d0a22146c1a48030801b00740ca80231b1a001400b85110a36))) (q (ReplayFast.packedGroup 6 0x86000832e803b000477e401b80023ac200bc001202900560008c1480270004769401180020c02004c515001224a43578009125500362ee85f28017097403382f6801314ac28880108007062449340018002002c0c9800880030054000800b009e0022000c0030002002c00485ab0bde17c41f98aef0631000e00580010012005c629400180160004006801519a6000c66b839f0bbe006c2d585610be208c43318c3f15e10036001839f002a178c004801b00410006005800d002a004c5be8cd319ae006c00086631f29004e0048f3f0003000400d855d002a335c01680090c3216ac0818170801b002c00a800d16fa006c0018013083e333c2f6886318de0e146444013800a241a006c01b0c3e00242d581148017002c004801500060e7c009400b802a2ad400a800b0012006c01284e91a7a14244ec80910a9604b43558a808017002400a8003073e003466b800b0027152c2f1400b802a002c5be80150012000c019841f0a96333a006c01500060e7c00e80130bc6003200ec01b0012154c01e400d8a5600540018cd307b6002c5be8013199e107c06a84630eda1dac3a58b6d1f22002c0048745002a334c308869900122f1c01781430019004e2a58008801b0054308801b0aba1a64295855f14fa29ec53f8a810c5e16fc34a87cf1e2a00341da8a3520c2009a006c01519a600240018cc7071a0e8c0c782908017005400485ab194218847624009802a006c001839f0aba1584018800900c2012402580230016309c35f8c2b113222943f681e5000222c427988068017002481c800900be018c01880150036131c0158029008214c44384009802a000c1cf803b0bc600241f98031003610940018013008630ac1ee8009002a0e7c01d85e307e6105c018801b0b6615742af8bad098e04d40ae8151181a002c5e68e69044a096c006805b0175004e0098031008a14d4002801c8027004c29a804480270054001839f0076177c0188009082e178c1f9803f106a006c1778043002a122c00982ab180626c424d8bea8087006c0048b97114100fe00a801b00063a94263804302a20aac5e48beb03ce0eaa01dc031008a011c00d855d005a00cc278803f0075011e02280090062005400d84bd1d123a940218c2b008e3344379851700e5011e001841d0a6629e2022c009008a00c400d80151d4a010c66b8005007d011600a80090062006c752804319ae1574016801b002a309c0df89268087006c647403f8aba1e8201dc01b124d002600a8031003615740048057005900260048015006204ec61580451241002600a80310036000c1cf855d0abe002420b85e308de39a42f6886301360f1c02b804300762ba45738a9f007e0e3412d83bb00260e8c611403f9986199c63f4009802a00c400d800910c62ad402b8ae90d5a005466986671911002600a80310832002402a86ac801300c400d8015083229e4037855d0abe309c6698ccf0026051c02a8009146a0fac781848b10ae23ec62d8051007d002600a8031184e334c0a380130c3218940238acd094a00240e540478062006c574801515d6000c572841f16fa18bc14880591a7a171456c402b8732006c011804b0092011c00a855d19ae316c6638291005500c600a8ab50061015600a8ab4806300c42a380311036006c01ec5ab172e17d2019c01b0aba1b72018c0150aaa08d4295850b0a26144400880150aba11c427482f5198d009682a8afa802b005402f8063003600942638015000a00a61cc801b0046012c023855d0ff6202440188070b02068a012c01b002a018c2a1811e80432bbc63e401d8036073a00bc01b1d0900560128431002a01d400e8c6d002e0ac4427401d802e184434d8005004a01d411a803d0036007400a82e3002e01a401880290d06006c1718235007a00a42b08231003615742968ae912a2121401082ff11ba3d145f781f711dd00c600e8155002a005c0358024803b005c308869b002e005403a801d0a0e296c20b8076803b005402a4017804a00542d585b5002e03ac0a68ecb032a21840a983a100ca09b40de4017804a3b6c00a801b000a01a40018033073e005c038807505c608d4021803d003900a6021801b000600cc1cf801d8a5a2ba44a581f3002614ec66a83231879005e00b801d0c32000431286110cba0d0200ec0170002009403a8029002a001403485b50c4e00741a0833d0062006c30c861f20763a947ac85648063006c2968926803b005401280750052005c00080050c3200c430b80910d6a248200bc349002a296c03480251db6005400282af042601d401482b304b208d405b803d000600cc00b8299026a05440ae800b05be07bc03d86d0802f01b42838501082e007400980170f3e07ba00ec01b003a308a03ac069103501ae308869b003637047c287c080d3009400d885700ea17b45cb8015000a3b2c0e1892080770144621822118890096034803b002a16ac0124069802a16ac2fa805500760654032403b8036228200ac5430a820052018c2370036186431286270c3e18447ae8f5906ed00562a280150036206c04680750235005600a86110d3600c403481ab11763b6c01d8c8b0702090a01dc5ab007501a603486110d3600042da862703622052034c6110c321894313861f06ee184434d80010b6a189c1a081b3067900c627d80011f5622ea00ac5450062) (q (ReplayFast.packedGroup 6 0x60048003000207e400f40018002144c01940018012011c005802b0066144401b864508fa40741a580008017000c016805480131abc02080068007001400680290005000600480010d5e0d541ab8005000e234c78b80428003000428a803a8003005c00487e90016005412880050072015c35a80008017002400b87e9004200441628058801300640b080050016005c00a80131256002401685110d5e0d541ab8047006e009c02188d30f4e0ffc1628c211c7209442ee8787005e08bc007801b0055004600886bb0099005e012800b8a2a00fc7c287e900161af435d8051069a005a005cae900161ae41a6801c8043008435a90028043016c35d89dd06a6289200cc16f002b0014003401180ba26b41ab8014801b00f401c40078022000c003800d0031006e235836880231454006c039007a193c00888d3000e00e400680190bb21aec00d8527008600ac292891d20ea00bc2c58197036e027a00dcf850033001c009c0390d761ad400f40118022001c0244011800e00e435a8bff003d001e2898511123a002401680071216009c48285bf0c661a543e3878114ca2424284804a800f144448e800d002200ac1fd80070ab2170400988d30032145400f401987f617441a88f270fb63f3402283690772116c2bf858b003200ba009c68b048a17541a785150ea600c400f40118d5e14544a785150d5e144448e86330b8a142c49e400d801a00e42a486af0069003635d803480171ae40104001855e002c00088f280172e140d48f16800300041b3904480030abc0008bcf0005000615782dd04961a4c0058ea3001a0004139400b855e2554325855b0496007c342879d0f461cac39b8011003624f41b387c903da18d415d830700161edc175847d009d00463d187370f3a1cac4aa864b05ba1a4c00f8023069600440f689de8023196c0ee83cc801b2554325891b0b9a0b7415785dd04961a4c1b3805300461f2400980a103da3a8c12480110ae615fc006400b85760b62001c00300150176001888e80b7000c7d4405980060f0a02bc0030671015600184e480a3000c5344047800624ea022c0031191010e00188f0806f000c498403580062402017c00312a500ae0018918804f000c48740218006288a00fc00312b500760018a5e802f000c5174015800629b2007c0030691001e4a68003800a016c00380170006230a003c00700721ad402f80570075000e001834b000e00e424586bd07020dec00a80431e3a17644a88949001e23bc1a9831511a6007477d852708aa065448b83bb1c15005600380390d6a000c1a587e90075003e47f834d11dd000e0038039006a003c2a78035001e000c00380390fd20142007c00700721af400a800f08fa001c01c80030086005c18e85d9003e25242708527004d0056007831d00c1003e00380150072003c00a80070072000c3f4805c802b001c01c8003002a007c74d8042802b011c015802109c211f4003803902c213343c386b50666000c245802f0bba00741fc80150fd23c744a88527045e245a00ac007006a1a34294801509fd00be3918017006a001c469802f11962564294823f02f601144aa8055122100be00b87e91e3a1ed44638951019e23ba010c02b008e000c24580170e3e008419e823d04a2234c01b87e91e3a1ed40174037800e00e424580350a5213fc0228042804300d4003861d0042185c294402b800e00e40018f891d06010a001c059006a000c49e8007007200ac02882a1006a0dcc469817b126e0dac1b888f7006e23a2015c035002e2314023893906e6234c11f82a302f6070449b857f00560dc447440619d06005c1a0400392560dac23e852706e2001c00b8039006a0d040238e830006009e47f88ef118e245c1208f111e3e309200bc00700721ad40028035002e001c02d8529002e00d449e805b1266001c01c80611e1a240c0bd80b9057a255448886490ab6392c31b894e802f00142938061002e234c0bd805b1e1a24747c2802711e90186002805f808e249a02ec6b512050006000801508da02b202dc525007601660038032806b00d435a8058806b001c01a4059800a147c495405783f209640fa40558b9202d2023c007008d014635e8938805314ac01440078a2a001c012c0250075005e1b7801680230044340404f800a155a016c50b0059012e357891080931aec01c40478d7a00e2010c623004100a628a8028808b02e421340358a3600d2021cb3f1331001e0038e9a805f231c477802f12a100960028024808300ec01fc1f90a2a00e4002803d8d7a249a01dc0051255004e01d801280430174010403b80ba0b82019c6b5007100c63ed8f26802f1a3474d85dd002d00be15180ae802f0da41dc8017055e2f3c15683f50f7900b62708e9b001213a2015c64b005500265fd80088057173c0fb87208053149401a40078a82001c00484f7000a247a003c515000d009e48988e520ea2492003c00500121384003892b004a24ac289817b0a2223d44898925123a0d44321847d2039001e002800909f613dc2708027125600941b1879702e618e40bd822d0caa001c23d86770afe144c20a801d11a600a445f8719121500a60c58c48804f00144958009000a009431c8f0d0d12230447289230c8e156431b87ad0c1615fc23e84fd1239009635989268033192420d400180020062011c0010585) (ReplayFast.packedGroup 0 0x1400380090002147c00f80330a16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24496 : (runProg 6 (evenMask 217) (s24496,get4 s24496 0) p24496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  intro h26 h30 h32 h42 h64 h78 h79 h90 h96 h106 h111 h114 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24496 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4026 u78 78) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z952,(R (R Z5465 u42 42) u106 106),Z952,Z952⟩,⟨(R u53 Z1885 53),Z6278,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2921 57),Z7428,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4588 u42 42) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1137,(R (R Z5670 u42 42) u106 106),Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z6508,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z4824 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z5789,Z1392,Z1392⟩,⟨(R (R Z2397 u78 78) u106 106),Z6768,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3451⟩,⟨⟨Z661,(R (R (R Z5151 u42 42) u106 106) u114 114),Z661,Z661⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6030,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2668,Z7077,Z2668,Z2668⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4247,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5489,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,Z6328,Z1939,Z1939⟩,⟨(R u121 Z2940 121),Z7461,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z250,Z4672,Z250,Z250⟩,⟨Z1182,(R (R (R Z5711 u42 42) u106 106) u114 114),Z1182,Z1182⟩,⟨(R u111 Z2232 111),(R Z6554 u30 30),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3211⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4861 u42 42) u78 78) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1470 u30 30),Z5820,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2444 111),Z6797,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3539⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z5192,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1718,Z6082,Z1718,Z1718⟩,⟨(R u53 Z2729 53),(R Z7132 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4368,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5543 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1976 u118 118),Z6394,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3003 57),(R Z7527 u30 30),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z321 79),(R (R (R Z4758 u42 42) u78 78) u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5745,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2291 u106 106),Z6632,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3317⟩,⟨⟨(R u4 Z560 4),(R Z4884 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5851,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2481 111),Z6874,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3595⟩,⟨⟨(R u32 Z777 32),(R (R Z5268 u42 42) u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1789,Z6142,Z1789,Z1789⟩,⟨(R u53 Z2759 53),Z7295,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4510,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1101 u30 30),Z5571,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),(R Z6454 u30 30),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3052,Z7662,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z366 68),(R Z4799 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,(R (R Z5766 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2348,Z6727,Z2348,Z2348⟩,Z3380⟩,⟨⟨Z599,Z5071,Z599,Z599⟩,⟨Z1590,Z5970,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7038,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨(R u26 Z879 26),(R Z5302 u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u4 Z1837 4),Z6208,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2845 117),Z7384,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4040 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z964,(R (R Z5470 u42 42) u106 106),Z964,Z964⟩,⟨(R u117 Z1907 117),Z6300,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),Z7436,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4622,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,Z5685,Z1156,Z1156⟩,⟨(R Z2131 u106 106),Z6518,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z431 65),(R Z4841 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1401 32),Z5799,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u111 Z2430 111),Z6774,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3471⟩,⟨⟨Z670,(R Z5159 u114 114),Z670,Z670⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6044,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R Z2692 u56 56),Z7087,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4314,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z5497 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1952,Z6336,Z1952,Z1952⟩,⟨(R u121 Z2944 121),Z7468,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z270,(R Z4688 u114 114),Z270,Z270⟩,⟨(R Z1205 u56 56),Z5718,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2248,Z6578,Z2248,Z2248⟩,(R Z3259 u128 128)⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4866 u42 42) u78 78) u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1474,(R Z5825 u114 114),Z1474,Z1474⟩,⟨(R u111 Z2448 111),Z6825,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3563⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5220,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1739,Z6102,Z1739,Z1739⟩,⟨(R u53 Z2736 53),Z7141,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4395,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5548 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2001 u47 47),(R Z6412 u30 30),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3013 57),Z7579,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4766 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),Z5752,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6646,Z2295,Z2295⟩,Z3331⟩,⟨⟨(R u4 Z566 4),(R (R Z4889 u78 78) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5856 u114 114),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2487 111),Z6897,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3619⟩,⟨⟨(R u79 Z793 79),(R (R Z5275 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1815,Z6162,Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z7301,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4558 u42 42) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,Z5584,Z1113,Z1113⟩,⟨(R u120 Z2062 120),Z6462,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3072,(R Z7688 u30 30),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z373 68),(R Z4805 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1364,(R (R Z5771 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2356,Z6736,Z2356,Z2356⟩,Z3386⟩,⟨⟨(R u79 Z638 79),Z5100,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1594,Z5982,Z1594,Z1594⟩,⟨Z2582,Z7056,Z2582,Z2582⟩,Z3689⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5311,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1853 68),Z6218,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2892 120),Z7400,(R u120 Z2892 120),(R u120 Z2892 120)⟩,(R Z3990 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4166 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5476,Z969,Z969⟩,⟨(R u117 Z1914 117),(R Z6310 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2932 121),Z7440,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4648,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,Z5692,Z1161,Z1161⟩,⟨(R Z2210 u47 47),(R Z6536 u30 30),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u26 Z452 26),(R Z4848 u78 78),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1430,(R Z5804 u114 114),Z1430,Z1430⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6782,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3503⟩,⟨⟨(R u79 Z733 79),Z5169,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u1 Z1677 1),Z6054,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 Z2709 120),Z7107,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4340,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z5508,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,(R Z6362 u30 30),Z1961,Z1961⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7475,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4704,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u120 Z1218 120),Z5730,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2268 u42 42),Z6594,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u79 Z538 79),(R Z4874 u78 78),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1479,Z5836,Z1479,Z1479⟩,⟨Z2467,(R Z6842 u30 30),Z2467,Z2467⟩,Z3570⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z5233,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6118,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2745 117),Z7168,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4410,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z5558,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,Z6422,Z2010,Z2010⟩,⟨(R u121 Z3027 121),Z7601,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4773 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1296 26),(R (R Z5756 u42 42) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2320,Z6666,Z2320,Z2320⟩,Z3351⟩,⟨⟨(R u68 Z581 68),(R Z4895 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1557 32),Z5868,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2495,Z6934,Z2495,Z2495⟩,Z3637⟩,⟨⟨(R u65 Z840 65),Z5284,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z6178,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2820 53),Z7339,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4564 u42 42) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1124 u118 118),Z5655,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2070 120),Z6480,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3093,Z7718,Z3093,Z3093⟩⟩,⟨⟨Z384,(R Z4811 u78 78),Z384,Z384⟩,⟨Z1373,(R (R (R Z5776 u42 42) u106 106) u114 114),Z1373,Z1373⟩,⟨Z2363,Z6742,Z2363,Z2363⟩,Z3417⟩,⟨⟨Z644,(R (R Z5128 u42 42) u106 106),Z644,Z644⟩,⟨(R u79 Z1598 79),Z5994,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2634,Z7062,Z2634,Z2634⟩,Z3696⟩,⟨⟨Z924,Z5428,Z924,Z924⟩,⟨(R u68 Z1860 68),Z6242,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z7411,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4226,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z5481,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1925,Z6318,Z1925,Z1925⟩,⟨(R u121 Z2936 121),(R Z7448 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z237,Z4656,Z237,Z237⟩,⟨Z1177,Z5707,Z1177,Z1177⟩,⟨(R u111 Z2221 111),(R Z6546 u30 30),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4857 u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1445 u96 96),Z5814,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u111 Z2439 111),Z6788,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3530⟩,⟨⟨(R u79 Z737 79),(R Z5182 u114 114),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1700 65),(R Z6064 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),Z7123,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4352,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z5535,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1971 u118 118),Z6370,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2973 121),Z7492,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4726,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,Z5737,Z1235,Z1235⟩,⟨Z2285,Z6612,Z2285,Z2285⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R u4 Z551 4),(R Z4880 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1497,Z5844,Z1497,Z1497⟩,⟨Z2472,Z6850,Z2472,Z2472⟩,Z3589⟩,⟨⟨(R u32 Z770 32),Z5256,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1773,(R Z6132 u30 30),Z1773,Z1773⟩,⟨(R u117 Z2750 117),Z7197,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4474 u42 42) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,(R Z5566 u114 114),Z1076,Z1076⟩,⟨Z2026,Z6430,Z2026,Z2026⟩,⟨(R u121 Z3038 121),Z7641,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4778 u78 78) u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5761 u42 42) u106 106),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u111 Z2325 111),Z6716,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3357⟩,⟨⟨(R u68 Z589 68),(R Z4902 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1564,Z5954,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6967,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3647⟩,⟨⟨(R u65 Z851 65),Z5295,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),(R Z6194 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7356 u30 30),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4582 u42 42) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1128 u118 118),(R (R Z5665 u42 42) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2078,Z6498,Z2078,Z2078⟩,⟨(R Z3100 u128 128),Z7787,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4819 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1388,(R (R Z5782 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2382,Z6749,Z2382,Z2382⟩,Z3425⟩,⟨⟨Z654,Z5147,Z654,Z654⟩,⟨(R u32 Z1612 32),Z6006,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2660,Z7071,Z2660,Z2660⟩,Z3726⟩,⟨⟨Z938,Z5452,Z938,Z938⟩,⟨Z1871,(R Z6256 u30 30),Z1871,Z1871⟩,⟨(R u57 Z2916 57),Z7418,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R (R Z4012 u42 42) u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4028 u78 78) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,(R (R Z5466 u42 42) u106 106),Z954,Z954⟩,⟨(R u117 Z1900 117),Z6286,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2922 57),Z7430,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z188 1),Z4604,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1146,(R (R Z5671 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u121 Z2125 121),Z6510,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3105⟩,⟨⟨(R u65 Z422 65),(R Z4825 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5794,Z1393,Z1393⟩,⟨(R Z2398 u78 78),(R Z6769 u30 30),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3452⟩,⟨⟨Z663,(R (R Z5152 u42 42) u106 106),Z663,Z663⟩,⟨(R u32 Z1623 32),Z6034,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2669,Z7078,Z2669,Z2669⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5492,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,Z6330,Z1942,Z1942⟩,⟨(R u121 Z2941 121),Z7462,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z251,(R Z4674 u114 114),Z251,Z251⟩,⟨(R u32 Z1184 32),(R (R Z5714 u42 42) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2234 111),(R Z6562 u30 30),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R Z3237 u47 47)⟩,⟨⟨Z517,(R (R (R (R Z4862 u42 42) u78 78) u106 106) u114 114),Z517,Z517⟩,⟨(R Z1471 u30 30),Z5821,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6807,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3540⟩,⟨⟨(R u79 Z743 79),Z5208,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1734 u42 42),Z6084,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2731 53),(R Z7133 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4382 u42 42) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z5544 u42 42) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1977,Z6402,Z1977,Z1977⟩,⟨(R u57 Z3010 57),Z7535,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4759 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u57 Z1248 57),Z5746,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2292 u106 106),Z6634,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3319⟩,⟨⟨(R u4 Z561 4),(R Z4886 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5852,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u111 Z2482 111),Z6879,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3596⟩,⟨⟨(R u32 Z778 32),(R (R Z5269 u42 42) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1805,Z6148,Z1805,Z1805⟩,⟨(R u53 Z2760 53),Z7296,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4528,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,(R Z5574 u114 114),Z1104,Z1104⟩,⟨(R Z2056 u56 56),(R Z6456 u30 30),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u64 Z3069 64),Z7663,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4802 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1355,(R (R Z5767 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2350,Z6732,Z2350,Z2350⟩,Z3382⟩,⟨⟨Z609,Z5072,Z609,Z609⟩,⟨(R u79 Z1591 79),Z5972,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2573,Z7048,Z2573,Z2573⟩,Z3683⟩,⟨⟨(R u26 Z882 26),Z5305,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1838 4),Z6210,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2847 117),Z7388,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4044 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,(R (R Z5471 u42 42) u106 106),Z966,Z966⟩,⟨(R u117 Z1909 117),Z6302,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2929 57),Z7437,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4624,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,Z5686,Z1157,Z1157⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z436,(R (R Z4843 u78 78) u114 114),Z436,Z436⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5800,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6775,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3486⟩,⟨⟨(R Z675 u30 30),Z5162,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6046,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u120 Z2697 120),Z7091,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5498 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,Z6342,Z1954,Z1954⟩,⟨(R u121 Z2945 121),Z7469,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4690 u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1209,Z5723,Z1209,Z1209⟩,⟨(R Z2264 u42 42),Z6580,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4867 u42 42) u78 78) u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1475,(R Z5826 u114 114),Z1475,Z1475⟩,⟨Z2454,Z6830,Z2454,Z2454⟩,Z3564⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5221,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R Z1760 u106 106),Z6106,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2742 117),Z7158,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4396,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5549 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2003 u47 47),Z6414,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3014 57),Z7580,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4767 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R Z5753 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u47 47),Z6654,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3337⟩,⟨⟨(R u68 Z574 68),(R (R Z4891 u78 78) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,(R Z5861 u114 114),Z1553,Z1553⟩,⟨(R u111 Z2489 111),Z6902,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3620⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5276 u42 42) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1816,Z6170,Z1816,Z1816⟩,⟨(R u53 Z2817 53),Z7302,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4561 u42 42) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,Z5585,Z1114,Z1114⟩,⟨(R u120 Z2064 120),Z6470,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3086,(R Z7693 u30 30),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z377 68),(R Z4806 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1365,(R (R Z5772 u42 42) u106 106),Z1365,Z1365⟩,⟨Z2357,Z6737,Z2357,Z2357⟩,Z3388⟩,⟨⟨(R u79 Z639 79),Z5101,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1595 79),Z5986,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2585,Z7057,Z2585,Z2585⟩,Z3690⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z5312,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u68 Z1854 68),Z6226,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2895 120),Z7402,(R u120 Z2895 120),(R u120 Z2895 120)⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5478,Z970,Z970⟩,⟨(R u117 Z1917 117),(R Z6312 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2933 121),Z7442,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4650 u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R Z5697 u114 114),Z1163,Z1163⟩,⟨(R Z2215 u47 47),(R Z6538 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4849 u42 42) u78 78) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5806 u114 114),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2436 79) 111),(R Z6783 u30 30),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3505⟩,⟨⟨(R u79 Z734 79),Z5170,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1689 65),Z6058,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2710 120),Z7112,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4342,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5522 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,(R Z6364 u30 30),Z1963,Z1963⟩,⟨(R u57 Z2951 57),Z7479,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z281,Z4706,Z281,Z281⟩,⟨(R u120 Z1221 120),Z5733,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2274,Z6602,Z2274,Z2274⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z543,(R Z4875 u78 78),Z543,Z543⟩,⟨Z1481,Z5837,Z1481,Z1481⟩,⟨Z2469,(R Z6843 u30 30),Z2469,Z2469⟩,Z3575⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z5234,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6122,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2747 117),Z7173,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4416,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z5559,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 Z2012 111),Z6424,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z3028 121),(R Z7633 u30 30),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4774 u42 42) u78 78) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u26 Z1302 26),(R (R Z5758 u42 42) u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2321 u47 47),Z6674,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3352⟩,⟨⟨(R u68 Z583 68),(R Z4896 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1558 32),Z5872,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2498,Z6940,Z2498,Z2498⟩,Z3641⟩,⟨⟨(R u65 Z843 65),Z5285,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),Z6182,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2821 53),Z7344,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4566 u42 42) u106 106) u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1125 u118 118),Z5661,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2072 120),Z6486,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3094,(R Z7737 u30 30),Z3094,Z3094⟩⟩,⟨⟨Z387,(R Z4812 u78 78),Z387,Z387⟩,⟨Z1374,(R (R (R Z5777 u42 42) u106 106) u114 114),Z1374,Z1374⟩,⟨Z2364,Z6743,Z2364,Z2364⟩,Z3420⟩,⟨⟨Z645,Z5136,Z645,Z645⟩,⟨(R u79 Z1599 79),Z5996,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2635,Z7063,Z2635,Z2635⟩,Z3719⟩,⟨⟨Z926,Z5429,Z926,Z926⟩,⟨(R u68 Z1862 68),Z6246,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R Z2908 u118 118) 120),Z7412,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩,(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4228,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z5485,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,Z6320,Z1931,Z1931⟩,⟨(R u121 Z2937 121),(R Z7449 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z243,Z4666,Z243,Z243⟩,⟨Z1178,(R (R Z5708 u42 42) u106 106),Z1178,Z1178⟩,⟨(R u111 Z2222 111),(R Z6548 u30 30),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4858 u78 78),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5815,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6789,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3531⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z5184,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u65 Z1703 65),Z6070,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2724 53),Z7124,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4358,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z5540,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1973 u118 118),Z6374,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3000 57),Z7499,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z304,Z4730,Z304,Z304⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5740 u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2287,Z6614,Z2287,Z2287⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u4 Z554 4),(R Z4881 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,Z5845,Z1498,Z1498⟩,⟨(R u64 Z2473 64),Z6851,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3591⟩,⟨⟨(R u32 Z772 32),(R (R Z5258 u42 42) u106 106),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1782,Z6134,Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z7198,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4476 u42 42) u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1088,Z5567,Z1088,Z1088⟩,⟨Z2030,Z6434,Z2030,Z2030⟩,⟨(R u121 Z3039 121),(R Z7648 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4779 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u26 Z1313 26) u30 30),(R (R (R Z5762 u42 42) u106 106) u114 114),(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨(R u111 Z2334 111),Z6719,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3359⟩,⟨⟨(R u68 Z590 68),(R Z4903 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,Z5958,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6976,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3649⟩,⟨⟨Z859,Z5296,Z859,Z859⟩,⟨(R u4 Z1833 4),(R Z6196 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7357 u30 30),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3884⟩⟩,⟨⟨⟨Z175,(R (R Z4585 u42 42) u106 106),Z175,Z175⟩,⟨Z1129,(R (R (R Z5666 u42 42) u106 106) u114 114),Z1129,Z1129⟩,⟨Z2083,Z6502,Z2083,Z2083⟩,⟨(R Z3101 u128 128),Z7792,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4820 u78 78) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5786 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2388,Z6760,Z2388,Z2388⟩,Z3427⟩,⟨⟨Z656,(R (R Z5148 u42 42) u106 106),Z656,Z656⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6010,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2661,(R Z7072 u30 30),Z2661,Z2661⟩,Z3727⟩,⟨⟨Z940,Z5462,Z940,Z940⟩,⟨(R u53 Z1874 53),Z6258,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),Z7419,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4030 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R (R (R Z5467 u42 42) u106 106) u114 114),Z958,Z958⟩,⟨(R u117 Z1903 117),Z6294,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2926 57),(R Z7434 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4616,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,Z5678,Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z6512,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z424 65),(R Z4838 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5796 u114 114),Z1394,Z1394⟩,⟨(R (R Z2399 u78 78) u106 106),Z6770,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3458⟩,⟨⟨Z665,(R (R Z5154 u42 42) u106 106),Z665,Z665⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6036,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2670,Z7080,Z2670,Z2670⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4250,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5493,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1948,Z6332,Z1948,Z1948⟩,⟨(R u121 Z2942 121),Z7463,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z254,(R Z4676 u114 114),Z254,Z254⟩,⟨(R u32 Z1187 32),(R (R Z5715 u42 42) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2239,Z6570,Z2239,Z2239⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4863 u42 42) u78 78) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1472 u30 30),Z5822,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6814,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3546⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z5212 u42 42) u106 106),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R Z1736 u42 42),Z6086,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2732 53),Z7139,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4393,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5545 u42 42) u106 106) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,Z6406,Z1984,Z1984⟩,⟨(R u57 Z3011 57),Z7574,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z330,(R Z4760 u78 78),Z330,Z330⟩,⟨(R u121 Z1274 121),Z5750,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2293,Z6636,Z2293,Z2293⟩,Z3323⟩,⟨⟨(R u4 Z563 4),(R Z4887 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5854 u114 114),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2484 111),Z6886,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3613⟩,⟨⟨(R Z780 u15 15),(R (R Z5270 u42 42) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1813,Z6150,Z1813,Z1813⟩,⟨(R u53 Z2761 53),(R Z7297 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4548,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,(R Z5575 u114 114),Z1105,Z1105⟩,⟨(R u120 Z2059 120),Z6458,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u64 Z3070 64),Z7673,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4803 u42 42) u78 78) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,(R (R (R Z5768 u42 42) u106 106) u114 114),Z1358,Z1358⟩,⟨Z2351,Z6733,Z2351,Z2351⟩,Z3384⟩,⟨⟨Z619,(R (R Z5092 u42 42) u106 106),Z619,Z619⟩,⟨Z1592,Z5974,Z1592,Z1592⟩,⟨Z2576,Z7049,Z2576,Z2576⟩,Z3684⟩,⟨⟨(R Z911 u90 90),Z5306,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1848 68),Z6212,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2848 117),Z7398,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4046 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z967,(R (R Z5472 u42 42) u106 106),Z967,Z967⟩,⟨(R u117 Z1911 117),Z6306,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2930 121),Z7438,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4640,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,Z5688,Z1158,Z1158⟩,⟨Z2193,Z6526,Z2193,Z2193⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z440,(R Z4846 u78 78),Z440,Z440⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5801,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u111 Z2432 111),Z6779,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3500⟩,⟨⟨(R Z676 u30 30),Z5163,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1663 1),Z6050,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2698 120),Z7096,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4330 u42 42) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z5500,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1955,Z6350,Z1955,Z1955⟩,⟨Z2946,Z7470,Z2946,Z2946⟩⟩,⟨⟨(R Z276 u78 78),(R Z4692 u114 114),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1211,Z5724,Z1211,Z1211⟩,⟨(R Z2266 u42 42),Z6582,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u79 Z532 79),(R Z4869 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1476,Z5830,Z1476,Z1476⟩,⟨Z2465,Z6835,Z2465,Z2465⟩,Z3566⟩,⟨⟨(R u79 Z748 79),(R (R Z5225 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1761 u114 114),Z6110,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2743 117),Z7159,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4398 u114 114),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R Z5550 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u111 Z2005 111),Z6416,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z3015 57),Z7586,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4769 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R Z5754 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u47 47),Z6656,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3339⟩,⟨⟨(R u68 Z577 68),(R (R Z4892 u78 78) u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1554 32),(R Z5862 u114 114),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2491,Z6904,Z2491,Z2491⟩,Z3633⟩,⟨⟨(R u1 Z814 1),Z5278,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z6174,Z1817,Z1817⟩,⟨(R u53 Z2818 53),Z7303,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4562 u42 42) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,Z5586,Z1116,Z1116⟩,⟨(R u120 Z2066 120),Z6474,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3087,Z7700,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4807 u78 78) u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1368,(R (R Z5773 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2358,(R Z6738 u30 30),Z2358,Z2358⟩,Z3390⟩,⟨⟨(R u79 Z640 79),Z5113,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u79 Z1596 79),Z5988,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2622,(R Z7058 u30 30),Z2622,Z2622⟩,Z3691⟩,⟨⟨Z917,(R (R Z5421 u42 42) u106 106),Z917,Z917⟩,⟨(R u68 Z1857 68),Z6234,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2904 120),Z7405,(R u120 Z2904 120),(R u120 Z2904 120)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4188,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z5479,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1919,Z6314,Z1919,Z1919⟩,⟨(R u121 Z2934 121),(R Z7444 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z225,(R Z4652 u114 114),Z225,Z225⟩,⟨Z1164,Z5700,Z1164,Z1164⟩,⟨(R u111 Z2216 111),(R Z6542 u30 30),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4852 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5809,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6784,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3512⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z5176,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u65 Z1694 65),Z6060,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2716 u114 114),Z7114,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4344,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z5525,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,Z6366,Z1965,Z1965⟩,⟨(R u57 (R u26 Z2953 26) 57),Z7484,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨Z291,Z4708,Z291,Z291⟩,⟨(R u120 Z1224 120),Z5735,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2276,Z6606,Z2276,Z2276⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z546,(R Z4876 u78 78),Z546,Z546⟩,⟨Z1495,(R Z5841 u114 114),Z1495,Z1495⟩,⟨(R u64 Z2470 64),(R Z6844 u30 30),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3577⟩,⟨⟨(R u79 Z752 79),(R (R Z5248 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z6126,Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z7191,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4418,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),Z5564,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2014 111),Z6426,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z3029 121),Z7635,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4775 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u26 Z1308 26),(R (R Z5759 u42 42) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u111 Z2322 111),Z6682,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3353⟩,⟨⟨(R u68 Z586 68),(R Z4897 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1560 32),Z5895,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2506 u128 128),Z6941,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3642⟩,⟨⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),Z6186,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2822 53),Z7349,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4571 u42 42) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1126 u118 118),(R (R Z5663 u42 42) u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2073 120),(R Z6494 u30 30),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3098,(R Z7754 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R (R (R Z5778 u42 42) u106 106) u114 114),Z1375,Z1375⟩,⟨Z2368,Z6744,Z2368,Z2368⟩,Z3422⟩,⟨⟨(R Z650 u78 78),(R (R Z5138 u42 42) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1601 u96 96),Z5998,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2639,Z7064,Z2639,Z2639⟩,Z3721⟩,⟨⟨Z930,(R (R Z5444 u42 42) u106 106),Z930,Z930⟩,⟨(R u68 Z1863 68),Z6250,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),Z7416,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,(R (R (R Z4010 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4242,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z5486,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,Z6322,Z1935,Z1935⟩,⟨(R u121 Z2938 121),Z7455,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z248,Z4668,Z248,Z248⟩,⟨Z1179,(R (R Z5709 u42 42) u106 106),Z1179,Z1179⟩,⟨Z2224,(R Z6550 u30 30),Z2224,Z2224⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z493,(R (R (R Z4859 u42 42) u78 78) u106 106),Z493,Z493⟩,⟨Z1447,Z5816,Z1447,Z1447⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6791,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3534⟩,⟨⟨(R u79 Z739 79),Z5185,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1706,Z6074,Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z7128 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4364,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z5541,Z1023,Z1023⟩,⟨(R Z1974 u118 118),Z6382,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3001 57),Z7501,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z306 u15 15),Z4732,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5741 u114 114),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2289 u106 106),Z6622,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u4 Z555 4),(R Z4882 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,Z5846,Z1499,Z1499⟩,⟨(R u64 Z2474 64),Z6852,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3593⟩,⟨⟨Z773,Z5261,Z773,Z773⟩,⟨Z1787,Z6136,Z1787,Z1787⟩,⟨(R (R u117 Z2752 117) u118 118),Z7233,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4486,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),Z5569,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2032,Z6442,Z2032,Z2032⟩,⟨(R u121 Z3040 121),Z7656,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4781 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,(R (R Z5763 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u111 Z2336 111),Z6725,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3373⟩,⟨⟨(R u68 Z592 68),(R (R Z5063 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,Z5962,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6978,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3651⟩,⟨⟨Z864,Z5297,Z864,Z864⟩,⟨(R u4 Z1834 4),Z6202,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7358 u30 30),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4586 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R (R Z5667 u42 42) u106 106),Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z6504,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3102⟩,⟨⟨(R u65 Z415 65),(R Z4821 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5787 u42 42) u106 106),Z1390,Z1390⟩,⟨(R Z2395 u106 106),Z6764,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3428⟩,⟨⟨Z657,(R (R Z5149 u42 42) u106 106),Z657,Z657⟩,⟨(R u32 Z1614 32),Z6014,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z7073,Z2665,Z2665⟩,Z3729⟩,⟨⟨Z941,Z5463,Z941,Z941⟩,⟨(R u53 Z1877 53),Z6262,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2918 57),Z7423,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4022 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4032 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R (R Z5468 u42 42) u106 106),Z961,Z961⟩,⟨(R u117 Z1905 117),Z6298,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2927 57),Z7435,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4620,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,Z5680,Z1153,Z1153⟩,⟨(R u121 Z2128 121),Z6514,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4839 u42 42) u78 78) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5797,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6773,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3470⟩,⟨⟨Z667,(R (R Z5156 u42 42) u106 106),Z667,Z667⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6042,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R Z2691 u56 56),Z7086,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4252,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R Z5494 u114 114),Z992,Z992⟩,⟨Z1949,Z6334,Z1949,Z1949⟩,⟨(R u121 Z2943 121),Z7464,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z264,(R Z4686 u114 114),Z264,Z264⟩,⟨(R u32 Z1190 32),(R (R Z5716 u42 42) u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2242,Z6574,Z2242,Z2242⟩,(R u111 Z3257 111)⟩,⟨⟨(R u79 Z525 79),(R (R (R Z4865 u42 42) u78 78) u106 106),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1473,(R Z5823 u114 114),Z1473,Z1473⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6818,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3550⟩,⟨⟨(R u79 Z745 79),Z5215,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1738 u42 42),Z6094,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2735 53),Z7140,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4394,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5546 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1998 u47 47),(R Z6410 u30 30),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3012 57),(R Z7578 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z334,(R Z4765 u78 78),Z334,Z334⟩,⟨(R u121 Z1276 121),Z5751,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2294 u106 106),Z6638,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3327⟩,⟨⟨(R u4 Z564 4),(R Z4888 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5855 u114 114),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2485 111),Z6896,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3614⟩,⟨⟨(R u79 Z791 79),(R (R Z5274 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1814,Z6154,Z1814,Z1814⟩,⟨(R u53 Z2762 53),Z7298,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4552,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1110,(R Z5576 u114 114),Z1110,Z1110⟩,⟨Z2061,Z6460,Z2061,Z2061⟩,⟨(R u64 Z3071 64),Z7683,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4804 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1363,(R (R Z5769 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2352,Z6734,Z2352,Z2352⟩,Z3385⟩,⟨⟨(R u79 Z637 79),Z5099,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1593 79),Z5978,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2581,Z7053,Z2581,Z2581⟩,Z3686⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5310,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u68 Z1851 68),Z6214,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2891 120),Z7399,(R u120 Z2891 120),(R u120 Z2891 120)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4150 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z968,Z5474,Z968,Z968⟩,⟨(R u117 Z1913 117),Z6308,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2931 121),Z7439,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4644,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,Z5691,Z1160,Z1160⟩,⟨Z2198,(R Z6534 u30 30),Z2198,Z2198⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u26 Z446 26),(R Z4847 u78 78),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1429,(R Z5802 u114 114),Z1429,Z1429⟩,⟨(R u111 Z2433 111),Z6781,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3501⟩,⟨⟨(R u79 Z732 79),Z5164,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u1 Z1668 1),Z6052,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2699 120),Z7103,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4336,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z5506,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,Z6358,Z1959,Z1959⟩,⟨(R u57 Z2948 57),Z7474,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4698,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u120 Z1212 120),Z5725,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2267,Z6584,Z2267,Z2267⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z535,(R (R Z4870 u78 78) u114 114),Z535,Z535⟩,⟨Z1478,Z5835,Z1478,Z1478⟩,⟨(R u64 Z2466 64),(R Z6839 u30 30),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3568⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5228,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6112,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2744 117),Z7163,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4402,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z5552,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u111 Z2008 111),Z6418,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z3026 121),Z7597,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4770 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u90 90),(R (R (R Z5755 u42 42) u106 106) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2319 u47 47),Z6658,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3341⟩,⟨⟨(R u68 Z580 68),(R (R Z4893 u78 78) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),Z5866,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2493,Z6917,Z2493,Z2493⟩,Z3635⟩,⟨⟨Z833,Z5283,Z833,Z833⟩,⟨Z1818,Z6176,Z1818,Z1818⟩,⟨(R u53 Z2819 53),Z7337,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4563 u42 42) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1119,(R (R Z5653 u42 42) u106 106),Z1119,Z1119⟩,⟨(R u120 Z2068 120),Z6478,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3092,Z7701,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z379 68),(R Z4810 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1372,(R (R (R Z5774 u42 42) u106 106) u114 114),Z1372,Z1372⟩,⟨Z2362,Z6739,Z2362,Z2362⟩,Z3413⟩,⟨⟨(R u79 Z641 79),Z5114,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1597,(R Z5990 u30 30),Z1597,Z1597⟩,⟨Z2623,Z7059,Z2623,Z2623⟩,Z3694⟩,⟨⟨Z922,Z5424,Z922,Z922⟩,⟨(R u68 Z1859 68),Z6238,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z7407,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4214 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z5480,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z6316,Z1924,Z1924⟩,⟨(R u121 Z2935 121),(R Z7447 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z228,Z4654,Z228,Z228⟩,⟨Z1172,Z5705,Z1172,Z1172⟩,⟨(R u111 Z2220 111),(R Z6544 u30 30),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3203⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4856 u78 78),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5810,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u111 Z2438 111),Z6787,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3527⟩,⟨⟨(R u79 Z736 79),Z5177,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1698 65),(R Z6062 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),(R Z7118 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4350,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5532 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z6368,Z1968,Z1968⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7490,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4724,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1229 u96 96),Z5736,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2278,Z6610,Z2278,Z2278⟩,(R u64 Z3276 64)⟩,⟨⟨(R u4 Z548 4),(R Z4878 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1496,(R Z5842 u114 114),Z1496,Z1496⟩,⟨(R u64 Z2471 64),Z6849,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3579⟩,⟨⟨Z758,Z5251,Z758,Z758⟩,⟨Z1771,(R Z6130 u30 30),Z1771,Z1771⟩,⟨(R u117 Z2749 117),Z7196,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4420,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z5565,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 Z2021 111),Z6428,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z3036 121),Z7639,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4777 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u26 Z1310 26) u30 30),(R (R Z5760 u42 42) u106 106),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u111 Z2323 111),Z6694,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3355⟩,⟨⟨(R u68 Z587 68),(R Z4901 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1562 32),Z5927,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2507,Z6942,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u65 Z849 65),Z5293,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),Z6190,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7353 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4578 u42 42) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1127 u118 118),(R (R Z5664 u42 42) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2076 120),(R Z6496 u30 30),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3099 u128 128),(R Z7759 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4818 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R (R Z5781 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2377,Z6746,Z2377,Z2377⟩,Z3424⟩,⟨⟨Z653,Z5146,Z653,Z653⟩,⟨(R u32 Z1611 32),Z6002,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2649,Z7070,Z2649,Z2649⟩,Z3725⟩,⟨⟨Z935,Z5447,Z935,Z935⟩,⟨(R u68 Z1864 68),(R Z6254 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u120 (R Z2911 u118 118) 120) u128 128),Z7417,(R (R u120 (R Z2911 u118 118) 120) u128 128),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,(R (R (R Z4011 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4245,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z5487,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z6326,Z1937,Z1937⟩,⟨(R u121 Z2939 121),Z7457,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z249,Z4670,Z249,Z249⟩,⟨Z1181,(R (R Z5710 u42 42) u106 106),Z1181,Z1181⟩,⟨(R u111 Z2226 111),(R Z6552 u30 30),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R Z3209 u118 118)⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4860 u42 42) u78 78) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1469 u30 30),Z5818,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6795,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3538⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5186,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u53 Z2728 53),(R Z7131 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4366,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5542 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1975 u118 118),Z6386,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3002 57),Z7508,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4756 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5742 u114 114),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2290 u106 106),Z6630,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨(R u4 Z557 4),(R (R Z4883 u78 78) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1535,Z5850,Z1535,Z1535⟩,⟨(R Z2476 u47 47),Z6869,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3594⟩,⟨⟨(R u32 Z774 32),Z5266,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1788,Z6138,Z1788,Z1788⟩,⟨(R u53 Z2758 53),Z7261,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4488,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1100 u30 30),Z5570,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2054 u56 56),Z6450,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3041 121),Z7661,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4783 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,(R (R Z5765 u42 42) u106 106),Z1347,Z1347⟩,⟨Z2346,Z6726,Z2346,Z2346⟩,Z3376⟩,⟨⟨Z595,Z5070,Z595,Z595⟩,⟨Z1571,Z5966,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7005,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩,⟨⟨(R u26 Z873 26),(R Z5301 u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u4 Z1836 4),Z6206,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),Z7383,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4587 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R (R Z5669 u42 42) u106 106),Z1135,Z1135⟩,⟨(R u57 Z2102 57),Z6506,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z4823 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5788 u42 42) u106 106),Z1391,Z1391⟩,⟨(R (R Z2396 u78 78) u106 106),Z6767,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3430⟩,⟨⟨Z659,(R (R Z5150 u42 42) u106 106),Z659,Z659⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6022,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2666,Z7076,Z2666,Z2666⟩,Z3732⟩,⟨⟨Z948,(R (R Z5464 u42 42) u106 106),Z948,Z948⟩,⟨(R u53 Z1879 53),Z6274,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2920 57),(R Z7424 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4024 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24496 ok24496)
