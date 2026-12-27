import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s36923 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 118758396592166) (lf 90117)) (node (lf 127005875314855) (lf 136354475212805) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947084) (lf 1026943874973335642) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 96766418878476) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1384581) (lf 3408255) (lf 108864402407486) (lf 1384581)) (node (lf 8781505959783715618958) (lf 8043744282121173909550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995625029) (lf 1022407285298987028) (lf 51132995625029) (lf 51132995625029)) (node (lf 974931) (lf 127552879132686) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 918834388467810358) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8486529193584326639668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189267) (lf 1022431475628900388) (lf 52233044189267) (lf 52233044189267)) (node (lf 208915598770236) (lf 10066788374) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 103364428988556) (lf 125353251864660) (lf 103364428988556) (lf 103364428988556)) (node (lf 125907840344261) (lf 8412697194487219961932) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 16845881406) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 972885277557686304) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3457381) (lf 8117504237917893689392) (lf 1204359)) (node (lf 3825541157) (lf 1117018060974129252) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 1135032465456332900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 114358605185036) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 810743599364210734) (lf 8117540277710028996676) (lf 13624254603)) (node (lf 450611) (lf 8486529190285791756334) (lf 450611) (lf 450611)) (node (lf 52232641470487) (lf 1022408384944848918) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056371) (lf 7231862348601457147924) (lf 2056371) (lf 2056371))) (node (node (lf 10256632912558071889926) (lf 123157517230134) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 172627486801970) (lf 9150503894947532996662) (lf 172627486801970) (lf 172627486801970)) (node (lf 9224371956933029675162) (lf 1022439172344627238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 90170288537626) (lf 3195139) (lf 3195139))) (node (node (lf 122056126677134) (lf 138547525812308) (lf 122056126677134) (lf 122056126677134)) (node (lf 1035945575462789254) (lf 9298194953222417596492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9003056068993060733092) (lf 16846028880) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 91270471270436) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1220741) (lf 3506539) (lf 936857579513495608) (lf 1220741)) (node (lf 4094042125) (lf 1135043453861691397) (lf 4094042125) (lf 4094042125)) (node (lf 5436448841) (lf 1022399588180606988) (lf 5436448841) (lf 5436448841)) (node (lf 8389501005) (lf 82472901722126) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222795) (lf 1026916381612605486) (lf 8191345275000580702288) (lf 11745222795)) (node (lf 33538661720085) (lf 9297978767246163886132) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1022435873004388378) (lf 135804250415255) (lf 135804250415255)) (node (lf 974951) (lf 7969849205141493235732) (lf 974951) (lf 974951))) (node (node (lf 3825410071) (lf 963882479369502796) (lf 3825410071) (lf 3825410071)) (node (lf 516151) (lf 8412697182392592056374) (lf 516151) (lf 516151)) (node (lf 139103322218701) (lf 107758783856696) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178765) (lf 120956614574106) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 1117010363385823237) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 125359358771284) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 639588115048153100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 8117414159328276348964) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139269) (lf 3375481) (lf 8560172059089269456956) (lf 139269)) (node (lf 105015240155307) (lf 9150404811357684154414) (lf 105015240155307) (lf 105015240155307)) (node (lf 1080987069898621072) (lf 15234859020) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1657386792527921200) (lf 7674638246268285353998) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 8043744285419708792884) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 120952923586592) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1693419988264484952) (lf 127553281785876) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1269907) (lf 1117004865827602437) (lf 1269907) (lf 1269907)) (node (lf 5570601027) (lf 9298239977124063477814) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212113) (lf 1022431477239513148) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293463) (lf 990888681219162144) (lf 3293463) (lf 3293463))) (node (node (lf 8412526037914533249156) (lf 1117012562409111557) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 8412697199984778100822) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404901) (lf 7674539165976971395084) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457359) (lf 127554355527716) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155655) (lf 3359067) (lf 127554489745446) (lf 155655)) (node (lf 127005875364007) (lf 138553498501125) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 1135030266030424154) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052578913616040) (lf 999876089398886412) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1646737) (lf 3539327) (lf 118760007204926) (lf 1646737)) (node (lf 7583703081) (lf 9298122879135705120814) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 855765299705135124) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 7674539170375017906196) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 100061195714567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 8855473082258443518004) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398212635) (lf 1044959919126413348) (lf 51133398212635) (lf 51133398212635)) (node (lf 1711436585126035516) (lf 107762206408726) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 120958896734348) (lf 126452763508820) (lf 120958896734348) (lf 120958896734348)) (node (lf 1026932878448541828) (lf 9298140910026889052236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134568226422340206660) (lf 16845930564) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3440941) (lf 13288128544) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3408231) (lf 120958090969136) (lf 1335435)) (node (lf 7046897705) (lf 1080990361923141637) (lf 7046897705) (lf 7046897705)) (node (lf 5436432399) (lf 1117024664016584816) (lf 5436432399) (lf 5436432399)) (node (lf 2056395) (lf 120955675049996) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 918829990555516974) (lf 122058944790596) (lf 11476885643)) (node (lf 12148170915) (lf 9150620984139798331438) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1022431474689376278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 7674593213570546450452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893331) (lf 1035927978913873974) (lf 10268893331) (lf 10268893331)) (node (lf 172627486720026) (lf 1026920777310175286) (lf 172627486720026) (lf 172627486720026)) (node (lf 1810525) (lf 15235072038) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 96767358402586) (lf 3326211) (lf 3326211))) (node (node (lf 999903581216882830) (lf 123159664697430) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5436416071) (lf 981902372551442516) (lf 5436416071) (lf 5436416071)) (node (lf 13208400238713586335814) (lf 1044959922616074328) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3424567) (lf 8117360116132747804708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 122887) (lf 3408241) (lf 990906273405468728) (lf 122887)) (node (lf 1351112876781502476) (lf 7527082325669036064814) (lf 1351112876781502476) (lf 1351112876781502476)) (node (lf 62127843418129) (lf 1022408384273760268) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 792711602964267022) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731791) (lf 1080959577006932014) (lf 8191345279398627213400) (lf 2214731791)) (node (lf 11363464594523139899412) (lf 1008918478797242420) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061571270) (lf 124805575901216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 104463537258516) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 981896878013235276) (lf 5972893717) (lf 5972893717)) (node (lf 1564855) (lf 9298140897932261146678) (lf 1564855) (lf 1564855)) (node (lf 1135030266232520908) (lf 124808529051704) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211535) (lf 891802890870751264) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 1135024762768031830) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 138553498501204) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 78074720927756) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 8560145024297365651492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204817) (lf 3473785) (lf 8191291220809935880252) (lf 204817)) (node (lf 131403519221927) (lf 8043699246124900122670) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 1022408384407977998) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 999877188910514190) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 123157383012404) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 9298122882434240004148) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509721) (lf 138003608223776) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 82467130441750) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698111123) (lf 1135019265209892940) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 1026932871938080844) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 1044959920737026108) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277083) (lf 108856349229088) (lf 3277083) (lf 3277083))) (node (node (lf 30239321546787) (lf 1135026961791287386) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 9298140915524447191126) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803303) (lf 936825693675978764) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260753) (lf 936839987327336486) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 1044931877552980016) (lf 548875)) (node (lf 8486322024707362447494) (lf 1035953265466703877) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 121510062301325) (lf 9150621008329054142554) (lf 121510062301325) (lf 121510062301325)) (node (lf 199018853187658) (lf 8191210129628363997196) (lf 199018853187658) (lf 199018853187658))) (node (node (lf 7379454317793767374980) (lf 100064618266629) (lf 127556100358206) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 8855419035764380090414) (lf 11879702673) (lf 11879702673)) (node (lf 12544182333624451366932) (lf 1022438071625023508) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007267) (lf 855765297221861396) (lf 2007267) (lf 2007267))) (node (node (lf 10182981044251920580612) (lf 963870384875814966) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308765289750364200) (lf 9298239976024551850036) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765570287955625000986) (lf 124805710282790) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1139548160517701820) (lf 118757322850326) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12819062927) (lf 131950455947348) (lf 12819062927) (lf 12819062927)) (node (lf 5839069255) (lf 1117015866581385292) (lf 5839069255) (lf 5839069255)) (node (lf 13134568224772871192612) (lf 1022439174492110918) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408175) (lf 990910671452045344) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597603) (lf 3178857) (lf 12616958008) (lf 1597603)) (node (lf 11879653541) (lf 1117019160485757030) (lf 11879653541) (lf 11879653541)) (node (lf 6375956551) (lf 9150666049822886068324) (lf 6375956551) (lf 6375956551)) (node (lf 1941613) (lf 666610813934665742) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 963865983540641797) (lf 114362497499206) (lf 9887797105876965343236)) (node (lf 819754100241744018) (lf 7527091336166825705524) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610110882003) (lf 1130525562327777302) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549861) (lf 891794094777892884) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159251) (lf 1135007169977434117) (lf 12282159251) (lf 12282159251)) (node (lf 1024061) (lf 8043744286519220420662) (lf 1024061) (lf 1024061)) (node (lf 68725718556749) (lf 1022439173015715888) (lf 68725718556749) (lf 68725718556749)) (node (lf 3547567) (lf 103364428267546) (lf 3547567) (lf 3547567))) (node (node (lf 19327623184) (lf 1026938371710943318) (lf 19327623184) (lf 19327623184)) (node (lf 5973286981) (lf 1080981565829988436) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288167) (lf 14764761180) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227961) (lf 855774093315080228) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1171591) (lf 3539313) (lf 999920069864292408) (lf 1171591)) (node (lf 1433647) (lf 8855247898978539700270) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1130507969470382092) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484301) (lf 999877188910317582) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 1135002772535476270) (lf 122060555403356) (lf 3288473613)) (node (lf 103915996881045) (lf 9298077846437966217268) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 15234170912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 8117459186528457113620) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893333) (lf 1026932871938015237) (lf 10268893333) (lf 10268893333)) (node (lf 12752224432) (lf 1117015865104990262) (lf 12752224432) (lf 12752224432)) (node (lf 778331) (lf 138003608223800) (lf 778331) (lf 778331)) (node (lf 3227925) (lf 1044925280483049504) (lf 3227925) (lf 3227925))) (node (node (lf 6778331173) (lf 1026940568519524357) (lf 6778331173) (lf 6778331173)) (node (lf 630859) (lf 1135032458745249876) (lf 630859) (lf 630859)) (node (lf 66527500738633) (lf 6493920523659648335884) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162439) (lf 8117459195324550135844) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 3391869) (lf 8560280145480326545468) (lf 79791760605869320014184452)) (node (lf 105015105904783) (lf 9298077843139431333934) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 1022431474152505358) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 8117459183229922230286) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5570207763) (lf 1035926877187244037) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 8855419039062914973748) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930329) (lf 2056224) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905708437720) (lf 10066591766) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14832328853) (lf 117656670355540) (lf 14832328853) (lf 14832328853)) (node (lf 46734412128323) (lf 1135019264605585484) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709823844560) (lf 1130511271360757822) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277089) (lf 122052099375136) (lf 3277089) (lf 3277089))) (node (node (lf 56628540203047) (lf 125359359041636) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140421) (lf 1117015867252473942) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915945) (lf 8117306059743079727116) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391829) (lf 8191201136722760400934) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7969876242132420296752) (lf 1204357)) (node (lf 3288670247) (lf 1080989263955099748) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 9298276025712291807322) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 8560172032700990390284) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 117656804573189) (lf 108864805060676) (lf 1812062219)) (node (lf 1080961229026295952) (lf 1035951071275302958) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775721031) (lf 16845537300) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 990873288056242196) (lf 2023651) (lf 2023651))) (node (node (lf 12147957909) (lf 981884783385329718) (lf 12147957909) (lf 12147957909)) (node (lf 11511308765289616048152) (lf 8043699250522946633782) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350219) (lf 1130512369261789222) (lf 122610379350219) (lf 122610379350219)) (node (lf 210014640521278) (lf 127553416003606) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14966513807) (lf 136348502523988) (lf 14966513807) (lf 14966513807)) (node (lf 127008023044291) (lf 9150611993433217990732) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705543946405) (lf 1022435876628267088) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309873) (lf 14898937888) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3359083) (lf 12751192120) (lf 172037)) (node (lf 11745452171) (lf 1135039055815114757) (lf 11745452171) (lf 11745452171)) (node (lf 1504246260973486094) (lf 9298276032309361573990) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 925805) (lf 675618011578810382) (lf 925805) (lf 925805))) (node (node (lf 1171471) (lf 981880385204600878) (lf 8560289158177139441734) (lf 1171471)) (node (lf 29140480991253) (lf 1008906384169156660) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653084887) (lf 1022408385213284378) (lf 135804653084887) (lf 135804653084887)) (node (lf 991351) (lf 9932570644) (lf 991351) (lf 991351))) (node (node (lf 7896026202252887867526) (lf 112155823800325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072765) (lf 8855401025763917086774) (lf 2072765) (lf 2072765)) (node (lf 15101305051) (lf 15235153968) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 114359544709146) (lf 3227913) (lf 3227913))) (node (node (lf 3422855203) (lf 1035945571099918422) (lf 3422855203) (lf 3422855203)) (node (lf 7047159881) (lf 1035947767908483156) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 15235530846) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 1044925280483213348) (lf 3391803) (lf 3391803)))) (node (node (node (lf 139271) (lf 3473779) (lf 14898937912) (lf 139271)) (node (lf 1360121175547961382) (lf 1008906383766503470) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1080987069898653896) (lf 1022435872064864268) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040911023) (lf 8191093037137563779086) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 98964972666932) (lf 5436219409) (lf 5436219409)) (node (lf 1098981675319574676) (lf 1026919677798547508) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426882133) (lf 124807857881120) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 114359142055956) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1035940073407561804) (lf 1269787) (lf 1269787)) (node (lf 1556656) (lf 9150611981338590085174) (lf 1556656) (lf 1556656)) (node (lf 15101321431) (lf 2056248) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 990883183660941344) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436579) (lf 1035947769988956250) (lf 125906229436579) (lf 125906229436579)) (node (lf 614411) (lf 1117024657037197396) (lf 614411) (lf 614411)) (node (lf 108807751488355205487820840) (lf 8191020978444014092300) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457357) (lf 114360215797796) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384583) (lf 3506557) (lf 7969876249829001691198) (lf 1384583)) (node (lf 7010555477762724118670) (lf 1026916379263664174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 981902380672499858) (lf 1044959917650018318) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367919390896) (lf 118756785979406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3422773267) (lf 1116991672560844852) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220161190) (lf 1035951071677956148) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117012018962432152) (lf 1022420480512458788) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072827) (lf 8117315072439892623382) (lf 2072827) (lf 2072827))) (node (node (lf 12684796045) (lf 15033475156) (lf 12684796045) (lf 12684796045)) (node (lf 97926090784102505085681668) (lf 8855401037858544992332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811075) (lf 990896378270679102) (lf 811075) (lf 811075)) (node (lf 3309861) (lf 12616957984) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120685952419553286) (lf 126458870685798) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132458639373) (lf 9150621006130030886998) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 8117315066942334484492) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539285) (lf 107763280150566) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 8191345251910836518950) (lf 155653)) (node (lf 100617059360931) (lf 136354475319416) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939107644646129676) (lf 1035951074228093018) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 882782497342423052) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1646725) (lf 3441023) (lf 114361960628286) (lf 1646725)) (node (lf 8781505959233624260750) (lf 1008923975952810030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1022408384810631188) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 675621310113693716) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 918834388602028086) (lf 10403111059) (lf 10403111059)) (node (lf 31339772813353) (lf 8855464075059188760628) (lf 31339772813353) (lf 31339772813353)) (node (lf 52233044189259) (lf 1022435873675477028) (lf 52233044189259) (lf 52233044189259)) (node (lf 208915598639164) (lf 103364159832086) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 120956615032972) (lf 125351037140999) (lf 120956615032972) (lf 120956615032972)) (node (lf 918844288368394372) (lf 8486484170782192386124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 1022431477776384068) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 990899676335603744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3506533) (lf 114361021104176) (lf 1335431)) (node (lf 7046766629) (lf 1135032458745249797) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 1080990369439416422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 8117540246923703418892) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 819750798618968110) (lf 118760409858116) (lf 10403045515)) (node (lf 417827) (lf 8855464071760653877294) (lf 417827) (lf 417827)) (node (lf 47834326425623) (lf 124804636540950) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 1026920777309929477) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1414164371881738266) (lf 9298077847537477845046) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 9224371956933029609626) (lf 1130525563401519142) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 8117315074638915878938) (lf 3227907) (lf 3227907))) (node (node (lf 122058542629014) (lf 981902372551442437) (lf 122058542629014) (lf 122058542629014)) (node (lf 1035945575395639430) (lf 9150666036628746534988) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074083391570215076) (lf 990910671921840216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 792723698129174564) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1351813) (lf 3539307) (lf 990900775847247928) (lf 1351813)) (node (lf 4093943821) (lf 1135043454465704056) (lf 4093943821) (lf 4093943821)) (node (lf 7583965261) (lf 1022401787203895308) (lf 7583965261) (lf 7583965261)) (node (lf 1024109) (lf 8117261024846317568014) (lf 1024109) (lf 1024109))) (node (node (lf 783705509597364358) (lf 1035923578652311557) (lf 120960238452816) (lf 783705509597364358)) (node (lf 11363464596172608782372) (lf 918833285667848244) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 118211661586583) (lf 10335576090) (lf 118211661586583) (lf 118211661586583)) (node (lf 974935) (lf 8117423157731438084116) (lf 974935) (lf 974935))) (node (node (lf 5972893719) (lf 963882479503720524) (lf 5972893719) (lf 5972893719)) (node (lf 516143) (lf 8486484158687564480566) (lf 516143) (lf 516143)) (node (lf 15101305037) (lf 124807723647032) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 127553684439066) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1117010364258517078) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 126458870415444) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 6493893502061884063756) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 8191201135623248773156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204805) (lf 3408249) (lf 107764756545596) (lf 204805)) (node (lf 97318524510351) (lf 9297978763947629002798) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609772716176) (lf 16845471756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657386792527724592) (lf 96766553096206) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14026940557) (lf 981883683739484212) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 1008923976355463220) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691900403601361141784) (lf 124809334456352) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1693419988264484920) (lf 7674539171474529533974) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1269899) (lf 1117004866700378188) (lf 1269899) (lf 1269899)) (node (lf 13356277955) (lf 9298276005921082507318) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 1022435875286089788) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 999895880608120864) (lf 3326231) (lf 3326231))) (node (node (lf 1026919682161262724) (lf 1117012563281772634) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698504387) (lf 8486484176279750525014) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 84671790792716) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490127) (lf 792724797640802342) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 936845484885475376) (lf 548871)) (node (lf 6715398561535624495238) (lf 138553498574972) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510062301381) (lf 8486529214475047567450) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 9395699724) (lf 893027) (lf 893027))) (node (node (lf 1384601) (lf 95666571689989) (lf 8191345265104976052286) (lf 1384601)) (node (lf 7583703057) (lf 1008926174976098350) (lf 7583703057) (lf 7583703057)) (node (lf 51132995510293) (lf 1022425976996937748) (lf 51132995510293) (lf 51132995510293)) (node (lf 1666396739890462770) (lf 84672327663636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 100064618512438) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 9150620987438333214772) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232909840411) (lf 15235055652) (lf 52232909840411) (lf 52232909840411)) (node (lf 1139548161054703836) (lf 8117459187627968741398) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403111055) (lf 126452897726548) (lf 10403111055) (lf 10403111055)) (node (lf 1026932878649892996) (lf 1026943874033811532) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13134568226422340206628) (lf 1022431477910601798) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3457325) (lf 990906273405468704) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3424615) (lf 122057602613296) (lf 1597579)) (node (lf 11342766245) (lf 1080990363466727526) (lf 11342766245) (lf 11342766245)) (node (lf 6376005703) (lf 1135039062526099568) (lf 6376005703) (lf 6376005703)) (node (lf 2056363) (lf 122055186694156) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 95663149137925) (lf 127556503011396) (lf 13624369291)) (node (lf 12148170899) (lf 9298194936729743179822) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1022435872735952918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582645) (lf 91269397528596) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282175639) (lf 1080963973643681797) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 1080963973643927606) (lf 1548349) (lf 1548349)) (node (lf 51133398294605) (lf 16845684774) (lf 51133398294605) (lf 51133398294605)) (node (lf 3416479) (lf 936833390257569818) (lf 3416479) (lf 3416479))) (node (node (lf 158331889188880) (lf 123159664312327) (lf 158331889188880) (lf 158331889188880)) (node (lf 5973286983) (lf 123159664312404) (lf 5973286983) (lf 5973286983)) (node (lf 13208400238713586335782) (lf 14496325720) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3473719) (lf 8560081973902582349860) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3441009) (lf 999913472794427448) (lf 188423)) (node (lf 1351139265865973796) (lf 810743596075876398) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 12396716465226405969936) (lf 124803965452300) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177933) (lf 78069083930638) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473615) (lf 1080959577141149742) (lf 120960775323736) (lf 3288473615)) (node (lf 103915996995749) (lf 8412634130898297126964) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 91266109194272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 8191237155624174780436) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 123158993141765) (lf 3825475609) (lf 3825475609)) (node (lf 1564847) (lf 1026943872557416502) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 124809065988152) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 936838887815544864) (lf 3244303) (lf 3244303))) (node (node (lf 2751766563) (lf 1135024762902249558) (lf 2751766563) (lf 2751766563)) (node (lf 15638077641) (lf 1035953265466703956) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 5682263784414951669772) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260741) (lf 104464611000356) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335889) (lf 3187075) (lf 114361826410556) (lf 335889)) (node (lf 105015240155279) (lf 1008918478394589230) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1130494775464869902) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856721) (lf 9529917454) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 1026919677798285317) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 1008926175378751540) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 127558583386144) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238745) (lf 855766396733489174) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111115) (lf 1135019264605519879) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 1035940071327039564) (lf 14161600707) (lf 14161600707)) (node (lf 123709958095064) (lf 12617277500) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178785) (lf 114354578456608) (lf 3178785) (lf 3178785))) (node (node (lf 30239724216359) (lf 1135026961187028999) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688581) (lf 1026943874704900182) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404873) (lf 990868890009731084) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293521) (lf 990883183661088806) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 11811618864) (lf 286739)) (node (lf 8486322024707295297670) (lf 1035953267547095140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 9298194960918998990938) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 104463000387596) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 100064484048903) (lf 7674737355146901635140) (lf 1138699)) (node (lf 16174686383) (lf 9150566940944269787182) (lf 16174686383) (lf 16174686383)) (node (lf 12544200348022960848916) (lf 1022439171136667668) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007251) (lf 891794094777696276) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 981884780365135877) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308765289750364184) (lf 9298276004821570879540) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12765570287955624935450) (lf 1022420480646676518) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 9335178535360133824700) (lf 8191345243114743496726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966546575) (lf 136347495596037) (lf 14966546575) (lf 14966546575)) (node (lf 6912925767) (lf 1135030265090900044) (lf 6912925767) (lf 6912925767)) (node (lf 134705812644037) (lf 1044959921408114758) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457327) (lf 14496235552) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 990896377800671288) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1135033558256893957) (lf 15637749925) (lf 15637749925)) (node (lf 5033746447) (lf 9298240002412830916708) (lf 5033746447) (lf 5033746447)) (node (lf 7584194661) (lf 7674512145478718750734) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758472331) (lf 963865986695086126) (lf 118760544075846) (lf 13758472331)) (node (lf 1482805) (lf 819754093865517108) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 1044959918186889238) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 936830091722686484) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 1135007170581987382) (lf 14429642899) (lf 14429642899)) (node (lf 8389107765) (lf 1008923976489680950) (lf 8389107765) (lf 8389107765)) (node (lf 1567320846287667276) (lf 1130525564072607792) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3383707) (lf 7969849208440028119066) (lf 3383707) (lf 3383707))) (node (node (lf 158331889188880) (lf 1026938369496236039) (lf 158331889188880) (lf 158331889188880)) (node (lf 7047028805) (lf 1135024762163740756) (lf 7047028805) (lf 7047028805)) (node (lf 128108608413863) (lf 15235514460) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277113) (lf 882795691481956388) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1044956066809086008) (lf 1237127)) (node (lf 26941189316623) (lf 9297969756748374245422) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579089) (lf 1130511268005314572) (lf 132505178579089) (lf 132505178579089)) (node (lf 1135039063399366860) (lf 9529720846) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5435957261) (lf 1135002772669693998) (lf 127558113624156) (lf 5435957261)) (node (lf 134702322458773) (lf 963869282075836468) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 124807186710560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 1026932874152804428) (lf 14563877015) (lf 14563877015)) (node (lf 12752224432) (lf 1135030263614505014) (lf 12752224432) (lf 12752224432)) (node (lf 778327) (lf 127558583386168) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 11006148640) (lf 3277077) (lf 3277077))) (node (node (lf 6778429477) (lf 1026940570734198874) (lf 6778429477) (lf 6778429477)) (node (lf 6107537483) (lf 1080990361923141716) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738601) (lf 7231790286609372577804) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342663) (lf 108862657576996) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1106053) (lf 3416479) (lf 120958896275516) (lf 1106053)) (node (lf 105015105872015) (lf 963865983540953134) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1022435872199081998) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 108861181181966) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812127763) (lf 1035926879402246196) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 9150566944242804670516) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570696) (lf 1022408385884373028) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521933528) (lf 6936714444521079078934) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12684845197) (lf 117656804573268) (lf 12684845197) (lf 12684845197)) (node (lf 55531042021443) (lf 8043744298613848326220) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 936853182742134846) (lf 1859683) (lf 1859683)) (node (lf 3506467) (lf 127550328602656) (lf 3506467) (lf 3506467))) (node (node (lf 88858040197222780681601030) (lf 125359358771207) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 1135030265761988694) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 8191093036038052151308) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424597) (lf 103365233573926) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 107763951239216) (lf 1335429)) (node (lf 3825541159) (lf 1117018059967332357) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1035953273654001764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 107761535320076) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 131950455947269) (lf 8191291225207982391364) (lf 9597722763)) (node (lf 1466419) (lf 1080987067549089838) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1022401787874983958) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 999880487445200916) (lf 2023635) (lf 2023635))) (node (node (lf 810731505810817156) (lf 123157516566533) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228358171) (lf 1008918478931460150) (lf 4228358171) (lf 4228358171)) (node (lf 122610379350171) (lf 1022431475763118118) (lf 122610379350171) (lf 122610379350171)) (node (lf 25636356158) (lf 792718200034033690) (lf 25636356158) (lf 25636356158))) (node (node (lf 14966841495) (lf 138546787287045) (lf 14966841495) (lf 14966841495)) (node (lf 963880284776317062) (lf 9298185946023162839116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041039229124) (lf 1044959922079203408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 15570108448) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3391851) (lf 936856480001851448) (lf 303109)) (node (lf 95668988559498) (lf 1135039056419192944) (lf 95668988559498) (lf 95668988559498)) (node (lf 1504253957957566478) (lf 9298276037806919712880) (lf 1504253957957566478) (lf 1504253957957566478)) (node (lf 8389501029) (lf 6124994650483552600078) (lf 8389501029) (lf 8389501029))) (node (node (lf 3154239499) (lf 981880385338818606) (lf 122059079008326) (lf 3154239499)) (node (lf 33538930286629) (lf 8412535051706494795828) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 1022420479841370138) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 8191201126827155750932) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 112159112200268) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 9150548930943806783542) (lf 16980091061) (lf 16980091061)) (node (lf 139103053766861) (lf 16845766704) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260681) (lf 8117540254620284813338) (lf 3260681) (lf 3260681))) (node (node (lf 10699552943005363372067) (lf 1080981565829988357) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 13490512069) (lf 1080983764853276756) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 16846143582) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 11006312484) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204807) (lf 3506547) (lf 15570108472) (lf 204807)) (node (lf 1360121175547961358) (lf 8412535048407959912494) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1008921229187940496) (lf 1022439170599796748) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1974385) (lf 90169483231246) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 98961684070407) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 1080962874132299828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426865737) (lf 124808529051680) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440295513) (lf 8191345242015231868948) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6107127827) (lf 1035940073541779532) (lf 6107127827) (lf 6107127827)) (node (lf 1540272) (lf 9298185933928534933558) (lf 1540272) (lf 1540272)) (node (lf 14967070935) (lf 855787289937690684) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 999890383049900064) (lf 3211543) (lf 3211543))) (node (node (lf 125906229469349) (lf 1035947770123173978) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107521035) (lf 1135039055815114836) (lf 6107521035) (lf 6107521035)) (node (lf 108807456308923179341512744) (lf 81373255860236) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490125) (lf 8191345250811324891172) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646727) (lf 3539325) (lf 8117450202418946539582) (lf 1646727)) (node (lf 8781505959783715651750) (lf 1080959575597416494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076883) (lf 15234875406) (lf 51133264076883) (lf 51133264076883)) (node (lf 1085498367650955440) (lf 8191345238716696985614) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 1116991671687872519) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 1080987067951743028) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9150593986187843141784) (lf 1022424878559035428) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056411) (lf 91269531746326) (lf 2056411) (lf 2056411))) (node (node (lf 14832279693) (lf 15033073671) (lf 14832279693) (lf 14832279693)) (node (lf 97926681079912863791333380) (lf 9150548943038434689100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811043) (lf 1130524465500487742) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 972881979022753824) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952352403462) (lf 131956428636165) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59929625468941) (lf 9298194958719975735382) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905372803273) (lf 91268860657676) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408215) (lf 8117459196424061763622) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 120957419880486) (lf 286725)) (node (lf 127005338427555) (lf 136354475212807) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082885) (lf 1080987070501879898) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150634525732254580904) (lf 936825693676175372) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253521) (lf 3473791) (lf 8117540274411494113342) (lf 1253521)) (node (lf 1450033) (lf 8412679163596036030510) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 124804502323220) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 675621311724306452) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 100061195714565) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 9150611980239078457396) (lf 66524279136309) (lf 66524279136309)) (node (lf 52233044189211) (lf 1022438072698765348) (lf 52233044189211) (lf 52233044189211)) (node (lf 1711436585126035516) (lf 8117423158830949711894) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 120958896783508) (lf 125353386082388) (lf 120958896783508) (lf 120958896783508)) (node (lf 8412634141899923931268) (lf 8855419052257054507084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1044959921273897028) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 1044942872669356064) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3539301) (lf 118759067680816) (lf 1597575)) (node (lf 3825606697) (lf 1135032459349426276) (lf 3825606697) (lf 3825606697)) (node (lf 5436432455) (lf 1117019166458445926) (lf 5436432455) (lf 5436432455)) (node (lf 1859787) (lf 118756651761676) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 819750798753185838) (lf 8191345268403510935620) (lf 11476787339)) (node (lf 417811) (lf 9150611976940543574062) (lf 417811) (lf 417811)) (node (lf 52232641372183) (lf 1022425977131155478) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 8117306064141126238228) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 1026920779524898870) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 172627486801946) (lf 981884780365381686) (lf 172627486801946) (lf 172627486801946)) (node (lf 9224362949183415074970) (lf 1044959919260631078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 91269800181786) (lf 3260675) (lf 3260675))) (node (node (lf 122058542629006) (lf 981902375437156438) (lf 122058542629006) (lf 122058542629006)) (node (lf 1646665) (lf 9298239989218691383372) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1022438076188426328) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 7305703376888051138596) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1613957) (lf 3285391) (lf 999907975236206648) (lf 1613957)) (node (lf 7315365925) (lf 1135043453861691399) (lf 7315365925) (lf 7315365925)) (node (lf 7583965257) (lf 124803965255692) (lf 7583965257) (lf 7583965257)) (node (lf 893005) (lf 84671925010446) (lf 893005) (lf 893005))) (node (node (lf 1187857) (lf 1035923580867362862) (lf 122059750096976) (lf 1187857)) (node (lf 11363464596172608782356) (lf 7896125296833490157620) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122609976533143) (lf 15234973722) (lf 122609976533143) (lf 122609976533143)) (node (lf 974903) (lf 8191210134026410508308) (lf 974903) (lf 974903))) (node (node (lf 2214797333) (lf 981896874993221637) (lf 2214797333) (lf 2214797333)) (node (lf 4228309039) (lf 8855419040162426601526) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 124807857881144) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 90163711868960) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 1117010364392734806) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 131956428636244) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 7674485122781442850828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 103365099356196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335877) (lf 3424633) (lf 8191246184813662093372) (lf 335877)) (node (lf 105015240155303) (lf 918829987132964910) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1130485979371716622) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 891790796243009550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027202705) (lf 123157382332421) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 8855401024664405458996) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509769) (lf 122052435230752) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988264353848) (lf 8117261029244364079126) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1794203) (lf 1117004866834595916) (lf 1794203) (lf 1794203)) (node (lf 13624713411) (lf 963882476215369804) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 1022439173821022268) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162395) (lf 11811553312) (lf 3162395) (lf 3162395))) (node (node (lf 1026919682362613892) (lf 1117012563415990362) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698504331) (lf 8855419057754612645974) (lf 14698504331) (lf 14698504331)) (node (lf 128108608659657) (lf 792710503452639244) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211601) (lf 8560081975002093977638) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 990888681219227696) (lf 155659)) (node (lf 8486285992611741450374) (lf 138553498501127) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 9150612001129799385178) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 103363488743436) (lf 893003) (lf 893003))) (node (node (lf 1646745) (lf 95666437472263) (lf 120959030493246) (lf 1646745)) (node (lf 11216124826914795094032) (lf 8412697177994545545262) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544200349672429731908) (lf 1022431474555158548) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023669) (lf 792714901499150356) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 963870381587218437) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 9298194940028278063156) (lf 66524279119897) (lf 66524279119897)) (node (lf 50033349713947) (lf 16845668388) (lf 50033349713947) (lf 50033349713947)) (node (lf 1139548161054703804) (lf 108861718052886) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12819062935) (lf 131948912214021) (lf 12819062935) (lf 12819062935)) (node (lf 1630279) (lf 1035951073288568908) (lf 1630279) (lf 1630279)) (node (lf 107598382910851810972958756) (lf 1022435875957178438) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522861) (lf 1044949469739221024) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3457383) (lf 127555160834096) (lf 1335443)) (node (lf 11879653543) (lf 1117019159478976517) (lf 11879653543) (lf 11879653543)) (node (lf 5436399631) (lf 1135043460572610680) (lf 5436399631) (lf 5436399631)) (node (lf 1663147) (lf 127552744914956) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 95666437783598) (lf 8117504250012521594950) (lf 7453250302387237781643)) (node (lf 12282388643) (lf 9298239972726016966702) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215052822) (lf 1022438071759241238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114405) (lf 7674638249566820237332) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 1080963975053443126) (lf 14429659287) (lf 14429659287)) (node (lf 499765) (lf 1116992771199762486) (lf 499765) (lf 499765)) (node (lf 68725718605909) (lf 124806381371440) (lf 68725718605909) (lf 68725718605909)) (node (lf 3482023) (lf 990876586591322138) (lf 3482023) (lf 3482023))) (node (node (lf 158331889188880) (lf 123159664713814) (lf 158331889188880) (lf 158331889188880)) (node (lf 7047028807) (lf 1026938369496236116) (lf 7047028807) (lf 7047028807)) (node (lf 13208400238163494748198) (lf 15235481688) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178809) (lf 96768029491236) (lf 3178809) (lf 3178809)))) (node (node (node (lf 319495) (lf 3457393) (lf 13959299128) (lf 319495)) (node (lf 1351139265060569100) (lf 8043591159733843034158) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 123709085556937) (lf 1022420478901846028) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980484325) (lf 936826793187606542) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 1116988374025961518) (lf 122060286967896) (lf 5435957263)) (node (lf 103915996995733) (lf 8855355988668131672116) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 124805710135328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 107762072190996) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959257) (lf 123158993608780) (lf 5972959257) (lf 5972959257)) (node (lf 12819292335) (lf 1035951071812173878) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 124809334456376) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 990882084149297184) (lf 3178773) (lf 3178773))) (node (node (lf 3557072931) (lf 123159933132890) (lf 3557072931) (lf 3557072931)) (node (lf 15638143177) (lf 1080989262411497556) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 666609712812425228) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293509) (lf 107763145932836) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598033) (lf 3219847) (lf 118759872987196) (lf 598033)) (node (lf 131403519221903) (lf 8855355985369596788782) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151171) (lf 1022425976594284558) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856689) (lf 103363622961166) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 1026919680013271092) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 8412697181293080428596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043033) (lf 811040) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933528) (lf 990874387567869974) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403094669) (lf 1135019265344110668) (lf 10403094669) (lf 10403094669)) (node (lf 8338874188302428700867) (lf 1080976068271833164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095056) (lf 15235252284) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211553) (lf 118753161838624) (lf 3211553) (lf 3211553))) (node (node (lf 56628540153895) (lf 1135026961925505114) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 1035951073959657558) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 9395503116) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342673) (lf 1044926379994841126) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 103365904662576) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1035953267681312868) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 9150666044325327929434) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 7969876222341210996748) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 9060384773) (lf 8117459212916736180292) (lf 1006739467)) (node (lf 16174686377) (lf 9298140893534214635566) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 1130525562193559572) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 936830091722489876) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645284720644) (lf 981884783251111990) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94300641405253634983526424) (lf 918834385179476022) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12765561280206010400794) (lf 1022421580158320678) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 25636552798) (lf 120956346138646) (lf 25636552798) (lf 25636552798))) (node (node (lf 14966841499) (lf 136348368306260) (lf 14966841499) (lf 14966841499)) (node (lf 98531217821732469624815622) (lf 8486529206778466173004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644005) (lf 15235334214) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522863) (lf 999920069864292384) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3260777) (lf 999903577189630008) (lf 1089541)) (node (lf 15637815465) (lf 1135033558861054054) (lf 15637815465) (lf 15637815465)) (node (lf 6375923727) (lf 9298276031209849946212) (lf 6375923727) (lf 6375923727)) (node (lf 8389533805) (lf 8191020979543525720078) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 963865986829303854) (lf 8191345269503022563398) (lf 13758505101)) (node (lf 31339638579237) (lf 7896026217641687826484) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 16845553686) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 972858889278521364) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145171) (lf 1135007169977434119) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548469) (lf 8412679167994082541622) (lf 1548469) (lf 1548469)) (node (lf 123709890977997) (lf 1044959919931719728) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178761) (lf 104463939911706) (lf 3178761) (lf 3178761))) (node (node (lf 158331889188880) (lf 1026938371845161046) (lf 158331889188880) (lf 158331889188880)) (node (lf 5973352521) (lf 123159932780628) (lf 5973352521) (lf 5973352521)) (node (lf 131407143297191) (lf 16846127196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309881) (lf 936838887815708708) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3391859) (lf 14764703800) (lf 1368199)) (node (lf 34637904994319) (lf 819750795330633774) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353737) (lf 1022425976460066828) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 6125057700878335901710) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288604689) (lf 819754097153851444) (lf 127558247841886) (lf 3288604689)) (node (lf 846776247694688404) (lf 981883680853753908) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777753) (lf 104460248924192) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 8117504222524730900500) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877013) (lf 1026932871938015239) (lf 14563877013) (lf 14563877013)) (node (lf 1556668) (lf 8486529194683838267446) (lf 1556668) (lf 1556668)) (node (lf 123710025195735) (lf 811064) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293461) (lf 855775192826560544) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414891845003001860) (lf 1026940570868416602) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 1117019159478976596) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 7969660049559096819724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375437) (lf 8117504231320823922724) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187975) (lf 3441021) (lf 122058407919676) (lf 1187975)) (node (lf 131403384938639) (lf 981880382318870574) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569923) (lf 1022439170734014478) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587504) (lf 8117504219226196017166) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3422740499) (lf 1080962875541815348) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 9298140896832749518900) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 1022413883442593828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905708339416) (lf 90170020102166) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14832328845) (lf 119852807913477) (lf 14832328845) (lf 14832328845)) (node (lf 55531042054213) (lf 1008923977966075980) (lf 55531042054213) (lf 55531042054213)) (node (lf 827491) (lf 1022431477373730878) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 458784) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 125359359058020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 9150611998930776129622) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388489) (lf 90169349013516) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473749) (lf 8117423167627042734118) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 8117459201921619902512) (lf 1597573)) (node (lf 7046766631) (lf 1117018060839911524) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1080989269927788644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 108861046964236) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 138547525812229) (lf 8560226106682844512324) (lf 10403029131)) (node (lf 3691421747) (lf 1117015864568119342) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 124804636344342) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 9932374036) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 123157517213750) (lf 1237015) (lf 1237015)) (node (lf 4094058523) (lf 8412634131997808754742) (lf 4094058523) (lf 4094058523)) (node (lf 122610245001371) (lf 1022435873809694758) (lf 122610245001371) (lf 122610245001371)) (node (lf 210014640521278) (lf 10335027226) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14966841487) (lf 138547391594580) (lf 14966841487) (lf 14966841487)) (node (lf 1035937878814244998) (lf 8855473095452583051340) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041039229092) (lf 13959454800) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 7305658340891777351716) (lf 3391797) (lf 3391797)))) (node (node (node (lf 565253) (lf 3441003) (lf 990899676335603768) (lf 565253)) (node (lf 4094042149) (lf 1135039055815114759) (lf 4094042149) (lf 4094042149)) (node (lf 1504253957554880526) (lf 1022395190134030348) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 7315693645) (lf 7305586271203111387150) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 123156980359214) (lf 127556637229126) (lf 9961448974183116652550)) (node (lf 33538930286613) (lf 8486322028001467220020) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 1022425977399590938) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 103364025614356) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 112159246417996) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 9298122883533751631926) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 124807186710584) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 118757591285786) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 1080981567239487574) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 1117012562409111636) (lf 14027399367) (lf 14027399367)) (node (lf 8781695141208057757862) (lf 15571116136) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 7231970443788607258660) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335879) (lf 3539315) (lf 104466221613116) (lf 335879)) (node (lf 1360121175480778766) (lf 8486322024702932336686) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1080978823225868432) (lf 1130525561656688652) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129454063665) (lf 7305658328797149446158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 963869282075574277) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 1116991671688134708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865689) (lf 118753900298272) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528440295481) (lf 120956211920916) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107127819) (lf 1080976068271767557) (lf 6107127819) (lf 6107127819)) (node (lf 1597507) (lf 9150620988537844842550) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 1022424880169648188) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227927) (lf 11140382752) (lf 3227927) (lf 3227927))) (node (node (lf 810740302977712260) (lf 1080983764853276677) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758980291) (lf 1135043453861691476) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 7674521151578461880332) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408207) (lf 8560280132286187012132) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187973) (lf 3359103) (lf 8191237178713918963774) (lf 1187973)) (node (lf 8781442908838841073806) (lf 1116988373153251374) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 16845488142) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085497268139327664) (lf 120955809267726) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403094675) (lf 1135006070465789957) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 1117015864970772532) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117015867454455960) (lf 1130511269615927332) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2072701) (lf 96767089967126) (lf 2072701) (lf 2072701))) (node (node (lf 14832607381) (lf 15033491540) (lf 14832607381) (lf 14832607381)) (node (lf 97926681115943860034904068) (lf 9298122895628379537484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876195) (lf 1130525565012131902) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 12751192096) (lf 3211559) (lf 3211559))) (node (node (lf 100617059377319) (lf 131956428636167) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114947140) (lf 9298239994716249522262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803241) (lf 7674638245168773726220) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424599) (lf 108862791794726) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3342681) (lf 122056931524646) (lf 90119)) (node (lf 127005875298467) (lf 136354475335800) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1117015867520909402) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579047833768) (lf 990868890009927692) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1384593) (lf 3506559) (lf 8191327250706466537534) (lf 1384593)) (node (lf 7583703087) (lf 9150548926545760272430) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076821) (lf 1022420479438716948) (lf 51133264076821) (lf 51133264076821)) (node (lf 811059) (lf 82473304375316) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 100064484294710) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 9298185932829023305780) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278171) (lf 1022439172210409508) (lf 51133398278171) (lf 51133398278171)) (node (lf 1711436585126035516) (lf 8191210135125922136086) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 120958896783500) (lf 126450682986501) (lf 120958896783500) (lf 120958896783500)) (node (lf 1026930679425286276) (lf 9150566957436944203852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 15235317828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 13153894432) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3359079) (lf 8191345257408394657840) (lf 1204363)) (node (lf 7046832169) (lf 1135032459483644004) (lf 7046832169) (lf 7046832169)) (node (lf 6376005707) (lf 1135033564967960678) (lf 6376005707) (lf 6376005707)) (node (lf 1859755) (lf 8191345237617185357836) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 918829990421299246) (lf 120959433146436) (lf 13624270987)) (node (lf 12282405043) (lf 9298185929530488422446) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907479) (lf 1130512368188047382) (lf 65427317907479) (lf 65427317907479)) (node (lf 1728691) (lf 90169885884436) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238889312262) (lf 1035927978779656246) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 172627352502298) (lf 123157516812342) (lf 172627352502298) (lf 172627352502298)) (node (lf 9224371956382669815962) (lf 11140882470) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 8117360110635189665818) (lf 3293443) (lf 3293443))) (node (node (lf 122058542596238) (lf 981902375571374166) (lf 122058542596238) (lf 122058542596238)) (node (lf 4899528773) (lf 9298276018015710412876) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 1022439175700070488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 7674638258362913259556) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3375473) (lf 13288128568) (lf 1105927)) (node (lf 7315365901) (lf 1135043454599921784) (lf 7315365901) (lf 7315365901)) (node (lf 62127843418185) (lf 1022407284762116108) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177957) (lf 738668406630514702) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973581) (lf 1080959575597105157) (lf 127557308317776) (lf 1140973581)) (node (lf 11363446580124630417428) (lf 8043699249423435006004) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804116066455) (lf 16845586458) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 8560145015501272629268) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 981896877879017548) (lf 3825410069) (lf 3825410069)) (node (lf 12819292335) (lf 9150566945342316298294) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 138001997414456) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 855774093314916384) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 1135024762163740677) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 136354475212884) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 8117206980551277395980) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195205) (lf 8117423166527531106340) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598021) (lf 3449251) (lf 108864268189756) (lf 598021)) (node (lf 97318524477583) (lf 7896125293534955274286) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 124804099473422) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 936826793187803150) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 936845489248256140) (lf 123157382996020) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772698647) (lf 9150548929844295155764) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 124809468690464) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543862660726840) (lf 84672461881366) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14698111115) (lf 1135019264605519877) (lf 14698111115) (lf 14698111115)) (node (lf 14161584323) (lf 123158993207372) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 1044938474623098940) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244315) (lf 104457765847072) (lf 3244315) (lf 3244315))) (node (node (lf 1368103) (lf 1135026961187028997) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9150566962934502342742) (lf 1679437) (lf 1679437)) (node (lf 128108608659625) (lf 882782497342226444) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244369) (lf 96768163708966) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 999895880608186416) (lf 286731)) (node (lf 8486322021408760414342) (lf 138553498591356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 9298185953719744233562) (lf 114912724033677) (lf 114912724033677)) (node (lf 811083) (lf 7674701295563557027852) (lf 811083) (lf 811083))) (node (node (lf 1646761) (lf 98965106622469) (lf 122058542137406) (lf 1646761)) (node (lf 11879702697) (lf 8486484154289517969454) (lf 11879702697) (lf 11879702697)) (node (lf 12544200349672429731860) (lf 1022435872601735188) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056437) (lf 81367618813972) (lf 2056437) (lf 2056437))) (node (node (lf 10182836929063844724740) (lf 963870384741597238) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 9150666023434607001652) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765570287955625001034) (lf 1022413883576811558) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1139548161054572732) (lf 114359276273686) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14966546583) (lf 131950321729620) (lf 14966546583) (lf 14966546583)) (node (lf 4899528771) (lf 1080987069562355788) (lf 4899528771) (lf 4899528771)) (node (lf 13134550210374361710628) (lf 1022438074980466758) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359023) (lf 13959299104) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3506535) (lf 999902477677985848) (lf 1597587)) (node (lf 15637749927) (lf 1117019160351539302) (lf 15637749927) (lf 15637749927)) (node (lf 6376005647) (lf 9298194966416557129828) (lf 6376005647) (lf 6376005647)) (node (lf 9224444023323630321834) (lf 666610812324053006) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 95666572001326) (lf 8560226107782356140102) (lf 1155085)) (node (lf 12282388627) (lf 9298276001523035996206) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 1022439171270885398) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 96766955749396) (lf 16712114357) (lf 16712114357))) (node (node (lf 118209782161559) (lf 1116992772072472630) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 1135007169977679926) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605901) (lf 1130512369932877872) (lf 68725718605901) (lf 68725718605901)) (node (lf 3514795) (lf 10335223834) (lf 3514795) (lf 3514795))) (node (node (lf 19327623192) (lf 1026938369496236037) (lf 19327623192) (lf 19327623192)) (node (lf 5436416069) (lf 1035945568885194836) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777095) (lf 1044959922884509788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211577) (lf 846766893926121508) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3482023) (lf 14496235576) (lf 581639)) (node (lf 1351139265865875468) (lf 1008905284254859310) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 132505178579145) (lf 1022421578413490188) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906676941) (lf 990869989521358862) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 1135002771930857477) (lf 8560289170271767347292) (lf 2214731789)) (node (lf 99517816152213) (lf 9150503893848021368884) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 124806381305888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 7674737328758622568468) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155865) (lf 123158993141767) (lf 5973155865) (lf 5973155865)) (node (lf 12819341489) (lf 1080987068085960758) (lf 12819341489) (lf 12819341489)) (node (lf 6376087639) (lf 124809468690488) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 999889283538255904) (lf 3195157) (lf 3195157))) (node (node (lf 3557105701) (lf 123159933149274) (lf 3557105701) (lf 3557105701)) (node (lf 1663051) (lf 1117018059967332436) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 6051198665889813790732) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342661) (lf 7674737337554715590692) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598057) (lf 3375485) (lf 8191345264005464424508) (lf 598057)) (node (lf 96218744414351) (lf 9150503890549486485550) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 1130512367651176462) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 107761669537806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 1026919677798285319) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730988573316399126) (lf 8486484157588052852788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930377) (lf 1859616) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708437736) (lf 999881586956828694) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12684845205) (lf 117653516222469) (lf 12684845205) (lf 12684845205)) (node (lf 1613893) (lf 1117004865827668044) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 16845865020) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244321) (lf 120952453529632) (lf 3244321) (lf 3244321))) (node (node (lf 30239724199971) (lf 125359358771205) (lf 30239724199971) (lf 30239724199971)) (node (lf 51132458688525) (lf 1080987070233444438) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835915977) (lf 7231862344203410636812) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 11140530214) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 104465416306736) (lf 1138821)) (node (lf 2751782949) (lf 1080989263820882020) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 9298239996915272777818) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 8191237151226128269324) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 8926167047) (lf 8560181070686570725444) (lf 1812045835)) (node (lf 16174686353) (lf 1026943872020545582) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587159) (lf 15234924564) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056439) (lf 972858889278324756) (lf 2056439) (lf 2056439))) (node (node (lf 12147925139) (lf 981884780365135879) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289750265880) (lf 7896125297933001785398) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765570287405265141786) (lf 1022425978204897318) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 25636552766) (lf 122055857782806) (lf 25636552766) (lf 25636552766))) (node (node (lf 12819030159) (lf 136347495596039) (lf 12819030159) (lf 12819030159)) (node (lf 127008023060679) (lf 8855464088253328293964) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 16845946950) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 14764703776) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106501) (lf 3309929) (lf 1044939574134423608) (lf 106501)) (node (lf 11745452195) (lf 1135033558995271782) (lf 11745452195) (lf 11745452195)) (node (lf 1504253957957566534) (lf 9298240003512342544486) (lf 1504253957957566534) (lf 1504253957957566534)) (node (lf 7584194637) (lf 81373390077966) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 981880382318559237) (lf 120959567364166) (lf 918813498284261508)) (node (lf 31339638579221) (lf 8043600170231632674868) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881991) (lf 124804904779802) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 990873288056438804) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 1135007170716205110) (lf 14429905047) (lf 14429905047)) (node (lf 16980091061) (lf 8486466144289054965814) (lf 16980091061) (lf 16980091061)) (node (lf 139103322218715) (lf 11811971120) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211529) (lf 108861986488346) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1035945570965700694) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 1026940568519524436) (lf 7047094345) (lf 7047094345)) (node (lf 135805189808295) (lf 14898978910) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 990882084149461028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3424627) (lf 1044957166320730168) (lf 1630343)) (node (lf 34637770711055) (lf 8043600166933097791534) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353681) (lf 1022431474018287628) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 7305649321597894688782) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 918833288956182580) (lf 5436088337) (lf 5436088337)) (node (lf 1098981675319574692) (lf 123157382594612) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106603593) (lf 124807723647008) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 8191291198819703324692) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757524684948) (lf 1035940071326973957) (lf 118757524684948) (lf 118757524684948)) (node (lf 12752224432) (lf 8855464076158700388406) (lf 12752224432) (lf 12752224432)) (node (lf 15101321435) (lf 1859640) (lf 15101321435) (lf 15101321435)) (node (lf 3326229) (lf 891803990382395424) (lf 3326229) (lf 3326229))) (node (node (lf 99517145063587) (lf 1035947767908483077) (lf 99517145063587) (lf 99517145063587)) (node (lf 745547) (lf 1135033558256894036) (lf 745547) (lf 745547)) (node (lf 66528037642281) (lf 8117234002149041668108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440973) (lf 8191291207615796346916) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253511) (lf 3473789) (lf 127555966140476) (lf 1253511)) (node (lf 131404458745999) (lf 123156979941422) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 1130525561790906382) (lf 14698569875) (lf 14698569875)) (node (lf 8892402629997261095088) (lf 114358739402766) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5570224147) (lf 1116991671687872517) (lf 5570224147) (lf 5570224147)) (node (lf 855784546461073558) (lf 1026943872423198772) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117015867454570648) (lf 124805576065060) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905574121688) (lf 7305658333195195957270) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14832607387) (lf 119855693643860) (lf 14832607387) (lf 14832607387)) (node (lf 55531042086981) (lf 8412679180088710447180) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 972881979761164350) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 999902477677985824) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120682653817520134) (lf 126458870415365) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 9298185951520720978006) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 6936723446222775697420) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490133) (lf 8191210143922015158310) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 108863462883376) (lf 1138823)) (node (lf 3288670245) (lf 1117018059967332359) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1117018066946818148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 8191291194421656813580) (lf 2056431) (lf 2056431))) (node (node (lf 11476770955) (lf 138547391594503) (lf 114362363281476) (lf 11476770955)) (node (lf 434227) (lf 1135030263077634094) (lf 434227) (lf 434227)) (node (lf 52232641470535) (lf 1022407285433204758) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 6936714443421567451156) (lf 2056419) (lf 2056419))) (node (node (lf 47832446984211) (lf 123157516566535) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228276251) (lf 8855355989767643299894) (lf 4228276251) (lf 4228276251)) (node (lf 9224371956933029675210) (lf 1022438072832983078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 7305649328194964455450) (lf 3162371) (lf 3162371))) (node (node (lf 104463940632718) (lf 138546787287047) (lf 104463940632718) (lf 104463940632718)) (node (lf 8486466154191170060422) (lf 9150621000632472748108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 15235416144) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 8560036937906308562980) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3457387) (lf 13153894456) (lf 1155205)) (node (lf 3288637453) (lf 1135039056553410672) (lf 3288637453) (lf 3288637453)) (node (lf 1712209) (lf 1022398488668962828) (lf 1712209) (lf 1712209)) (node (lf 893029) (lf 8117243010447808053262) (lf 893029) (lf 893029))) (node (node (lf 11745239183) (lf 1026916381478387758) (lf 118761215164496) (lf 11745239183)) (node (lf 31339638464533) (lf 8855256909476329340980) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 1022431474957811738) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 7231979442191768993812) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 963882476215304197) (lf 2214797335) (lf 2214797335)) (node (lf 4228309039) (lf 1008926175512969270) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 124807320944696) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 8191345245313766752282) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 1080981567373705302) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1135026961187029076) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 16846225512) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 7969840206738331500580) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598023) (lf 3252619) (lf 8191237177614407335996) (lf 598023)) (node (lf 97318524510375) (lf 8855256906177794457646) (lf 97318524510375) (lf 97318524510375)) (node (lf 1080987069898653840) (lf 1044959917515800588) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1657386792527921232) (lf 91268994875406) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14026940559) (lf 963869285229969460) (lf 14026940559) (lf 14026940559)) (node (lf 1098981675319459988) (lf 1135006070466052148) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12691760790363645214744) (lf 124809065988128) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 66527500640313) (lf 122055723565076) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1270064574753816586) (lf 1080976069681348684) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4765294659) (lf 9298194941127789690934) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 1022425979681292348) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 936845484885409824) (lf 3277079) (lf 3277079))) (node (node (lf 1026913085091496068) (lf 1080983766396960858) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698520779) (lf 1008926177660452950) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205353373736) (lf 82472767504396) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440975) (lf 122056797306916) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253509) (lf 3383707) (lf 107764890763326) (lf 1253509)) (node (lf 8781505959783715651726) (lf 1135002771931168814) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369429) (lf 124804502126612) (lf 48933972369429) (lf 48933972369429)) (node (lf 974947) (lf 122055320911886) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 1135006071070359604) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 1135030263480287284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 1022425978070679588) (lf 1794139) (lf 1794139)) (node (lf 208915598770268) (lf 990874387568066582) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 14832607373) (lf 125351037140997) (lf 14832607373) (lf 14832607373)) (node (lf 125907840311491) (lf 1008926176989364300) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 12751495230) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 936856480001851424) (lf 3227943) (lf 3227943))) (node (node (lf 127005338443943) (lf 131956428824688) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827885064449117683724) (lf 9298276023513268551766) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063176) (lf 8117360102938608271372) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473751) (lf 114360350015526) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p36923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54c60d8c01152e2fac17d8bc10d820d0c2338b4b0a5a0a8489648c1852e23044f8c9f113ea0242460c6fb244223041a184e7243e14b46be854f136a26c4906522193aa274c906521f930a260490648c18526230445f920c9afb35f42af8d7aa43b1bec2298457171646dc600473b8e7604444228752a2cf01c48b38804a4372edc5e0852f08a22da23f3c07108961ce442f87e6a4331a5c34792138be61bba908c0df012120b6909861f0df6303c90886970d1e1bc437785c30bfa17ec2f48c2f105a0d3c33c482d8d8215dc5138a250aa20f5c38e88851102213c439882d101647d45fb84ed01222f4422991931735485e2958bd0a42b22148bf91f4a4273604908c33d06862a9c907c29306b1483614b82950121482e1988324a413475c87051ff864a20e428b487d88de0dac1cd48398f821f1440947fd90ce1ff23eac87d1626194456783d110fa2c4c3268b050aea19445678649161e18c42218611107221fc40d87d5108e198c56e83770b2208fc1ff51958c22197c8ca88388fbb110c30887dd086d470e2a786c3238547f60728090a34b1f143e0517f909e20b243ec87d10fe21bc198863123fa4694567852f15fa2bcc2ab91fea10f18448bf87bc90fb4824579887d210e156c8d08ae6a10f48245798afd0c32185c0b29086a2fb0d048be5209907218c48db8acf0c9e2c142ba83d70c21481e43e87b7240b1c5c341832089a310fc2685203a23a21ba900c661050a09ea8ffc6190c2e14a40b28522a3fb18c437f51fb872636528c2c577230947e63608714a3ef18943518524a3eb0e4c2d451f38c921c328f8c3c7012147be3b5876590d61d928f6c77123d7459c038483b8ede1ec642f87b08fbb20ec43987dc8f6b205c3da51e988d612aa8f3c5b30c0947960958090a3c7195c33c51e1907e18428efc5370e1e1a4c28f50878a72148a438c487210d1cae3958870a3bb110c33151918c824642399c73310de1c028e5d1cb0ff92026404873310de1bfa8edc87f101147663628718a2d301c48b48318a3af183437f51d58d8a1c528e9d1b7159d13de142835089e713cc04684f6a3a31b5c09b830089a30a1433144cb89a21a6c26551cf8d8a47361a28716a397219c44151c98d821c5a2d6c5770b591c263208708a38f08bc115859ca38b15fc2c1820ca387439438a51c1901220e428786850c2146fe39988390c2146f62ac856ea377184412c883b10e61e428dcc7070c2221bc43f883890230a4c1ab472f8e5e20428dbc6410a5e46d62a886ff10de1ccc404887d220946ce22f850ea36321cc40551af87ca0f8c01951ad87c20f74019445f88be202a8d5c5c50b5546a68c58882a34f16042c18032a34b19443808b12a34711bc2ad8526a3431b0c2a98714a33f21dc3ecc84f0fb146762a086510e21466e330919990e221cc4244fb18452088c7d85197a1ba211a3c7c639231219843c7919590fe211a8c9c4690a56143a8c8c87d0e6621bc29786fea31f193c31747b98dae04dc17d4795a2e621f212ec5770c2220ec39587911052220412e85ad086a1c72396c5770f721ef4395872d0f2220a441f825d0f2a16b28c6c6a709a51e5621986108e631cc43ca518b90ce20aa8c4c28704b1461e4418714a1c7438c3085185872616b28c1c82d109e1ffa8b8c71d22e209628c0c611101e45fe427883ea2fb0a84190517b85420ca28bcc467095145de23786d70ab604dc2695175901245ce43f886e8f27213c3c951718f26213c442516f81f6046a8b6c6d10de545ae18b807122d31ecc8b3c8450e7545961b1839c85bf010c11581bd03c10b5616a869505bd458e02a822d04ca082a8b0c14501da043c0d7915f8e9e4576436876ca2b711bc2905159819e06aa07fc10101fe1aa28abc2a705f5435e36a90d6a2ab0ef422e51498b660f048a445b58afe16d431751538d6a0b628a8c1bd03bd43ee02b91529f1b0cc487d4f85a2a23e141d78f8ca2a70da41cd5151876e0ecc7bf46018c020e848a7c3bb077a10628a4c05522914536112830e8a3b1474317514b87be18ba8a4c20f00620e7a8a3c3bd08c1451602b83c10121450e7cd865d1f1d1dd64368774a27b015489e5141845601540de820ea27f099489d513d841e006c048513b80aa08b410847d190d61f4289cc73310de1c1a89bc6f90c9a1ac438651358df2151419c86ab0e1d44ce1a38354a2630f2c048512f8d86119c896d12522571c1c894c86f224f1ccc3db8320a24b182c34583212247215c43387baa243021427a416b8fb61844397884082d305a40b58032a23f11bc37d852707c60e7288ec87f0f6d446e15086c50652446687a8716a22f04ac0d3445f8e56220222cc4590112117a86cd0d90a4d44561a190faa1db15d431f90eca22704dc2665111834609ac0d0510f8afa166a886c3510392442e142824aa2131bec1ef8524a20f04dc0d1510587ae1c54340850ea2071be432883df0e261a4c292510186fe00ca87fc64321fb0ccc38050fb864a43e63dc872b21ef220438d50f5910243ce43987b8a1e31a0c38c50ef853e0c82876c1d30b21181e1e38606a1d7202c39590e991021c52873c71721cb184444090e390e620ea870c4690a5a143a86fc36307761ab41c350dd90fe21f286dc72f110d436623a84770065435e2bf865904121702300c369074517fe2ff808f0c01) (ReplayFast.packedGroup 6 0xa4c8c188ff03a6162c40d887f0f6e0d641a3893324370cb48be51838082010c90948219042213c3d04df78082010c8c18df7242b23fc909c33505a937de022859b144a01cc2e1857524260d6c1ac832b067a18fc2c5829f1bee2092909c575050a18fc2c5881f10ce1e24196824aa383207c4338788a3731e6c161518380e617a451a88d10b8601142cd8a250aea010402191b911fe1abc63582d505b624cc195829b0d9207c42d5833f230546e6022859b03a628928c1d1830641448e3c987bc9a4b448c3454c6b8082010c15382da80e701cc0218d0b00e601142cd8a251b0e161c6de4433842e349212ecc6b00e10436086916a80e701cc219825d126644e634a868d20ff0d2417c4e5586920d62039ce5500e6006c0408d5104193956219868d0caa16e4039801d01060e6c50584e70de90976219868d00e6006c04082e104ba28d432a8da10cea0a4c105425d8d5e23fc022859b144a01f4040807f05c2020c2d2913d002e01cc00e80431aa223441ce80c30c7e074c12e4df7a34a0c826d0c6550b7510ce2198553141627246c0c6cf09ce1bb2219c4331aa3195c1498674886701142cd8a25086628d436686ee886718fc00b807300fa030c468801b0102169410684331aa234344994d518106007403985a5073a1b0401f8043068a07c412e9171047a08fc6fb44338d8218fc468832b1a1a24cc1a281f10e5a45f212ec6c1068a07c472a8f9d08660972686c6d10ddd166e2be859a918322048798320905720ac43387de8b371ab42f9859a8c57424483f85871f95187e31588c10c3e19c401f804318a533f6427882098a734ec686823f18c524ee2a8882d87ae14b489c91c08c3f18ac01f8045118217a42e1882d0aea1bec314861f0cf210746a8863b0526314c49d897706620f4c29791b898a7010402186fb0d421a3c6298959128e229c36083310a5a11a41a1912d053e0b6c46b4c538c7600fc02180450aea0ddc298858918a633f440f886710ea090c3834d518aea27a451a89690d820a4c31e83d311a20d0c41fc611107e213c4428d478aa21c72658c77103651ce642f873900e1275640f886710e918ae41688c10c5632c430f867913aa1bec34b868f241a1bc427684f11b0134ce132820c9a5f12dc25f81a69a4706cc90d84e0900320043acc86b0eb134662788090996317a42e185751961215643988550d1532c602a80530df61a8434b868f0de20bf46588cb51a320b9c6ac4d1980aa34aa658c4d5123224a42a8892109ce244423583931b7d317665a82e71a5518ae4168c5d1182275434b868f0c561bc239dc73b00e1329e0d68c77a42a1d723a7c86d0e9d31be1d884e298d7487439b4c658ede06d2315c5850df618ac071845708a60e2c2a48db51b12318c1fc922b16fd18ae33885fd1b4213c42b184e72452451402980510c5632c46328435194d18ae028862b18de346463b462b98d6014c34b86a100aa0bf430f862b00a209f46918d191aa2484c6994d19894a3462691c0530d2e1a8402a82fd0c3e18ac028827d1a5e484c6a34d198df615444d34c6b80aa01446358d19086a348a916cbb50a622dfa915c52f0a5a2d9a6d0cda10c3e0144315805504fa014c34b86a105fa356469d8cb518fa34ac909c2e704a622926ddc0eb0245368637d809109da36062ae8dbb0aa21bec674c55317bd317646085e90bfa20b44ea861f1b42317433c4c9998122e4c2958bc898bb36041a586970d1e1bc437d8c99245248b491580df012204ec27681552426317264acc090a9e2fca62ec0df0df6030c22d855d0126026c1f38d3319d2325462e80d5007202c48aec1ab0e8745743a1522da4522a7a915c6970d1e1bc46c086fb193248ac6958c7d04a634ea915c349042148a6278922788ae024264cc9ed1932283a6c0cd81244b0cf41ac5223853e0a8456047a990ce1ea242bc86710ae1a2a3cec8730f39200e42f8802a4431dac3a3c86b0e8d487e0d6921b9006485642f876ea4271bec90c4da18d2e1a3c6d086f0a30745fc3de4dbf8d8e12a48c185a89b43230433885e90bfa170c41685850aea275437d86290cb6484c27884e72432486c6d086c300aa28dc6df92150e39368604880c501c203746dd855f083e0e2c6da8da118c631f46c4803707ea02541d7844b01621f963f2921d90da1d0a90dc9cb241948662a8855317d1484e37d8c09118217a44ea8c27242613b40a98bf30a9e1b0414286a10d2e0a4c54f834322e2079c0f882fd16a5484e507920c9b7f1a8434b833d06820d0c17c829314c5365e1a08d7d8686298a64cc0250b0a11442b1856512da0e144d083770aa214ac8524be19b7e34ac2d38d96905b1a5c34792131059275634b861f0d1e17ec33983c90dd920b65f0882d0d2e1a3c37785fb1ade0cb4350868f13aa0b640208331144e48341ad4be1905a1a8434b868f118217cc6b786f11ab2055416c8c99057a27561988b0691831a5c34786ee905b1a3c34b86ef0de24864416861f17c2275433c86970d1e1bc437785fd0bf617a446049f18e8621b43ad49d58bf617f44ea8db50aca27c24eac6fb13aa486a4f8d21d13e1275637d852d243a27525f0c68f0d2e1bbc2f485fb0de2486403b84f109da054c65a86fb0aba0e846dd8d970aa212945f049d593aa274c04848c186561bec3508697069e0a4c46084f109da)) (q (ReplayFast.packedGroup 6 0xb6294ac6b1221d4a4e328870aa5231864385528f86721c3a946c33923394a2636388852512220a945c291051e0242944d17f0ffa16a425485c309aa1bd2943c29f06514a163fb8822a507190437f48098c8214bc404927ca5031944386527f8a8e1944388527d88d614bc93dc3d30a1d49e629a851ea4ab08c40f252498d561bba914c2350c0547d623491e187ae143a8efc48d23271fcc406517b8aaa11bc28f511f86721c3288dc3770b11445e31d8706a2271ff42545105a0b21b7c86650d986c60e7a7a7d0e3105136fe26c86e09b770f4c8c947dd87a21f72699c5430ad521fe03b925490e715dc6df486d88aa48a23c7c2870f1d21ae37d90d890cf1b1c8fa48658df6477a300c0570c01217e02b911e90bb1544882485b8682446a42cc6d72225214e34d9248909f012c6dd484d80aa34ca422c6cf1e9d20d619f917a90670d2488b45898aea1622087c039021d16a62bb85a883ab00ec0ea437b807a0dea1bcc03d06f102c601b80b0824b012c09241238096048a093c04b024d04860258120822700e408940bd809202f20fac04d03e907de02681f683e701340f941fb809a07ea08ac03902290df601e837c83f301340fc4111807204421cac04f072916ae2bb85aa8f0f21cc3c347f190e61fc240ec87310391dce43f8772904f21fc4134725908a1c923e5c8450f951e0642287808eef21143bb4819908a20d23cbc8450f2d1fa642287e88e47217c39147c990be20ca3e2c85f0f911dfe42f877e8ebb217c3ae475190be1d423d2c7c50f491e363e2878c8fef20643fb47db90321f6a421c84f23c120de427884c903f219c432479f90ce1e7a3f9c8670fe52056433881e8f871f0c40a47cf8f861f3a403c7c3100d1fb63e187ec8fa71f0c3e94817902e20da3ccc8170f311e0e40b87828ef3205c3bc472190da1c823e3c86d0f8d1c7e435871e8ef721ac3bd468b90ba1a2a420c85b0d1520f642c868a8ee7214c34546119086184239fc8410c211cf641e861083771dcc0dd40718e7e01c239bc73d00e11cd639b80708e531cd403840158e520052392c72500291c9e39380148e471c8c00a47218e4200523e0c7c10f8a499e444871ca35715dc8d5480b910221cc40585168b1715d42c5458f8aea163a2c6c5750b1916462ba8590a487015c933523d8b02490a6d0c57f1b4147ce325923c8c3f1be430f487d80ae21f28e3c6f923e5468e2be91c6a2df01048b7516580ae45928cec6f92339456e37d91a2a2a31bec8ad514984564542881c22f2291082e02a820a841b0154106420f80aa083a109c05504250e7e02b839e8747015c1d1439d80ae0e721cdc05707350e8602b83a08423015410841df8086077a291c6fb0a45148637d85208a4f1bec293451f8df6147a292c6fb0a4914ee29d91028e1f1be438741c78b06071a1b6c58106d9030e02880c28b8315fc2e0413980a604e205bc03f016d046e020811a8b3b15f42ce45a18afa16822dfc57f0b7d16f62bf85bc8b7715fc2dd45b98afe16e20eec04303b9079602181e483c3010c0f041e38086078a1c2c04507090e0e0228382871301141c44387808a0e1a1c5c0450715167e2be859e8b4715f42d147138df21c4a388c6f90e211c3637c870c8e171be4385459b8c8e166a8fbc6fb23ed471602a91c4a1bf011486f5277848208f46fa527586560d6a38fc71f002949ce19a835aa4e3029c317526fa05a409436f9012a4db0e7c2c0836b0d5149ae354810924d111ce2388473006549a63138625015a469a86dc2f903360bf23f1c189030a027405b443b88761c7486d87e2a4cf0da41ce52658d221a64376426184c2097c17c526380a2015413e52618c7e074c125525f80ae132a92ec6c10e39496e36086c317f5444e2ac9112a4b3154c5f95231a46242aa92bc6cf099a1a4c3785255825a13b436784cb099a0ef41b5839c8def154460446f58dea1a3437b524d9a3215c2921c3bf078a0db268cc4ef1a31484e0a986f09e9f13b42674e9b8da217f43774e939e9e3a6c15f8f709c5f3a54717842d1d25449e029805506011ede368878b82560bea039c0730662010402192130c3e1e2c03980450b36190c92a87b7124a0d048b947b780fa020403f8d510bd2020c89e82930cae170c1a5827b0c5a1edc46a834124991ede2ba864303a60a7c893858b24860d0440f887f124e219c3db88530d8221d4193868b0e0e056428384650a52149448a52558f16494e1499250a24f074c14f9127248549461a383588f17010402192130f15493e2bb86c924a11e2e03980450b360cc43c588a111da18ec885507f8da241fa3c5c073066201142cd86430f1622fc885c34322e51e2e0398331249e074c321870110ee213c3c5910b06b1493e0398331249d49460f885aaa49f0cf4926c64322e5492e0a3916aa4931a4c25a86f0a48f15d440d858b0b861bba3cdc63b0aea206c3cd886f0b220b242458706a48b18ec38052398afe48e2921c57510361e142c5824b0b860a1433a47a18f424906427878aa47f3f1475e82bf206148f601f804508a2108a91dc3d721c148e62f486cd1b4148de0f39235850a0962903c5e90caa19d28b9c70122e6481a3f0c84f0fc148ce2a787148e671ccc3db52319ff2169c84c522f85621aa2635c6af18d537de19f832080e701cc2e180450b3628942ba8df70c7e) (q (ReplayFast.packedGroup 6 0x265c09c808d02a238dc0d984890ede39bc3e483630bba16141c349839cf2013472f804f1ce631f463d90d91cde5154a2b91412206396c2d08e810b0e260c4d984d9143d515e17a82f10d520dac1d15455a8aa0bd43785455a2061bd2376c5b30b6e1bb28b7c15122dd514e0de81dca8a308b411a85bea58b170496285b8a89f168c119910ea89b0384072841ca89719bc334862e8353014c02881a8a8930f7c29a8522a88f11ac28b5445812217f437a544386ee502aa20c55121d150fe3628716a87b0f7c28f543b8caa17a4339529fa4fa14bc94f5439a5aa1c52a1bd4370dea13bc278867da41a19ee33e86130cf550de2b186f4a86b192c228867290cf15dc43354338d56471aa18c6ff22ea4782a17c6ff255a1b8295dc5770b924aeaa16c82710dd50ae43b88370cbd50a623784c8a4671b0c91954278b86197aa12c5cb0dc14b0e85492c32199508e2aa9278a8431e7c40f8857058a11fc372541f8da616e2a0ec5e10caa19caa0dc4e90add50660e9883d19fa162aa0bc843107950569a98716a827139c3785411a5ca0e0c1b184c8a81f33f4407540da812100aa05c58907fa50263ed8822a80f08cc0f25405878e0e2aa01c29d0ee5500644287e1086d4ffe15386a8a7fb170c1428660a7f706f410553f9910a33f42c581c905ad4fde34e82d6a7d74fac44253f5903a21229bbd37711054fce2e58588a7e3437438b53ef8f1a21429f6c2ab022e0b629f5c8370cc14fa634d86f2a7cf437438a53e5a32e1c529f1c5a721a5041e2fe807301210416082810727c31bac37486a8a7bf03240d553dd82724f6e08381050d514c5e30986210839108e30193170c11106e211861908354f66087830f0eab1ed43aa53b5874e0d7c08893b506f107d62d381f4a7af035c63253d58eb204829e9c61b0c5a107a9e8c66b0cca18ba9e7d21f09bd4f3635a85a2a7971f4c3b153c9a03e4f1e21a8e62a78b039423153c38822118a9e0c0e308c14efe090801303e54ef611a86f4a777059429053b987820e829dbc6130c42107a9dac7cf0ead4ece32e90d4a763023c0438460a70318d49c053af875a1ce29d6c2a726fd463636b8137231a47429d5c6d50cb208242dd53a98d661c4a9d3c407082618ba17fc2210076012c0a091ea85ef0bfc34e82f6a74b0524075849d02494e8e0db806900d61e0c3da877903ee0c542e381d492ef15444bb53a1a2fe20f29bdc0db26f54e7e2cb8386a73b03ac088539b8aca13d29ccc0ed02214e5e262839aa72b1d6c3a78110a7270034058539181d604443a68759109d4e3e17381b703ed4e361b190d90bc60e1a3a4d21d0e914d26087934902454e2e1b183828ecf03cc0af81230eba1d9a902d0dd223a48129c4c6a50d320bf29c3d38510861ef44429204a70b19fc34388c191821c5a9c1c23103c14e068cd86fea6ff1b4417c51f1808a47c29bec59707154dee04d80b6a6f32f0c2968c02a6ef207c37153758a9e4bc29b9c46b08ce2efa9b8c54f18014dbe69290eea6db1b949b5c77310c14da60798120a6cf032c0648f5ea6cb035c0668e48a0330ed41d79018a6c700e401e803b1d41205e1da8d9a8fd7205c3f54d1d9b1a34742d38da8a6c3121c088535f8e6e205c2ef535d8c861c029adc5430ad14d6623984cca6af1a9c26653558a86106286cc3bb21b14d4e40f8882a6a3443c1c090d8a69f170c37a534d8aea4ad23cac7950e054d2e08793498e9e1d6a9a3c29d26114d1611191eaa68718f4992534187a6100a99fcafb03a6307299ec6b90e314cee368930ea673082418052df89aa4b7a99bc1d30b15454e1539152a66b0cbc8775333854e4a5a998c6ab0de14cbe35d8856a65b1acc19b870ca6570ab41065329854e0b5a993c4690a214c961bb8590a6471bfc3ca87188fe3123c3f88880a643139c989531f8d6a443a96dc6ad25b54c76307850ea617190c985531b8fe21fea98cc6430dfd4c5e36685c0a5a31ab496853158d9a4c3a989c6cf261d4c4626c84aaa53f190494f530f8d5e1bc2986c6c521d14c2e1998706a61315dc3648856a60f21e487f53058ee621ba981c3b72603035c8f6d1ed03554bfe19a8354a5fb023c04584fca5f7170c2ce52f98e9e1cd297bc08509f94bd61ef853d0a494bce3f9881f10ae123c15b86e4a5e31ae497152ef91021cac37f52ed8c761bfa93cc3df24f14bae29a856ca5b71b3496d52e98bc61bb2973c6a925cb0d9c1c152e3a1d6143c30686ff25c31e5438a50e98a5a482487452df8b861bb296ec5c3071a16e296dc5e3259d4b6619c8710a5af411c24e8f00a59f16e42df86130cb2468c967820aa5ab1e5438052d383820772968c6cd0bc61bba967c1bd0b394b361b1839aa59712341fe87d90fe94b262a09292a58f3e3c7c4842d1ca54b16117820aa587122476f52c186f21f3c03852bf8c9a1ac438552bd889a15c295dc8670dc24ae64138860a56f3e4c7c4849d1de10e063278381221d4ad642a8880a5671cbc42052958c9a4a52958c37723bd4abe3559249079a1bc2956c72b10c54aae21f8436a55312a43fe880c8a274a7c28952a783a6491a952cf9b1f261b7c7ba47998e6e1e6414652a38b8e446e31e911aa3bf14ac8ef8dbaa54322048d88dbaa20b441486a529fa2ea1c1a94ec6430e0d4a6e2a18570a5330ddc8535209a3621cac90452978d5e) (ReplayFast.packedGroup 6 0x54f611881dcaa7708d43045539870653841c35537876a03643945535879213e2a99c3bd074153361e394ccaa631b7c18b552f811e02240ef8029016d54b636985beaa57012c0a18738a63f077498f81deaa531ab42ce527181ba030ca419270aa4f19b414c552589ce132a9bec3c726f907862cb81e0a6c303b40a49360aa4708a40a78738aa4300f43e2873900160de2a8fc0010006057aa8ec2bf0229546e90e94e2aa330d2c13c551784a651eaa8ac48b22bd544e1f3845aaa2300941c354e781be030a898c0e329cd02ae11a9130815302ac054862eaa1f0f9ca62550d81ca08d43388298aa17103ca625509855200caa83c03103bd541606f845a85e30bc41bc55038a8e4ea21fec3d107f9540635592c8a9ff1a4c34d86f090a7132c3678853099153f61de839c8503003409042798502188c13c54fb8cfe1842a7cc5e3275553de38787110d561acc3ea45b78c9a16daa7ac6d105f553ce2f486f4a9e31a5417d52bb8d8e136495d54ef8c9608d433891f108313b1631a90fc90e321c476254ed8726171c4394bd581d62f529cec13d273953ae90e94bca9d3191c2ce54e7881e02daa72c3f529c7025406380b0a9c3193c2ce54df807a0ebc8f5515da2ba02c2a6ec3bf0121536e01b80d729b304fca5154d787ce52f2a6ac04f23d9534601794d0a9a7025ca5f425d812e034c12e94bea9a312fc1cd54cfa7960e52a66c5970c090bc617884dea9970f1c1c354c9877a0e6aa63c3c1073553161b183bb0705530e207845aa9830f1427a54bf81a60fcc05854bd812e02c2a55c145295552ee09f94b9994e048aa5bc121062e52d63da876097ab04f49ca8bd4a96717cc3238674907720ec18b54ad8e9e52b2a58c0c923d952be1df839aa95b1db40da54ab81d6457aa54c2332289529e90e87c707f20de400880b0a75f013c9d740198032008404842b183820ac200bc017003e02423aac755022952961fc80b0a947012c8f654a190aa20a42d65399809e0d7c96040a1828a4e6204fc09f014218baa4fc3c902a612ec27a549d8b2e0e129cfc3c7273d526e12b80bca93308aca29522d810e023c05b802b07051cee01c873aa4570d9c1c44c99a45648b464c522ba4563262a4bc26304da18ba9dac0ed09164ed2a4ac49d0245524e0718407014202daa48c0ed057e043aa47c737291b1ed4187548b827e03cc653812087470e841d180890056030a890c0892241522610b81b703a94e4609e9390a90f03548f654858c961082a41c0a504c6030a8afc1ad22be0442966c3bb259944c60729130a903099c1068029018551fe01e83b123d551f61e1840b070551ee04c80bca8f31274659481d8b162074414547782960c4aa3ac0a3234d51ce0298055271134f60b191a69903320467b8d3d05823212638c0c918e151c663f814919bd51be348870ca8db17245e5546b857a051c0874d85827a2f560758120960b15fc5828bd506ee2e8c6c1c5c5173d2c162e585c7173a0ddc5e94b018afa15fc5808b050b922c0a679cd831b0a0ebc6cd443399e610cc6845469829a0514647545fa3d61b7c3d98318a70715f42c19382990f055427e4b0ba8be2c2a640d469190e0aec6405469857a0afc67c4cf3844608746794d83876e0ecc6c14c57819e035c62b5467882a0e22634c04d009231a2a32c09b018549b61df926c88031f642004bd58afa15fc5ec8bcf979e17145ea546396de2dac2e38b68a8c3048c40084dea8bf17145874d499a92306c2e58c229a93171c2e48c1c9a8735246a183f31895517609f8122a8b7013c0258ca4a8b336f46d686df1aad515e2be8583046607829edcd87091236b266bccd70912337a9e1c57d0b020e1a936c57f0b0212dc1cf51e788160f0c1c251678786038c2078462864722048798322a29b15f42bf807b00f2180a6d3c0e327853646071845a9a4717ec3394ce98aa233a250fccd119920afc63f49979b22369c24e8cae930715f42bf808d0116180a47dc3cb0ce223be07284608b6f1ac438945998d721c5a02dc04b00b639022cad16709bd164e39b87b5229909fe309861b04fd01760a984bf0271016e0278e7300b639ac02e86af0d6a071473c859507820eec74085931cdd165635a86af009a397c0278e7305ea39bc2db8e810b271b7c2cc89971cb612241698e36838b054c25f83bf09f101760268e5f1cd6016c0278e7322de38dc0e28e7902a612fc1df84f921be1ab43758e6f05be017474041c5a2de38dc735805b009e39cc2c984891cde0eec0e24593809a397c46d82bf1cb60b7c2ca86ad1d021b7c4cb41c5a2de38dc02d804f1ce6437c1b182f50b26071474045b7845e479a2ccc6df0b0e287a17ac363070d0bc63e58804838b016c73586df132e23ec24482bf1cde396c2cc838680bb396c15f858711dd016e0268e5f009e39cc63e8c7b00b6054c25f83bf09f2017409c802f27b616dc1cf405d80a60bd417886ef0b6649b202dce53009a397c0278e7318fa31ec02e84c3098e1aa417881c500b6083c109822d0ddb0d2c1ac405b809e39cc24a8e79009a397c2d98e8100b61b7c73545dd83661db43a7810e80b7016402d805f1a45017673c804d1cbe013c739805900b601744c185a50b6616dc3768e810bba0b8473586df28ab0c5c4d9c7b118c9177663d8c7d27b6013c739805900b6017c02e8e6b0dbe)))) (q (q (ReplayFast.packedGroup 6 0xe341c99670ace70e34b38d0d7184d59be1e1838aac4b03ac09e9624acdb58d460156118b8617249d58c1aabef55041e695f6a8071afca0143fd878a0e2a0b5c16b07f9575602280430b4556bead795d4a56311a495855dd88ce57720d4c5390aae148434d86a72c960d340d4961105f159ae2339310acd315dcb33c3d7108559962f093aaa65f15dc9975663815e061ab30c4d50919597ea62910e889b107c2268420ac73189435455ef854258e2155c2a9055551260b285390aae5124af7565daa121aa2b2dc4672bcd59663438320ac73119cb1c5657887e15a2b2ac71f0e81594e0e49324aca308149fe564f8da21abc379564d8b0e0deab25c03f0082060a993c52d264d592627884e70271569629695a4ac8f1ab4a2753e98d264fa2b22c3b70e71590e3498524ac830ddc1fe563f8b860dbc887563d8d9a16e2b0bc3772c2d58ee1e88842ac731b2c89656378dc211f49f956358b864eaab19c05500ae17023c0c1f30f021d7ab18c08f041958be0ac95feac5b1afc14e9420ac5706f410656298b921aec2d556278892198a910d2210359457604b80cf22b958969a58120ac4703b4087562181da17760a285dcac3f00e401e8492ac3b172435d86e2ac37193c2cf55e78aee579a917c02f006248ba3d1c7f70f45586622183fcac2f124c9a09615821602bc0c056138aea0f4c31b8842a6531abc99456118406564aaa7c6b52a9d583e05f80e6ac1b18fc2c4560b822e0b528f2c1a5034602fc8f25409a8124d02b04c48d0fee2102b03c1650aae1482b02c5771085580e233936b2b5558062aa9428a68314ac9a055ff8ab2441aafec03106fe513a157c2af006516fe36a85beabf70ddc9f955f9870e106aadec20905f1540e2e595bc9c0b1944a814dbf8d7a36fa701ce0507e2380a303c59d0b4608d4a6290d70c0d57de0458608ab7b18e4ade858aa81b0ddca0693f2abeb0ddc9f99285a50a124aaf9c4430cbd4fd62e5863306ee110c9f993f50cbd57c62ab8165289157be2ab8165034606948b795eda6f6060aaf5c60f10ad57a626c8bfcabcf1b1c42b55e583ce0be2af1c8150e7957862bb86bb2b35577e3bc8726abbb136424755db81fa046aaecc813234a0ca2aebc3c50705570629595c0a7af1ce49eb55cb8a560f4cae555d5a79a57542ce53118d7a4c42226c44d070d57561e38382ab7f0ddcadf55d3a0920fcc703514b8c96452aae8d4c50b3d573e1e88402ab9b038405b55cba3025702ae4c6451085440635a9100ab8f30ec61985c7186d57162e58c38882f122c76044098812105c31755c3906e198aae0c46907a61452adfc6330b9656f49f955b58a5656d2aded3f50cc156ee30995b98c4210621b2c365071156de1e28386ab6b18cc2e5846906ee0f4c2c4940f0a2956ce2f186cd0b7556c60c480e10fc54406327910f22021672ad7c1d9006556b61b28382a5b71ab42f192db0b3a16841dd83630c9e0e0aad5c6bd09b21b92ad4c1550235569e02b839900654ce636a9338ab4b11a428a55a380a601440d355a1a3460832acfc6bb0b9216ac95c86e2ab3b106c20f80452359566e2348854a2030764880544f8b46513c0ee51b3a46611ac2a791b28f570bb412c87930f5548de32a8677246e3682709cfcb0486384a9fbc68d27ed08f667e88370b1608f4330559984121b5417c53fd8cb209ec9fe85baab2f170c3305595a756435c1e0887d21f614928d7c63b0b150aae35382ab235e149aac9c5572b2314e4ac7d58d02d21484291847707ca00caac6c47507c6147aac5c57f1316469aac4c6330b9633f441b93f307e2197aac3c5cb2b0b4ddc2cc53eb8c6616642e593eaab0719649d582090b864802ac0c4e708de2162abfd0d7298e4eaaa11c46f2845144e1e9852f0a252196388861910c955f61a188430f7a203c19486890a2955be196956eaaef0594293481d8c66171440e9576aaf71e3443d52d5a5aa1c5a913c455244d55e687e9203266955de2e2924eaaeb0d2c1ab5573853e0cb419055718e4a1da40af556f853e0c843de924109ee4982a36c5cb28d955b618286bf0dc552862bb94a0820f17ec083556b8c6a4bbaaa8c6352aa154560a2951485e30ec41785399874e4e628afc14522bd4f660a393d88fbb18dc3ee55698d8a4462a98c14f2a61548e1dc9522a97703cca5d55678d7250e2a53c0cf294d559609f81acaac7052c9ef53518c9e4d429c5c3c32715477e23491dea2c300e48b05527846a549aa8ec1472a3952460a39490a92b050ca4a548181ba5202ab0c145022107d610e81f4a8371564a0d538d878e4e32904c52d241106ee2bd81baaabf0f1427c54cd846653320f0c23303c1540e19d9502a93f158ca4f549d878e52729f9c63327e55076323941ca72f0ef49cb555d8462077a9b3c0cd26cd4d9606c9364aab71b042d5484f827a213aaacc6c10b512136116884ca7f708ac9fd548381ba520a02dc04900b50bd61dd82f4a8cb036ca325557878a4f0aaaac3bd2485187e30b861ea2cb0eec8b251498086452288cc341223245f2aa9c57721ca4722977d2ef287d54261559508aaa34b54a1f554f8bea0e02aa6c53f0b6d552e1ef853d0a455526a6285b8aa8f18fc5e086430c722f245e286b12a8d20e641c8326aa8f0ce48e355458be61ab468655438daa1702aa0c3cd09f954fe1c2802b016d) (q (ReplayFast.packedGroup 6 0x35ce2218d72a75314fc19c85b715ee4c949fa8ac8a2a710c429f83392de6474457d829f0b6e30742ba86b9264a2e3c1bb863d2d9a454c5f753258672059429d51d18a7e0ce42db82a70d66253c30c82d702ca4524292869b2dd5454e23384d90ee6206c3f78861264a124415f95aa929f0cec9d446078fe210c419c85b70a52151c564894b129e368cb7484310d62471c32686d906a2181ca9e9499055a0be48e886d52d6d368e14f84690d7216644418881103e215c8d884dd0c1e15e42bd8cd50a2a06bc0ad815d1b451fc621883390b6e14a42a386b9054e454c08587f12dea5bea18fc687063d5bee3dc8b748fe311a426c87f124655bde21883390b6e151c35891c70d722e3cb7ac5512af9540e1a496f5180a10c419c96f715d65bec60081d309ee540ab7ec5cb0aea1ae4442888319fa207cb1b8856adf710c4b7cc339226d5bdeb7a8c05086238145bf863706720a9c1a882852dee221441b91dcadef1ae438a87b919d15bd62188649265a2bacafa833d2c2b1ae4b398716abeb0ce489b8c010c924cb4575956f0686204454554198d7215d42e59418ab9715dca0b55b586864e1a18fc31f2b95174e14f86b90aea18fc0e9883d0d1633f492087a5234a4cdc930824f05860c842e985d101a20c341a18798a81b18dc1e984692b6a57d4a0681592c295bce3248710ade3452417b56efa23a206ab75c2a705f15b4e11c8282ace722048799572ace3178433a532387a246fa218c349086259c435c8343153e59ccb668bf308ce13649915673886259c41a18a9f26222bfc14f86b9181211a4b698bf309b2153c8d088830ffa4cbcb3984a8adcf0a4c13c56d3886204dc60484692ce24c4457f86b9053e0d0c54f86f70e2a220c9978c272d2f082417b5671ace210c49888aff053e1ae45f984672b4959c6218931115fe0a7c35c96cd181211a4ad2c32d2d1950f663b8126a64749648d096712227444c441531186924bfa6d1c7250ee110c61a48da287b314f4a1e43d58c8e443a151c577068645fc15282a310860f641ea84310e4216b4aac877d043a07ca760c20305f1368e36c96d309e6569476092ff26465a5cb758da30a7a5ba47c8d6b31e7721bc86e91a09b47059426c84670d72368c79d8f9126225acc43a87f325e645842475311adce1b5498856ebab4a1ae436c96d309e63b0497f969726465bac29e84d908ce0b84b7796b310ea1fcc40f848f2b5636fc2e1822927565bc46d592f2ade32be49ec80ef2cb55bbe2338ac9065e0a7c3818875103e4cbc6df963517195baead286d92da613cc76092ff2d2e4c8c26c90caad2f4c8c4d689a915c60d0c197829f02ca2a0c381887510de4374b75853d16ea1904b76854b034a03041e896ef2cda5a5ab77c6a7055e0f8c29356ed8d721c52b75c6b92b2a2fb438a932f0a96119429053238a5214c499181652dce1b54aca9311a6225ba61a18a6aa6231ae4aa592f50a961a9c9889186adcf5b9c5648b8d053e4684b2d8882adcf552c97a854b0d4e1a6c98896e591064682991cae316ea0cbc0b2954b0a963cce32195669d831b64b6984f30d72569497f96e72dca119c26c8d772646152c0b28f331ef6068c8b78ec122c24bccb4456e595c65b94197864125a95b9e36c96d309e6569435c92ff0a625b84b72cae316ea0cbc14f816525ea1194b4656e3830e51940d253238d7242146bb93230e3214f4320888325e62b22b70c4d921115b7e1bf836c89bb137418686e482cf059c1f28526adbb171caad56d3ab4a5b362ad8165220d59b62bb91bea623119c3fe96cd262156961a496d32b4a59b42348ce925e15b661988643221559b6b6995a517be119c97f8aeb065e0a7c381966d225d5b4ead2852d17be1ae423392ff15d60cbc14f90ff2d1a59b643a8343103e579c545966d1b7d56961a486d72da604dc8ab81a302b25b74b6f846925e25b64b4051d7a3621cac8eb95a4adbf2bacb6cc32f053e5b6438156dd8a5a2bacb6dc32f053e43fcb6cc86f223a0c9ab6bc3430e2d5b4e36b854b026e455cb6996d708d24bc2b6bcaeb2dab1ae419787950e295b4e2968aeb0d720cbcb68c64328715b3e39590fcad9b047417d4593844a164ab65c29f15f55b2635e84d908ce1ff440f84a925ba36fab63c5c92d8b13dc33056c386624d72b60c11905a95afe3198842a90308b4a4056bd845a0a62b5dc6910afa452416b56b99726110c61556afad5e2b22b5bcb75171e4aec5c656b58dae11bc09b855b09995ace2989282855f0ab4157522b82ca45421b2c3652456149ab58d06d20ee1b7c81856af88862beab4bd69717d945462ad9150ab5f5754ad75659a1e6596487156ad8a3e05dc29356ab8086010416e56a9a5421c62b53c87925055a962bb81f1237555f68758dbaa70f55f49c3831d282d55262f09549221d4a161bb863d250a4c92b51cedd2196122485356a195d60a84234968cad3f15448fa569d90ae46c498e569b871a435ab3bd0f32ced5a662a790e8ad2f2a0caccc34d2b315a5636a8da0ad27172c9f984850dc14fc69f8886ead230d348ab568f88be4782b46d3852d17215cb44c8830e2d57868e495e111015a1e31f9416ad0b566c4405683834e068c05180c2ad031544575567f82ee05cc20f567da0da418c2448ebcacf70f1427e56798192522ab3bd65910a959d60b2954aace3) (ReplayFast.packedGroup 6 0x174c8be8afb1c0a2e3c1bb934304864d02176cb4d06722d3418f82ed183655345a54c1b863e57d41768b4f169a14fc19c82b52456468459942b58b9618cc18f96fd056a0a6c55c86b327f10bb65a68da308f60cacaa682ec88f70c141a086b92d124e14b1642ed9b460c141a095f5169a4c941768599110a220c67e881f2e2e0ad4b0e8c1a85db2d3429f95f505420d046d19325060a1ae49d48599056a561444185c30f52207c17695ab0dca4fd40f38beb10ae54b423e847b298a41ea9d4c30505421ae460e85752456580c5f74da3abea2d346d1970b27522beab85cb4d066e55326d1c341054257d46d1970aae2f30745c792a318455c5635986b90a7e1c4c30c9712ae172becb868af69b472d34359833706820a8435c853f0e261864b89846508de5c2c3458855234a22041948da323a95c4e1a082a10a3e14942a581590e33584438c570dadfa1662afac31f169a1924996865b2e2657d448f891b2e1a2ae2afad5f52e275c445a648218c7e2082b88c53f2e095c3e1969568ae1b2cfc2348339226e174c5a54bdf88d2119c5ef570b8db213cc2ba8d7709b22faab84c8830e39597eb2f85bcae0f0cb43f8563f8d72293c5758ac915ee11a4295863d0aea4e1aafac6b9169a1924afa834105421544b1f55f5abea2d32b82c3392de55a760a99540a5bb0f4432f92dd086d2d365a6969c83631c940d8531d90ea21bc42b91db26392d365a6831f06822d4cb29d653167d5c0e0ad815d2e031c9467681b18ee206be0d7806903612d365a6831f06822d4c59996fb9e765b0a9fec6470bc235425a6c31f169a0d045a94b4d863e1b64b7d8341123a24845a786b9068618d452c95a50dfe21dc437917f106e437438a93fd169a5b1e2e485a90856197a9fec55b0da61964b2896c7073205a48ad862d06b24ff413381a4adf70c7c36c8341123a24841a18a592df656945a685770ab611bc1ec864316361bfcb7fd5c910ed5bee32b82930ab65b1c1cb81650346456c0d2812d0c5a02fc04881ff04f55ba679d9282aca308dcb2856c78da6156c23784d3099216e40969540ad3b5a74b6396fb2dd159c63239670adf70c7cb638b530d7e35fcb5bcb530e2e5adc44255498da61954ab9922b2d6e2bfc29e85752a923082b7bc53d24555ade237885b02b24bd4ae48b92ad3b5adc35f969d1afe5b1c604959b11021bdc8ea56e98db22fcc27996e0ad8f5a7489456b7ad3a0c7c8948b52ad3b0a8418f829f15720cd45a9833120b9552635a86472a91478e8f191d4ad0311a4acd885711021eec8ea8505065158de2e59636a2530cc489496c2aca71ae4a2055c987a25722b1fc4690e3a22048d896772d3e0cac2948710ac2343d419455fb845e0842adac1f12c515696294922aaa0717242d44841908213543fb848e88bf117c91952858c7e1cfa8f1c8832d3a22028e8d0f50b3147062bf85ff1b79461e8e09260a2a70a7c1645071850a0d626d1c1590a96148a4d5c3430b3120860e9933710420b22460c29323c5181e26c84670fe6207c303849090230a7c35c87f186862302303d63f1b7d0ad62e586330d72221444196fd19fa207c2c582b50dc5140e2db96f318390c7e35c91532a062044281831f053e181a18fd1532a06204428186b9063e181eb7e84318aa21c5218fd1532a0620442818607067a172c319843105360c7c3f889ab0a8e2b224d5c343067a172c319857506720a6c3f88ac9149e1944389868d2b7a2be41eb91bf108e5b1a3f8c3391c0a1acc9fc92332df5181e2e586b90b322214441888119fa207c8d893f30dc21214b4f4503a2a6540c35c84310a06151c83887f1067a454ca8186b92dea181a3f8c3490a0614a435c91532a0611a421887f123a20a7c2cc888310ae183c44091b10a1e152c28a815923661fccb0f81a31b4604dc4d5450388621ae48a9950310221fc48e88469067216dc2819071adea2e2a6b3c343152d140e19c85b7053e196c35c86d90ca21c4c3468695250a0cf41a18a972c220cb431c95bd0bfe41c46b3941710ae140c8c35285853e1ae4ad251d186722bdc2db854715925a04abe47f1a2a6540c21882a71c0a47441a487f0a3a32e2c29583d323662fac6adc3490f7120468a9950308d210c48e88547250a594c6ad881113fa27ecafd481188621ae48a9950323a2151c94296531ab615d419c95b5053e566c440859908d215d440883d30c7a505a408c8112dd156d621891530d72540c8e88547250a594c6ad85750a5211a419c8ac907a618f440895b5149d20461a388109ab70ce460e8af71716356c19e834310222a5a6adc3d306920cb432295731ab6421a942c43123a2151c29491532a0611a419c82a70d66471c16c82d7171e042c0e49653250a3072b29d1532dee540a8e8d1532a0611a421883390b6e5bcc60e89fd13f64744afdcafb0ba70cb42e951d186725bcc2db8c1d08d20a9c70286b323a22e3c16c882306ee14ac08587f70925454e1a49152a3a30ce4b7985b7183a0a9c70286b3129e2e3c318965305ad454e218853f0d72454c19c91d10b6e4ea414f93252d6e0d0cb7f96fd0e2a152cafd8465277557ee2e585750d7221543b9886310361b846df95fb09aa5ad45ba56ff886214fc54b816524562facaca92bb18355ade14f84310b6e166444096fd171618dc9fa83d121c54fd65c5865b08b2))) (q (ReplayFast.packedGroup 6 0x2a54a5885c32c0610fc228921917120f4438e843b1106220405d87fd10ae43cc25585790af60ca408f9570ac070d04150867b050a580c9f894350a9619548b881f11825580e33d89e917121914b018c0f0aea0ddcad787730a521fbcad8810b0921580e33d8285283a304c1e896a4a9632a541a082a105c2506c60986552962303c32386b5283a178422893258b3a4fec99254b18aea21543b9888110361c7488d854b27e22e22a0dc5772742493a6d0c559283615bc272920c872f17ac3698655072e16e26bfc9ed13d21afc1708559259e2a548e688851106207c6bf85c31b424fc62a184510ad936865c48da1181e4d362ba95c89b432e2432386b50b3a0764ae48da10aee304a967c2932ae935fe2ac86e109aa0d6c2b7829527e2489a13fc34105420ad4894827e969b166444288370cc210e6142835a84ff0d042cc8883103e22143c982a12e1a1afc4f589e7181e09fc5f484671b7e56ac42b85d70baa0c246bf834b06b633b454a82852962096a13fc9ed13d20d0413f854326e24d3431c85c32c0509fe35a8599110a20dc3f082e1171218dcb018b890c6e170c2e48c130da64b3c5a6838d298a184c22183d123ba16842dd8439050a4fec05c834b04fd580e2cc8885106e1984142828706a20d2c54a55b5a2de0682ad7c57506ee5822aa4c1a103460d2ca32541f82c603040d253f582c204cc0d153f1825a04640ab53718166058c0c3534d8c9e1ad4887837f0b3a076488084732a124d0608b816102660422955c6e10cbe1354b2b51d781660f8420f42ed8c9e46b41768032923f05940c2491b82a204e22e9c53924550c7e29c81650aae5b8a176c37f08310ad615a83390a060c7c5a996530a060c7c17682b506560cf435c92ab1666119cb46829f066a2ae215ac31f0a06475c89b8b4b26822cfc234891b123e0ad45a78649265a174c55c5341a3ae0c7c281913716960ad4b888b4e856b475c28182ed067a0ad42cc51d78a060c7c5a982ed067a1ae49a08b3f0a5a14ec8eb8716a683140c18f8b530db24aac2798b3309b20cc483651d791020c7639591d7063a1c0a955c31f0a061ae45a982ed067a5bdc58d93f12d6548de3238ce18d6a56ba66ec81f0aea337229dc4690a753376b1b885697d70a1c1264bdf8cb2507a5bfc02127e906c62bc857b03623382506c76b035d183e32a96708a07283419c8b7f0542140c3078bdf24fe44dc35f82ed067a0d2c9a085992dfa2fac5c593712d512f7e15082ed067a30142cc96fd226e3002506c2a105da0cf4281912914192dfe281860f16fe0ce4b7985472de614a4324932d226e0a845ef86bf246e478c2a78b7517d60f4c31e8575282d2dfe281860f05422f7c36c84f30d7e0bb419e968d16fe578429d8bf3184e13642a786552d5247645c988830c96215cb64885b0aea3374346832d18424584303453b8a5a14ea5bfd1291811183e28196030c1e283419c82a105da0d2c5bf927f226e0bb419e82a10d7e4aac9a0ca9b26823072955c5992dfa22045c591b10a565a7a93fc33924fd2dfe176833d063e301454585992dfa2214600917f106e16dc358864d2b6a151c6018b7f0da618dc5a685c32be5283615086bf05da0cf45068a09181211a42cc834b1106220454f885721e620d46d5c5790af65c0a307c5032c06183c19c96f30a8e14a4324932d226e0bb41a58daaa46f0bb419e961515d536ae15086bf05da0cf46d584692d1a478c91b91cd10b6220428590f32ae658fa91bc32d149d36ae545970715d5183e15086bf05da0cf460484692bc2309c1a586550da62a7c8e6888511061e4c3f088570aea183c61086470bc216e491b838d0dee4aaa29dd68b0c164fc437f4503ac061afc176833d06960594aa482a12d0a36ac19c89f30a76140c31c85992dfa221454b8b8b106e0a1c8ee45038a7e0ce415086bf15365a2428191cd08ca4d326d5c6d909e60bb419e8bf30b32119c26c88831b56215ab42c16505da1afc19e846f24565a148ad96890a7e18e45c983cf08b25a84873554985da0d2cb0186bf067a0c7c36c9711153e0a84aa491cd0fe213cc5f9885b11062204196846709b2215457f857519ba30848b086470d6a181ab50c4431b395a2661583392e2a2bec23dc32d08f55a16237853d07be1afcb895549ad6e15dc6138717110a22048799548acbf14c4ab5423d8b9608f2b16c79f0585580e176833d2ba157d639596c2aba30a84894554dab4e17029fcc6350dfd4fd603b811aa753021414c4da18da63682982c575260a4bb29a0d1cd0aea5a126d1c05300a2067a6d0c5e10caa191c9628da31b414c9632385e12cbd368e9fd95d099ab13f42674b4da21e531496749f386725532176c31f13e60bb459f86b9169a0ce466a8b4b0b6e151cb7a8b1a99ab0c7c4f98b4d067257d45a782ed167e0ad44fec5512dd927ce17686b9169a0d044f9832b066e11ecb5049f3969a27cc2db85470a520d044fe85991102221417695f519a9306e2bd8c1a9ae7056c0ae81b099ab46c422c8cd51ae6572266ad69f16fd27ce15089fd06821664b7e888105da1ae44f989ef1802566c2bc857b10b6306e0ad815d0e4a1dc40d78cd493fb2d3419c95f50d720bb4602846905422d344fe85b70a5215448f149fdabea0bb46028b4d183a11a415086b90aea1dcc40d88570fae1eec4fe89fb0c7e) (q (ReplayFast.packedGroup 6 0x156c1ec570b853a2152904c71b24122202268c35709a215b2b83c22d0386097c10553bf9b7e4d4c919477f8eba1dfc9df5701812a02f2b71c6ab0e155aee0d68c771b095a9e8128eaf0912406ab46cf871f26122474e4113829203b40894f4f9e9e493ab40c72f2d4d5956235854d23c146be8d789d525d9593641b87bcab0f192cac3563f87a6210a8e0c57d238158b635296baac4f0eccb2655fd8c9e57f28a5c6fb229554c61149530aa2f032ca8b56078a72581ab08c6c32c7d16b636085aca66f18fc99b53318da24cc2996c649265957863258674abbf5a0c06e81a6ab6314b42988b84a52315140b2855725214c761e4845aa1c311a4296931d0e0e182c3068857101a4382ad7c451083e106c9db83dd299650d20ffc1ff2ae1561e2288678a9df192c33994ef0cf1553e2b68d7f2233023488c546184620d6a9f5c0d52c4d1c4619d8710a70f151495f536b8a8a5c129a4c16525e94a6e228929a929f19444a753258d660cdc38752f78c9a57528f1c5e10b3d4776042845aa39b022497b416b87a205aa88cc08508b937de2a292d8954710fc2b74951854237da420c5590ad51ea62ba936b28491c462a293ea8a0705940d044f781d64d221c2c63723b90d861b18384861315740d041b1819e47b205dc0bb0a060c2455140bb86c202ec420815b02ba13dc15086bf068206c42cc88830f521c44442830913365c544a888569737050ca30484185420d04b08859889ef02ec0d883410b32220415086bf2b36216c0ad815d0a765c3444187a90e2222143c9924106125a2c42096150af615e43058b9b12a200ec01b88cf049a0d2c27b4b9b850e462412d8b9b049a00dcb2a94e2973700ecaef94889083166444086bf2b3611a444187a90e221fcc295961f12a11c46026804b05dd10e61438aa681770d84184968b017610e2286c6412c7511ee2ba863d108506c618481b1108206c4388850d06125a2c1a086bf0db20a841b08bc908f62204879957306522b7c0ac815d02b62e6c5b8854308a24fc4aa781850ae2156408c84f8973706c418483611336267c38883410d7e0f4c32290e712a315e42bd97008c0f1dbc0d7447b86821c5a0d8c2b50e220d0415086bf0a760c244a88a3d147211a4286968b254211ec5d28b110a86193c35a8b9b1106220442b90f30af215ec194815902ba056c39281b10a0a06143b8810b035e181c672855917f92e6e35f871692a30ad4388834105421afc29d95e10a1a0c24b4586d905c211ec4a88b4d17352bb62288aec9ae7156427c4b9b8c8e2e8456886550bc24b3c35a932492a325443884aa386c22f22420c36117b5143618483410d7e0a841b08711154621045e48bdb17a22dc42ba863f27e2152c8ea90e710b6220c286885690832a8c388836106125a2c1a086bf0db20a8415a8469173615d4acd96810d161dcc44091e3234a1fbc8e6854b0652587c0ac815d02b635cc2a193f1147a21026b9cba5259e29c25cdcb9b18662d36228854315db15b42b885592b725b8c27c4aa38e220d8418483410d7e0f4c322895117a215d4873495186821afc950471186c20c24b4580bb179210e65df968b2b610d86198911886135a2c89b83410e221664441881f110a33f421c968b0d7e0a84551895115da15d4ac393f3284a215c184836108d60bc2576cbc1233a2da24a8c3410e22166444090f308725a2c35f82a1056a5c34acd919d12aa25442bc857b19da35cc1944aa386821c442cc888108725a2c35f82a10c6e5c2c2a2870f0d662d342e58aa32c2a2b62551c52b1b62566a388d68b226e5a2c1a0871115464e1cb4582b5233a151438796f30d6611ec5664aa395da0ad48ce85452de62e5a388c4392d160d0435f82a10e222a8c9c3d3872b5e1514b468ad70d66471aad7d6f315b64fae359870ea70f0a8418281d32ae60cb4b1687ba95470ad429596a908d215142a595af09aa15aa388d68b15da0ad455185450c621c42576cbc12e2e2f32551c43907a65a2c1a086bf056a14ac23485451b624e1c84696f306962a8a21cd7192e0e5a2c1a08439226e2bb221cc43927d52bb660085450e1e1accb0a8aecae335c1cb4597192e0e5a2c15a85452de61c3c359847b15e15c665da8bbb2e2f1514b7957158d0a1434b89c63910855c1eb8889f32e0e5a34b85c3410b32220487988850a062f04aa3823d22f95c1eb4586bf0a6e1c4438786190d265c4ab71c15506aa5b260ca8184ab73192c22883cd078a56e4a1a4841830a06c42b5810b10815a3e6a385512d1d5ade029812d244d4a866a3855125415a8602980510341582629c922b2c115a362818bc490cb155c29b8864ad170cacab4568987721ce2b42c33514a559c614986eca96314a42b852f988a252c2089d2f90225595e2e48866aca71d64a2e51198d7e4462948c5210a461a4c948563f8aa61c72b1bc34b034556c62e99636a117155c2b649eb80fe0464ad840bb817627acb1f487190e2422ab1fc2b52c6f1b64b04c5390aae05946bf856b02aa0612b01c6190c4219d2ab8c6d30cb216eaa58c64b118135fe2b595350ad927ae05d85d3056909fe1ad916306a902ee1508341017644a413f45bd81fa56a2255c4510cf510ee32a85bc84ff11ec57a40bb86820a8415a827f225202ea08fc655286902ee60b8d7f17d2136423389e713d60d0415086bf259e) (ReplayFast.packedGroup 6 0x1ae434682d306925bac23ec35903ce0a141edc34322e10b4e1ec86b9063a1acc1b9863b066250e208ac0f9047a0f6435c831d0d6a1acc15986951ab615641b98f990e2a220c440881f0e564bb4294856d0ad606bc22a84d50eda0e2c37286e10e9e42a40a581150b0e3b7c1698fde86e702ec597423d837208f43598bc8847b0c74ba996ed07b106e615a83d881f30f6407c82b5037203e45e241b98d6603e41ec86b9063a5bb431985cb110a20dc32f8661050a0ad4bad9275287103e61ec831d0d665cbc97096ed0c66172c8ea9377110a22040a78cfd106e46c49f9858b0cbe198401e8221047a56c4b7e973322360dcc23e81b912d62e2428785112a6e0f6c07c871eab6318cc2e588370cbe198406c8cfd27e60ec401e8b71133e2efc2ca83d32b1246ca11ec3d9063a18ccb7688850d7208f4a1c52e1aebe4b845b691b717754b861ec831d0d7256c497092ecaebf0f6435c86b3182e2f6cabe8ba4aeb7110c5b85733ae665bb2bacc8832bcb462c1ec831d0d2a1a34af296dcaeaf052cb9d575185160a24a4751d58d725bb49a9942489a32a249d58b3c88f705d420c43d98d5e5d4423d84d107b247545a89757153a5d0c8fc8c24aeaf5d441ec83430e3520d61a0871c87b31abc23d84d10d26152c2a883d9180d134626886af066a2d3223dc8350d5e11ec5e38b912d6611ec357831d17225bfe2ba96fe88f75d5c3578b6f106a5cbc5de8331063a20d431d852f0e0e21dc1e9847aaeaf0c7441a86af0d265d6443b92ed2e6214c4bab5759aeb65d62baec34114c15d6e9a6831caeb31abc18e88350c7615d4349884307ae5d5eb038b86aea320d418e88810e5649141988834ae9f0ddc0b557318a5a14bc5b7570d8752112a9a5c18f030120d635786b32e1a2abc1a18834a39f03ac09e934a906b1acc357970d155e1a54346883516c6356c1a482f917fe079c2a986c320e245c241ac2a10d8a1acc3578bdd063a15d441a8bff08ce4ad4b0848358d661abcb868aaf17ba0c748e782a10d8a15d4442888121e6566c41a8c1902b2456c1e783df08f62e9ab86c6b30d5e1344b8692f918595c3635786b32e1a15442a98c1917fe174c616570d8d661abc5d3831d17ba1a4cb98970ca1e30f4442187bd110a43c4190573187a618f42ba91811b7550261bb9409268534961508d2522f944a629c856c89a31abc2689731177a1a4cb038bc689a35cc435791292e9e13442a98be70d2a5d5cae89750aeaf0d04ba8cd5b168d44a6268974f0a961abc34997510a3e44a429c8c28a2531a4c18e912907b21abc3499756aea31abc34983df2ea25d5eb038b90aea30c74ba786af0d2644a4b038c28ae9f5cc435786b30d265c3660c96071859134635784d10d6630b418e97510d5e21bc86e91f90e361c5436286c32e1a2fe459d86af2e860d0c543570dae9e21bc86e87150d8a5d5c18e970d22521abc34a8d5b16415c36349970caeaf1344b9886af180d134635997310d5e5cbc60c974f063a18cc2ba84d117ce1b0c23387152872220c195885705422d1cbaac34906a91346357972f2e621acc60c831d09a21c6cba9c8810e565d46198924489a31accb9886af2e5e3064ba7831d0c660cf4ba88885110220dc39592ed248a14a4195855909a15d46b9886af0e2a1b145a386951ab544a6319853106ee44a4b59574fae9e1abcb98972f18295d3e3578c28ae631544ba786af2e622f1aba7d74f063a18eca18574fae621abc3598c2cad331b0cb4c5731863a1abc359973117ba2f641eb857506625c4c43b9244ae630c74b98974d8c765d2e29691b4ae930d04ab557318d5e1acc61d831d0c6615d435786b32e615d1e3628b62ae630f5c2a8846910865cc4442833d0e355d16143825aa86311a42969430ac2f17144335129a33e586261ac531223627543834bcb88d2585a52dc29906b10c7618e86af0d6a296c5ac86952e8a21bc86e8d5b23422fd253cc2a10a75296e1508c35068244a218ecbcb063a1ad452d8a79186a58a61a18bcd866245ca5e5c64318692a1643b917f0d761a5434695e50b55296e52d868d0d6a30d418e9743068e5bac5e581e70c860d1c198870110ee45fcb14920f1799296e18e86b501762ca218ec2b50d725d1443790dd2dae5d1443790dd0b320cf4ba288750ffa0c7435a86950d1a02ec52d91570f72047454285532cd55d16b618c34863b0c74ba186b9186a1ad4349960728825ce2ba0c1592e815d0e1a395bcae835704b9fd1752d6556f634a868d2b795cf6336862e863b4bfc18e82b4ae7726cc187431dae5e30d435a80bb063a0d245a0431d81760cf4b9d86bb0a76472418e8880ae770d245aa573981762d02956d2ad2d650c76296831ca85b18d4b14942d0dfd5cde1e488eeae6b0f5c8d94c358d6a1abc3598c3525fe0d2405d8b5aae6722144418cfd103e5a4ab98c55107ae470c4218bff101e221428b91d502b257fc5b1572f8d26581a9bbc6b926ee5bb2a36cbcd17b2171c5e94bcfa8da2f3ab96c84710c24aaab95c5c90b8a30d2b94c5f30cf55a4e35c9692ae4f36eca079342ae4b0efc1cf47998f32089411386e2ae3310b478752cb83a64d0c965881b0a965c62965c56d0ad610fc26a92caa5b314fc96c57238d861c52b90c14b23d95c7e36886f0ae3b155c93c571b8c921c2ab8cd1db1b755c562e19336ae1b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e46a7d8d468d0f1a1433f868722591cfe2bf857d0c0904be3218331025d0a8eb5989d5268504be1518c2922e60cf41a18341153a2d4439f8c250e0221dc43790dd223a0d0c54e8341025d1cfeb3286d52756082460f85c32dd6491457e8877084f33f499b42a386620a8c440872b26b90a8e198863522e60d0c54e85c116a20d1c1988635140e280c151887710de33f441b911d025e309436a93ab21ae560c10485c30782109cb75871515fa152c14f9337064e307c0ac85e723c90a8e76292ff15f904be8fc86c116a2281450084310546301c1938159025d17061a095d08b770cc48be45af868250fa0dcc1b9185a0cc40dc8c2d10f24d72097ca07140646845f896b522ee156c8ad83bf10be0824ab885af0c5a04ba0dcc1b91852208c19c927f226e2e445e38c1f0c6e15d49a1873f07a6301c29f81d329ed0cfe31a8700837306e460f96f9185a0cfc9838afd066a4b3a0dcc1b9180e0f5c11bc575250906e619f8293104616ec5c8864b1aa2170c0dc8c1f266e49cc57e41b9867e16ec5c8864b1aa2170c1ef82930cae20bc5038a030afa183c8a58c25046e219c5f8846f2ab20e34b6f81b88b770cfc149864507a216ec39f8c1f0aee183c612433f8f7e2a742e08b5105420cfc3c845c1910e1efc1a185c1180e1e4414d86830e3a153c6ad8bf08b830d0c44387bf10f255cc3c88afd0d0e1a0c996871d185a152c321833124161cfc3838159079e14a4291435386920d4a2ddc5750c7a0f4439f43698b8216ec1b494c692a30cfc4a881f122460962970d573234a21ec87f52c5aa7a0d428c4c23303bd2146235854f0d864b8a097c34704f64a2c09782f68f2355cc1908afd06560cc407c91c71859109e31186c516a21b0461286c317e21adc5038a03084e2a7486b8209046e08e41cc95a7055e04d418044278d8a2d443608c250c721adc33f8343050e4b140f391890f221e4c39890e3110a214438d84270cc54b1631c96eb0b762bf42e195732c9a19828fac6890d02449e1a18718a1d7068c05181a699c303e4021804105b52bb61f283df19c129ce1538d5a8b1302ec59e437586ea17442c4486981c6451a359c6552589112622484188a6b192c22883df0a6a1062224c17f08390f66434911a822b5ad48bb83bf10bd03e61ec86930892045407c431d8656491207cc0f907b20c742ba869501761acc31d8a7323ea356c5768a570662491443b88372ce22d142e5865f084e210a576caed0d6529ce07c855107b229cc05d9311166129ce2a980f88d6703e42a883d901f21acc34a80bb1692356c90c49098aa62a02434c9d52d65162e1a292d4889324242c5844901f2152c1ec831d0d2629cc4348a7694e75cbc48448698d7221a2484c69501f211244848a730b162bb618e863b2c5129ce53a8d5b0a9e29ca484c3d901f224245764869adae18ec2ba888511021cac97685290a3e0f3c421458b87b21acc1b986b301f21a546ad85531765112607c854b07b21acc34a868d089226744d08bc901762cbc1a382f904061544ac88bbe88931a3407c844921d6449c34a83470d1a0be40f382e107b20c7431d825101f2152c35c920f23ea162c5dd85c72bca5b74a16884b22fe14a443492aaa3eb154407c5127976a0d1c2a79157026e2eaa875c44907b203e4576c0bb21d51126224890987b25cbc2c9c0bb164d112622480f90a961a5434683472e860be489382030b262624ac88bc28b275d648e4444987b202ec07c833d0a961ae418e82b30d2647d443b887519fa20dc40f8aed164e24244829279162a483c59595890c76172c9c093f3284a1b8c32f83b1029e11242c94aed867a47d443a80f904a257942a98aeca3eb03e42a5831d0d264bb429493baa1d7154459250e5acce221207cc3d901f20c7431d8baf8662559a576c6951ab62ebcade8a728fff093c068824a8b1729d45929743177108f6a46876083730f7c0b4915a823f1a543dc40f987b20c742ba86b3037208f45df83d701f22f6cb76863321c903e60dc86b301f2047c26a929b1791047e07c81b90d6608f45df83d90d720c742188883103e1b842e185c717ae047c5e4423d837203e435986932e3a2f220dcc1b9047a0f642c582b48dcf02ec5af458b81f20f6435986950d265c742c58be91ab61abe05d8b488b171a4c07c971d0d6627b44f484510c960f6435c831d0d2a1a3426c846729da304c32a811f0bd6561c2e1920d0b161ffc43488852cd61b9c38e82e5067a1e2c5a4458b8c7e15d467e88432c1a0f3c1b79354837308f407c83d9063a1acc34981b92e3a305cb7686330b96475444284d509b220dc5f4865f0ab210fc9ad423d81f20f6418e86af0d661a5411e858b0a520ad4b9990eb066a2bb2875cbfd1ab61ad605d8b608b170f64288c6b905a743ac8fa423d87ae46cc1ec82b50d6614a418e84d923aa03e435c86af0d2a1a3419a8aed01762d841a482fb023a59ac8e58430822b581c15a40f987b21ae4349823d022a0b4c07c90e90e2a220439596b30176581c58c40f985a603e4b3883d90d66144405d8a628a230b4c1ec831d0d661ae42ba80bb06862c8c38e863d2c762212169c0f92ce20f6435c86b305661a341a496eb2eaa0d640f3832b050a0b4c1ed968485a70f6418e863b2acd045607c823d2ce21acc349811505a629fc5398a651012581c53a42d387b2) (ReplayFast.packedGroup 6 0x1cee076873a8de7361c6a48c73102e1a6434886f30afa16041c4841518b2312c36f8bc698e715f42c1821518e608a411181df19ed31ce6a98225044234d4b148d08902f33bcbd08d871a92479c40b8c7319de033c01b8d870afa0bd4a6a8d9298e7361c6a491e718e633bc06780372f42205cb1c94d51a8931ce67780cf006e1a6434886f32f42361c6a4857d0b0233046818c8f07120bd41f38d8d275e1d146394d038dbe04bc6c3857d0b02150c1c44cc199de02bc34c86910de65e846c38d4923ce205cb1c8cc10dbe58340974cc19b1a08a467780cf006e361c02793af0e8a00dc39a874f0afa160c2c093c30712023c1f380b1001a043c0ef8d0298e702c4a71809718e6218c660579984523532a65c57d0afe172c2e48a14a38b014c8e24d499b0e15f42c094cb1b0e5e646a457a5893a1652bc9c04f009a345a932d7931b1d352630e86150ae2499409786731a9236f2bd1d459025d5e860a68d4b8296352a638c0d718e15e7e5e185c7178151e609782b515ad2c2e6d494791b252c062bf8b0116165df42e58b08973703cc5cd545785a2515a585c57f16162c02bcec61d0afa18542bf85ff2e8619e2bcdcd9b085a364a27bc13d09ed34f60b08d3caf330f0c9e147678a0a12943b357978afa15fc3389228af2b15f42c094caaf27369424e8cac8927119c24956398afe4592655cdbd2c72367a4cbc9971956126424d8ca4995736342528caa941b1d645065791819e52ea267c6990d46014c02b84ceaee7033ca455379a6f2309a385c6150d221c2aa8ec3c9190d35262be857f1a91471607d91a690c70144bb9439f8afe16041cf44df89be0ad427046bf845a099c8e240ef90c61b82004c76f0f621db43ba874f028e00e411082bf2a3a043c18c830f0012004c07880ef0d7e1ce40ea87730c7e206c1ba578f8afa160c8c4578d8ac6147aa05c63d28155e2e312861502fe10649bd57898ac613d2b80c0c72e015e1e06b81acaf0b013410e8734af030e94ba18cf2adfb086c17381f2ac87187430a96fd2f02590c33a5781af0218546a888c12f0708bcaa7578185261a6434886ef24a25dc2bbfc6990d225794377577d8b8e1714587577b8cc25de68cc833ea23f1a4430a911eaeef1a6434886ef0de205549ad55f58d3215f42bf86912bea1bbabbac57f0b0608b410757738082160c2c080a301fa00cabb8c57f0b0608bc107576f81925db691080bcaed71a94bb4c57d0b061a44aae82d6aecf0324910947aaecb328465985a7194926ce4d98318aec75d8c66c4817902e0ee41db8d98902f205c6d451e78afa16048f35763999a169c6754cd799ae31fabb0cdbd1b0e161c685575f8f1a093abadd3372dde55cabacc3b508955d4e1e69743846a1cfa67dcd01188e0fcc67d4d5d989a35741f98d60ac1b15f42c093c30712150cb064c358c7630d29edd3db192d5cce6228ccf047e3322b97c25319990836117820c99eb08841128cf4adfb15fc2c1829505260832b6fc6990d221bc29c4c6990d4a15fc2c182fb109a4e22a37c61528dd5b7615f93d8ad7f00ec11091ec905f189430a882ea3ef160c2c091f69a070afc68156b58d321a9417d9389068e590ab31c29f065e0b0ab2ecd0b1a7208fc630564d9a16355c15f8c96ac8708bc8e2563d8afa15fcb1dc089010e180a8fbc16923ed58e632e8d38ac5315f42c1955cac1b18942be86150b020f0c20f8388abeb1bc41e69228abdf51645875475820651d2af2c6990afa15fc34885ff045e1bc4ad8c3cd0c0556268e6955387921182aa7c3cb0e7d54de06794fb828a06aaa7bc559099548461e49210a9db18d48da54dda3f246a42d654d19ea637b411f8f64a9530ad4097548d8062081c1ce543f856a25e29bac46b26e950b632085c928564a0a9adc5fb0bfa02429aac68d0d2630c2983c45d0aca5c6a73dd0c11cf610b485a52e380a2014c28152d99cee10d485852cba18a42ec2168e7ea5271b3c27e528580ee01ec27a524b80ee01ec27c520b8d564a4a8c2c5e92c79452e32190e2a247010ca544c3b877e534402e4c3180a6015c2694c2d853a0c14a104c2582ca456a60ac499093a3c5a5ecc05729b92e8e44090f311061e7c442924119fa18fc14f832d03a64cdc8be824b05861ffc16485910766089c92542138b06084c6904b0f825e2e4460a8bd918760cc43218c2517460f5c5878701086221dc614c67f108530960978bd918762e448db8c1497b315145c88c1506724a346fb94f70b6e2e8c3188bd918620f4c295846906ee4b2a60fc6452aa5301e2979282972314e42ab8b9097e30d04af74bcb8d361a9c3c5c3490f152e46af8922b2a9d2c3e4408b91110243cc44292411c0a151c19c8b0f0b6e0a7c1968c31064e18fc0e981592cc6093a5e3c543025d2e46afa8c3a8e33153c38c439f877a0e7a5a8c29f22552bf6363918495db03e437d862507ca597254ec6fb2c72149a501c32b065a53da0dcc47508ee1864576412f8372301c0b28a03025e30b2503d573140b43d4b084a038a7e4b6419c86192c861c3a0dcc1b90fee1f6c397812f185a2f1c502833924fe44dc5c88c1f2b8218f45014a05940a30a40978c2d0a525c12502cbc7025e30b40dc87f70fb61cbc31c833924fe44dc5c88c1f0a565704501c15917952806234885690bf15d4b5f482f81661082399c733064d)) (q (ReplayFast.packedGroup 6 0x1f4c46c832d0d6226040e9808100fe01f4041801705c2010401f804306723f0c74f8bd526963bca4e9c08100fe01f4041801718e21f4c6418c8d13a5326e19c92ce93a71ac4021804511c6274c1bb81d3065a0ce47de4c838d62287447c89e303a65c9a638c53f18b3010401f83390311315e03f807d008201140408083133a290c62b80171906316426c89c918e2326c4f48539193e12142438eca993f01040228edb0912429264dca43133a020403f807d0106315c00b8c8c98b3020403f807d0106315c00b899d148631644f48c8d9b761cbc44396ec98b3320c62c808100fe01f40418c57002e011464683f9214642a463884f8991b320c040807f00fa020c62b8017133a14e464684f918e24342646c041008a5a8a641d4a9133931664ce94a9010201fc03e808318ae005c521899d008200fc0228c5909b227246388dd90912385a638c08100fe01f40418c57002e290c35c899d0aaa55f44f44c59810201fc03e808318ae005c4ce803f008a316470a8e1723be13e42aa89e898b3020403f807d0106315c00b899d008200fc62c8c710a56122c4f48dd51bb2155427c4c7180fe00fc0418e271ae6388a62cc03f1c4a00fc2af8e2a98af26dc5214c5586621c02627c0bb10c624ca625c54f253d311e0e991ae98870cdc16a4c418aea215a61fc6350e09144e3208512987b14fc605c6ab251d2a16020803f0311284e0a58eb493870e4c8bc49b7817624ca4bbc0bb124a1ac449947698c8644aa00ec575237e1e149304017802e1da404889770ed2024400e834d136e04dc8bb9697073926de00b8769136e02424dec553135126de2a9897091bf151494740178ed2024400b8137069a0074b4b839d0dae04dc1a6854b09a61a9c3dc40178ed2024400b855311be25024d8d337065a461a46fc54b0aa259d44d240178ed2024400b801913621ac41f3834d003a010c022957f0aa627244db8531142626f4323859b246e57542cf89c3150a237a509c6b1139219042988043008a110cb59942d10ee284c4e14a858b862a149854abd8aa2154c4d249b18ed2024455e8553136226dc1e883770c7a59b440d92a321da270c63588de96ab14e40b28182957b0074abf4aa1a55a36fa509c6ad106e509c2d046b18d624bda431c2a719c11f4e19d87cc8f9f139c99847cd81f20a9cb55477d80aa0144316862105051da602880530a960d340d3475781ba5af22dac0dd05310eee06f845c86c30eec1b040a5818600ac01480a5014e16d4b18839c83ff45940ff92cc8e9b0334a6f46c98d92506a390d3532b5511ee31e944283eb2b1c2968ac28263187430a935b0ce901a6677805980da1bcc06780c91a7201a462b8c3d1a7e1afc62f8c49073e31541af85a700b231040988c4301e607d423d83952796517223dc39f18aa1254252849d18b631642b1837d8792055427a41f580d2033c02c8c4118ae032461e8d390d7e312469f8c5f073e31542d386a50afe1a4461f962918960b6c9c48c47057e0b9c55e41318de60e7c62a835f10c6064c61f8c5b094a533c4274059819e01a469c8c571a7e317c0648c3d0d7e31241cf8c550b4e04c4028947500b104c6379857d0afe010c0988a1280b301a406780c9187a310c02c8c4d0636065c62741318b0e311a02cc0590082471403480cf1a72032461e86bf1892315c69f8c5f073e31542d386f32c52311c2c3834f0afa15fc62780c106862a8202cc0cf00d2310c69c80c9187a1afc6248c571a7e317c1cf8c550b4e0144379857d0afe58a4623858700b2284c0cb91a7189e04c41a08b5480b301a40678d39019230f435f8c49188e06dc3798c571a7e317c61f80ed073e31542d3835f00b201b401e8093002a1c943e9876903320e540af854d18b501a669c80d7018a1bcc1b7857d0b0600fcaae81f518e25e2c680809b1ac20df465f8069238a3234160916086fb1bcc1b786250c2a11ec05b406981ae07d46548a0d01ae07d469c8c7100a200fc04d91a701d21afc68d806902420bac69a41f5819231ec0fa8051007e026c0b091a683eb014401f809b234e34e435f8d3f0b0615f4aae8059018a3454061825123ce0e7c0fa837d1a1507d607486f30c4a1a8c3528c9b0212327c6508ca52eca05ec0db835f03ea1494390877c873f15fc2c094fc86fb1bcc8f38587013634e4028803f234e1afc34c86a30d4a15f42bf8691238a06640998a9d073e0df46498c830eae322a1bec09b0d32031406186a50d221a8c54e86f30b0e0944028803f234e03a435f857d0afe1d34160837d1aca344c6af87578aa2169c605437d8de6161c028803f0136469c07486bf00d201b4062817f016e0f9c1be87cd0f9e1e0c3ab81110916347c6c781b703e90df6379837d06f6122c1af8d8e8e9b01a4035810f0e9a1d4c3b287772912075465c8d21001e15440af51e79a7234fc6de47218de600f42be857f036e161c390815d181534fe1e597969a2b026c06280c31a72026c028803f234e09ac50680e91a721afc03481211a2a0bac1738d3e9a2b34541728d108f031e040904d3981aa34e26c3c3a927ad35d6076915e9aa70ea48f54d49875a47aa69acd751a0709aca324cc18e9e31ce3b681ae8de7361caab8d872f2a1bca5e3c57d0b06077a219c2150afa160c0ef8432902f53ac39a46f39b0e35242be858118e6205c379946718bd) (q (ReplayFast.packedGroup 6 0x1144539441058a22e2483c717067a0d0cb59886f23b6005c48388b921d25a64ae0854b116605648834907923a14e4a544901802e228c49786b92dae24bc35c88810e565acc4809441060a2452464c3432669224e00b96d911911826020803f0a72062229ac043008a478a19bd18311ad0b1629a94a8802f460c4498609058a190c4a080170d6e1b0c36286c1066e273448a89a5120e276219bc609066e14b4985886f23b65a7a4a3c29f1881005e304864312820ccc00b8893058a50e42a58947139a2af42738d32928f1824a2083369283224c30483372e96238a00bc609066e005c4a3930d1281253614e8c409283251c00b8609066e0b1487496990d6e1b044af894d120225044ac8907868e241a4afd73f1b75251e00b8893128e257c48a8893058a0d1c36889cd0c120cdcb59886f21ba47e438a89d90d8656f4a0989a492bf0b844af4017810201fc03e8083002e15444afc6090c86224c19b8947122a14c43e7491d82ca592a483c4e72b7a1bc23ccc3770a621e62449c893008200fc5aa4893a3061824020803f069605940c0964b065614a448381a3112604dc321870710de4474473921b1239224e4de8892920f0594020803f03020cac2a5855b112718244d486430d8650e2304c893120e18244994925826e0bda304c2c518d623fc14f83370c120d1c49286950d5a56f45128a351ab627241ac84672bce0a143c49260924b0b1463588ff053e0cdc1a386d11a1a1bc42e1920f1476282c31c84e713920d643618467050a26c451285e3112e28d44b495cb07a651244f4490791260b1435588df067244cc48e489391265a2c19b89710aea249436280410086257c47f832d03a6349448384831d3d257e4928337058a010c02286ab0e1a471c32888f512be0cb40e983771f7925c616283750d621aac8e38a16925b03e4377492788d25a3a449d68b124a249c49282c50d561c3438786510b5e1ac41a08885110243ccab988ed11ae584c4494927ae1e23fa492c04100860b52487c7bd24824982483c8ff22fa5bbc87648978086011432785a28c931924b7148938a7e238a3e7c34125dd1e6698589d521d908de39782368dc701040218c428c130b14635832d11fd0cde30482c5066e31ac040807f00fa020c00b88d9133a43fc43b886f19fa43748fc898929f24eacb8a89808c13182419b82c518d62364040807f00fa020c00b86e313124eac2e193371036437438a86c312e21f3c4bc46e38c120b1419b8c6b11b2225c040807f00fa020c00b86d9006a2e8c8fc46098d62260226dc1e724710dd60228a250b3628ea19bc337058a01fc03e8043008a0204041890713021ac42cd86ad25b626744c785a10b4644f431a85c30c26186c8c188d921fe0ccc43b9551106e0cf49004337866e25e41ba84db133a49141958a8489b744d41624375866e25e429492ed0a8a267219bc86f21ba16bc48342c58c120b144db8c70858b182403f807d0102020c162801713290b1616283370c86182435c8251006a136c44983312d8621dc43a8cfd2482207c1ba84dd269a24043cc892d0b965a4ca1286e32702053cba84799808a5d3448a8535287d13761ba881f0d720a7c0e9926109ba33743ff879889b702ec3044305807e01141ef853d29090b1619b86090d7201144db897710ea207c26d890f13022494476830506660b14372490f936e25dc43a881f10ee20dc4e983370c86182435c80bb120e249c61685c30bc21b846df892d09aa0ad4487865f0ab210fc2b484430a862402616c4db066e0cc44bb886f223a26dc30480bb11aa0a7c1938159120e437435c8043008a16842cf86930c325bb42a5852728822452162c79f060a0a74a1082c50912350226dc97710ea207c43b8837136e0cdc32186090d72010c02282b301f2313c9e685a10c8e170c37186e1029e00d405d8907112624b426d97510cc1274e19b864313a622043958c5493a70cdc3218c55066e18244db86b910ea30b44e98c4f81762492616c875103e21dc41b917f066e18248e4833d23f226dc32186b90dc65564aad82e30856197c907892c93a715dc02180450b8617242cf85a10c8e03e4496898f11ea0ccc61649b7810201fc03e8083002e18244cac97710de4374b764977ad860cda4a9c63528711f4e32095668c1301fc03e808101061f4c30480172ad224ba3e9c331066d182619b86430c1224bc19886c528720cda304c3370c8600fc02283470c121c0443b886f19fa20dc86e91f9145e4eac10486d50b865bac47c9337143a599458787152b06197c33f861b0c5a10fc8df841d07a2258a304c32b06661f3447c43378c12290c19b8969189e23fc03f807d0102020c196829f136e005cb76888121e60c9c0ac8041007e060c2a18a0a8c130ce419b86090d62254c8ce86b1143a0ad44c046098c1225dc05d87d3120d25de4bb82b50c1125de2a28c588c13258c70288f903a60ce470288f9065a265403f8041008601140418fbd1d3e12242458fbf1f82151427e433798ae320c4bb83370c1203e4646460986ee010402180450c1223e219bcc8306ee274c0208043008a02ec19b88d50c13074c7d98ea106720af47de433786ee1ac401f80450102020c99683370c1224b42e595bf1c320904830497798ae274c35889771439323646f94a89907274c4ca8c718176241a4e9c9d30fa7) (ReplayFast.packedGroup 6 0x5a600b81688157005c05549bd802e51124dbc017286d26a600b935888e7005c23949a5802e4a2a3f1c0170fc5267600b926a932b005c934498f802e49324c4c0171a3121b600b886c9303005c9064979802e46b24bbc017234d21ae00b886a92e3005c8a24033802e00ca048c017012125a60a197a4926707c44994963843208947f4495f9c1a08fc7e2495986865d724a0d56d28062182499cafd23525842497c017079247f248ec14102412456207922c920f18fca0c49018c6e4faa450c04f11411f3e32187ce91ff033cab248f9865e2d4238cc6c30e3123d631e96408b270ad42c944dd888613723a6c0490e990da6310836891db0a44b0742138afe084a08ac55b0229239e31e9408808704f402148e381da51aa3abc2670ead2366064947a91af03e49f642d781f20b5a16ec0f905b90b6607c82d891ab055437a48d18a565032466c64b2b5d22fe36095ca835305940d448b98d725612459c03d273122b658286f2914f0d8ca6448a38c6e5862021c0eb021d001e1f995210e8a02c400380110085228606b8d52913f0fcc2e64897a1e643ba389c6ab0e25224e355807700ae014c03d868d0d263352446cdeb1f160fcc7c148639b76503c88d42db81f20b6a415d21f09bd205e0a681b480e7192c15192390afe187c903943b00e65c1c87d944a90231294a5d432988d21b141a0959b0d16505c44091a50e3a142c19447ff806e205a3f8c0c91ae91f360a380cf001245623cfce0b1c5a1b7c71247898c6618d45ad472d836e52242e381f68dc70ebc01e80d702961cd2358c0cf01ae3882306c5a9105610da304c2f726560bea2f5c6b90d8230422e6c0cf297916861d783b7212d167e01c80371b9914d641b87e108864b7226ec3d1086d120e10d82e7062e52d409343eb865a0a7c0e9863f10ee21d44378cfd24821e7c88e90ed04961ffcb3182c9064e0ecc11281470e750f661d8837886eb00ec9a243378286048a162c7bf234a1cbc43d85150c1a1c12161c017012208d437742b9802e02ac377428b82de067a12acf6b1c9610b47b4411f8cb253e4ad9949925b5043632385f32a51020617d884d05f901f61728d8480e7192c32a844f0bd619ca021c03d07e60ebc96040418e5a4cd201fc63704aa0e149918846806b55cc0e9911d248d007680a8e0104863eb200dc63f0039005e08680352306005c01f801b0082074c145403f850e23d200bc035003601f400b8081053200fc0218fad1c02090c039407f9d5e0afc809404180fa005c04082990d62010c50b88ed050e3eb4020807386724052020c041007e090c1608dd0808b0d0cb0a401b8036011401a801700fa010c04082991f59006e00d803514760a1c0864045803600d451d810d050e006c0208043242a01fc00d80351476005c03e803f008a020431c81d30532289480d8e011a6e1ab40398897109225a41f690e280ff006c086803f14861ae403f8e010486047c04188fe80ff01f401a801701020a62039c043008a57542d086312b2d00d6086801b058600d408f88ff05720b0c00d8035023e23fc32d8043008a0dd40e980731f9a192c4b48377133900d603f8034858700d401f807f058608fc19c8e0c858700d4145c07f00860ce47e2407f807e010c93b4035806a0cb401a832b00fe4cb4a1988f9021a00fc02183430176384c1a488d480ff00d4195801b0082010c03f82d511fd01fe1968035821a196c00d828b00fe23fc01a8375057320445214083853e1fc201ac01b00fe0a2c47f889f008200fc01a804303a649843c4881521da4cdc1d98ea71bea3eec7a98147045206c203fc28b00fe0104021804501061ac419c94331ad63f1475e90630572074c46c83770912235c836919d09f90ae64768a1d13020afc15c86b90912120c9b6428ba65a047e00d88632ad224ca086c10d0036005c37188d0821b005c45680171142005c00d88d10d6222fc021804503a63f341bb927f114d03c6197910a80370cdc17082c501e218d400b80352db2223445683312d8645cc43b8875067a33f492088370f3e207c43188a1053e0f64144828b003622fc26e81d3266e1734161810d0591006e00b88ad066e0b1400d8043008a193c44b96470b3e23342e1811f1b7e22ca1ecc0170086011433092610b86586c45f4337adb2005c2e088a2858b03c432d8017066e229c45696b310de437416288a107b20cf400b807d0102296a1ecc017115a5acc437911d2ae50cde1ec80f10c6a0d0cabc8337230603c446a965f11b10f660788635008200fc1ec88630686442cabc832b11b2239c30481812e82238a1ecc0f10c6a0d0c8b9957906561f3446b42c5802e16bc1624305866619042ba81d307b243b41f5930b10ee4904182884287d70fac1fc975f0c210f6619986411036209440a91bf0f1a21d412783ef26150c161f6824e858b218c45142a38caa4612078c0f1002e5b6445640f18dfa005c2e08893058a01cc32580f12db2229a078c2c5008a166c00b80f12db222fa078d6b310ea1fcc2988041008a0a8c1bb83d90f320744766903f0b864f6437a80f12cc10b164808863002e22e416286b90d82233447c8a2f060a258cb59886f223a2322182c64b0a6a2874ba6830513c522e644090f30e565acc45c8863002e229c46488d69173220439583310e0652a429491f2858b240448396d7002e)))) (q (q (ReplayFast.packedGroup 6 0x1942ef88c70f9220643b7880509260bac0d9834b1ef9000612682c907261b048d0888522fe16a42e18005000201840338065006e196c2cd86471aa2177c86c88311c3a1d1ca3280bd1ce50ba617484ae8927018c03384af095a119c2714403868a24ca163c49f11321b0420184f109de0b1c4dd85f3021a124c33e88dd03b621b2163c49f0d82100c4b79441134613bc27884d511321ab41638d0d0b8614fc8e491f9067a152c1ac89a52a1a44a2163c90d0c6a1b04a2089a3007a00e42d7888511061f643f982c7092224fc232971c8a7f18d44428881106e1cac330833f050a49d2201c49f0d82100c99d86f5121a170c2f989bb0c6a16bc442917f106e16a432f84252c09100e24f86c111ba124c4dd934f0805124eaa285f30c8e24346a886430666162c4584403893e124c368890d080616ba24fc4e70d9e124e35686f0880718d44428881106e1cac32f86ff087e52c2126c2c9049a100a18ec31d232648ea201c9930d82270429b8a4108061fbc3f990dd10ea5acc4b0942308622782201c9c1063a2784a1189610c8214c494188770fb230b2126c2c90a6e5bec520400585920014126863d0a6e290460888230fb60b1c4c943ff8d9e5802126c005059209341ff863d1822208c3ed8403185a14a4298896f12ea139c367917b0aaa50a4aaa856687ff18f460888230fee1f6c40d8827059200dc01e849307a230b4b0b886707fe14a42e1843f0ae213c427788950cfa2632201c037007a0f4c2978402892700f401c853109250b1e2988c2c849b1b0429b82c7126218f401d803d0b22208c3fb849f049a266a24fc99b0c7a00f401d8591006e239c4f385571036209c37a85c32ab20e3441187f721ba00f401c834110a61c744e38499093e1242163c5370076266c9a1881b1046209c3fb824d0dea170c36886f10d2a16ac0f3907e849b00f401c84d509ce124423389c6800b0b2429b8541049a259c2c6825125f228e436086330a7e206c41288270f4a46ac163858f12620d1c002458f8b1a4be451c85c50c6614fc40d88272ab21b0486e8cfd0aee0d0438e858f11fa4c841c989c68b1f0e3414e883d093e271c2738852858f14dc2c692f9147218cc29f881b104e1564b0b89c6800b079c002806300ca00ec01c82e1275a07cc9bf88fd0ef60a6c3d68317058d1636467858d0a96163c51c86330a7e206c86e86dc8b1f233c2c6854b113a15644e387130b1e219a389d18b11061b722c6c8cf007616344e384e70e2624c440e8a3908a215ba389c13724ad1636467858d13ce153c1a18713069224cc4984713806e00f4708907d082a103c2b646dd868649722c6d423138e155c2c683432c21163e2e189b68b1b220c3f9888519fa00ec01e803924f2266c34984650d36124496f858e849b00f401c863b1822208c3fb824d0b1a1b7418e871309aa139c248846508ce5c744d147138c76304441187f70a860c7440d8827257a161416487130dea180c11787a3118e22dca11961711611e8e37a85c3249e1e8c49589132846585c48647a38da244e4378471388a215c236ec63b1822150c412878d0b0a22ac36e8beb13191b7644a88cd0ca3114405a929b131213c427785fd0cf9163631d8c1110461fdc2c68939063a14e44a2458d8c76304441187f7007a00e449c831d128a155c2b584d509221194b03431d8a5a313a126c63b1822205443a82c9049a0c742c692cf12b9163631d8c11102a212c40d85c50ca1093631d8c11102a21d4412878d10360b2497c858d0b8a093438989dd0f461b7488b47a3865655d2389d2f921ba508c8d089ba8dbb14b44c6424d806e00ec142824c8b1b4be431d8c11102a212c40d90dd13aa0cac36e889b23f2152c2c6828f0522262469946dd8656194633082850b1b43748e4833d06ad151e01d8039065e454a2a0c2c90a6e290431d8c11104a1e3429b8a41006e00ec198824e8a6f00dc01d803d226a4e1c50d853712c215044a7919d11ee0cac876863f2ebe209229bd135270e286c01c858d13c214dc99288f72e225df450185468b1b4e1c50d80370076239c4c94547853e208229fc03b007a17142c642c9988628cc16489d70a7e0ce4b798a29007a27cc5088c0b145a4fcc40a884b1036437431985cb0b3219841a182852aea230a164cc4314660b244c3852b13ee4a344ab42c9930e315447887a3142215d46218a330fae255c2a38651053e00ec01e803908d2587c3fa87ef0ff233f43b987a50b1e0b24163832b0dba1c4c51647a3988628cc3eb89570a8e3154478829f007600e42db832b130e11a4b0f87a305911f5e01b803d07a6191420187d70fe6315cb0f898698af11a44c34c55988628cc19d8e0512ae00dc01d91371422239c4c34c4f88d2587a3d0c2c90f42093a621c3310c8600dc01d935d188321dc920824e93ab18ec92289d5182130b601b803d2b9d304601d803d0b212fae01b803b17d52f66173962496ab1d4c0214131857a4f6200bc01702612d4600b9776960b005c69e4aed802e471255ec01724212a1600b91f694b7005c9ad4a43802e2bb251dc01717b119f600b867c946b005cb5b4a2f802e5532512c0171b410bb600b82ec855f005c1574a1d802e564250bc0172b4d282e00b910093d3005c8f249e3802e563a155c0170555276600b958a93a7005cac949cd802e489a4e4c0172a11) (q (ReplayFast.packedGroup 6 0x4ed212ec3af04b92fae30a862508390b3e07c82cf0d512ee62d382c8966f013c0268f56957b2af4806821f1f6d2af611082251f51290e5218abd044e08647f64abd94863f8c10e90109487086c11482251fc928ce7f78219202528c60de9162945b4e9c05b4a2982965afa511c1531475286e1149644942308b410549f7a9522f124f9d0d72afe4b34018944e93cf41c44d8400f84a6003a4f0c141090527764ee89e11c520fc470d49e187e60fd485349dda13e38841fc90c293af398c216901e93a34b2c217842b1ce5271e71b842d1da5257e11082251f59001e1d78006803b007493b895e92f304b40ab493389de24ca1b6c05126f6026c4bc836d0065270623592a92ca926ee27391bc90e721cc436829506b126be296932722ea4a724d1c86f223a16ec05d8c21049e04ba4c9cc21049e52a45e0498d82861274270498780a22af24bfc1bf03b90cde07983b517360ad419b4975829205340a78e8e92df038c1e194c292c305349e7495d81ca19c44abc3cb08b9099e1339270929f165c8a4494581d6517249fc08b275124e67e39033057e3b0a499c4f1134a1bb2495c39310aa1fec8bc49238a9e36ea486cf7f07f237a2482c6c50d821b0c59b48f785422ac2478c0dd012123ae75c8e9d1d163aac2a38e8691ab165ca0348278fea209c46a82bf1dae0fd476d48d5a0a20fd482548279fae0fd47ed47f59bb2382415f8df2849f0ce412747bf81ba0d62318c05300aa0bda211c5c31a190ca602a822f0121093e61e8423226e093c89a8c00849f108c194882711aa1aac386863103a60cb4ab980350f7a1b3467e924121da4d0c12783ed183e2ee237fd077280e3f12211c8d5065255cc3df872f0f7a209c355870f0a5244dc37f88df07a65a7c5e0885f17890ca621183290d561c3c2a28aea8653108c355870f0dfe0ca42a28afa8653209c21191370d560ca446f8af68653108c355832911be2b5a194c57508461aac38686310e1e14a423483772c261fd424684d52662151455c82a10651230ea0386f4904f1aac46f86ab2502108c46a88c3159107060e081e28dbb06441ab44b395d6153c57144238d561c3430d86190c2644dc38786ff0a8a235c25982d726524fdc16a82a9261e4abc9248171023205ec27a835b04fe08d49148423145e25c406e80ac89671aac3878545226e1bfc47582d902320d6c25992490dea1b3c36e84f48c0708a40a589b2896744dc35588eb104e00c41ad82312292235c61e870d0c2a184c37f86f90c064f841e684790966108a301d13706b608c437f93150c061b7636e88e691d71a7415491892491239e044808f053123767948f390cba3d0a46ac33d06a9233e01e803b006e37ba463c34306822962461d6732c222dd436786ff171e18e43559573223a4a9cb7c8b8a916f4d3cbad48b19ece3d1c15f8e9091570684b1b80c2913b023c04584f491373b1c15f903691330cbcab44897a8ca067a44ac2a903bd21ce37a867106b120d61a1832490630f8c5214827a8c2077a412d5c31109208e19a9296904358cc518458f8b1e39521b3c3c706ce0e1a080c5250202046a40ec0ed2db9206e05e82d70552082a40cc0eb28d520060a183ab093a137a0d9c2e5036631dc48e4337828613844008336900b034ca5e47dd8aee0e4c3ee47f9865e225a3fbc0f302bd1e062be86ad0d5102f615382d6801f08643bf874b017a003400787808fb70554a6047d785ca049a3d2c0f30936048a3d1c0c724425c023cec3430e391e1e11882d68e271ab43774705877a541237fc33928651b761a583548c67053ca4745ed891e042c16c41d983b256822e2c22b2c5516ae87582ae813f027c05b4591840217b4b4a458f8f1626022c6c3cb08c503061a6813721ae082432c933907320abc06096d28b170a1c330456787ba0db22aac02d03b9151e173948a8a8300dc01d803d00723a946e784151d4114fe19788e48a6f0004195853f006e00ec32185368a7f0ce4504453798821c12271c3d3236513767f08fd30b4e3e8224fc0e308b90ffe1e1845c8703467c383424d8a8a1922002c86723524682000c24d059214dc00280011446127c4e3838109aa266c23383ff0b8612461c9855310e50ffe4cd846709aa1ab401e80391a1a24c41ff87ef0921124e070829887ff43741a096108703093416485370002001451186f5093e271c35680370076170c37886d11262219c2018829119e1e1c376834b050a0d541958248863b03fcad442e98d9e1bc2163c5430ad9019e36886f10d2a1bd472a878b015615ba000c24d000a0b2400080670aa615444d785d313a1019e17482c712461b0441a888312fe1b0403386c123164d3c2d442e9858e248c3608577071a0e4c4d784e726420ffc47589d1053a15444bf8469256648ea163c97f05d20b1c1c68393135e139c1ff831d13a10ba62a98551135e56044e842c792fe1b0403386f52676170c47585a910521e742a34067807a00e426a84e7135e119c8bc931b0921000616486c1049a1ab416383930aa64684442917f0b52170c6868001120a119c94440018592093416383930d824684442917f0b52170c44187fd0fc2154ca6e849f0d5a001401b80390806000403384dd05d224e444a864f07024d448878e1d1da6103c46a90b10cba407c4d288aa85d31ff423382e92cb5019e030806300ce) (ReplayFast.packedGroup 6 0x3d5ca6842cda2de12d407c82d1059a314c3544c63a7c20b3418e46f998d632d46ac8d3b0282318a19dc3c90df2055427e86cf0676555c210500d8d5a17e43774fed92fa283c29689ce9fcb4b94a6284d29dbf29640c14e1f833e12ec0d24a5994b206441ac4def9dbe387c82c4c6398c633c46f78c7c94b305cc7f58a589faf164c0974a5982de12547eb81a714b23f92241d0551e2a120c8024feb831a0d627f4d3c920553f9677e8e011d5e3d944a28c7711fd3f8e80b8efd05ca404a7a1cefd09ee3aba007c00f1e863f767f38efd0906404a7a1ca551e853f5e0ca83589f93037caa94dd19baa374252ac2871f9229527eac3ad23d93f36143970094b30ce41a5834914b11fde04c87f69df30b941718ef89f932a2c2968a9e94ab55a452a4a59850e2a7c2e08a589f8f408c7948f651d5e03b406b915e9f870f3437484f89f83408c713c42b203d387e15f8fde9c2f43149d9902a9bb33764a718e349c0b385c8608e2707e642925ccce0525a52e565ca8b98921b15442a98be6911b24344464e039c060fd41fc903a9c2f3f0470b83f11c3d3f061fa83f921353efe309861b04f5379ea4c92d305f124366f3890c9f7b18e412493ef0cc13ee60a5813f1dfd360e1188d829d6f051475b4fb784625264969907e9f674f943314d83912a07925cccd8317310eee1e483ba9ceb39d485643ff881e0ffa389c7130dd60cd418e4713925a1c4cad4802f070d27464e892d925953eae110821b1f413ea61eb8c1299ab56dc9cf871298d731ac66a4fa78aca11627a1cf431e293e8e1d983ad21313e2e0a2814b1d7139d621a8e749f070f2420d4de787ea0fc46f34f7f8de647b46e683a71b15372606480cf1b912f5680b8efd1fce2f547574f6b82e60d52007cf651ca63dcc778800f1eb938563898f6a8b4316848f68e9f1c293dce7ba8ef105ce3d727b5c41b070e24b401795a88e8706ac3a185cc99bb33748164b37966e37b201ac0351841267634886a50d4626727b4d72f18cd3d7e8a6810898d703546354f57827e052c7804f519e323bf432e8f0e99bb3f9c2d3901e993f337464f4f478e22316408d4f0b8a923c2a387c70f26ca3d1a387cf8f1e723b646708d748d571aac3874f4b81c20b0a639d21d18e53d1e46e8ecb1aea3d167578ee10cba3b627a1c13f1c5237bc73e4f0b99323bde77b90c286771aac19d831c9def40a432e90d29de740a4757848b20353b568f7815e9cbb093c2a44e3f9faa38fc76a45559cba08cc2aa4ee99c8a37bc6f14edb81ba0b0a76bd465030517c62f880909d97450c7b242cb85964b4a750c1411d413b1eaab8ea49d6b3a940bd8bea9d5b012c7854c8d834a068c061815319193a9630a86250831108630a86250841225616c889505a9042635286a30211246e07d891a9d430b9c0074c71809631c274fc5a11c9647b274ac3c52b590216044808509f13a3e0a98c4e9be70ecc81d4dd19ba237cc7d1822320213a1611a88f09d07052c8b440ef90aa03ba5cac5cb0b922e526a4cd151a9139861df83a09137226c7e44e5d83820ac43c04e4d828a47b2725c3b3075a424a724c14502963aca71fc2bf2091388e7118e949c7b3ab480582bf1f4d38ee31a942b067d38e6b9595c5185d388e7b582bf1e9538660a594549bd3013c02680491cb9374e01c803d006e374a692cd251bd1385685783a7213931c60278c709a93352474181411d1d37466f98dd09a4b03546924de99a4a03640688de89b9f00e401d80371b9d37066e0822104523f724d1cc2115ee2d2c4d190fe92ef0b941758fea821304244bb4e138b0248ba708c3c9278132c606b804b027e537c6584dc38096370a2d0c0d7035a1dbc3b88739114216826e6c03d01ae37326e2c04b1b89337606a8cdc9c0b01e41574c9f993e337268ac1451a2937f609f943d0355327e06c8c9e9be7089c10f82251baa3ee26f7c095050e5db26e8cdd51ba107060e081e30b061aa26eac21528a6290a6e8c22104523eaa6e6c3af23d91d5611082bf0ea93716027804d1ded370e02680491c7536fe6df8f7304463d126e0cfb70446414a6dfc22104523d426adc04b1ab5368602a822d012135ce0248e3e9acb407c24a92cc9047208c34e930e9abf063c7944d5b809238e2621c2291885284e4ba8a129aa7034c06b8dec99c3035c6704d49828e051409e8ee89a83035c81148f180a223c269ecf291c02227c80d4b379eea3e1c59b8f1d1f1e051c12e4bd585d62f5269cd02b09363bf218ac2e7062934d669a90c7075a42c269ac3b7075242f2699c23105a9349669280cf01ae37f2692cde501a63d7a66accd51c92031c6f24d219a42349406980cd1b8134966f480c71c99348606780d70192371268cc6d112591e8e09f87a29a2b052c09f8e849a27014406d809099c3032473b4cdda6ce4d947304cd5819e03246e14cbf8c6a5dea65cc9050e3918a67318f651d5e1fc479446178c2e18a420f4755828e1d5418c4c9f81963932646c0270271320e0a294ac98e3012471e4c6b819603446e04c59804e02da092c0eb024925a6025896898af0ee48594c55809e3522627c1030271310e1dc945e8f971db4a9b473b8e9e1b8a1bcc14501421cec3a9800b0f960de2620c0cf29ad30f602580390e5230b63ac84f5092a213a60fc3bf097e054c27d4c1186820d0c52b4c0b87e2))) (q (ReplayFast.packedGroup 6 0xcec09984b8807f00fca7144b980160d3c6978e1f02ca05dc64c8e7d216e10b4861433b80160cec32d875709720efc275800b069e130425d82f71fad1306005834f231a3f5a25cc00b069e0cec32d87570f7e014425c819303165a0c17b86168973002c099834f06760cd426084bb0972196c0058757069e0bdc028861328ca185e4d284ed1fad184e00583e70c2605540be8e851c2a13f2309c65b0eae12546a486131aa623ac3a194fb0ed61db43ac921d1009184e7c78ddd0d6206aa260c7bf00a2068c2608153026e269474288f1018608c401584fd201a56dc463862b134517e635891ec8aab1884309967e8677155425b84bb07ce002c1a78133092a0a2c0cf8d4902e6348419d81ab258d167e31a919b187d15562aa800b069e069a2aac133051312fc4e841338cb65cdc00540e780a604cc0cb8994801f11242a4400b801e05dc005407f825e0ad45b3400b801e05fc005807f01ce0f340078c870512156c2aa859e851301fc1ac834b239a039c00781a10512167c8ad83e50185167e19c85488513002c03f83cd01ce321c2aa40e780165a7403fc00f02fe003c0bb807f059a003c03f817d0512167c3e584bf00a6002c27683cd0cb63e9c0738329012208542fc9405166e3a72144c07f059a0a22223d0411d9e0afc7e742898f9601fc25f800f02fa12ec029800b09da0f3432d8fa701ce0ca40488de9042a17e411994051f16373c6358617088e0a223e5c07f097e12ec68a87cb1a2a01fc25f800f02fa12ec63583e713a2102c144cf8b1fd20a246e9805b035647b43b6921d18ee0e9c73788dd1c353456166807e98ef3cdca5e8e1c983f4574700407f801e05dc03f49f198ee251246ec76b0e8e3f323e2c233059515561f38d49092a15547b28ded01a21d0a2aac5551dfa1be670097911e51155606a86f90aaa06aa37cc0d51d0e3b9c6ef87c5297915563b58759109e048c6a080f31b9501fe03f800a86771dac3b68759243a0ceca718d411c810cee6ed884f1bbd01fe007817d1a9205fc32d84951caa0cd403f845911ba110c4f8407f9a921bac27686cf0db212541f389f1067631ac37c81a10e8606ac258876d0aaa487403f8ee90b9a52ec6ef433b9a920f3406f8987065208cc19d8fdd01aa23ac0d5876b0eda1d6490e884f1dce52f46ef49f19a4a23743a181ab0ed61db43ac921d100a3a1c6a08dda900b213c77388051bbd23766928f0f1f1e52ec79c47439d3a37b478e89f11de10cee74e8f751de23d4c7b982bf2c49002e0058d59001e05fc19d800b183e003c25d817d1c2e3454765433b801e05fc00781771a4a2372005c743097612fc005833b0f973e647c484351ca50cee19d8eca8017196c69a84590cb613ac0078d351b4e1d0c25f84bb00163f247f4400b82fa102c6e984bf00163b8485e90ab028a013c1d38289290d1f1690e87ca8017102c0be83e702ee374c7c58227097e3e8c06a84ed29aa3e8c79b8e1d213217343ff8745009a002c02d87c51ffa261cb13822b1fa534d63a184bb1c2e12fc007817d02fe345669a8f45028a00e46928de51a2a3f026f2d0c7085642f268ac2270cba53548584c3d8b9e0dea3a1c00f02ee003c0be84ed09d612543a18ef10cb63b2c6d38c3d1bca3c6c746884f0eb648747448e4b297930f678e8ded01a2167c6f68e9d1f36213c09e82270eb61d7c61e8c55243a0ecc7c494bd2a1e3e1a3a1c65b1a2a1d0c744c0c52aa51d0e007817d0cb613ac68a8da70e8535063b5876d0eb248749c981229a2b237406a8d408e8712543a18ddf2976378a3a1c743092a52ec09f81ab0ed61d644278e8a8e87196c7738d150e86392e1f3845891bb3b2c24a88dd29763d426f0c0f3297127c642789f1297937763b5876d0eb248746ee85cd1dc6213c7444ddd9bc23774714c0f328b91c2e3858e1198a636ca223c44723d9356632d958898a72a1464c400781a6001a5ccc2a71731284e0a28a12931b0eac4c645378db214da3d2c14d0f491f5e09f87d68b1718e42c54a59842e4e3a52ac3b71c95049609e8124945f4b2498341138072044a4f4c34d13d11cb610e872c8fff033c3ff470f8da628ba222cde3047e3c8203fcfad00fe3d0a19dc65b1f910b360cb8358801f003c0bc833b0e1e111452c9151092a0cac166835906960d2452a8c52859b3e5c76e8f411dee0b347c580ed2a8206ac0a9876b2ca63c52629d4a91f8d11160078c531c22327c6ac8f9700b6430c76e905520523e2c01c8225088a47b26acca591c22387c1a58e550e1e454427684eb001e02bc1958c991fda02d40488215193e016c6ac8a551f1606ac8118d3720263abc004803926063ef2708c4eb001e196c9e04d5994aa3d92631c04f009239c2387c00f02f2003c3878c538dda5192387d2bf049e296432d95f72b1252a438746179db236748268fd9001253ea19dc00f0cb63842166c0d501ae4082007c61714b2454419c8c991b66185c52c9151067232640078f971a4a3c2c76f81552a821b3c1e682cd1f720cec7f281ad0eda48747148f4113ba52f219dc1552a821b3c2588db506751c4e19a916e8d53013c7564617801e3b7c0aa841b0c2e0f149e184fd0d9e1c4a19dc6eb18c5003e32d84590cb63f2476f849514b2454419d83c9066a56a40168359069645bc72a865b2762082c0ee815509fa1b641958c6b001e) (q (ReplayFast.packedGroup 6 0x2eaa1b4c0352de6093c2db89f6822f2b8c2018af8806b00d4674887b022d06e60d281a10692246a01acddd006a41d208bc187030a3774aa595491796246a01ac87b030a37746a882b3006a1b6408b8f95219241440a681af0ed61dbc3ac87b128ee0c64170821b0452246c80190cf220632b208bcddd10f6061c6a880351baa06e40c28117193202cc1988bf3181230ac3618d590636142438e88852e26217c2bb8c2126f2178c50541b98a461484aa58b8f07ca06e49f480b722920da4b1d49eb8fd25d6243dc16519d2377483a815910f627ac0b281631ab300d446b83311b3604646ac8b5306924ca4b278357275a45240de80ab05d935661508d589b374ccc6cd49eb90f60acc0b28ddd193241bc7ca90c9006a053436c9051035e1dbc3d8831928ee086c112822904420b848019027219e3f6c8a093fb13d60a442f78da09bab208c37a835b192b04642fd898090f705940ac8d511baa12cc14f8327234a21ec87f8c949bab35446ee907493ef04bc15a8fd713ee551c5e083490b965bb444288372d892f2e0c383491baa2f2a6eec55d1a6a37747eb818706b653fc292910907ca57326eec55d069234d40c38bcb07be37561f295cd06a12f2e0c2852517964c440804dcbade202f26cec341140d35661a08d589b37216c5a94d5998121c645f94d51865a0cc457f4035866200d269ac1650ab934be14f8732882f105c83c4d25857a177268ac229275d33ce06482bd2c4132b679f90c91e26310c85a4c778d2e1a8417d4c5f8cde25f2621c0f329290da63668368987f1b443044c3581f24ffa601c14f1885300647393c483af075c16b4b8f85ae4fdc35388310a492e2e5eb8ba1268630ba59bc67106b52a5e5d380bb1645117e22f85169517119c361857505424ad24ffc1650a49268e08d87e2934302348ee41bf837e08c498f497d81c6027a405c3d71016351a240c5fb0901059e2fd816691f71864310867891eb1bcc1b78d0b1a525934bb094888d671b4c35948eb81762d3a46ec551167d201630e86152f3a19ca3ecd4a9006a551c8858a768f973c3478c85a71df51efe32187328f3739041298efa8e930ea41d790948e871d0c7b080d11bd51d0e06a80cf1bfd1abe6ea8dc088a71abc60c442782aa59ea11bc3c92a0907f61e28f8283831bcc1d983a71b2504ce09b81fd05ed039e05d8b52806b52a45e440178dae5a42005c24f0015003e1ee89870cf1002e01a8625026613ac36784ed006a1a4430a86252786002c0079643092a005c25d806901ce326468f8ce3195a37f41738d4c81cf4f0c210882f038205e40b98109046e0d3c6d1401789d600d49e1861d0d46185427686cf18621d2458280170cf2109c6c8839f06b2039c269400f8a92003c229823711f61bba0e0c0b5084104ce2ad8132801700d4367800b0afa1a8c34f8691066a4cfc0e08d0a806b093c3cd803509da13ac005855b0e9256943a18c2a8f37093c3cd803509da13ac3df897d13011efe19587bf141e18fc4e747bf8f3600d427684eb13011e6e005824f180a2f14195863f18551d261a795a313011d0e19a96cb13fe0cac4d28a9b06861da2358c3cf0a1d16ae85b93e32009164e2d582fa88931b0495a91f882cf192c2f98a5b08a602d40b344278c96114c05a93170cf10e1e88b863b2cce21da1b3c2a1053e2ada165d0f50f3900d619a824f0d9e13ac16585930cf65ca42e186eb06ce0d6419e8035070e2b5cbad8bc0870f0cd41958643084e14c461a88f915ed00d65c98aff0c8a00d21b3d7290c3e19ec19a864b0cf218842248367070e39547094593849e002c2c98bc518562e3c29887cf1caa2d3a2c9c24f001630ac0058643178a0cac49d96f718090b2e2c984590d62187c21f83350d9e13ac22d808705961d0c56b830596ce0c145e04743866a0cac2138531253a21dc43787d9223a1d0c47a8af68e8714c43e7879911922d2c9298a96884f2b245c5829f03a61e6c88e85bb11922c6c9298a6a87d721dc1f584268d63164c98e859308b2187c36784eb010e0b2c19a824f15fe2e4c5e48c2107a219141bb85752bc643b2315c6452ae643c48d2867f24cd0b2e08686ad0b360b2c973459389da1b3c275859308a65bdc11b44818be6544452d42378c96481c19a832b046e18ac6a886b11516273c5da8c0315d60d0c46480910c8615dc360829f11f21ef43dd900d19fa215c600848121d91ac6321893b178629dc36085512cd20d0c442871c8c7f190c49d462b8be6296c4fa897d139e18fc49d4237a40e093c11b8d5115fe30245e48c27153e0f5c14f84690d820d0c89288be846f17cc52d8fed144e26844f6969f07ae08da2c9d6f70b25185e1a08b448c270d045b0459380160cd41ac833d0b26190c6028afb178a14b447c4593849e30aa260c343155912e614f90e0896b1bcc1b78cf319d6366c62f94db1965120e7108d9d1f1e3b6482687cd1fb1002e19c800a82cf059c20f43e1a9c61d24b8043dd80a23b6a19dc3e10185059e1ee95f8826711bcb56400b801604cc19d84b926f6196c3ab81670976064c2ad854919323c547cb90551e824014358854682cf0cec25c800b069e4fd419a865b0eae1254ad4816703460bdc6a4817702ca32642c9848282cf002c1a793f5066a56a49bd87bf00a212d40a981370316060c2a48167018626942758fd68973) (ReplayFast.packedGroup 6 0x3c8c2458a4a9817016446d86f3007a47b40da83a70eda322c3a7848b2ac126764ce825d0ada187430a86792dbe002cbc795e50afe1604b92979319ea036462d8359032a1bcc01e819b1a923dfc66d8c7f196e302c66c4c5b8ae6338c6a68c911a0a390c02c8009036909760be825c8017139c005469f91b647b212ec6990d221bbcb6f825d0aca002cbc7817f02ee0f242b286250d4615cc34f8c6d2d5a33a46838ce71a9e324c3e68c5a98db159411b853d0ab9097612e899d8d321a4437748db828a052c642425dadbe236c0bb825c91b718742be86150afe58a411986792b610976b6f825d0afe160446d800b2e4a260e35f873a8d3f1a6434f84f5250a054c4ce473b8de633bc6cf8d0b192e33146ab82210e76524246dc25d2dbe0f3434c869109e2157c1ee8d9f1b7210bc63d425dadbe0f3430e86150cf233d44c1825d001613d212ed77f2dbe15fc2c084e72e4a5e4c0bf86f3007a33bc6cf8c97198a31840a2825c8d7f31b435f97928433086c10c8d2c8227337c63f8cb719ae236c089500380b2333c0688c449fbb01648f64c8f890a122c64740d980b2336c06c8cce936b1bcc2be894312e60ddc4da427b8c3a189ca73819704f536366c686f298cf336c66c842d18cd358e379803d0e6a47b490e8cdb196e534c6224ccd8ab2246a10bccc9042e333268dcd0b042e34a267bccd3029a358a67acd1b19ea087c67b4d4b9fba352c66f4c6d809e01246364d998de60ebc1d88d989fef12146374fe9a8d251c266bc6f306de335a7f0ccc919a6090c6224fdd829e05346684d1b99ea34b2650c04d00963282680cd1b042e34027edc07b00ea118a7e7c12f056a5e7a6e5c5a7137107666e5864701f2372c05e915705ee1b540ec49f5825e27d42e389f89f9b01ec03c873e94b3333464e80690de600f4a2d87370f065d8c52c4ca3994633440a08c9c994704fc0a58ca29f8f199cb9e4fc18282052c7784f9f81f21a7415393dc995b08a410d82211f3d147637d851c946732b45194fbd877a3eba044c08929193ee620884589f5f10446c84d8d874e0ec46c64fa780620e0a7d1c6d705f93e0e8a7839c9f0325fc8c781e49ee31ae4a0a86e49edf04b40cf4f6d876e0ebc8554f69844208a47f04f63807200f47664f61a0b63b8415f8fe09eb7035ca6f4f2d90a625c437a4f27a382593458040c79b92031c6f64f239ed2333a51ac29514693bfe27392569df3002c92b4a3580a628d45124eb791823ada772c56b1fad3ade33c867b0caa57ea74cc22904463eba106c5b3041925de4bb8ef91dfd390e721814b1d6d390e7b781471d3137ae6f58f2c96bb1ae43628b5c9be70edc6f949a98996015c4d44deb9dca390c7938deb1e452d763608b5c9eb30e9c1d590a09ea352647274e759ea239d2776cf4315e5393e7278f591dda3dbc6f58f609ea310ac2178e709ddf037c8a34e97826e0d240d34593826e1b5c2c94e519dde3d8c7b88f5b1bd63942509c3b5075e3e024baca1312ea3a5a7a6c6d71e990cee19d841c9d2f3db40a3814b1d2d17c627684eb012117be2f785f09e9b04dc9ab87b894bf02ec52f4e65809e01247324ddd8aba3772657c55d195d270e36389c29e8702ec55b41bb8e5e06ea7a0cf1b2eb53cfe1a190f90641375e15f8dd688bf11ac22f4909a32e46823d3c5510aa62f921a2c55112110bbe0f883450aee0a743618f3f10aa52843d384a505dd3b6e3618eda929b1b2c4a6483f87ae3d043408685107d3d061eb91e12d1e30a44074f3f868a0a749849708883f1144325841e9db71b1476d4f37966202ec5f34f1b867a279a789cbbd01762c92191c3232c2111262bb84489e174ae4b0e4f078d860b2a77bc5752e9d3ba6361854f2d513b8e2c48bfe9dbf38e4ae34c4f834e313c0d24edb8d722cea765c4671d953036b9c8c0c8d0f1a1c878458f8b1e39541a484f109de18c44c04ecf958202ec589437386e62f72765c29f26dd298e53180bb155d1e563ca96ec9a630d0c6984ead8aee18d42e486bb067e21dc8bf88370b52197c212884281df0a7c0774ea196f602ec58b4e8d8aae4baa744c467128d0e1e2ba838688db15e423688569c971a74378483987ae145e41c85169c4b0f5c8c096548efb17cc37a43e587ca0f8c3be80329c4341b4781849b20e914d632c86370a6918361c9860c9c3f170c0024e1d853e20e22c7c6d106921bc437a86310d2a17ec2c74e178cae0a4ca594baba3422eaa65fc5c9197d1b8631a833f287221dc43a917f103e1b8270ac34323a220d2370c5c92ab212643704dff88ce4e823f5c6cb0542215a2efc3b70bbe1fac22542cb86860b2c8774401815e1002698d61121ea20d2657cce920e931d681a8dff1e0d164ead185928427353c63a8d31195e37ac1094e13918e423a6ffc2e71fed37ae0658ea09bcb186431086729bbb33a48374dd581f20b646cdc69d0ddd3566349869b0ddd21ee20188bc85cb3c447c98f3d2112413c172887a995b086c1128fe6818f37240638e5297d71bcc1b78bea98bf3dbc74c82bf1e9917de2fb85f50121258e10f822512c652647da4c3587864b92610c6d118692f2e36886f10d2a0bf212fc3c70651070e0e1825f0475052607286710b19043e0a4810e95c75734014953c93ef19a462f487b9e225dcc712436981c2027a01ac03506d2093c09782b50aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cbd1407181b205ec35286910d4601c434c80d902e22a740038beb0a91036606c962902260972109c6f3007a33bc6de8d2911ea016446d83b30eea5e12089c00701b205fc089407183c601c40bd817d02e20d5413d938311ae0862038c1e300e209f469f85830afe0d5442684332c520e7c0e086bf0336084a13ec1e32c5205fc12ec57319de355c6858c970f9a3182120d4591a961bcc01e836f19de355c6de976100b23da49af407180e20974a37407184ba078c003811302f605c4038938311ae26540ce835480e31bcc1b7800703c609740898eb502e205ec038800f2f0200f47f08059048249b427986bf09764e2465197750841090635282d71aa235a474c8240842701a4109869e80e3003c352857d0afe5d4c2ff97430cb6590c1e081132c521afc0bd82d71aa201c2089c00f0d4a58a416c811280e3334c02c807084bb05dc0f1962902fa001c00794a912f61cea10cc19d1329085e10c8d0f044a34420f1c35b02fa03661ad800701b205fc007965d25fa2f1a089cc8128f1036630e861502260364007857f0afa17fc30e8615166e19e206cc61d0c2a0364089c675179d03660bf800f0afe15f42ff861d0c2a19e4aa782332cb9001e00380d9022634fc2b2857f0b06352c1aa884d086633bc1cf8d8d0d7e267206cc17d000e044c2b2857d0b0603641cf8d8d0d7e0a54b2181df1fd22962089c35b02fa001c2b2800f0de600f430e86151fd2036422a86750e7e5e0c1cf821504663634bc980ad20061ce43b7835b000e15941cf8d8d1fd205dc0da811281b315945e7400781b22fac30e8007001e1bcc2be86150afe078cba986731b7a367c63088ad07e61fb20f1c0d903c60d6a06cc17b000e18540bf861d001e1a942be8583015a5574ba982dd143d02b60bf835a800f265c003817d02e2036405696291fc102b610b80590159085e6cc800f0afa15fc2ff97430cb6590c1e096290d7e352c5148069042e358a038cd990de60dbc6ae8cf700e102b66a58d990ade02b49c49775086632846b142419fc21bcc1b7857d1aba33dc226895506f90366003817d02e2265c2a282db01b231146698241199d03666a580d91b3206d43b6921d04fa0974b168a431ac6013462482411a1d097630a861d0cee003c2be857f22de374425a8edf065e2c02003c997000e09725e7c00f0de60dbc9ed8b518c4e470216dc00f0c3a15f430a857f0cf217fa003c997001e187430a82db2c520cd450f8fe91b32003c379857d0afe5e742ff83c10cb6590c35f8a2919b6311466b8217000d28a6379836f00b201c467d8a291a85287e3398f2685b7265c0f1c57d0b060cd40f1965c82271a9416d8a1f0225189e007857d0afe2f3c31349978a8605fc0bd81750afa15fc2c189972aba4dec1aa884d18d21cea4f3c9e717a12966379803d19de346c7ee499d8de600f47ee47ed972a2e5a038c071042e06d43b887e908963402038c6f3007a01c48f687ed0896336a313c00f0afa15fca3640ad8c4a189c57681990159265e007861d0afa18542bf86790bfe32acaf7476986621da24c1c997136925a62428dac91e712144b448e9991e1bca34fc1c10866328c6688a59199111363798cf90b0e35a2210c43323d90df63798d69189a32ec1d987fe84fb1bcc6b08c4d113e32ea12ecb050301041e1108e82801f003c12e86a52ed2041cb6f80212b5209749c18107001e320447481072dbe15fc479805709ce47ec470410784ba1a6434886ef1a7e003c13e976b020e1bcc1b78ea50c2a1a443868e10820f097434c86910dde34fcafa800f0c2a1c34b6f86f306de18941be944d083a2d440838153016605d4084437d84ba4e0c13e86990d221bbc69f800f0c2a1c34b6f857f0b0616041be84ed02aa1524b92816913050df612e86990d221bbcb6f83cd130257d213ec25d0d321a4437796df079a57d4278898084f735b463082431a150976007835a84271bcc01e869e801f1bcc1b7825d04fa084c34c86910dde5b7c005800f04fa05541e684f4801f5b7c13e8155001e1a64348827b1a7e0ae44968b7e84f715fc2c096df00165c94210827d02aa1a64348800f09de0f7413d8c6702de189c31280ad15da01a435f962919464e24bba837c88431bcc1d383af1b150df6379803d1a3647b213ec00f04ba5b7c34c869104fa3b1c69f86ee84fb0974b6f800b04fa4a1430a96e31c2109f634c86910dde5b7c007827b04ba060c27886990d2213bc1ee857f0b02002cb9286bf2c521bcc01e8d3f0ada319c690818f11b64e24bba8d1b1efd09ee27784f10d321a447a5801f2b99084e0bc8420801f084cb6f800b001e0df413d4213adbe097413d83c9001e002c94284f502a6084c379836f084205cc417810884275b7c005800f04ba4a1430a96e318a6084a13dc21304ba003cb6f86f306de3a94005824f250a314a109c25d1b65003e34c86910dde5b7c007816f0afe1604005972528ae33d40bc9003066a45bc65196b52ee25ccca2d86f3007a47b41d38ca51a8a32f42a38d16801f1a6434886ef0c3a5b7c4ce856304ba185427784f100161a6431386912f1e316c13d95870bfa003c436805328e6498c4da8553042509eebc78cf50d4a0b6c2bf85812e4a1bcc1b7861d0c4a189c2be86150b064534b1e95e52f261174226882f02e63d7c019827b01d209f46058c7f143e) (ReplayFast.packedGroup 6 0x5bb4af996c70b864eac5f142c58a520b122cfd1a117ce26ac54044b986921bd41aa8e550b860cac142859e858b3cec9fc4217843214e42a1852927f221bc86e82170b5e2c6210bc5290a7218d4162855909720d2c9fa941f27f221bc86e8877106e16bc1e895f30b86085cb368b4289734fe443790dd0c6a3044ab5859914ae2d1c0789321156d0b1629493f910de437429c85af23422cc210cc5430a52086434f86f316da11a41a484b916f215645398e9710b204dc36b95ff159a028c353830102b20cbc4d482c5106a080c53644b98a9e1b0c1aa92ff065612e456646f38c8246d235fc47304060c02352c91b05b1086634f82190c865d2a351c34108d219e6362968e8433150c294821916562db458783d30c820d0433c834b25fe2b6c2a883310c5519e653d8679262a0cd45e9835b050a5a9234fc52929d91a6605d8b148d2319d42b745e38b86178c23d8c0e8d03295c05d8a928cf323e456d467796924c549688af5129a303a313c3d306ee189a33ac33510460d6c37a8119015518be235968e8b8f1b142e3462790c6502c2a58aa28c4b2ac405d8ace8c3b028ca73461592ba1bd2306c6c70c1917fe4de94f310fd171e1a0968e8a3b15dc7a74007800e14722cac00727a1160e0038fc68b03001c7c0457f800e3e7a1b4c00706d10b3e00382ce8afb001c6104573800e27da288c00712f9133e00393dc896b001c5164267800e099a04fc007013d0c76003831c8813001c20440a9800e02a224fc00724e1117e0039496889f001ca254105800e0412226c00727c110ce00393a681ff001c07f4421800e18ba1f1c5510a210b4e2a882d2873f4d3c927437d84822c3a1b7c64b28750c5630d86230ce50bc6322883e85bb00ac01883e310d50b6e35a8b0e84fb33f48bf955b161a4cdc617427b81762c7a120c0bb168908de78586bb2a05086605d8b2a81df15dc2e480ee842f1b4cb288a1717bd084eaf48b0e83c74664af941df8d2a392a004c3af0011074677f8ef88383153c22f41b3865e34ba099c13f0365044e1a68132802f04dc00b405982820162084c563046d036629791910e2a0f4c34096810a1d034e0a6882a81030f2451740718a9a2702034c6431799016610d8314801f088440e400987e6034ca5f87e50895001e007857f0012001c02a80571f9a0164bb189f880b3001c00780090afa15fc4fa800f000e3f3402b81c100a601a402a80470de600f4659813f0841001e0048007001e1bcc1b7805900e23a941e48c87000e01c4379836f105e016475283c90012003c27e8153160a042202cc009001e15f42bf8fcf0102001c00486f3007a15f430a857f1b5e33ac6d48059076212140a68bc112f62a145da911f1792326429780d90b2a22cc24a86011b2503662be8583042a07440ef8d088103001c004800f0de60dbc2be857f0b0217fc03883e71d4a113c69f9783073a352c10b812f056a2f0c6ca835f11660e4c02c82f119bd01c6003870b0013003c34c86a3001202040388563022501c60078fcd00ae014c00386f30afa1a4426781e300e2114406c89b51616084c29883772e36289a109c021003e003c2be89d91332171c4c2407183c6003c7e6805700aa014c37986990c3a01c421982130c4e532c2428d1d1041084e0e080690de600f46d48cb311e6364a0f1c4cf001e3f3402b805500a6001c2bf8daf1a3e363c9328dca8103003c0048fcd0c3a18543398080822730c492540d980ae014c0078fcd099e26d458580550afe25944ad827b09b23472040c009000e1bcc1b78ea500a601a40078fcd00ae0154023803d01b2020412083f10866336c654813f1d3d02060288057001e3f34bcd8c788013447c004821903c6036408986150c3a19d41e489810d321a942bf858302aa054cb1480812eea084a089c0070c4a18542bf858104fa3e0c13e85630d32001c00786f306de1a8c089848b192e0554a9a84d3105e2bb213ec3c90de609f41fc849f18c109f6007824123810026677821903c60e7c2b18059001e5e0cbc9954f04660854045857f0afa17fc35186990de600f42b99535166e134c19a916f11b647b40da83a719fe35140048c8a8483003c2bf857d172a2e5cbbe8b9c843309f430e86150ce6036400386f306de3a9400782190482470213ec1e3001e5d4c16d427b801e15f42bf946284bb0fc42254241801e15f42bf8edf0c4e22b4298852d170108660038a8483c70864003857103c6115432d839f1b1a18742be86150b06097413d8b370cea1afcaae824084f7001c2b8865b073e363430e861504f619d435f9629048109ee0bc80070ad615c41cf8d8d001e1bcc01e86990d4a34fcbc1978f2006352c67a90db2f2626746668cdf19b223cc64e425d9b1a001c00786f3007a15f42bf8ce31b1e369402c804f029a47b410a86052f3236ba10cc0070ae2078c2288b0501b223a4af68cef18f6325c3f88cc483c71bcc06c89690227003c5a840d99b66001e00380d9001e01dc03d84fd000e03640078fcd00ae014c2be857f099e26b44fa8b0a81b3001c02b8053001e1a64351854301b230c4925898281b3150c00780071f9a015c029807b0afa157c2b08805099e01c44da8b0b299622b45104071899e003c7e6805700a615f42bf89bf143228acbbe8b0a800f185434880d902fa1c3406c81e3000e003c038951d1a7e)) (q (ReplayFast.packedGroup 6 0x163c5bd83311e650a965ba82690aae2dcc2a58b170d8a0d0438e8881236248ec5b2426996ea250c13482a5162e1b1475082070ad615b449984ef09e2115c533898114b60d6c9398d5906562b14b0382cb0aa22dca152cb7504d20d242c793110a3a2dec5628b730d7243fc43790dd086109a65ba894316f218d41348349054a2dec033835512660cac8858a66854b09a45ba86b9069214745b9944116c909a65ba8b1711322b1475089430d222c5c5ba8341054a2dcc58b826916c90a9637d960702ca44a4349869b077644641524535849e2df228ec55702ca14e40d281a32bda45bc19a855702ca069429c937b030d14562bb86c71bfe219a077c6bb01dd138e2ba85cb232913069fd881a881b1b0c919854f08d6444a202caa7155a475455743e3881a10142104143828603ac427848727290e1e27284e913010bc60c88354840f0bc4103808909e213bc2af83491caa0d54180817703490c0636883dd0eae44e217cc9a524a10bc629482070112150c29c82f12e92139c9fc886f21ba4684a768b3085e3139c3e78b39163e2d141988c4a840f081c2f486f5040e17a42b284ef09e219f2162c69505f101c61c98070854b133c0d0427d88ce1242103c27d09e213bc273898106b60cac1ac833d0a5214e493986430e0e21bc86e911d0b1e081c4828d4722fa2c92103c63f040d09f62c7811e840f0d9c3b4411f823e081c2a28b2f0a862dc429c8bbf0a520d04130c55105e1081e044811f0a7215142a18529040e114c54b846904c20cd49678d972d1e1ae4ba34261ad3e20342a8846904c22b045b192230d725aa499789471afa1b9c9fe8b5a84c315442cf42078112150c08f85390a8a14a4b388d9704c219d4103856e84c309845608b490cfe2c8a130c6c5124e2e2454a8af5140e19141308be884d31b1453c421995525074552411f823e14e42a1852904323c4c13e8b2d068209a213ec0bb236e2c52134cb6f0c860cc42a886868433022408f8529043259c413483e312b109a6234968f0d061da210cc5392db259c4340411f811214e42949671023e09a42b78675043109a62948539011259c408f820704330d9c10c411f8a52047cb4f872f10f24c6208fc0890a8614a4152856f08ae115408f85ff0efa0cac13e855104d10a9604485430a52152c2ac877d066209a413ec38716d109a6320929f0e0e5bfc5d64207866a081a10ccc110ed1085e5348a8d0f322932103c82306b632544db411f8c2a0d6a044c5390a8a085c0448c17023e14e42a2854317122efc294820717d2086454a921904d23064b7692bb110a304c36a853484d30d2436892ff0de21bd472a8af50d5a170c14289b1181d081e1a4855914e63a5c42c81370dae57fc0338af501461194353847309960c0460c829f071a079c10386b92942304a10cc3430692119c36182191832166426c888511063dec6bb88370fe6240497988572bba0a942ee42198692019cbaa92ff0a960cac1658af4823f14e42a284530a8a14e45a483410a862e2431b8bbf0a5208649908af504c22a541e89573116e1ef46079605023e304a130c9bb087e0f4477b8c0f0d5a36042e185e30a3a304a10cc5450a72150c5c48bbf17d2119c5a48341243258443ee88830cee304a044c2190a8a085c0448bdb08d2150c5d283d30a520d241308a73097257fc58884c102b20a7caec851484c308642a2821701122f6c2348543174a14a45fe854f12461b0c406872f0ffa221c3ce8aad04c2084c4e184a92d3630da10cc5450112085c294861317b611a433c8b608113085c29c85450a8614a4162808904c212e410c82692e6a2df2134d2191b761cbc44396ed24662ffa130c34900ce1bd43688e5525fe152c0ef86f10b8641fc130868f0d5a56f40f3826909c6194c13e842108d2203c3584089858a0d242d685591d2e216409b86d72bfe028c353847309960c0404480c28b5b0b141a482170a72150c2a285290b5a08642e38a7116fa2e9c1a196e08b8f0f4c2e38ee917fe1ae490c96a88b8f46cc1a18a888b5b0d2403386f506aa1b4497f854b0de2170c19586ad09c616b45388b7d1e0e2b422d6cdbb0c4e204c5538b070686469487744e393ce2b7a162c2170a8a150c29482c509c61a142d68a972d3e154439788872dea5bb4ba345ad8d0a11a42a185450a524c8431c85c708d20f4c3518ac1053e5a7c45f880f2c2616b2342c5430a8a2dc4597837306824c8456f867f8aa217ae196862a89c7138c23485390a86151429492190bd6171e2e38b228bd70f4c2cf91b3167916b65ad811f16bd167e362957c89c715142948b2f17661b141a0862e858b085c2a285430a52365c2718469058a151410b85290a86365c271863708d25a7cb47880f0cfe58fa271cb71165e18dc362968f1a8e1a1487242c58cf22c8a10ccb7109c62eca10bc217043214e42a18b85177614a416283490b3e2a44b59886f21ba16b425cc559097221622d6c53923422f922cfc641068623e497f8af0858b1f3c5a2421784320b1410b44b98d4e1b5c09b834d283e1afa162c5390a520d249fc887710de45fc86e84b9058a156474b8859026e1b5caff80a30d4e11cc2658301071a079c10182070b5a17acb6b8a8e858b14a42a1853927f221bc86e82c523422dca162c52909724fe443790dd10ee20dc8bf86350a72167c1628be70d72) (q (ReplayFast.packedGroup 6 0x531480f4685827e4f7c3b58759019205b475794ab109e3bcc252950b203d141e7b2813f2052408c2b697870eda48743a785071e52064c73194e51c0205b40b98eaf202a1a06075946b2025141e7b29029204615b42a580d702b2522c34085070d0a035ca5d948b0d96135469b842d09521fec15088548d0b398c2b6811d033a3f8a340cf65027e09dc81197870ed61d9479480d7291615b43fb8e63033a0d0480b42779e5203cc7b290290ac640ac28282771c0223fc04b8ed484ef158c08e8d3b0d0209c60d181a128ca09c413b84328d033d9479490290ac640ac34080e3027e02dc0158093295e1d9c80f4681892a2834714467f878640a433f8e01081e05b479492cd203e0eac24e8b9b003614c429592e52b5a59bc29292bf17d119fe814814d1a6e02bc0678465035a3ca43b5876d0ede064c0b78759243a200c731901529c6091c1f383ef003a4b349be901f205a2634a4a86db01ea03dca0b4465a052053406781ad0eda183c80d876b0eb200dc8ae83e708ca3bf407994bb292a3592232c465029a06b43b7819900b647b4809952312be4df4816460f87621214a534459a052409422c816d1d5e19fc73180c90c1d19fe0c9818b20563bf424d81428c1f4094814845902da3abc243817329563bf41abc18d06ad11668149025029a380406781ad0eda4874340867f205615ac3428e63012a538ca52843507ce406c22c901f06c2183c8b2467f832a19fa348c495093a1a1e966901e8d0b1dbc401818b1dfa200424d901f1a820f9c3824681a04a053481480cf035a1db490e90230ae20ed4a7280d31cc6064c0c58d388cff40948148e01019e0d5c0b78eaf090e52ac77e818f0ad603c233bc13f1d5e19dc81594ab035a3bcc3b58759128a19e624a84a5114e407a33bc3c90ac653ec339cc2d0ed5078601881e08ca30f9c1f9937d20351636757816d1c0114561da83a9075e409480f901b096e4b32240c0c90332398a232c3b10756406c80f8363272d11162228bb70a62303a222c52f242d08fe1f38235047e406c1fc937b1c0108fe1f3808f088a08fc2c2838a888b08d480982331f5a022c0438079011e14a43bb87790ea60e2c2fb844508ca3abc15f949100863ca40c58efc88cb08d404595d7005e49cc08d4445846a404c0a582331f5a00ec1178fe7009a0854043902508ca163481183b501ae1cda11fc235202608cc7d6822f1fce06dc10a808b010e075415982bf26f63abc11f8e00878f05e41ad423f888a08fc12f83c7015e3a1400e8f651fce404c0b7814b1e5245bc08d8efd005e03a4173838327aa0f9c3a085cc888b097c0578f531f42033c240801d1f5a05bc2228fbb0a8e45bc77a4481846a2dfc8f844798dea4414097421d8436087482d444d8abe047a1b7c6710ae10c16298870882cf139c0b386f4849349745eb41678ab2059c2fe85e909ce15bc43f89cc82cf139c2ac8304803311444dd861f2a0211441b782490b8617f42fd86510ce64a6c27885f30c96150c05a95f102ce0064240802508f2106422683cf05364be433c85150c8619dc4dc898b142a276c29685751c4919de33b89a7122225cc23486c88cef15dc433914b1051145646288b50a2a22ba328c6510ce709242f985431199194636882490be6114430f865100a6009402a854325364fc437595b70c620bf4add82a72b0e0c741a796c8849311446f285430c961064339865706de54042b884e70cee01e401280232b6e04340ee8d1904920cc433cc9cb11a628dc2018936849311442a185710cee192c2558de5083e01e420c80252b6e043401181dd0ada1ab437786b725fe0cf40e4854b015e0a14124878521ba1c7233bc4ab08a2150c2b884f109de260233ac3f522b9194e03681ac8c4f21f429046158ed61db43ac874f109e010c9ce86cb1d95184e04a91592ede1db43b7921d0f62538c18783d10c8a086c8dd45ff8cb245922f1ce5f05ce39022e3ca5f161d16b608f856a898308b42604535825e140615a80f089b70cc41968af4822303ac245811088cb255c2b844238c864d74125d57b04950fae1aa835b067a48d2182c05324bd09661d880d281e303c45938fd7049e17045e440f181e24c4456b41db83b60432078c0f1178a09645e4824f19360ce47eb8a77226e0d241a1956f178109660788bc50dfa0cbc12c8fd724a61f6212cc0f1178a0964b388a7684b30fac59383410d8a0cbc0788bc52a8e23e499a82cb0a521ef43dd854b0f2609641428305178615dc9a3884308ca14041e7851f17690c1632a85e90c1e5784182425992a2096426d8bc287d70cbc0788bc524a6551472a8a7717820a141a1890f266903c6aa3897b0b3e2f2407890fd113229dc43b886f164e0d2c41b8535025e0fac72a8bc1050a1ab421186608b3f093c19c97551fad14d686e96ed0a9614d40b28551176914d60d181371755147619683430c5512e631b95f2822b04dcb4b81148777139c25c42a588de20c48ad4045849e2dbc022807f0b962d9c2a2932515863c6cb0a407f96ce4dac5b6404580fe0ce42a285b716d1006e1348b7d16ea0a9400d83bb16f5006e00d804514cd006e5ba826916fa147489b8b7710ca55d45b9828507ae0cb400d451d84d20ce45be43bb84d214d2152c711158909a65ba82690aae2dcc2a582a516f218d4a188b64854b2dd4134854b054a) (ReplayFast.packedGroup 6 0x404c0798011123a0b9c7f3822f24de1bd409741ff882210548118f5b203507ce0db9013010e023c0088f6502960ca470081f3205607fc382902322ba0fcc16641ff8022398c21781fe83e707cc1948e011eca06dc10a80110e0a06648118efd0a2a536a0f9cf650652380406780372026052c10a805b23da3d94043808f002245643b6921d08b607cc2e64329a0263d940a581b7042a023c0088d912046035cbc3877126f6016ca6f82cda98a406a0f9c441204506de7b2901f009e404c10a814b03e6380401b80cf036e361c81141b7811e01e4043808b042a404c80f81b703e638040678037009e004423182cd205a17dc19483ab074e40941fe901a8653033c01b9720859b404c0a5804f042a3f520ffc45b204507ce0569013029606dc80f81f303fe0ca20f9d013029607cc79481b7203e013c10a808f002213fc6c890230752035cbc391ed0ed61d94a8f41ff842a021c04792bf2a7e07fc166901a865340a40088c9883e707cc0fcce0102e60d6a0f9c1f9203e06dc7f58efd1eca059422c81f32052022c043808f0022033c1fc83f52036408c33b8463084e05bca198c9883f33fac80f81751eca380477e8011019e0ca4815819503f20bca194c0cf1dfa12941798191278d0bce77e8fe31bf907de3da82b3061d06de80f81b703ee3d94809814b07ce08541388f6522ba3804166901b07d2408c216842b1cc6066481542cd809e00f41d391ec84e33d94064822b859a398a0dbc1b707ce407c8098d3b1dfa05047b281f31e5208ac815915d1022380406b8271204508ae1f38f6503e63ca41158e63033a0d62115cefd019252ec77e801103f3125424e889d204907ce7b28efd20260854045808f002211640f9902b032606547318fe3019238646fe86d9092a13ea0f9cf6508b2404c0a084a503e6398c0c89017141a1f5a0f9c08b011e004406493df0ce635042c641b79eca06dc700803707ce407c0279013042a052c06781f32046102c80d83a70ffe3ca40b88e4d1d5d07ce80f804f07521ffc794901f13ae10ac17941b787ce407c0279013042a104420a902320360ebc01e8f650296035c0db87291f5a275c215877b046608aca32902b1fce3374128819d03323f8c0fc41b7a03e0d7c01e83af009e404c10a808b010e023c0a580d70dc61ca43e3877b2c4e40b41948fe7036e275ca32825120260854b7e81f31dfa0b8c0cb901687ef05b479443e9802225ba1e5c49b1e520bce0c9902a84af0534b44423f8d9e1bc486f885281470af480a401180220d5c7b2401180223bf405181f79fd63ca2051c0a300220b3477e40a3814640a411f902504ae158c815850502b23d940088efd1cc6069404c93df086a1dac80f87650ef612fc7308c3b02be169417082f300263f9c51981f684af028c7b2823f204a40a40088efd204615b406b978709761dac3b687710e8e1f1c3f4819b0332405c73189d728f652bc966825104ae00c41ae901b1fce0fc43a683af06f6083422585cf205908fe7b280a300223bf426a856b090206b43b787b1047e3abc66682e10ae205440c7819b03323ca480b8e6308ca5d9c700825701c63f9c8099531205a0f2c194423f89aa028c81480111dfa121c7b2856b0902457c0768d5e8147028c7b241ff819e0324700937b1cc5028e0088efd059a004477e80531cc603240518f2903fe05448b782b3047e408c2b28089023e273417082152eae404a11fc17b02fa08fc2af842f20550d5e0a59012847f10fc70080111dfa014c8128089029a19ec8ae8651003907fe73180a30a8618a40ff9023085e275c81594c50abe5a9a0ffc0111dfa014c2b085652056047cb538435026e1a1a051c0111dfa05dc1ab4011814600448118565204a1584815849b1eca07fc0b8817b0df1004600880a302f638040088f6501ae04fc05181ad0ed61db43ac921d07d252fc058901b07ce531480f83f72056204411f43f7814605c42af8f29188640921f4c0a3012e08fe0b88f2880233d9406b80a30a5204fc69b8eaf01d608fc70081ad22be1dac3b687710eb248743a787c70fd251746c2804308ce0b84365829d2e161dcc41e88490fde09dc7318051023e135424683af07e632c4a5f844b002218e461e866084ef538c1f483f7108508fe75780eb1eca035c05185291a6e09dc812855f205608fcb1094bb2916457c25084a7053a1dcc3f7848d19620c0c809423f847e028a13bcf650146050c11fc1751e51050e26a8eaf01d6035ca5d915f092a127434396a6814740a47b280a304ee158c11f902520361564966867f203e3abc24e814284ef141c2b8423f807a028c7b2813f009640a42b19025090a0ec411f8e63019252ac0d691ed1d5e1db43b7860f10063804637816d1e52404c183948a847f028c2b190251eca047469d819301be3ca42328b9b1c02125424e809b28ca407c0ce95330cb208fc5ea826f096908fe0bc957481473d9409f804b205240ac2b5856d04ee1a1473180df0146406c01e823f1d5e05540b6816f130e380410a80cf23da0ecc1d3902d203e448c00e423f827e330408840a38cf2028c0ffc1af13e23aba051c6851cc6028c09f902902aa05b44c38e01042a00dc06788ff0ee207fc80f84a518aa350411f902c83ff4594a7382f50bce07fa342c13f205203249ef876d243a1a14700809529c652941f384352036)))) (q (q (ReplayFast.packedGroup 6 0x86c0a0803d003e01643d980b99142394a00fc05300aa0bf4153801f004a02e415d8b991cb502e673680b90f8a396a05cc2bf16fe38da052c0571ce6014c720849d1cf201ec03b8495094a5e2473f40a1a39e0492045c2c1008501be213800b0fb501263b18759100e1dac32984de802300447b280491cc607bc77e808b204a01bc70080cf014a408c0508f2903261164815849b01721c142058259203502e6045902503de3bf40248e6301423ca40c9902b09363d940378e01019e0044138901e8143012473180a520463d940378e01019e028490e808b204a07bc77e813f002203cc2e683e70e0a407c6539494814b01bc050921d011640940f78efd1eca00440528f291a7a1a4419b40a5811640941da8f6500de380406781ef1dfa01247318011032640ac24d80d280df01bc052902280df0124731806f092a022c81281ef1dfa127480f92cd203602843e380110e0a1044a6483e720520d7424283d8814b01bc0248e63011640940f78efd093640ac0ce901703263ca47b2814302f20c6c80a406f9eca07bc77e813f014a1d643b581b70092398c03780a50ec6201c045902503de3bf400887051002407a037c0a50ec6201c04590251eca07bc77e813f002201bc794833720460fa480d83b109bd01be0528763100e1d7c04590251eca07bc77e813f0096004422c81ff00de137a052c1ef1dfa02e47b240a183de3bf47b2875b0142029405cc84f1c520fdc75740a58eb6029480b81ef1dfa02e41758fe701421db404590251eca04fc0248e63002234ec24e901f28ca09bc13a8133036f5e1c811413388661c1205cc08b204a3d940f78efd027e0124731814f0796049a052c08b204a07bc77e80491cc63d940c8819d1e521e9481540a19eca3804067876d036d022e0f78efd0092398c04580111a7604cc811898702aa3abc80980a100fa361480b82e71fce09cc052884f033a407c252902a814b037c3828eef0c960292050c1ef1dfa3abc07590131eca1d6c3ac874f0ed651ac80a81f3019e38041f481731e5202e405041f383de3bf4ab28f64826707bc77e81f31d5e03ac7b280d70092398c0fc81910266405a0fcc1f9205607bc77e81f31d5e00e47b280d7027e012c794956529162044a5d876f05c2407c24a90131436151c81691031fcd07e60f78efd1eca035c02481f91cc507ce7b280d703de3bf40248e6303e640ac0fcc193033a3ca480b80f3026704cc80941f38092398c0f98f2902de1b720f9c1551eca07bc77e813f002207cc700979122ba12541f987db203507ce0248e630116036c51d8e2683df012411540fb8932034a05cc17f1de5012605c80491e523d94064801106b206340ca8efd205603ec0bb816f1d5e52ac77994a9086a002c34340fb80923ca41ac818d1dfa03ec0b88eaf01d640547b280c91a4a404a07dd0151eca01247948359031a3bf409f93df0eda1d3c07d816d0d023aba07dcf6500923ca41ac81952056063477e813f20524f7c3b6921d017203247008189012a10bca5280b101f6408c21a901b07ce0f2480f84bd1fc903ee008817102da1f6c8148e0120360254a5240b980923ca47b280c9204a11640a680b92056063c77e80fb092a05c40fc8eae81f701247948f6508b202e4815851b0022157205cc42f1eca40940a693df0ede200c3b6921d00923ca422c85290192004469b81751c020254058864502d60ec426f849502ca33a2024cf6500923bf409f815901720684064801101f606ac2ae876b09fe1d943fb40fb80923bf47b2813f019212546f040499eca0d5c02481ef02f638040be916f05660d640cd902b01f6054419e8f651a7634dc8098613086a0b8480f81390986131c167801c83df01248b78f6506b2066c815842f20460544029815901160044814932527be1db490e8435203e0ef4048862701c632646208e0080933d940648eaf19063d9475780c929f63abc7b280a1028a0564b1180491dfa03b404c80b91a6e1dac3b68765243a057c27f846903de0cf40d2854b03e6275c811949f204a5a9c9b083e923c2380440795c90b9907ce00884c50ab907be04c8eaf01da1dac3b2815f07ae1db490e80491dfa3d940088d37202e066c815842f086a1414811901f20523ef470085cd0c8a421cab940499d5e03b47b28145007205640f980990192012405c8d37023a067c19e82cd0ed61db43b887590e9e38a40a786cb0c2a0a840f788e30f550b367578f65019253ea0f7c49503d607bc8f58725074a0e441ae839b203d09c61d580d2845f0b9c0a741f39eca23643a3876b2ac6404a0dbd013029606aa0a7c13f26d1022e1ac81f31d5e404c0db9025029e022c794818d032a06447b28efd2056398c24d80c903f3329c4a241f3836e022c7948f6502e211620dbc08b1e5207e40db901303e612fc77e8141036e07cc25b902b097e3bf424a808b1e5200447b280cf05e60644731842f2046033c043808f22b2544c6a041f380222272045cf6503e60f9c809814b0116307a051c00b1139022e117901304e23bf41e3808b011e004475784fd113a125400580a309ed09c611781b7002212fc44e422f83e60f9c8098215204a053c1178efd1eca0ca470082cd205209c43b6874f26c20f1c7574329a2ba3d92166c3e7082210540bd902320365a9c75780d720320de2138cf6504e2205a117cf65141a) (q (ReplayFast.packedGroup 6 0x3eca023c01f004204d41a582fd147e190c198882d1321007e010801f11a600840238a3f00f60a0403a845d00460d0cb088881236222143f08021004604d403b8281087e014402995f113da0f5ca23843710be05641578a27033e0d249688464808f008c01083432c2222143f0813500ee0a0421f845112da0f4421b8401055e09bc232401f803e01dc140804708a2008c36180571152155c4a4834308d60e9cb47405780ee007c0238023026a015c03c96111102032c8d8826f24fa155c48c80bb13c901e600f80770aae46dc1794057850201dc00f8563008e008c361813500ae0a8c03c80810f3a032e1e88023026a01dc140843f110a22043f091b1086e49f42ab83ca8103008c3618077114a155c45d83410a5e18ba00fc0770502011c2288023026a10fc02b801f0546568c19e808111522314b0883d107265002040c057054601dc140845100461b0c09a871d110a22043f091b10102256c2c78403120502060118135050210fc1e8927d086e4b8c1e5401f803e0cf4ad1401f80ee0a040238451004604d400f89652c2222048d8927d25c6279200fc0230d8604d402b805500a2014c99e801f08b63e6478b9007217636dc44180c92aca1354251881f0ed61b9442b875905ce03d448e407980aa014c5e54047808e232c03a807901020a64008404780461b0c09a8077050210fc02b805100a618d438a8885106e198c32f8227003e032c040888b008e158c7cc8f172176559409f8c550ee1011e0118057008e014c95b825923da0e4462b4259827e0534788408180a2007c011813500ee0a0402b805500a61e6c12990071ffa158c24e90008043008403b402380ee0084011807704b2155c4d389cb04ea22d41a582fd137e0204a764275850201dc12c8563004604d40288053068609d40ac819f0692244436280bb0f3a2714442888122fe43cc1cf933513724c54470427580460d0c03b82590aae269c1eb813523ea06dc8ff891106565d5212cc02304b104d6011854b026a153c12cd6a102b2568c1a4885b122104d62a5805100a6109c0d095a302b20d2418b4077826a248401189ad00ee273c028805306820a8438c8159061104d61a4863080ef0a0429a82cd13f2008c4d68259063624841a5887a8047118409a805700a6008c265828100a254942b280771d2e119209ac05700a6008c265828100a21184a92856508c63a5c0d08159062e04d429682751331118e2e9846180a6008c0288e97034224840ac885a80470a0403a807b0ab21184011855908c6283c0ac854b032a0bf47c683431179008e02880530ab2067c19e834b0692118c5078559050201d403d846108c6015c01186b30ab63fb424086c5139e5a3c23480f089032464494890b0d825102232c9370176291a231c28124fe224c19c91c71fb5116e02b805308b3433460a90ba886707cc0c144278a964b8a200c05702ce0a8c15789ca87e720942cc42cd80ea015c03d84008103269c16689ca80ef01d41f9807701011006151846087ef3fcc1739030874f14bc296893c80ef01dc03d8563074d0fce03a807b0c92540422e43d9865e44b21e5c39313b50de62ab92e2804301dc03a802106721514388927f13450a061ec837907e6152c028801f00ae4b1c670813f03561dac3a3875905020f2c1a4834b07ee0b9c19b43f7827e06ac3b58759291637f409088a50d8603d4893428185d60a04a4d43f380ae01444e843e986720d521ecc051003e015c02997191e190f2e841842d21010e9e9aa84f886f3014400f805700aa3ff42168ffe86af4b1c7ab91ec866f41342169046865314c4078431b82ca368a18bc85b12310bf602a80512dcd09660b2825885e70d0c45d42cd8a5a25ca157c393146d09d605d890a84e7152c165427185363e8a137c05700aa1954aa142598692368a115c46f0df61b3c3c042259cea39ea0ffc1870b7a06220fcc335017907ce07180b683df298465f8a5c83bb0cb4588414386622b0205cc12f028602e4589414382862bcc09785572cea581c29c960902ca2b3c23b856b06562b742b685230c8214c4ad48305087e0f3c0c1840110ed06de15086c5224d050e0978add0a5a5a64573855923a6150c09ac55121a104ce442871a824b57c409740b98faa37da052c01124aa3d4a050c2250452198202cc80f110a2172012c6d72b06082486b86592ca208e41cc870f055e04d499c401f9cd601540298e410bc6007c0128059014238da02cc025003e015402985e31cbe086c720814100b205b47298e45047a38a2012c02300f20acc01281dd1cb50166729801f00aa014c2f18e411b9237f2012c01f00a6390415f82bb1c6e39b40bc816f1ca63724a5d8e44803f014c72080571ce601dc03d8495093a129473c8e7f2f12007c0298e4100ae39cc24e8e79092a01542f18e5f0436050403b807b01721ecc27c86d9062d007e0298e4100ae39cc24e8e79092a492c05280590566014c02a80250db21b4417e8b7f0d2a38dc37782bf003e396c9cf8e6e80b3029409280531c82015c739849d1cf2125402a8e5f014a02e43d980590db2492a05cc0571ce639dc02a80530bc622447208e5f0436050405c412580a6390402b8e73093a39e424a8e772496015c739805300aa390472f821b02821b64368805905fa1ecc153888f0171007e73b805300aa390402b8e731cbe) (ReplayFast.packedGroup 6 0x52740a4801c838b026c7bc41899a260f3483b40e3845240c204dc0cf0136383206dc51520ea071406d80e305ea062425f856520ce10d4736818b030906267bc82f505d20714071849501b6145483683bb0ad6022436b929b08aa5044831967d07622582071c0db1ef2071475e81450a2a41d41b5818d0316417473680c9085e10d48359067259a0ef41d093df20c61dac3a384071d1e15948399515001a0624a4d80e31fe608045114407877615ac044812b0b2202aa1b5c0db1ef2071475e851520ea3cc407682f505d2457c0c285652cfa06042a192cd26f6419c21a8e6c85eb145483a906b085e0daa06dc1c51d7a3de428a907505ea101c7988181030a03b4209906b01ae10ac217915f20ce39b496680db2cfa227451144139d7a0ba44b78faf22be0f24b3e440785ea059465742f5826e04b47bc81c51d7a051401c851520ea03c415a812f05ea12fc2a390671cda10ac83582e901be261c7e481ad042a0b343b88c5520ed0bd63678ebd20da59f42439073080e0bd48b290df25d1101e83a9067099210ac238947d20d50ba66b780d5019e032480a8e0d1cda4deca3284070826117a119c0d70b1907160a8851522de03e40e2823312360eec17485348467145483a8137267614d42b796090ad6022448680ab017a08ccb5841c5a2de145483a8d6f038a419c21a836b9cda065c1aa41c5897e0714a578c3b06d615f22c6c14d076a20aa2adc5a71685151e28a9075086a30ec8334523a59a59f228dc3e72a3514560cd8354843f40c4110821e8a0f196c044421f843e3f1227dc265109a44fc2e2802d017a56a207dc3ab01f512ee044856a81370324736937b019239b404d80d5202a035c83580c51ade101c20984ba896b042c818814b1ade0acc91f84fb20ba01f43ac876b2aca456406280d701aa0324706906b202a39b404e826d04c612d227dc251029652647f982e704361dfc3b7956501920644736421fa062086c1148ff3129e41da084d2cd20cd041e01d83c51ef20424025850709f641ac3ed81550abe13e483986d9043e3cc407e811b20620acc083421f827e012c01d867523da383410a821f0042038480a44fb9ef2042475e81c909f5141e0e48f790212158c3ed8ebd09f740c491f82ff16a9042606b80cf019241ac7068e6d081e042227bc3ab0762419c1b1906289bf035c6c344cba8c20b5a263c3e726f913165c3852d174d130e26181d30a62304a261c52b0a5e2f5a25ec2330b2e541c9cf44bb88be030a253c6cd0da613e2251c2e11bf9128694984f480ef08d403b422787924e6a068ce0920ae403c82280d1044e31520f1c63703c65aca1f9c343050e0fca24cd1ed029a04fc8f4448d80a2022402a44818a5a4dd2152c6cf054911ce2c785572c0e032c0b291290ad611dc01484572c9222aa232c46b0a9e1122231c4d908c3119c2bb86c712550e9e34694f081ff03fc08d407fa23215c2022c3a716de118c532846101762c541a384652dd61b545b58a7316ca1ae403f804516e20cc4370446588c20e9c5b7846314ca02ec58a8a7316ca01fc1048b6b0b920012230c3a716de2b0c35c846314ca01fc23981d308ca11845b5857708620f5cb89888488cb01fc5b2804508ca48ca239c46314ca0d2c1d38b6f00fe059405d8b15022a2d9402291a108cb2dc444086352d9d0e9e07883a708c629941a592fe874f119403f824f16e218d42318a6515860d2ca2481d306620a7c87e88990e6621bc58a850521ba0e9cb918b6488cb093c5b8846501e2118c532834b040e512484681d30682214458a83a700351196078824f16e2118c532807f27f221bc86e85af162a0bf499d446388ca118c03f824f16de172c5b4864d08e5118e1a1807f00d22dc4127846316dd11ce6fb80f088c7166444288370b1501fe03f846314ca1196b6c8b7088c759c45b642a582ca0a92230c0c10d31116e33d8571052e0a5402844238662108a0e9c0f108b60ce40e980f108b7116c59283412ba22efa0e9c461049e16dcb798bbd176e2eec2e5932515aa0acc19681d30dfd1186078854508c2116c7894461840e2efa22dc45b068e2efc2308bbb0c6a4bfc56a8ec510de43741a392ff15aa0a7c197873302b257fc8d08ba888c359c422dcbbf2db229d2226c2970599109e0a982ec88030cb41654025a90e4c0c331401f803e00921e5c01f08990eee00f85ac8183007c06043a7803e0eea152c01f05490be600f82f8870f007c1c34089803e022208fc01f023d081e00f820685bb007c16e439f803e17ba1bcc01f0be100d600f80348637007c5c74317803e5672184c01f1e950bf600f893285e7007c4394067803e019a176c01f125d0b0e00f82c28573007c15c42cd803e296a157c01f0cf90aae00f94ee8503007c5124279803e0bb213ac01f143909be00f8a0a84b3007c4f44169803e278a09ac01f0555032e00f89d28157007c4e64091803e2722040c01f02d101ee00f80aa80f3007c4db4077803e47c203ac01f08e5015e00f89a480ab007c4c74051803e2622023c01f10d900ce00f89808047007c01940218122007e00f802106960bf2010c021008e01dc1bc89de8043007c01186c3026a0a0421f805500a2008431a8fb3050a5462010c021008e27b41bc807680a73564bc64047803e008c3618135050210fc02a8051008e0d2c13c82850c72))) (q (ReplayFast.packedGroup 6 0xa4ca7985fb073a490c01580310476160a07bc34906aa0cd414a8293052e03dc16685e9025630fa07bc24f06aa55141708295052e343437a8d59074e03540a98051001645bc1768a3b09ea379415183c501ee14a44ff8c990c96106207bc29502a60bb40f3829714760d5492a832b0526043c2a5818f0aba4bd407b85750242190c383887722fe0524286826882932bf43618af908022a62090c32b24b604840a1cad1059629c2090c575065618f454f834321e103de6b380f6821f52040d281770449041e08386fd065e050a084c3331571041e1968ac081ef3b2481c8fcb001e3cd207ad05905c6401a074c07b05da1bd2071c6e71871036e77a82431bbd010e4bb804281ab1a34162409b9a660a62024c1552abd010e7fa89771e0a0b9c81940138d9e002c3784003838a004c83680db1e06000c75e80eb027a00e46b58043009211fc04d9067075603543a8875d100654ac08793a509c20a744a09403060e088c8dc40d580063af406d8f03027a1dbc0d68f788137010c0018013009259f48368ebd090e41cca62840b20d63de42a182328093036c781800327223af2021cf790086036c781800329563af2021c01320da036c781849d20ce125400185228027036c78180031d7a04f47bc809b002606b43b5876d0eb21d3c6c28043060640c2009c0491ef2026c06d8f0300063af4075813d01aa004c83585630aca41d483981ad2a2a1dac8318759109e125425288a720cd004e7bc809b01b63c0c0018ebd027a0ea41db906720ee06b43b58759109e361424a801281ab3de404d80db1e06000c75e813d0072528a04bc0cd28f5012604b906b1ef2035c06a80491e6103567bc809720d6035c06d8f032916036c7818f7900063af483580d720620b9c7f996210566526491f409780060f2404b80d51f5e060206ac0970006061204bcf790136012681880db1e06000c75e80eb0bba559491f84b50ed61d646c282e105ce4fec7f9401d804e046a001c00301b63c0c7bc813f0096007483680d51e62012404d94bb291606b424a849d05c21dbc3b890670796200c83992cd20c63fdca3f8307206101267bc80030a96007406a8f31009241cc0bd8e0d012e033c01b804901b63c0c079906d027e012c078915d2f22522c0d6849709ae038c3b591ed20c61d941f6837102be1c7c28782a103d2072c0dd404981b63c0c836813f01e2121483180e3009238a2071d06d01b63c0c24a849d021103560018f7901aa05c483980f1295205b43558e0d019e036c781813f035a05940c9876d1932146c73640d582e23de404d801d20da000c06d8f03027e35ac8398571032639b40d6876b0eda1f443ac921d02da3834a7183e707f20fec1f79063078653141c1873d20ce0d7427b849d292a37f41ca80f701ea4c2200ec0e320c60f14001801d0ac641ac7bc809b02aa036c781813f1ade035479894bb035a12543b784f90f621b6408380e90dd640c410f831d05660c62074cf7902aa0074001856320d6038c8318107078a026c06d8f032976125427c813f035a1dc40259077076e0dd47e28cd51ab200bc074811a820f0f1404d80db1e0652ec24a84f90db204fc0258fc3094e41dc000821f260503a61e2815509f203e406d8f031ade1bbc167938d1f8a419c1d4810681c73de404d80db1e06038c24a94bb1e6203560b680d481c7000c00e856320d6157c83983f1075e3de404d815501b63c0c09f80d502da3cc4a4581ad19621db43b882150f8e1fa4071825d20ce0d7c216837b1cda173c0c440d5800600742b1906b0abe41cc7bc809b1c1a061c06d8f03027e06b43b6921d29ca064c736401d82aa036c7818f79027e00740b8817b1e6238340679791035a12543b687db044e4874831889f20d50076818801d20d6055406d8f031ef204fc02580d509ea1f6c1df83cd20c6419c83b803d0452137a06acf79003a41ac06b907301b63c0c24a94bb1e6205b470683f50291007607894a9056a055400180db1e063de409f8d6f079213d42508495096240c400e95a901fa3cc417494ba803b055415980f9059e0ae4008895f01aa26ca001cf7920ea000c00e80f1056a04bc07490730d56048424a922b19320f9c04d814981b63c0c09f81ad29763504798816d1c1904860aa84f5077e0f24833842b20d503a606d8f03027e012c0b88f3102f6383401b80cf2f2206b4408948b092a1dbc83380e901c61ce2001cf790136036c7819075027e06b43b5876d0eb248740018495094a419c0a4948b02423cc4006817102da41cc2b68e0d294a229c83141498006125483a80db1e06129483381491ef204fc04d804b01d247b4071c01301c641da0a4c03d006e418c70688a702f615b2074c01320ee0ecc1db9063114e41aa009c2e101b63c0c88183f68007036c7818f79027e026c0d6876f0f621db490e876b0eb200740aa94bb1bfa517479880e900060034009817102da41cc2b68e0d294a0f246a0906307ce575c08d8c352b1a0acc0a484f92062087c36c831882930f9ca62906707fa44dc2c295d700621db43ba876f01b6134c27386d3098605249d781d520ee53347e2414985c208540f6820f1fe5007606d8f031ef2388400e83bb0136128a00ec0db1c4241b47bc80db1e0604fc119804920d638a4798817102da41cc70688ff019e350406983e707f20ee427b906320ee) (q (ReplayFast.packedGroup 6 0x431a086c01b008a043436190e908ce11245c141e5801e14d20edd5bb0555071600783588313015c1a8415f811215c20a4c339226e1b643128acd1596172c8998a490b16211c86e89aa81a3012c6b940538a5205240688019008a057c297805282bf14a4068814902be014e0e985e9001e014ca79415f81a214a43248167176605242f48019008a153c007845b05e649cc19e85eb15bd0526294864901a205245eb81671766387c294845b0a5219240b380d102922ecc5eb86c70032011421f83d10726154c30684370b861f7c3f086f503761ff48c5888509aa2bf412484ad03ce0cf4175937f165d05260a4804301a20064022852f03a6155cb0383bb1ab217f4023414981a20064022852f03a614a484540d1801e14a41ac833d06b60cac02180d10c9200640b386ed031215ac2b684d508ae052493981db05460e34a578c3b005622ac0ac81e502be4864362871d038a472c8bc41e58a6214b400d83670645076e0f2801b021a119c296821703ea2c641778b828313010c00780790dda17a40c440538cf6580c02941898a52192400c81670aae079400d810d0a5a2c645348403170503462f980d10de90436086801a81a303442f984f109de158c157410d964629c42018ba081a31b6400c859b298a0a8c0008647021a17cc35685850a5219240b3865b031200bcac6856b09aa15b4023821503b6468c48a8e9b046256a4b2494b30306195c30e80d103cb14ac29884c317d22a542018b4881a331aca628dc51a92006c2a98e51036a47b43b6876f0ee248743d887c901a2376418c82b7072211842ec90b88313575c2b5414989e20b34b0180711ab2147a038c24d02ce006426a85290aca081c0c4853900e20714007972880e313549b986c30292074c022927b101a1ff4254838d054601c45eb4149a6e6135400797290cf6170c2f48491029107165f4801b17664ac45fb4189840e059c29c92188293304c61792b1174104f62b8810f8086047a07bc5590975027e2b2808880e7170c62340439caa003e007864b013e010c087829701ee0a540a482930c3e01cc1a781770a7a04f437a86670aba127c0d2413d85260a54007809f00e60d3c02181770a7a043c14b80f70292157464640a581d604c2007c29701ee0a540a4800f134203a2040cfb1195a40da007c13d013e010c14b80f7052a05241498285049e0624019844d074a35646f286f5062a48f451d83c50a920a8c2cd821103ca4d8c0dd81c7010207141a7817f0906354c0e5820104163d747be80a51e3a3dd474e82e3001d082e7c591ec8403013c0268ffc83973eac10e8fee838b027c03941bb8d2a366a0c4c29701ee0a540a4824f0086152409d808d027a027c087829300e605941a7817f0312191c33681e507161bd49b18153033e030c01580290736082c0e2418980860a5c07b82950292093c04f807302fe0d3c2a48165027604f4294810f0526187ca1d82110a6e06ec0ab81a3033e062428c83a32906166c2c181e5038b231c6e2909114aa3ec40e291ed2602033c70741c59ece3d5474888b117b23baa0ddc09f00e60d3c14b80f7052a052412780430a920594294810f0526187c0a986f50cce127c0d2854b118e071209ec09f008605f4039409f866a0a540dd809f0dea0464226409f852e03dc14a81490086072c72e8293021e130491c8355067a06ec07c8529049e13540aa87db089a166c377809f27ee152c0e480f11972220c44087fd21e604f44e18bf30b762cca09ec8810e56221467e93191715044609e811083db1a842bf41e986f23cb20eac0191699072e07b810f052e0a540a4804300e606ec149864b0a7a05c408c817b0aba06e4019844d01d20cec1e286f4838b35440e28aff0c562e4a0e2c193253a21bc86e91d883272ccc5038ab882bf2cf45038ac08243178c735409f82ca187c14b809f0dea3564293931d1bc9027e14982970cce19b424f809f03720602039c24f052e0a5407b81490241010e14b829501ee05240878293049e057c0218355038a07fc039923903961f8c0c2864b03260bc40c6813b1b86247c0ca860119d2075420780f11aa2377475d848b20bd07566a88ce920d23aec7bb902f1fe2419406b80390436361a0e5c29702aa56a40c98c58838b010c1aa8297052a057c07b8149021e093c07c81bb02aa1f6c019844d01d228ec0c9859b0dde4fdca97818705e205940ca8c99044906ee44a85f31ba9010e0af810f01ee0a5c02181bb02a6064c62c813883770a4c021834f1ed6225a0c9c64b052a00cc07483c52b76348a039ca11227600a403980b68087057c08780f70086060c747834f052e0a540a482931a6a577a0c4c08d07060ff4018953d0219010e1a7815f052e0a5407b8149021e0a4c127891b02aa1f6c22680e9147635646f282a302de05e4a4285252276326402189dd1635057e14b829501ee052414986f5118e19b41668667021e00d41a794ff0c3e057c0ab80f10312060c04f910928ca15740d24189831e0594674887082bf0d3c30f829302a205bc24f819e8293014408f836f0de904866a88002821f0a5414b83790dea0b340878355024205bc4bc4121821e0a5c14a837905261bd433682cd0cce187c24f8f6e821f0a5c14a83790dea0b34087812d24ad043e14b829506f21bd416694ff021e066c422410f852a0a5c1bc86f50c3e) (ReplayFast.packedGroup 6 0x304a1fac07f16210fc603f8a7e87df01fc5a943ed80fe2bfa1f4c07f184d0f8603f8bf287a701fc61c43c780fe2d8a1e1c07f155d0efe03f8b92874701fc54f43a180fe2fea1cec07f17f90e5e03f8b60872b01fc619439180fe2ab21c5c07f182d0dee03f8c3686f301fc51e437580fe2b021b8c07f15d10dbe03f8af486d701fc586436780fe15221b0c07f14e10d7e03f8b8886af01fc591433b80fe2b4219cc07f17410cce03f8966865301fc607432380fe2a9a18ac07f17ed0c0e03f8bdc85eb01fc59742f380fe2f42178c07f17b50bbe03f8bd685d701fc5d942e980fe2b7a171c07f13350b7e16f82e320f6121c75f42e38912121476142df882e4212167c2cf0d7a0b3414f846705be182c42b96e485bf0b3479d90fc859f0b34167889905a35a645a342cf8a6a0b3caf88f9116410b3e44c82cd81720b3405d8ab2859b01fc16680b91d9e1ae416794411dd90b3e05c80bb0ba62ae2166c07f017202ec55a8ecf2d323bb405c80bb156a0b3455895f115710b3603f8f911d9d0b1676d8716856f15ac176856c81235c7c1a383a680eb01d42b3802301224d02127ce2b07c239fa071c07f01c5013e027804b095d088e2ce85a30bea56b210fc153099d083e23387ea83b315dc36088bf0892215c0ec41ff868245f487a91d883c30a7cb3b407f80fe167a0a4c46908d62b4a08fd055209a0fd4705407f867201fa042d0591e5e141482a407fae2e46742a2811f049e1c442b8856d03fe156404287e300fe3d1a08fc2b7023e078410780bb0cb61c449c38339251a000c196814911a20b3403241e1841e4e1c31c843f0e220adc19c928d0006011411183d309c5047e388936b03c2087c08f41e1a4fe4dac2a28711056e4e1cb3781e1159a0b1458142cd86920fa2164c5770d76505a162c52b2531023e6eb8df0810f023c043845c8573380cae9903c80ff055403f42b78e224a440f0824f06725d547764205aae22f7c1028a16856b03044f942af853e55cc193833d2c5d085e2a88216802b14cc3e18014855b068c0d2916f1dad043e038810e85570a1421142a387ae55ccb2c91a511021e4214ec4e509d20082044c55f011109be153959883af075c01042699db2427c24490be84bb0684888849e849b0a7c42b4249876a54aa119c8d704dd06fe1189493092615cc227866f081e06fa113c09f1f710146028856a844b0514b5d403582de00d2111c32d15b1087e1968ada842f59a444291f8841f093c09783390a8a280c00141d78552075a105ce691c6a0afc72c41ed87ca149a056c1ed0d4901960328b5b015a2d2a032c0651682082c5ac86b928822ca2105c20b166a01bc5ab81671695019610580651669082e0378b5716964dac5a5820b0aae2d0423586c300de2d5c2a58b5b041e2c7429792f12d1e2d6419e81c4841f2d2c0378b570416155c5a0801916b21204594420b969612540378b570776082c5a08275225214e40b2802908ae115423984f902a622aa105cb4b00de2d5c2a780ad16b620249f88b1c815b01bc9b58b5680df01bc0568abb03c30cb408fc339000501be0568abb16b63b1443790dd169601bc5a09233166a156408f8b5903b7139c1dd411f96b602b45a58abb1d8a21bc86e806f13fa2d02056cb29015a2d6c3c48b4b2d860cc443790dd00de24ec5a0406f8ba601ba056c0f911be2d2a037d1a1166901962e98b4a80c7139c07b4061823e15c201ec039007600dc0328061007a3d8c6ed8ea7015a16142cb8ee100c60f9c20784151db24afc50485010bbe19742114063807200ec01e8ea71ec602b42cb8063006e376c571806f12de19ea056c063007200ec01e8ea71ec627bc16f8eab015a072c03783611dc210ec5dc8ed2815b018c01b8039007a376c7b1841501e20ad4097920b141214fc4ea406f929600e401e80371bb63d8c4fd916708863b62031c063006e00e401e8ddb015a01bc4a58039007a3b749928329141101be0318039007600f475380371bb63d8c20784bd1e8a076a031c037007200f46ed8f6300763a9c29a84bd00c605fc6ea406380760a149928423141100f601b820b007a0acc705850100c637b201ec8e5007600dc1058df5007a386c0f088d524aa083c001806f0dea1e7c097420f86560ccc89b8a088417082c07c82b303c2038401e81190a6a1b64107903f1f0e018e030806300ca26ca107c0770dea1bbc1e284a0841705e429a800302f61aac29f8a0883c30784472835b06b20ce419e92e1141107861e38037007637d4168835a83b719ec4fd41d98f76142c19341cb83c25272086c2ad1d81042e298852f03a500d60b88034816f055401983c5052e02dc0bd83cd02160a541768de502e2003c279915b021a152494a932d24aa233c8b7839702fa34841d28a3b06aa13ec6f481cb06ad0436325841c821702dc0b883870abe06e205bd70502aa00cc1e683c5052a0bb414b84d502160a4c0078de503b607941c3856d0aae043405b816d02de576c0ca81d913ba006c0228a9708ce082c29696d914d1082e022848f0fe621d498c410d83364bfc8b740b783ca0a540aa82ed0ada155c2a58387052e00cc1e283cd1bca076c51d9705074a0a4c0cf834f0692061c05b8029004e284408d843b01f20f54aae82d70536072c086820b0592130c7cb8f1519c25362105c5ab2462137422283f10b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6a08dc0350a960cac0ff8b4e82071b449d596972b7a484c1cf40f58aea49843c6868a81b31024ae6408d8f3e023495240d59eea3e4c6018f9a81a7401c02690591f32401c715814b0436023601b81b0806b079401a80d9069e0cac19a80f501a61d5c04680d50a6a41fc36881cf07b9023609c891b005a54f4ab48ab91666154c6f74035806a054c04680f581b20d3c19581a703460cd43ab815902ca0bdc67480f507da0f840a08a0681eb03c417b80f5169e0d0463a40f58c6a5b6c277408d869e046a01ac535011a0d3c0e281df0f6e24fc01a81a302a204a41a781a504c603640e287570dea077ca7f8285065603d48478ce90a4207b429481c703921244321824b253903d61a781a511de098c06c8757050a040c1a781a50eae0cd407a812d01e105061a083ee825b4b0c25e8dee820733a497a852703da56b407881c7039209a421184b4806b0364081803502ad03661a780d9028204b40d1414182820d3c06c81a501ba14d49de81e88283002c29a411b8526577a06cc0d90207062c06940d983a214d2069c34f034a05cc081833502ee05940b7811b01a633a40a082a71c25034e19a834f034a05bc081816502e605dc08d832b05260a3c0698e8f03fa0364a4c897f050633a42aa84790396381407884a3077e2c6c5f8801a83fb313c04688ee81b307f406c8ce9104e082a06cc3ed09662bac06c8ac883fb09441f38ce9049d034e148828f05260cd4081816502e605dc08d82e102560be429a81cf01d23edc83f81fd2e3e1bd4069825f083505060f2814104160f9c600882681eb03d455c420b84161fd47498c7329c507f636c83cd03fa0f242518d2119d23e548288dc11c31046e0c5818f025a3a5c29a834f0016046c37a42a79f6e14d213cc32d06e106b6196836a821304241f7414d829a06b44f5877084cf14e4af895ec84bb0cc43df42598c6a0e0445142018ab2068a051c0a325f9073e0ef83cd0375034e34984bb01a60d9cabb861902ee1a3c310825d02fa05fc35683651ba603c431682dd050a03e434a834f034a230c37a8975093e099c0e383e527ea04a4a638057074a09a4b46820101ae5abc25a91ed039e108a069c4bb0d264eec25180f101f23e5c86190d12196035c07d83b501a642dc24a849b259a3c548b796a284731c6c9049191008907beb598c0703a506060c084110309075e0f781d709b907be5ae834303dd083e0eb80e283df1c5c442879304b5075e19895692db207bc2e341b384365d5a0c3c0bb020d05061f696d9149d036e153907e813715d410740898aae010c0b4856d1afe00a4a738832810f0d04502917c80cf139c03381da80eb1fe487b40118112004414383c30b822982008c01101120cac4ac80692ad20f1a008c65b011200441aa800311ce24fc19680b911ae036c04d819b031a04e409783bb00ba274404f80e505da061c0eb808707fe02cc03a409b825e004406d80030cb60d5419680b90112130419e893f11ce18e4b04814101c2026c0b681a10ab213e4030843f0cc6211c86e82c48283022409a81411eba3bc47b989e1078e0b445964141835e3d5c6e4876f0c061ec418c83130436178c77d8dfb0f1e1e8a09ac65b1eea39ac70581af1b920254121876d1f76487411880b10532110c072904c81b7000c32d8355065a02e404484c101f224fc473819d0322065c06e88f11d0a0854118878727ee1a9c09a80c32a9200ac0c380db2a72012c46781b3092a133427e856502823dd482d8df31eae17e20a0c141063227843d886071eb906ce017890d09f20e6c22c4125869e0042044c089050e18e498880b9065a0d0c14f84f72ae63cfc42387bd0cc61e4c217825a81130f0c034833d0662022443790dd10ee490431c8125017206cc0ac812f2bfe46840174125866a44340fc4089ad860f0a017c41509f6190cb6c8a870a022c3c2e0806916760cf4286887719fa20dc092958304de1b549d590d72ca2142c11c80b90b860f04a638bf5036638ec25c802f0bce056421f801b025e096404482788a1b13ec9ae8414824b2fe42bb8501161e5c4cae483d7003604945f3450b84de4eacb8a80b88a031054b6c8a8705261054912806889f70cc420a44f78686481227ac29f15e113ce6d080d489df0fb44168aea89d357ec89d960289cb003ca5944e3a7ea507c10241b789ba06dc1e342dfae622e1c29881d2847f0554176411b8d9e4c3c1ac8853047e3dac08d807b046a25c447680f1118e0b7a270c2a1072d05a62ab816880ff01fc35a44c380fe130a0a1c07f0285041e03f810685b701fc16d44c580fe13120eec07f03b9136e03f84da86e701fc1b9440580fe1012109c07f0425137e03f8a9688a701fc22944dd80fe298a26bc07f1dc5134603f8ece899301fc6cb40e780fe039a25ac07f2d7112c603f8d50895f01fc7d444ad80fe38e221cc07f087112a603f84d0894f01fc2c444a580fe5a12251c07f1931128603f9372893b01fc92d449780fe1bda248c07f24b1123e03f9222891701fc90c448980fe2902243c07f1489121603f88fc890301fc51c447f80fe24d2239c07f1261117e03f896a88bb01fc4cf444d80fe2d22222c07f167910ee03f8a94885701fc555441d80fe294a20cc07f1511105e03f8ba6882b01fc5ff441380fe30aa205c07f1811101e03f8c1887f701fc5f443f780fe) (ReplayFast.packedGroup 6 0x37b40b68f1d02f63e5c18d8119055209fc7ae93f7001a088415d833d1f3624b4042830f06223f049528197033602b405b84bf06963e642498f8928a214142ad40858f5a1ebc3bd87750e5a01a41e3405d86920174006834f000601247a982bb06ea1b141228ced067a0a141a5841d2dae13448738885001e1e4c41b81dd04b610a4331405d869e0cc40014049801a0d3c00180850576022c02e83490442052c0d5876f0f62012418c408b80ba0d24042800d069e0b5c16a82a904fe022c06b83a5023200ca045c34f06920b5c154827f0d424fdc07c805d001a021411080030576052c057808b11ce06ac3b6876f0eea090c3d8830f06321b6406b80f70202522407e85850ba2066c267953b1c5a4354740842f086a431c85e88ef044e12fc42041019bf6124c11a9009076e0ecc7ff89151ff103f636c82e7291216142e8953b1e3103de47381971d0a03dc17394890ba23c6207bd4651bf5035e0a581ab0ee2088401d91ed05fe013402d81971df502be1a796c0811709ac02d805d001a0214110803b02960d3c16a91ed074a046402b405d80ba09ac0c880c50692065c0ce808b142200a4455408b80ba065c1358191019e035c006808504420d3c00182bb0116543407b8e2d1bbe37ec6f182e7015d022e0a58f0f1e72022c7ff40f79a0601760648349001a0d3c00180850576031c6708c7d0696543474080fb1cbe0174720812117b24e8c71b876102da053c722405d98fa0d2c07d834f031a03dc02e40fba92608b4b83844f092503de0a8809e80bb066c73f818d1c8a0d2ca86949318fa0d3c001805d013e05ec0808e7d0a0a136a02ec34f2c164fdc16a892d015a0a140bd8ee500ba02dca9681d6815f08bc9d18760813f06040c28573013e239c6d3408586920d2c07e8fa1001a3eac0a5834f0006021477a82e7020e0acc16a80af061e05b40c887b11b923192042c0f711ce00341a78003031a065c0cd80851cb606e47ef842f086a3f644778fd3097e0eea07bc00d069e000c14b829501ee06340cb819b01f503de07e8fa1001a0d3c0018ef505ce041c15982d5015e06440ca80f681fb0d3c13284c1001a052c001833d020e1b1407e800f030e0cb405c40fd845a079c142875709260a6472d8df501ca02547ec976f085e45c207dce5b010a3f7c0a8842f086a00847ec83bd1fa503de77a8e5b1fbe032421a8fd301ee3e8417385531bf903de07e881b042216ccad486f502e23b92057c14b1f563bd47908fa101170b9c11e822e810b3c8472d8cf31d4d012636c82cc801b3dd40068e0b009206440ca818d1cd641647ab8f01019206ac3b5876d0eb21d3c21a9047010a25140b68eb8810b12540b681751d72415408880ae80930d240248f01032e066c7359059010a10d461d9046810b3cbc0248f01032e39ac7ba80c9033641640428349001a382c82783bb295203ec2178d75208e413475c8869077a054401940499e5e02141a48f75069e0cf4142811d009604fc045819d1cd60324bb381ab29161dac3b887590eca38a43fb84950d9613fc150855d0f560f2c0f581850092413c96b947f015f4b3481f40498ac601248268dcd207d022e08e800d2a92382a006c0af069e000c1a582431f7608c4006834f0006196c2da8134801b3dd4045904d035e1dac08f876d243a1d6404283490696003406e82971cd62c3c217818b11d6416419b84b701ed047e0cb819b1cd610bc82c400d9eea033c0578f010246003407980eb01623cbc75c8171023d048e7808f751eae413406780af024612540c58e6b032206740618f2f20b2024c8ae881100120f9ca62904683174134057809500124b3419b408b86920d2c1a780031eea033c0d782431f764fec7f7804d04621dbc01b950d20b6087412b904f047e109c75c8f0101d60cb42ee40859eea0d2c1a78003001e02140d78e0b1aaa0cf43b6921d048624fc4738fbb046203a4478904d1cd609dc2178132810b003c7ba834906960d3c001812d1f7600ec0c58215046a08b40dd86f51ab2416c7f784cb009a12c4273960709b6022c75c816d02f6246c0428f570ac64c0c826408b835e1db43a782c122c2022c797818d1e01062e1a5800f092504b611884928237188c30d840f06d1040e1f1915481670d54009835880eb00c4014802d29fa532410280c280df1a5434e831d03bd00267058009207d00d601a8293094900d619a83f4802707940098534804711941bd4013806a152c1a7828500ea0cd408180230016004c37a81df0d5a170c3dc86390cc2211c86e87150d8a01bc7a0837480470d3c01a8075066a040c195854b050a157401186390166170c08d84b51f65046e34186c50d86127479f84a8816719844258847102a437438a86c3093a0dc496893370629008e0b286fb269214f41ef86930d4e1a6c23b847529fe356444e9121063a0f3414c82c30306484c059819f00461d5c131826d0b02071a081c2850656040c19f86350a960a1443b886f106e437433097230b86356408d83850035046e9a4855c820718d4195800b0dea170cbbd4075806a152c08d807509020de436c834f06560cd41fa829f1e7e0e44148810306f647e44418ba3072a1ab4009839d0253596c1784075823600d42a5834f06560cd403a86432db22944148810316121b04a1c407580ea0a440818c230d825b4203ac0750686)) (q (ReplayFast.packedGroup 6 0xeb4223404d82de0a540098177066a012c02e838702e6000c1958293001e0a5c0b281630186069c2b1804d017201ae28089dd008a105c537829f06861314897404d8006069c2b18d211ba635241c3800f009a5264a9e82f71b8600c416694af00be223415c830b0b41017e022801b059e137a02ec153031e0ada026cdd30cb6069c6a485631a4201344468dbf1f0a356c3f38f8e809b34846a4865b03561dc43f4848313ba3db4225404b80260a542b585710156063c0ab404980060d5201ec2930006577a010c6b907a5003626b845306e63ba426f400386920034024834f0006054c01e80ad004204e201ec00d009208c400184270336065c1444003801a066c1dd834f000600f4258800d03360eec1a782d912364c4c29a403d801a066c1dd81df0a690086016953c801b0034010804b1df6086c0268ef1007a377c067803706963f040248231069e000c0d581b10eda1dbc1d2921d0e9e0d2402e8e4129c611041f38f0f2a1a3c6468a83b31e1a4e2c784405d832223c40ce8ee711c63a1c0aa83bb023212c2025c34b00960122010c34b00920084025c34927f500860068021043608a4035805d069600f402490091bf654347ff804b1cbe559404a876d243a52fc05884c71ff1012e006802104360d2c11490091a56012411880dd0532549c333849e8043017401e800d1f8201241a7802124aa45246c1805f05ce37ec06780371a4e012c0248231069e000cab281b10ed61db41d28747243a01b472f970129c6091c1e886110e620faa036c11911e1008602e834b007a00347e0804904620d3c001802105320314072806d2aca1dbc3d8808480db012c7e082e105ce4fec6fd8fff006e37349818ff90b2e4022010c05d00960d2c01e800d1f820124118834f00060a5c02f82e105ce4fec6fd8037019e55940d8876d074a1d3c01088191d56055480083b507723ffca86900880bf017401e800d1f82017c063973b069e01b4001405f801a0d3c001819100be0216187806d85660d24083405f8f5a1ec43ac876f029e45646f1405d869600f40068fc1009208c41a7800300ba01b406e819105323c74079805f0692247408381f70ec1017e10d805f22923d72036cded006e012400680c700da0214114821b1f363d740de820d258d02166f68037018e01b47c78e53012a012c024800d069e000c0528e9d010a3e6c04583a9075e3e247c38363273d022e01b8735291e487415994bf11aa3e1a042cf8f1bda394c04a80c7006e012400685c3076e286c8b5948f0e8a4a9415994e3297e02dca9e83e71f0e239c7d3406d80960124118800d069e000c072950d05323e6c11480a51d3a02dc7c992a5077245aa01ec34b00da0124006834f000604b4a32808b010a0b849fd8121007a317405e403d81920b84007809d05ce3ffcab2876d0ede1d3c40c8eab016e0184800803d025e0c1c124409d80b63f0477d821b1e1e50742c2865b036a37343b78f090f92165c78c83b70bb645943e54085809204b4a32808b001e01b4006834f000602747208cb5019202f4a0e85c51df6086cbab82b3057a2b8c74380b701090276024812d00da0034045809f013a05b4057950d017a44c434783d4815f3f04a0e85c519c2012c11295651bfa3aac76c8771092a086ca6f8ecd21b2271a04fc12d015e02f4670948b013e089405b8e8a813f3384a458f39025a196c04f82b31e7a2b8c1f3814c817b54340df40af98fa59e4663409f99c25074a4585c503663c92045c00f069e360caae80b700525734042d29b0a6901b60068fc100923bc402e834b025a51940428e5300da05b478e80f3123a1d843da808b24aa45241598f5d04360c3a045c00d123a1d7c024805f296e4a942cb950d1f0e1d347c7406d809204b4006834f00da000a042c049001a0d3c001812d28ca02dc036ce9d1b0603ac098805f8452086c7cd8f5d0bc2171202ec2e114623dca024c00d069e000c0248cf11ea60aec110805d011637b40428e9d0692017c04f8ef101d64f647b9822d04ca2844b83821101f6124c01486551f1e03641d78f8680bf01241a7800d00ba01b40458ded01c2017c0018f53057600ec6788f9301aa0ed41d883ab1f1e3e1c7c494932a1a046c2ca85ff0205027e1a78049010a01740458ded01c20e946788153031a015c010809f046a3e3c1db8f9a810b0d24024834f00ba022c6f680e1074a33c405780851ee608b41328a112e0e084407d8da1092600a432a8f8f02aa03645094085869e000c0838049069e01740458ded01c20e9405e82d7055209fc0578f73010a046411a8020815f01241a7800d00ba01b40458ded01c2017c1d280031ea60aec01d891b02a2008411a8f9b01aa0eb425f8f8881173d4c121800280bb0d3c00180491ea601741218dec80bb01741a793f700920b5405e82d7055209fc0458f7303360d2c0cb8e53015e24b47cd891b1eba0a1406b829501ee12fc7c494510b4e083a07bd2a5097604ba06bc05d069e4fdc02482d5017a0b5c154827f01163dcc0cd834b032e394c057892d1236124c05b8a35254a04ba057cf9902a201ec2178f8e811701241a7805d017a0b5c154827f1eba013435382d52c1600347a9822100060aec01d8119048637b40708085046a01ec4b8807700423e3c1b683cd1ca63e4c0668632810b01241a78003017a0b5c16a8f530486) (q (ReplayFast.packedGroup 6 0xcc4870403580262ce457282a10d8a0d041ec403180622a6c019d6d9002500c6018801300661f3c5a7403380662bec19a81f90392004c1559574806700c429a8013065e0a7c44c8703169e21d443784f715360d1c3df81590066308ca7c93ab00e63072019c5772cb61b045008bef022a3012018c0130a5a301429496c310de43748d0922b17dd008e3618e888027104c019802314e6004a011c0230716004c178846900660fd40188559026e0d240d1975502b20a7c19588388067004c2ac801305b6139c25d4031804615441c540238826174c009c39d00260e5c1a486c30aa6008c1c8847d006100362ab800c80630e742a98031073a1b0c011839100260e5c01982f101b61e7410988830ffa270a019c3f50062008c1c8839d0d861e7414f8129110500c61ce86c300460e44009839706f61b541a496eb07ea0774165402380260e5c1a392ff073a0fd4009839700621b0c14f8033071611ac1eb8035072a53e401140358aea5a1a019c013072e00c43688347021a032c2094031873a0fd40098397053e2c3c209855300620e2c0b285392b2a0bc4231837a80630e74587855307ae0e7423583f50d860a7c00981dd0a2e05740ad80310c16215c44196ec806309441cb848106f2505c16485790af60dec393872304121e0c3b781fb035e332a009c2e100fe2c3c1ce83412c22220c17084e100260e5496882f12cb60dea001d27300064bfa009c88301360bc2007c3a920863f4415f8ed0800f001c00780130a8614d2015c43b09b6020c1b7402185d629cc1744013800e192c149800f052a0a5c00182850042004c22882c71d1a0a042b891d70a96030c26a95b90066054c0cf815902e605842aa93d30836233420f8317286a50741bf83cf0b864e7c018860905ee1adc0f3941d066a0cac015803507b600f44d794471c3a292a01ec1d304fa2a3a01acf33005d00ae1958035068610741f8802b083100d619587c1064900c627481c70536097422984d709921c62010c007001e075429a400d82ca0692003c0070091002692e8020800f00d4018833506560a4c0078009001a001c02591b70aa20a4c007804d0d860b2c1e183f10a5600f408e805c8097074c025848b0a3a10ea025c531060a21bc88e88c92dd22a02003c009000e0cd40098293000614e4156400d80361b0c2a9805f1e66050a004c0350062004c19a832b0526003c142854b001213542b1800d0096006c3e9804c80971ae402596d10285012e35c86452ace016c015c467053e0b2c07a832308c25074215400d8a021b0c02f86c3053e0b2c53e83c30f32118410c40098a9600d4018801306560a4c007800d0ae214a429c80090a0200ac23586c30096017e1658a6e809749ec8ba930b0a3a0f0a015ca930a3a2e1a004c003002600342b8817d02fe01840188007066a0a4c14b865b00960664a4180c305ee31dc0158093014e5204a4c8583283a0e241728f6109061b7c004404b866a000c0098035001a15c4294854b0062001c1958293033e047402587950d72050c02ec04d2caa20343fe966b00b714741f8404d8a3a1062025c01300c2000c003819f025600cc1d2857102fa25d40bf80350062196c026879f00b60234185804a809b15c429c81d300660e9414b865b00ee374c69089752d1a016c8f6830b1c16012e0c58e6a801b19c400680130ac2115414a80ab0cd219bc01a8007066a0a4c0078557009645bc095818300be1444ae68697005600a41cd8a110b7236d45f084c28097000c149800f052e067c9bd80c3093e1e7c0158c770706017c6da83f91b110036009856108aa0a5405586690cde00d40038003066a0a4c0078297001a067c9bd80c3093e00ac63b838300be25646b88c5107f235ea006c5570ac245bc095818312b2144400682df1af500d60038013000628d41004031800e000c0098335001e0b34aff8335001e02e40098293006a00c40258149009a1544978404d8a5e07d2025d6d9149900c619a8031059900d60078335059a004c149865b006a0ba41b8833b06863ba41b780318a720222003c00300260cd41958293001e0a540ac817702de012c1c3805d006219c4333866d079a15b42a5804d059a31dc17b83a7015252640e18421000e0f3c11186050b620bec14d806b0292145a035ca4d1a622b82026c0310ce205cc00981770ada152c2e1816f066a012c1c3815900060cac149800f00da013402f806b001a144c0b28f371542074a006c557001901ae2b6854b02b2059403584bd12720b7c0db406d806219c40b9801302ee15b42a5833502de012c1e6866d0cce0a5402e838702b2000c195800f18ee0bdc1d380a92932070c2108007079e3a5411186050b620bec14d89dd008a006c233851704ba0d7a026c01302ee00c4338856d0a960cd40b7804b070e05641958293001e13244ac816500be144c0e985310f2900c60b78295002605dc19a804b00ba35241c3817300060cac149800f052e196c02683c5298a0ff474a83830b0a00ac01880c32a7a08ec6388dcf29d21a3c1d3844f14220b342b68d210a96021402f806d0fa61322036c00f066a000c009817702de012c14a805d009a0ff41e28383006254f4a7483a705263524a6282970056030c63881731b9e3a5411d868f089e28441668d211162226c040806d23d902164ac88b1113602049af806da606) (ReplayFast.packedGroup 6 0x15442588f3e81070fb42588082809b032402680b701ad013602683ed07460fbc36284970801013603a80c907de14d4054804d0c420fa406c80b7074503662018c2507c103260218534815f0a1c20e406b866209e2022c03900763a8a013c18300325924013810501be07cc035401f8aa2113200dc29f0d7211ac06e8dab0499005e2e1847a802b15ec2bc97031985002e07093110016005c0708015003e010c02286350662442c3808a4910de447415780cb00365a64534401f8016005c00a801f015e0cbc14f8f3f14de032c35c80d914d102be00580f7003e005c5248015068608e200fc00b0a96003400f8551158d007e14f800b0a96003400b80e1002a007c534854f04ba006c0ac83492bfd007eb6c8014802f002c07080af002a0cc400f80e10016005c05680c90a9e00f400d40c98016005c2a5800d002a2e1c7568b82803f005407080ad0c6a0d1c198833f10ee21bc41b90dd003e032200bc0f50016032c0708015015e2e1cb768885110245fc39580951d8a03e45638017003503e67629657158e09bc5c140f581c203d4060801b01f2005207ac0e1001602bc070801501ea005c00d80f9ad32011207ac01501ea02e45cf832f0d82254c04a40f5802a1ae406cd0e90089002e29a80150662005407a8343067a0384021833f10ee21bc8bf90dd001603268d0801a801704dc49283a714d6030406484eb09da002c06c40c981922e3207ac06900290386001801501ea22645648003002a03d444c80e101ef032c56340e181ea0d0436280150006038429d804481eb000c5588b1b01ea032c58c40f5802a0cbc31f804481d70cbc87f864310ee30a4a1c4015802a0efa074c46b053e0934943846d1835005607b801b01960d7c2a786c301ea0d5c00a836108024c4419d401581ea0d5c057825101960d7c07b83d701d6018420b80f70036117c19986390382470c8d9840d02ba056c2bc857b09b20052057c0431caa0bf414780bf015e03a207bc0f906c20d0c07b833b01ea0d5c09b804b0692105c10089ab02b203ee44090f3250d03e607a803d06ad03de07a8a7306ad03d617083570682000c19d80f52ce6476207ac4df077e152c00681db06be153c00d40f3800e49ca049c077012503ae1c6801b06c2137c1c990d70671032e2ab800c805301141758909097100362e9800d04ea00a4065912929ce140a065c00d02ca58da006c6fb001a032c29c96070d261a9c34d856d0ad6054c10f9535069a080c9bf400d81d61bec29c96070ad21a4c34d800d043d03ae29c81690052539cb3a81650866000cada40e781e2078c58d40e5821614ac22940e1853e23da06fd5cd0305037623595eb0381036e179894705d103661a5818881af039c09740d5aad20fba069ca8b0b5d033e344829b0bd903260f3955b0b8645b201fc7212465004e01f9700800f001c009404d809a004a030c0610025031e087801280a7014c00940c3838a004a05fc65b02bd02f609e801280e301c400940438086004a02fc05f002501260248012816f385c00940198032004a058c167002502be32d9118815b494c00940ab8cb61012031c063002502a62728012814f23ec00940a58cb624fa04fc65b11cd0276b0180128137561c0094095ace2004a049c8c100250236055801280bb0174009407980f2004a045d2070025011e02380128113187c00940878be6004a042c5e900250206335801280ff1994009407d8caa004a03bc64b002501d6323801280e717f4009406f88a2004a036c457002501ae33d801280cf15444054063800e3ada030c0071ca9017e087845a80bb001c1ac405b81be01d2026c007240d012e2ac80668093001c2554033800e0c02016c551107d004e0248033009a15440168bb10026190c2ac8067175e2c3a019c04d0a9a00cc0098643009200b453d8331010e559c5958b0f040e0bf40ef804a809b016cab4804c80b70cc4009404d805a074c0168b2b001a012601680f0806b0d24b66403180920d6a016c031006a004c298852d0a5200b4026834900b62c3c02e8af109ea0cbc32187bf02b2559caff87a680bb004c19a81f903920aac1a8405b8692012c36897551caa4bfc031869503be1bbc17e832b15e22f94278823515221b0c13982b6809b004c1be8b450c2e1b14031800317ca2bc4233832f03c22204b08402dabe200b4006827b161d00361a4800d0aae05940d1804d03520c7a026c1650e26099a01ec3490ab23a5c0898f4d017e0a7201ac031006a2c3c35c8013172200f4a208240807b00c401a8b0f01762e449888349009a00f402d812b06aa05dc0d1405b961e2e44988804d09760d2402d84f9074a0d540bf817706b21e9c0d2875701a5016e1a495ff02ee5d5201ecf97035e1dac3ac803d1afe125409b8f15027e049a026c6b90026152c87496d515e100f61a4908d02560d641aa82f71e2a41543ab807d05163b7201ac013040e00d4016c003289205a42ab816506960d24014802d225212eca739649034100d600180630026081c01a86d12eaa3954195803d00961a5435081cf03be01bc278830903061e9c0ac89ae809739541a486d100061e2c9bf94f5045a45bc07482b7091a063c0708182807b004c5f28f3b263100d6009803515e22d145f2832f17e100d60098469006a1b0c2a7803d157e0a7c19790e0807b153c36180130542)))) (q (q (ReplayFast.packedGroup 6 0x14065845308d2000c26886b90176061c247961503b20cf426480e30036009425384e3003e170c16993e70a525cb2012c01b009a001405d847f08e6000c00b80cb08a611a426886b9277e00fc2a792330baa175c18693e71106211c126802519c9006e0268005017611fc23980170006032c22984d10a961564b7684d70036220a002d311002e01340658029000a0d2435c836f00560a7c01e83fb09b2119c3d480ef06520fdc9d595bd04125a5c02b89f2805300141a486b9009a4c4401493bf09b2153c91985c32afa220c00587fd2cd6047417b83a703ce5264a708065095a0f6c9d580aa805300a4988800508d20d2400b804d0082016c01e806b053e18e40ec890707420c549d595bd04125a5c15a80578bca04ac02b8fbe80b70d2400b804d083204dc36b85590b260a7c31c832d08e2076426983990855010612880292622001402d83490d72005c14f83431356029c441832b057a01ac50080a32bfe576c6444029a622001423483490d72005c026802906e257fc01e8159083a0d0c0334029809a4c4400286b9277e13642a785c30b9210341b5838d275616fc20e81e7015e0f6a002c04d000a4c4417440058116005c065804d000a00a44418599246601d2014c005011601041a480170196013424596ed110243cc35c845d05c6074c1f8834301d10016159808b000a01041a486b9002e032c026808311060bbc25080db2b7a4eacabf85c32bfa00a2041c041002e032c02680828117010405440058b920104026800505d5010600b804d008200f41f8405b809a022c02d80b705dd016e02d801701960134066408b8166022c02d80170196013405b80c9019b4eac06085c309164dda064c34901960e841fb836b053e57fc23484af02b215440d68516816f0d2400b80cb009a1724acf823726ee079c1c6854b231a122a059c08b00b6005c065804d04de29cc1d0848b0b924dda045c49500b6005c065804d011609bc24596ed26ee220c2e4881f2b560bba045c01701960134250805b0116074c174829f0a9e11249bb963505dd022e00b80cb009a1254ad5886121ba020e24596ec80b7005c065805b01060104059808b03a501061a48017009a29ccaff82e902b20d0c02040b380b602a602682ea8117020c1a49311009a48cc441808b068611ac35c854f0ffa013c44288370f26121431c83f30b165d142ea85d7019a12647be408b8d72153c200408380b601341f8405b86921ae400b80cb009a016c21d803f083229ccaff841d053e0cb40ac8327234a2224218405b8692005c0419311068626ac45c8f71110a170c26a84d90a0e022c00580a7065601ac9b881370dae1564a7b89a9034e016c2b740a79356220487983430692005c02690ef1c2a58bc1b840a3814a0d4a045c6372c7e14ac6bc40838d72005c065804d06863dc426c83fb14e600aa03ac3430875019602685c3095a172c21c80bb27560192026c0750d72020c43790dd0862022c988808b066201d402685c90b86020c437911d002e032c05393ab01460abc57740a781160cc403a808310de4374b76911d002e032c31a910b149a0abc1a240a3811601d402685c90b86020c43790dd002e032c9d591a117c5022e0518075010621bc86e85990682005c06581d3066a01d402685cb181a17242e1808310de4374b76854b0b320cf45a1891712263044a0f84e304663cdc005810b0115028e03a804d0b92170c041886f21ba5bb42a58599002e032c2d781d3067a2d0c60882cf09c63cda026c075010621bc86e96ed0a9621d440f8877106e1ae400b8635255614a4026409d865e2b82026c075010621bc86e96ed0a9621d440f8877106e1ae400b8635285e0134955408b80ea1ae40418875103e1fcc26c80cf08ce215cad595dd028e21dc41b86350baa175c0128cec81070cc419f40758106005c06580748107005c31a80cb01064c4401786c301720cbc48694388107005c018832b066a0cfc05c9203065e032c15780758b820cc4596863f168d01a60658016809b1354283404181f6166201ac10b01ca0dca00bc0170082102c2e08034808303c402680350d8a0b840a08469054201042ba88571106351a026c52d08d200d415080410d8a4c1201ac01701e2013459f83ef0a5a00d4a7680f2806b010402683ef0c7603c400b8b3f15720cbc49d4017806a03c4026801700820f8406983ee806b013400b83310b822ccc9ae86c310de43740344017808211bc0b293492456456c00585290a6a03c41bb8035054a01d41e78007014e027421f801680eb12c412c808280830104026c3490165010629a804d0006010405440698e2e1c542a980a28083170403a8ab9053e01a412e833d02b2010407583cf07ae309459f404180821ab42a588dd27ea552c1158c2501ce0ac430c92fa80eb01042e0810916661b0c2a98952808301d405b88c70192035c003808b01aa190c36280070116281c5f68a8303e2010206bc8c70325035608b8a4e8193021c35686cf0ddd02a6001806515ee226402640a386822cca026c99300060134041c4b101a901360418347009a14d436894f9021a0fa42bb86c101521c54442917f106e18e4b8980c90b86028c32795c90015028e356916d0da254a496280a31bcd032636085a9084a197a054c491006a125a041c3a307da0a7c04186c307c202a401a840a8153) (q (ReplayFast.packedGroup 5 0x4600280071e3e395c7d2976704a63e740308062801f005c0028031000e0acc008854300de024c04d807d276e56eca32817911aa45946318c9f1c86150462f8e3f157a003c8f6400980121c72008c017000a002c322805d067a00040658061002200b422940118022002a00fc01f00231904002803106561c1c437911d0022017200fc26108a5005600280608003001400b800705661b64058805300320224021808700e6021406380c327720004a038abd002a01b403f8081008e02342888051000a001c3a1813b033a02540ca819b18c657ec6f58e4f036a47b4a02876b1eb21d1c738901d2a2e3fea00ac005002e014c06380070566021ca038abd0db2021400080b1277201cc0218089003202f402a94050dd61ba418e821f018a390c71f8c5f0d521d248f64013800a001c9124011867a55ca002c017019600440e980050096032c001801100260fec04e86352ad2442c59880251501004e002804b0196000c0088467002a0dbc245829f2342112444183f70046004c194401581961b0c00180110aa6136c4a940118022005a009d2d10009004627f80050096007c245801307ae005401080112e260162008c0050096007c00a84ff0916000c035801103fe10640128444804311a4002800306e20a7c22483a10aea4b4418a401587ae13fc002804b003e122c009800308d21b0c91981c1110a220c0ac87fd009e008424280152e25008623487fd009e056414f88570c16005401c803b006e0cb43d0401f802614b4a764013803e004c8db800a802700a400f800500420b841a480031caa0cc404f8fb7014a00ac0178f75035e1dac3b68747243a00146aa8e550da20d240198e6b0026382c05a84f3061100be1708635007a3d4c0179779014100f600286d106920b8436c8755044200bc6788e9d22de0e9c07f402f800a1b640d7814b107500ae00286d91efa40e47e581af0296088441d40298052008600f80030aa20f5c2e080eb1565007e00f802b00420bac0608639042e0bba010c02107e20d0c31c832d0545008600f80210057007c1a486c30a9e00ac001835506560fc416582e88057007c014c017004b001417e86ed0dea024405f812b00f5007e00b80050006012c00f844506e201ac1a086390545007e00182f51b3a0ba200dc04b002d00461a1911502664e142849712800b00140088251002e013400d83c70c72032c2038489090e15441eb821707a6030486b957f005e0e341ae923323860704442857b02b605743f08723087a10dc3a58096803701340028303002e013400285af11060a8436280cb080e12242438a011b56216a002c639009a00141b9804d002e) (ReplayFast.packedGroup 4 0x1bd406182b300f2001c02f806d001e06440c6803102de3524029807102e61d0c35781b50ee21e5c092828d0022371c0478253293237e2008c017000a0034029800700021bd40388031056601e402f806d001e030c0c6816f1a921abc0c880d1006e06c40028017001a0064005864500021bd402f843f00e2014c6d890d3076605aa007c005002e13c40388089001e45bc013400faa9222ac00e8182801b001402e8005002e0004007800d067a01240058035003d003e19e8017000a00042a580490bd6002a000c0170196001403080110016003c00080348023005c002800f0a5200c400382b307ce01bc049809b00fa4edcadd946502e605e446a91650022095401081451c9238c42168eb0804300140038c9f036a1dc43f480230042411a011c005000e327c0da876f0ed639941598e6720163ed47958045088e258c759809901da1ce40e6838f0e3d004600b8005000e01bc049800f0a52026c9db9465193e01f4add916505662354018817902e601dc1f380110046052c0da87710f2e271c71e89631c660a34129806100c63aa2011c017000a0f9c03b806f0126003c294800701364edca32803102e605e415995bb11aa01f48b28e2f00230afc0088e231c8e10b47a44011800a0afc0a38007193e06d43b887e900223f64010c0052e19))) (q (ReplayFast.packedGroup 3 0xc402e86b906560cf432192d4800f001c9398001000a005c009800906e2584444091b1019601841b784d100a65952004c0130011003619580308013005c00280010012002c05885d301720dbc17486b9254100260038017000a000400c804900de0b1c04d85c30a9601f4009800300120dac018805d110a2204195819b22fe43cc26888672ab60c841b881e704e1000600280610001001e00280068003001400b8001001a1bd4159807900be01b4007803100a601c40b9801f003a0044703401f802e001400680010dea030c1598079000e017c036800f03220634018816f00e2014c7a88c5e803b005c002800d0002) (q (ReplayFast.packedGroup 2 0xc00a800f15c22adc5f881d2800b002400b800500a5003e00d80098012000c0008017000a001c8db80cb001e00441a180ad149900460008003002e002400380b901961ae438b88810e5607ba007c009000e005c00080030172032c8db8f428017002432080068013002c0008003002e001400380190172) (ReplayFast.packedGroup 1 0x3480090006003c00081490002000c00a80070016003400280132d1e24ec3628ab28013001c00680050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36923 : (runProg 6 (evenMask 217) (s36923,get4 s36923 0) p36923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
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
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h29 h39 h48 h58 h63 h64 h78 h79 h86 h92 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u63 (R u53 (R u39 Z2820 39) 53) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u21 := (R u53 (R u29 (R u22 Z1032 22) 29) 53)
  have good : Claims4 f s36923 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R (R Z7626 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z952,(R Z4661 u48 48),Z952,Z952⟩,⟨Z1948,(R Z5817 u48 48),Z1948,Z1948⟩,⟨Z2714,(R (R Z6828 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z166 68),Z3882,(R (R Z7781 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1180,Z5277,Z1180,Z1180⟩,⟨Z2141,Z6114,Z2141,Z2141⟩,⟨(R u57 Z2921 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4322,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5403,Z1393,Z1393⟩,⟨Z2296,Z6378,Z2296,Z2296⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z7247 u64 64) u92 92) u128 128),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4566 u106 106),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1750,Z5681,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6600 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,(R Z7463 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,Z7674,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z4684,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,(R Z5841 u48 48),Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4190,Z7808,(R u65 Z208 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5298,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2202,Z6182,Z2202,Z2202⟩,⟨(R u121 Z2941 121),Z7087,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4344 u48 48),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R u29 (R Z1469 u21 21) 29) u61 61),Z5451,(R (R u29 (R Z1469 u21 21) 29) u61 61),(R (R u29 (R Z1469 u21 21) 29) u61 61)⟩,⟨Z2344,Z6438,Z2344,Z2344⟩,⟨Z3319,(R (R Z7319 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4584 u106 106),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R Z1816 u103 103),Z5700,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2610,(R (R Z6672 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3568,(R (R Z7500 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3808,(R Z7712 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1090 22),Z4721,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u39 Z2031 39),Z5962,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u53 Z2761 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4232,Z7837,(R u79 Z321 79)⟩,⟨Z1305,Z5325,Z1305,Z1305⟩,⟨Z2225,Z6274,Z2225,Z2225⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7140,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u4 Z554 4),Z4478,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5482,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2388,(R Z6501 u92 92),Z2388,Z2388⟩,⟨Z3372,(R (R Z7394 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),Z4609,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R (R Z5768 u48 48) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,(R Z6716 u80 80),Z2665,Z2665⟩,⟨Z3596,Z7527,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3858,Z7746,(R u4 Z148 4)⟩,⟨Z1157,Z5219,Z1157,Z1157⟩,⟨(R Z2081 u103 103),(R (R Z6026 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R Z2881 u55 55) u64 64),Z6976,(R (R Z2881 u55 55) u64 64),(R (R Z2881 u55 55) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4280,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1341,Z5382,Z1341,Z1341⟩,⟨(R Z2267 u48 48),(R Z6333 u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7172 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4501,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u1 Z1668 1),Z5504,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2482,Z6546,Z2482,Z2482⟩,⟨Z3428,(R Z7430 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z914,Z4637,Z914,Z914⟩,⟨(R u117 Z1907 117),Z5790,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2693,Z6773,Z2693,Z2693⟩,⟨Z3684,(R (R Z7566 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R (R Z7632 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z961,(R Z4665 u48 48),Z961,Z961⟩,⟨Z1957,(R Z5821 u48 48),Z1957,Z1957⟩,⟨Z2718,(R Z6836 u92 92),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z170 68),Z3886,(R (R Z7790 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u22 Z1195 22),Z5283,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2151,Z6133,Z2151,Z2151⟩,⟨(R u57 Z2928 57),Z7062,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z436,(R Z4331 u106 106),Z436,Z436⟩,⟨Z1404,Z5408,Z1404,Z1404⟩,⟨Z2304,Z6394,Z2304,Z2304⟩,⟨(R (R Z3184 u58 58) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4570 u106 106),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1763 u106 106),Z5685,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2581 u58 58),(R (R Z6628 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3530,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R (R Z7684 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),Z4693,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u39 Z1981 39),(R Z5847 u48 48),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u117 Z2749 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4208,(R (R Z7816 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),Z5304,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6210,Z2210,Z2210⟩,⟨(R u121 Z2945 121),Z7101,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4352,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R u29 (R Z1473 u21 21) 29) u61 61),(R Z5467 u106 106),(R (R u29 (R Z1473 u21 21) 29) u61 61),(R (R u29 (R Z1473 u21 21) 29) u61 61)⟩,⟨Z2348,(R (R Z6446 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3327,(R (R Z7342 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),(R Z4594 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1825 4),(R Z5753 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2634 u55 55),Z6682,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3575,Z7508,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3827,(R Z7719 u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u22 (R Z1097 u21 21) 22),Z5196,(R u22 (R Z1097 u21 21) 22),(R u22 (R Z1097 u21 21) 22)⟩,⟨Z2046,Z5978,Z2046,Z2046⟩,⟨(R u117 Z2781 117),(R Z6934 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4238,Z7843,(R u4 Z339 4)⟩,⟨(R Z1313 u58 58),(R Z5356 u48 48),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2236,(R Z6294 u80 80),Z2236,Z2236⟩,⟨(R u57 Z3014 57),(R (R Z7144 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4484,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5486,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R Z2395 u106 106),(R Z6510 u92 92),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3384,(R Z7404 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z864,Z4614,Z864,Z864⟩,⟨(R u68 Z1862 68),(R (R Z5772 u48 48) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,(R (R Z6730 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3635,Z7537,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,Z7756,(R u4 Z152 4)⟩,⟨Z1162,Z5250,Z1162,Z1162⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2895,(R Z6989 u92 92),Z2895,Z2895⟩⟩,⟨⟨Z387,(R Z4288 u48 48),Z387,Z387⟩,⟨Z1355,Z5388,Z1355,Z1355⟩,⟨Z2275,(R Z6340 u80 80),Z2275,Z2275⟩,⟨Z3086,(R (R Z7191 u80 80) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z638 79),Z4506,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1698 65),(R Z5666 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u80 80),Z6562,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3446,(R (R Z7437 u80 80) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z919,Z4642,Z919,Z919⟩,⟨Z1928,Z5794,Z1928,Z1928⟩,⟨Z2697,(R Z6787 u80 80),Z2697,Z2697⟩,⟨Z3692,(R Z7582 u92 92),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7641 u92 92),(R u1 Z14 1)⟩,⟨Z968,Z4673,Z968,Z968⟩,⟨Z1965,Z5829,Z1965,Z1965⟩,⟨(R (R (R u53 (R Z2736 u21 21) 53) u55 55) u61 61),Z6853,(R (R (R u53 (R Z2736 u21 21) 53) u55 55) u61 61),(R (R (R u53 (R Z2736 u21 21) 53) u55 55) u61 61)⟩⟩,⟨⟨(R u68 Z174 68),Z3914,(R (R Z7796 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u96 Z1216 96),Z5288,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2160 u58 58),Z6154,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2932 121),(R Z7073 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4336,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1416 u32 32),Z5413,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R Z2318 u61 61),(R Z6406 u92 92),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3208 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4576 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u39 Z1770 39),(R Z5690 u48 48),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2585 u58 58),Z6642,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3538,(R Z7479 u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3793,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4700,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u39 Z1988 39),Z5857,(R u39 Z1988 39),(R u39 Z1988 39)⟩,⟨Z2753,(R Z6890 u92 92),Z2753,Z2753⟩⟩,⟨⟨(R Z250 u14 14),Z4217,(R (R Z7822 u64 64) u128 128),(R Z250 u14 14)⟩,⟨(R Z1282 u93 93),Z5315,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2216,Z6224,Z2216,Z2216⟩,⟨(R u121 Z2977 121),(R Z7121 u92 92),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4361,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u29 (R u22 Z1509 22) 29),Z5473,(R u29 (R u22 Z1509 22) 29),(R u29 (R u22 Z1509 22) 29)⟩,⟨Z2365,Z6482,Z2365,Z2365⟩,⟨Z3339,(R (R Z7361 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z4598,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1833 4),(R Z5757 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2648,(R (R Z6697 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3583,(R Z7513 u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3832,(R Z7727 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,Z5204,Z1129,Z1129⟩,⟨Z2070,Z5996,Z2070,Z2070⟩,⟨(R u117 Z2787 117),(R Z6943 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4246,(R (R Z7850 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1331,Z5361,Z1331,Z1331⟩,⟨Z2240,(R (R Z6306 u80 80) u92 92),Z2240,Z2240⟩,⟨(R u121 Z3029 121),Z7154,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4489,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z5491 u48 48),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u63 (R u39 Z2415 39) 63),(R Z6524 u92 92),(R u63 (R u39 Z2415 39) 63),(R u63 (R u39 Z2415 39) 63)⟩,⟨Z3415,(R Z7409 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u22 Z877 22),Z4625,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u53 (R u39 Z1874 39) 53),(R Z5777 u106 106),(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨Z2680,Z6736,Z2680,Z2680⟩,⟨Z3642,Z7548,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3874,Z7764,(R u4 Z158 4)⟩,⟨Z1169,Z5256,Z1169,Z1169⟩,⟨(R u121 Z2123 121),Z6078,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,Z7018,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z396 1),Z4293,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1381,Z5393,Z1381,Z1381⟩,⟨Z2287,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2287,Z2287⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7201 u64 64) u80 80) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4554 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1717,(R Z5670 u106 106),Z1717,Z1717⟩,⟨(R (R Z2506 u80 80) u128 128),Z6572,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3472,(R (R Z7441 u80 80) u92 92),Z3472,Z3472⟩⟩,⟨⟨Z935,(R Z4650 u48 48),Z935,Z935⟩,⟨Z1935,(R Z5799 u48 48),Z1935,Z1935⟩,⟨Z2701,Z6802,Z2701,Z2701⟩,⟨Z3708,Z7594,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7662,(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z4680,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,Z5835,Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z6861,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3938,(R (R Z7802 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R Z1231 u86 86),(R Z5293 u48 48),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2194,(R (R Z6168 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u121 Z2936 121),(R Z7078 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4340,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1420 u32 32),Z5446,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2323,Z6424,Z2323,Z2323⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7292 u64 64) u128 128),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4580 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1805,Z5695,Z1805,Z1805⟩,⟨Z2606,Z6654,Z2606,Z2606⟩,⟨Z3550,(R (R (R Z7487 u64 64) u80 80) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R (R (R Z7704 u64 64) u92 92) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z4713,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u39 Z2000 39) u55 55),Z5866,(R (R u39 Z2000 39) u55 55),(R (R u39 Z2000 39) u55 55)⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z6902 u80 80),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨Z281,Z4222,Z7830,Z281⟩,⟨Z1296,(R Z5320 u48 48),Z1296,Z1296⟩,⟨Z2221,Z6242,Z2221,Z2221⟩,⟨(R u63 (R u57 Z3000 57) 63),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨Z543,(R Z4473 u106 106),Z543,Z543⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5477,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u78 Z2378 78),(R (R Z6490 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3353,(R (R Z7387 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z819 1),Z4604,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1838 4),(R Z5763 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,(R (R Z6706 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3591,(R Z7520 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3839,(R (R (R Z7731 u64 64) u92 92) u128 128),(R u4 Z144 4)⟩,⟨(R (R Z1151 u21 21) u55 55),(R Z5215 u48 48),(R (R Z1151 u21 21) u55 55),(R (R Z1151 u21 21) u55 55)⟩,⟨(R Z2077 u103 103),Z6010,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2845 117),Z6956,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4274 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1337 u92 92),(R Z5376 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2245,(R Z6322 u80 80),Z2245,Z2245⟩,⟨Z3052,(R (R Z7162 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z599,Z4494,Z599,Z599⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z5496,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩,⟨(R u79 Z2434 79),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3422,(R Z7419 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z899,Z4630,Z899,Z899⟩,⟨(R u53 (R u39 Z1887 39) 53),(R Z5783 u106 106),(R u53 (R u39 Z1887 39) 53),(R u53 (R u39 Z1887 39) 53)⟩,⟨Z2688,Z6745,Z2688,Z2688⟩,⟨Z3675,(R (R Z7556 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,Z7771,(R u68 Z162 68)⟩,⟨Z1176,(R Z5271 u106 106),Z1176,Z1176⟩,⟨(R Z2131 u106 106),Z6094,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2909 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4302,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1389 u92 92),(R Z5398 u48 48),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2292 u106 106),Z6362,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7223,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4562 u48 48) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1734,Z5676,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6585,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3495,(R (R (R Z7452 u64 64) u80 80) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z942,(R Z4656 u48 48),Z942,Z942⟩,⟨Z1942,Z5808,Z1942,Z1942⟩,⟨Z2707,Z6814,Z2707,Z2707⟩,⟨Z3715,(R (R Z7611 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,Z7627,(R u1 Z5 1)⟩,⟨Z954,(R Z4662 u48 48),Z954,Z954⟩,⟨Z1949,(R Z5818 u48 48),Z1949,Z1949⟩,⟨Z2715,(R Z6831 u92 92),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z167 68),Z3883,(R (R Z7786 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1181,(R Z5278 u48 48),Z1181,Z1181⟩,⟨Z2145,Z6118,Z2145,Z2145⟩,⟨(R u57 Z2922 57),(R Z7038 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4324,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1396,Z5404,Z1396,Z1396⟩,⟨Z2297,Z6382,Z2297,Z2297⟩,⟨(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z7256 u64 64) u128 128),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4567 u106 106),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1760 u106 106),Z5682,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R Z7464 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,(R (R Z7677 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z4685,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,(R Z5843 u48 48),Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z6874,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4194,(R (R Z7811 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5299,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2204,(R Z6190 u92 92),Z2204,Z2204⟩,⟨(R u121 Z2942 121),Z7089,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4345,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5452,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2345,Z6440,Z2345,Z2345⟩,⟨Z3321,Z7328,Z3321,Z3321⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4589,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R Z1817 u103 103),Z5702,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2611,Z6673,Z2611,Z2611⟩,⟨Z3569,(R Z7501 u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3809,(R Z7714 u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1093 22),Z4722,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u39 Z2033 39),Z5966,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z6928,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4233,(R (R Z7839 u64 64) u128 128),(R Z330 u103 103)⟩,⟨(R Z1310 u58 58),(R Z5353 u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2230,(R (R Z6289 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7141,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u4 Z555 4),Z4480,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5483,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u78 Z2389 78),(R Z6502 u92 92),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3373,(R (R Z7397 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z4610,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R (R Z5769 u48 48) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,Z6719,Z2666,Z2666⟩,⟨Z3613,Z7528,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3859,(R (R Z7747 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1158,Z5220,Z1158,Z1158⟩,⟨Z2082,(R (R Z6028 u64 64) u128 128),Z2082,Z2082⟩,⟨(R (R Z2883 u55 55) u64 64),(R (R Z6981 u64 64) u128 128),(R (R Z2883 u55 55) u64 64),(R (R Z2883 u55 55) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4282,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R Z5383 u48 48),Z1346,Z1346⟩,⟨(R Z2268 u48 48),(R Z6334 u80 80),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3074 u58 58) u64 64),Z7182,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4502,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u65 Z1689 65),Z5506,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z6550,Z2485,Z2485⟩,⟨Z3430,(R Z7431 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z915 u86 86),Z4638,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1914 117),Z5791,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,(R (R Z6778 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3686,(R Z7567 u92 92),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R Z7637 u92 92),(R u1 Z11 1)⟩,⟨Z964,(R Z4666 u48 48),Z964,Z964⟩,⟨Z1961,Z5823,Z1961,Z1961⟩,⟨(R u53 Z2722 53),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3906,Z7791,(R u68 Z171 68)⟩,⟨(R u22 Z1198 22),(R Z5285 u48 48),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2154,Z6142,Z2154,Z2154⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z7067 u64 64) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,(R Z4332 u106 106),Z440,Z440⟩,⟨Z1409,Z5409,Z1409,Z1409⟩,⟨Z2310,(R (R Z6398 u64 64) u128 128),Z2310,Z2310⟩,⟨(R Z3205 u128 128),Z7274,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4572 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1764 u106 106),(R Z5687 u48 48),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2582 u58 58),Z6630,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3531,(R Z7475 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R (R Z7686 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z4696,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u39 Z1982 39),(R Z5848 u48 48),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u117 Z2750 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4213 u106 106),(R (R Z7817 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),Z5305,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6214,Z2212,Z2212⟩,⟨(R u121 Z2973 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4353,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1500,(R Z5469 u106 106),Z1500,Z1500⟩,⟨Z2353,(R (R Z6448 u64 64) u128 128),Z2353,Z2353⟩,⟨Z3331,(R Z7347 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4595 u48 48),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1827 4),(R (R Z5754 u48 48) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2635 u55 55),(R (R Z6685 u64 64) u128 128),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3577,Z7510,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,(R Z7720 u92 92),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u22 (R Z1098 u21 21) 22),(R Z5198 u106 106),(R u22 (R Z1098 u21 21) 22),(R u22 (R Z1098 u21 21) 22)⟩,⟨(R Z2056 u48 48),(R Z5986 u92 92),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2782 117),(R (R Z6935 u80 80) u92 92),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4240,(R (R Z7845 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1319,Z5357,Z1319,Z1319⟩,⟨Z2237,(R Z6297 u80 80),Z2237,Z2237⟩,⟨(R u57 Z3015 57),Z7149,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4485 u48 48),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5488 u48 48),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2401,(R Z6514 u92 92),Z2401,Z2401⟩,⟨Z3385,(R Z7405 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u22 Z865 22),Z4616,(R u22 Z865 22),(R u22 Z865 22)⟩,⟨(R u68 Z1863 68),(R Z5774 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6732,Z2677,Z2677⟩,⟨Z3637,(R (R Z7538 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R (R Z7758 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1163,(R Z5251 u48 48),Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z6052,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4289,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5390 u48 48),Z1358,Z1358⟩,⟨Z2276,(R Z6342 u80 80),Z2276,Z2276⟩,⟨Z3092,(R Z7193 u80 80),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z640 79),Z4507,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1700 65),(R Z5667 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6565 u64 64) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3469,(R (R Z7438 u80 80) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z922,Z4643,Z922,Z922⟩,⟨Z1929,(R Z5796 u48 48),Z1929,Z1929⟩,⟨Z2698,(R Z6789 u80 80),Z2698,Z2698⟩,⟨Z3694,(R Z7584 u92 92),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R (R (R Z7642 u64 64) u92 92) u128 128),(R u1 Z15 1)⟩,⟨Z969,Z4674,Z969,Z969⟩,⟨Z1966,Z5830,Z1966,Z1966⟩,⟨(R u117 Z2737 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z175,Z3915,Z7797,Z175⟩,⟨(R u96 Z1217 96),Z5289,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2161 u58 58),Z6158,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2933 121),(R Z7075 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z464,Z4337,Z464,Z464⟩,⟨(R Z1417 u32 32),Z5415,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2319 u61 61),Z6410,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3209,Z7287,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z746 79),(R Z4577 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u39 Z1782 39),(R Z5691 u48 48),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2600,Z6646,Z2600,Z2600⟩,⟨Z3540,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R Z7701 u92 92),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z4701,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u39 Z1990 39),Z5858,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u53 Z2754 53),Z6895,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4218,(R (R Z7826 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1288,(R Z5317 u106 106),Z1288,Z1288⟩,⟨Z2217,Z6226,Z2217,Z2217⟩,⟨(R u121 Z2979 121),(R Z7122 u92 92),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4362,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u22 Z1518 22),(R Z5474 u48 48),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6484,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3341,Z7365,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4599,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1834 4),(R Z5759 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2649,(R (R Z6698 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3585,(R Z7514 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R Z7728 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,Z5206,Z1135,Z1135⟩,⟨Z2072,Z6000,Z2072,Z2072⟩,⟨(R Z2805 u86 86),(R (R (R Z6945 u64 64) u80 80) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z347 4),Z4248,(R (R Z7851 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1334,(R Z5373 u106 106),Z1334,Z1334⟩,⟨Z2241,(R Z6310 u80 80),Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R (R Z7157 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4490,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z5492 u48 48),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u63 (R u39 Z2418 39) 63),(R Z6526 u92 92),(R u63 (R u39 Z2418 39) 63),(R u63 (R u39 Z2418 39) 63)⟩,⟨Z3417,(R (R (R Z7410 u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u22 Z882 22),Z4626,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u53 Z1879 53),(R Z5779 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2681,Z6740,Z2681,Z2681⟩,⟨Z3651,(R (R Z7551 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3875,(R (R Z7765 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1172,(R Z5268 u106 106),Z1172,Z1172⟩,⟨(R u121 Z2125 121),Z6082,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2906 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4296,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z5394,Z1384,Z1384⟩,⟨(R Z2289 u106 106),Z6350,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3102 u92 92),Z7205,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4556 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1720,Z5672,Z1720,Z1720⟩,⟨Z2507,Z6577,Z2507,Z2507⟩,⟨Z3485,(R (R Z7442 u80 80) u92 92),Z3485,Z3485⟩⟩,⟨⟨Z938,(R Z4651 u48 48),Z938,Z938⟩,⟨Z1937,(R Z5800 u48 48),Z1937,Z1937⟩,⟨Z2703,Z6803,Z2703,Z2703⟩,⟨Z3710,(R (R Z7596 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R (R Z7666 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),Z4681,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z5838 u48 48),Z1972,Z1972⟩,⟨(R u117 Z2741 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3958,Z7805,(R u65 Z202 65)⟩,⟨Z1235,(R Z5294 u48 48),Z1235,Z1235⟩,⟨Z2196,Z6170,Z2196,Z2196⟩,⟨(R u121 Z2937 121),(R Z7079 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4341 u48 48),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u29 Z1450 29),(R Z5447 u48 48),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2325,Z6426,Z2325,Z2325⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7295 u80 80),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4581 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u103 103),Z5696,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2607,Z6666,Z2607,Z2607⟩,⟨Z3563,(R (R (R Z7488 u64 64) u80 80) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,(R Z7706 u92 92),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4714,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R u39 Z2001 39) u55 55),Z5869,(R (R u39 Z2001 39) u55 55),(R (R u39 Z2001 39) u55 55)⟩,⟨(R u53 Z2758 53),Z6904,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u39 Z297 39),Z4224,(R (R Z7831 u64 64) u128 128),(R u39 Z297 39)⟩,⟨Z1299,Z5321,Z1299,Z1299⟩,⟨Z2222,Z6254,Z2222,Z2222⟩,⟨(R u57 Z3001 57),Z7134,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,(R Z4474 u106 106),Z546,Z546⟩,⟨(R u78 Z1545 78),Z5478,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2382,(R (R Z6492 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3355,Z7388,Z3355,Z3355⟩⟩,⟨⟨(R Z833 u21 21),Z4605,(R Z833 u21 21),(R Z833 u21 21)⟩,⟨(R u68 Z1848 68),(R Z5764 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,(R (R Z6708 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3593,(R (R (R Z7521 u64 64) u92 92) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3840,(R (R (R Z7732 u64 64) u92 92) u128 128),(R u4 Z145 4)⟩,⟨(R (R Z1153 u21 21) u55 55),Z5216,(R (R Z1153 u21 21) u55 55),(R (R Z1153 u21 21) u55 55)⟩,⟨(R Z2078 u103 103),Z6018,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2859,(R (R Z6958 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),(R Z4275 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1338 u92 92),(R Z5378 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2256,(R Z6326 u80 80),Z2256,Z2256⟩,⟨Z3060,Z7167,Z3060,Z3060⟩⟩,⟨⟨(R u29 Z618 29),Z4496,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z5497,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩,⟨(R u79 Z2440 79),Z6533,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3424,(R Z7420 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z905,Z4632,Z905,Z905⟩,⟨(R u53 Z1891 53),(R Z5784 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2689,(R (R Z6747 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3677,Z7561,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,Z7772,(R u68 Z163 68)⟩,⟨Z1177,(R Z5273 u106 106),Z1177,Z1177⟩,⟨Z2137,(R (R Z6098 u64 64) u128 128),Z2137,Z2137⟩,⟨(R Z2910 u128 128),Z7031,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4303,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1390 u92 92),(R Z5399 u48 48),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2293,Z6370,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4563 u48 48) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1735,Z5677,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6588,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,(R Z7456 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z943,(R Z4657 u48 48),Z943,Z943⟩,⟨Z1944,Z5809,Z1944,Z1944⟩,⟨Z2709,(R (R Z6817 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3718,Z7614,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R (R Z7629 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z956,(R Z4663 u48 48),Z956,Z956⟩,⟨Z1951,(R Z5819 u48 48),Z1951,Z1951⟩,⟨Z2716,(R Z6833 u92 92),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z168 68),Z3884,Z7787,(R u68 Z168 68)⟩,⟨Z1182,Z5279,Z1182,Z1182⟩,⟨Z2147,(R Z6126 u92 92),Z2147,Z2147⟩,⟨(R u57 Z2926 57),(R Z7042 u92 92),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4329 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1398,Z5405,Z1398,Z1398⟩,⟨Z2299,Z6386,Z2299,Z2299⟩,⟨(R (R Z3182 u61 61) u64 64),Z7261,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4568 u106 106),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1761,Z5683,Z1761,Z1761⟩,⟨Z2560,Z6622,Z2560,Z2560⟩,⟨Z3527,(R Z7466 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R (R Z7681 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),Z4686,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u39 Z1978 39),(R Z5844 u48 48),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u117 Z2747 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4196,Z7812,(R u65 Z213 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5300,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z7091,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,Z4346,Z517,Z517⟩,⟨(R (R u29 (R Z1471 u21 21) 29) u61 61),(R Z5465 u106 106),(R (R u29 (R Z1471 u21 21) 29) u61 61),(R (R u29 (R Z1471 u21 21) 29) u61 61)⟩,⟨Z2346,Z6442,Z2346,Z2346⟩,⟨Z3323,(R (R Z7331 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4590,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨Z2613,Z6674,Z2613,Z2613⟩,⟨Z3570,Z7505,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R Z7715 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1094 22),Z4723,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u39 Z2036 39),(R Z5970 u80 80),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u53 (R u22 Z2763 22) 53),(R (R Z6931 u64 64) u128 128),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨Z334,Z4236,(R (R Z7841 u64 64) u128 128),Z334⟩,⟨(R Z1311 u58 58),Z5354,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2233,(R (R Z6290 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7142,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u4 Z557 4),Z4481,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u63 Z1571 63),Z5484,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u78 Z2390 78),(R Z6506 u92 92),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3375,(R (R Z7400 u80 80) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),Z4612,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R (R Z5770 u48 48) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,Z6725,Z2667,Z2667⟩,⟨Z3620,(R (R Z7530 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3860,Z7751,(R u4 Z150 4)⟩,⟨Z1160,(R Z5248 u106 106),Z1160,Z1160⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨Z2891,(R Z6985 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z379 68),(R Z4285 u48 48),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1347,Z5386,Z1347,Z1347⟩,⟨Z2273,(R Z6337 u80 80),Z2273,Z2273⟩,⟨(R (R Z3075 u58 58) u64 64),Z7184,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4504,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u65 Z1692 65),(R Z5663 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z6558,Z2491,Z2491⟩,⟨Z3441,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R Z916 u86 86),Z4640,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1917 117),Z5792,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2695,(R Z6781 u80 80),Z2695,Z2695⟩,⟨Z3690,Z7576,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R Z7639 u92 92),(R u1 Z12 1)⟩,⟨Z966,(R Z4667 u48 48),Z966,Z966⟩,⟨Z1962,Z5825,Z1962,Z1962⟩,⟨(R u53 Z2724 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3907,(R (R Z7793 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),Z5286,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2157 u58 58),Z6146,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2930 121),(R Z7070 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z456,Z4333,Z456,Z456⟩,⟨Z1410,Z5410,Z1410,Z1410⟩,⟨Z2313,(R (R Z6400 u64 64) u128 128),Z2313,Z2313⟩,⟨(R Z3206 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4573 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5688 u48 48),Z1765,Z1765⟩,⟨Z2583,Z6634,Z2583,Z2583⟩,⟨Z3534,(R Z7477 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R (R Z7687 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z4697,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u39 Z1984 39),(R Z5850 u48 48),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u117 Z2751 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,(R Z4214 u106 106),Z7819,Z225⟩,⟨(R u121 Z1276 121),Z5308,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2214,Z6218,Z2214,Z2214⟩,⟨(R u121 Z2974 121),Z7112,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4354,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u29 (R u22 Z1505 22) 29),(R Z5470 u106 106),(R u29 (R u22 Z1505 22) 29),(R u29 (R u22 Z1505 22) 29)⟩,⟨Z2354,(R Z6450 u92 92),Z2354,Z2354⟩,⟨Z3335,(R Z7349 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4596 u48 48),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u4 Z1828 4),(R Z5755 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2639 u55 55),(R (R Z6686 u64 64) u128 128),(R Z2639 u55 55),(R Z2639 u55 55)⟩,⟨Z3581,(R (R Z7511 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3829,(R (R (R Z7722 u64 64) u92 92) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u22 (R Z1099 u21 21) 22),Z5200,(R u22 (R Z1099 u21 21) 22),(R u22 (R Z1099 u21 21) 22)⟩,⟨Z2067,Z5990,Z2067,Z2067⟩,⟨(R u117 Z2784 117),(R Z6940 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4242,(R (R Z7847 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1320,Z5359,Z1320,Z1320⟩,⟨Z2238,(R Z6298 u80 80),Z2238,Z2238⟩,⟨(R u121 Z3027 121),(R (R Z7151 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4486 u48 48),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u79 Z1596 79),(R Z5489 u48 48),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u39 Z2412 39),(R Z6518 u92 92),(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨Z3412,(R Z7407 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u22 Z869 22),(R Z4622 u48 48),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨(R u68 Z1864 68),(R Z5775 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,(R Z6733 u80 80),Z2678,Z2678⟩,⟨Z3639,(R (R Z7545 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R (R Z7762 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1165,Z5254,Z1165,Z1165⟩,⟨(R u57 Z2097 57),Z6074,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2898,(R (R Z7000 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),Z4290,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,Z5391,Z1363,Z1363⟩,⟨Z2278,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2278,Z2278⟩,⟨(R Z3099 u128 128),(R Z7198 u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4508,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1706,(R Z5668 u106 106),Z1706,Z1706⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6566 u64 64) u128 128),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3470,(R (R Z7439 u80 80) u92 92),Z3470,Z3470⟩⟩,⟨⟨Z926,Z4644,Z926,Z926⟩,⟨Z1931,(R Z5797 u48 48),Z1931,Z1931⟩,⟨Z2699,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2699,Z2699⟩,⟨Z3696,(R Z7586 u92 92),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R (R Z7651 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z970,Z4676,Z970,Z970⟩,⟨Z1968,Z5832,Z1968,Z1968⟩,⟨(R u117 Z2738 117),Z6858,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3934 u106 106),Z7799,(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),Z5290,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨(R u121 Z2934 121),(R Z7076 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4338,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1418,(R Z5444 u106 106),Z1418,Z1418⟩,⟨(R Z2320 u61 61),Z6414,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z7289 u64 64) u128 128),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4578 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨Z2601,(R (R Z6650 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3543,(R Z7483 u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3797,(R Z7702 u92 92),Z35⟩,⟨(R u68 Z1015 68),Z4702,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u39 Z1995 39),Z5860,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u53 Z2755 53),Z6898,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4220,Z7827,(R u78 Z269 78)⟩,⟨Z1290,Z5318,Z1290,Z1290⟩,⟨Z2219,(R (R Z6232 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R Z7123 u92 92),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z535,Z4363,Z535,Z535⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5475,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2376,Z6486,Z2376,Z2376⟩,⟨Z3351,(R (R Z7369 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4600,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u4 Z1836 4),(R (R Z5761 u48 48) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2658,(R (R Z6700 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3586,(R Z7516 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R (R (R Z7729 u64 64) u92 92) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R Z5212 u106 106),Z1137,Z1137⟩,⟨Z2073,Z6002,Z2073,Z2073⟩,⟨(R u117 Z2833 117),Z6946,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4254,(R (R Z7852 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1335 u92 92),(R Z5374 u106 106),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2242,(R Z6313 u80 80),Z2242,Z2242⟩,⟨(R u121 Z3040 121),Z7159,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4491,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z5494,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩,⟨Z2428,(R (R (R Z6529 u64 64) u92 92) u128 128),Z2428,Z2428⟩,⟨Z3418,(R Z7414 u80 80),Z3418,Z3418⟩⟩,⟨⟨Z888,Z4628,Z888,Z888⟩,⟨(R u53 (R u39 Z1883 39) 53),(R Z5780 u106 106),(R u53 (R u39 Z1883 39) 53),(R u53 (R u39 Z1883 39) 53)⟩,⟨Z2683,Z6743,Z2683,Z2683⟩,⟨Z3671,Z7553,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R (R Z7767 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1174,(R Z5269 u106 106),Z1174,Z1174⟩,⟨(R u121 Z2126 121),Z6090,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2907 u128 128),Z7023,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z401 1),Z4298,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1387,Z5395,Z1387,Z1387⟩,⟨(R Z2290 u106 106),Z6354,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7214 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4557 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1726,(R Z5673 u48 48),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6578,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,(R (R (R (R Z7443 u64 64) u80 80) u92 92) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z940,(R Z4652 u48 48),Z940,Z940⟩,⟨Z1939,Z5804,Z1939,Z1939⟩,⟨Z2704,(R (R Z6805 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3712,Z7601,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,Z7669,(R u65 Z23 65)⟩,⟨(R u4 Z980 4),Z4682,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,(R Z5839 u48 48),Z1973,Z1973⟩,⟨(R u117 Z2742 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3966,Z7806,(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R Z5295 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z6174 u80 80),Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,(R Z4342 u48 48),Z493,Z493⟩,⟨(R u29 Z1453 29),Z5448,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2336,Z6430,Z2336,Z2336⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4582 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u103 103),Z5698,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2608,(R (R Z6669 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3564,Z7494,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3805,(R Z7708 u92 92),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1087 22),Z4715,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R (R u39 Z2003 39) u55 55),Z5954,(R (R u39 Z2003 39) u55 55),(R (R u39 Z2003 39) u55 55)⟩,⟨(R u53 Z2759 53),Z6910,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4228 u48 48),(R (R Z7832 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1300,Z5322,Z1300,Z1300⟩,⟨Z2223,Z6266,Z2223,Z2223⟩,⟨(R u57 Z3002 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4476 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨(R u78 Z2383 78),(R Z6494 u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3357,(R (R Z7391 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),Z4606,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z5765 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2662,(R (R Z6710 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3594,Z7523,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3841,(R (R Z7740 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R (R Z1155 u21 21) u55 55),Z5217,(R (R Z1155 u21 21) u55 55),(R (R Z1155 u21 21) u55 55)⟩,⟨(R Z2079 u103 103),Z6020,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2878,Z6964,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),Z4277,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,(R Z5379 u106 106),Z1339,Z1339⟩,⟨Z2258,(R Z6329 u80 80),Z2258,Z2258⟩,⟨Z3061,(R (R Z7169 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u29 Z619 29),Z4497,(R u29 Z619 29),(R u29 Z619 29)⟩,⟨Z1659,Z5500,Z1659,Z1659⟩,⟨(R (R Z2448 u103 103) u127 127),Z6538,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3425,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R Z911 u86 86),Z4633,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1903 117),(R Z5786 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z6758,Z2690,Z2690⟩,⟨Z3682,Z7562,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,Z7773,(R u68 Z164 68)⟩,⟨Z1178,(R Z5274 u106 106),Z1178,Z1178⟩,⟨Z2138,(R (R Z6100 u64 64) u128 128),Z2138,Z2138⟩,⟨(R Z2911 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4305,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1391 u92 92),(R Z5400 u48 48),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2294 u106 106),Z6372,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3158,(R (R Z7237 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4564 u48 48) u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1738,Z5678,Z1738,Z1738⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6592,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,(R (R (R Z7460 u64 64) u80 80) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z948,(R Z4659 u48 48),Z948,Z948⟩,⟨Z1945,Z5812,Z1945,Z1945⟩,⟨Z2710,Z6823,Z2710,Z2710⟩,⟨Z3719,(R (R Z7617 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R (R Z7631 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z958,(R Z4664 u48 48),Z958,Z958⟩,⟨Z1954,(R Z5820 u48 48),Z1954,Z1954⟩,⟨Z2717,(R Z6835 u92 92),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z169 68),Z3885,Z7788,(R u68 Z169 68)⟩,⟨(R u22 Z1186 22),Z5282,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2149,Z6130,Z2149,Z2149⟩,⟨(R u57 Z2927 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4330 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1403,Z5406,Z1403,Z1403⟩,⟨Z2302,Z6390,Z2302,Z2302⟩,⟨(R (R Z3183 u58 58) u61 61),Z7262,(R (R Z3183 u58 58) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4569 u106 106),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1762 u106 106),Z5684,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,(R (R Z6626 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3528,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7682,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),Z4688,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u39 Z1979 39),(R Z5845 u48 48),(R u39 Z1979 39),(R u39 Z1979 39)⟩,⟨(R u117 Z2748 117),Z6878,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4206,(R (R Z7814 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u121 Z1265 121),Z5301,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2208,Z6208,Z2208,Z2208⟩,⟨(R u121 Z2944 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4350,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R u29 (R Z1472 u21 21) 29) u61 61),(R (R Z5466 u48 48) u106 106),(R (R u29 (R Z1472 u21 21) 29) u61 61),(R (R u29 (R Z1472 u21 21) 29) u61 61)⟩,⟨Z2347,(R (R Z6445 u64 64) u128 128),Z2347,Z2347⟩,⟨Z3325,Z7339,Z3325,Z3325⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4592,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u4 Z1822 4),Z5705,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,Z6678,Z2623,Z2623⟩,⟨Z3574,Z7506,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R (R (R Z7717 u64 64) u92 92) u128 128),Z88⟩,⟨(R u22 Z1096 22),Z4724,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2042,Z5974,Z2042,Z2042⟩,⟨(R u117 Z2780 117),(R Z6932 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4237,(R (R Z7842 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R Z1312 u58 58),Z5355,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2235,(R (R Z6292 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u57 Z3013 57),Z7143,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4482,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1584 96),Z5485,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u78 Z2394 78),(R Z6508 u92 92),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3382,(R Z7402 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z859,Z4613,Z859,Z859⟩,⟨(R u68 Z1860 68),(R (R Z5771 u48 48) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2668,Z6727,Z2668,Z2668⟩,⟨Z3633,Z7535,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3861,(R (R Z7753 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1161,Z5249,Z1161,Z1161⟩,⟨(R u57 Z2086 57),(R Z6042 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2892,(R Z6986 u92 92),Z2892,Z2892⟩⟩,⟨⟨(R Z384 u80 80),(R Z4286 u48 48),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1349,Z5387,Z1349,Z1349⟩,⟨Z2274,(R Z6338 u80 80),Z2274,Z2274⟩,⟨(R Z3076 u58 58),(R (R Z7187 u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u78 Z634 78),Z4505,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1694 65),(R (R Z5665 u48 48) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),Z6561,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3445,(R (R Z7435 u80 80) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z917,Z4641,Z917,Z917⟩,⟨Z1924,Z5793,Z1924,Z1924⟩,⟨Z2696,(R Z6785 u80 80),Z2696,Z2696⟩,⟨Z3691,(R (R Z7577 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R Z7640 u92 92),(R u1 Z13 1)⟩,⟨Z967,(R Z4668 u48 48),Z967,Z967⟩,⟨Z1963,Z5826,Z1963,Z1963⟩,⟨(R u53 Z2731 53),Z6850,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3910,(R (R Z7795 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),Z5287,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2159 u58 58),Z6150,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2931 121),(R (R Z7071 u80 80) u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4334,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1415 u32 32),Z5412,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2316 u61 61),Z6402,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3207 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4574 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u39 Z1766 39),(R Z5689 u48 48),(R u39 Z1766 39),(R u39 Z1766 39)⟩,⟨(R Z2584 u58 58),Z6638,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3536,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,(R Z7694 u92 92),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4698,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u39 Z1986 39),Z5855,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u117 Z2752 117),(R Z6886 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,(R Z4216 u106 106),Z7821,Z228⟩,⟨(R u121 Z1277 121),Z5310,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2215,Z6222,Z2215,Z2215⟩,⟨(R u121 Z2976 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z529,Z4358,Z529,Z529⟩,⟨(R u29 Z1507 29),(R Z5471 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2356,Z6468,Z2356,Z2356⟩,⟨Z3337,(R (R (R Z7352 u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z4597,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1831 4),(R Z5756 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2645,Z6694,Z2645,Z2645⟩,⟨Z3582,(R Z7512 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R (R (R Z7726 u64 64) u92 92) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u22 (R Z1101 u21 21) 22),(R Z5201 u48 48),(R u22 (R Z1101 u21 21) 22),(R u22 (R Z1101 u21 21) 22)⟩,⟨Z2068,Z5994,Z2068,Z2068⟩,⟨(R u117 Z2785 117),(R Z6942 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4245,Z7849,(R u4 Z345 4)⟩,⟨Z1322,Z5360,Z1322,Z1322⟩,⟨Z2239,(R Z6302 u80 80),Z2239,Z2239⟩,⟨(R u121 Z3028 121),Z7152,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4487 u48 48),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1634 96),(R Z5490 u48 48),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u63 Z2413 63),(R Z6522 u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3413,(R Z7408 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u22 Z875 22),(R Z4624 u48 48),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1871,(R Z5776 u106 106),Z1871,Z1871⟩,⟨Z2679,Z6734,Z2679,Z2679⟩,⟨Z3641,Z7546,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3873,Z7763,(R u4 Z157 4)⟩,⟨Z1167,Z5255,Z1167,Z1167⟩,⟨(R u121 Z2121 121),Z6076,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2901,(R (R Z7015 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z395 1),Z4291,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1367,Z5392,Z1367,Z1367⟩,⟨Z2285,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2285,Z2285⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7199 u80 80),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4553 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1712,(R Z5669 u106 106),Z1712,Z1712⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z6568 u64 64) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3471,(R (R Z7440 u80 80) u92 92),Z3471,Z3471⟩⟩,⟨⟨Z928,(R Z4649 u48 48),Z928,Z928⟩,⟨Z1933,(R Z5798 u48 48),Z1933,Z1933⟩,⟨Z2700,Z6798,Z2700,Z2700⟩,⟨Z3707,(R (R (R Z7587 u64 64) u92 92) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R (R Z7659 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z4678,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1969,Z5833,Z1969,Z1969⟩,⟨(R u117 Z2739 117),Z6860,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3935 u106 106),Z7801,(R u1 Z180 1)⟩,⟨(R u96 Z1228 96),(R Z5292 u48 48),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2193,(R (R Z6166 u64 64) u128 128),Z2193,Z2193⟩,⟨(R u121 Z2935 121),(R Z7077 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4339,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1419 u32 32),Z5445,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2321 u61 61),Z6422,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z7291 u64 64) u128 128),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4579 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,Z5694,Z1799,Z1799⟩,⟨Z2602,(R (R Z6652 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3548,(R (R (R Z7485 u64 64) u80 80) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R Z7703 u92 92),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z4704,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u39 Z1998 39) u55 55),Z5864,(R (R u39 Z1998 39) u55 55),(R (R u39 Z1998 39) u55 55)⟩,⟨(R u53 Z2756 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4221,(R (R Z7829 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1291,Z5319,Z1291,Z1291⟩,⟨Z2220,(R Z6234 u80 80),Z2220,Z2220⟩,⟨Z2999,(R Z7124 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z538 79),Z4364,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 Z1539 96),Z5476,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2377,(R (R Z6489 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3352,(R (R Z7382 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4602,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5762 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2659,(R (R Z6705 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3589,(R Z7518 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R Z7730 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,Z5214,Z1146,Z1146⟩,⟨Z2076,Z6006,Z2076,Z2076⟩,⟨(R u117 Z2836 117),Z6952,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4266,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1336 u92 92),(R (R Z5375 u48 48) u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2244,(R Z6318 u80 80),Z2244,Z2244⟩,⟨(R u121 Z3041 121),Z7160,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4493,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5495,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u79 Z2431 79),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3420,(R Z7416 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z892,Z4629,Z892,Z892⟩,⟨(R u53 (R u39 Z1885 39) 53),(R Z5781 u106 106),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨Z2684,Z6744,Z2684,Z2684⟩,⟨Z3674,Z7554,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R (R Z7768 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1175,(R (R Z5270 u48 48) u106 106),Z1175,Z1175⟩,⟨(R u121 Z2128 121),Z6092,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2908,(R (R Z7026 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z402 1),Z4301,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1388 u92 92),(R Z5397 u48 48),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2291 u106 106),(R Z6358 u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7220,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4558 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1729,Z5674,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6581,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,(R Z7450 u80 80),Z3493,Z3493⟩⟩,⟨⟨Z941,(R Z4653 u48 48),Z941,Z941⟩,⟨Z1940,Z5805,Z1940,Z1940⟩,⟨Z2705,Z6808,Z2705,Z2705⟩,⟨Z3713,Z7602,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R (R Z7672 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z4683,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,(R Z5840 u48 48),Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z6871,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3967,(R (R Z7807 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5296 u48 48),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2200,Z6178,Z2200,Z2200⟩,⟨(R u121 Z2939 121),Z7085,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z509,(R Z4343 u48 48),Z509,Z509⟩,⟨(R u29 Z1459 29),Z5450,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2342,Z6434,Z2342,Z2342⟩,⟨Z3317,Z7313,Z3317,Z3317⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4583 u106 106),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1815,Z5699,Z1815,Z1815⟩,⟨Z2609,(R (R Z6670 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3566,Z7499,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,(R (R (R Z7711 u64 64) u92 92) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1088 22),Z4716,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R u53 (R u22 Z2760 22) 53),Z6913,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4230,(R (R Z7836 u64 64) u128 128),(R u79 Z315 79)⟩,⟨Z1302,Z5323,Z1302,Z1302⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,⟨(R u57 Z3003 57),Z7137,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4477,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u29 Z1564 29),(R Z5481 u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u78 Z2384 78),(R Z6498 u92 92),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3359,Z7392,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),Z4608,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),(R Z5766 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,(R (R Z6712 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3595,Z7526,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3854,Z7745,(R u4 Z147 4)⟩,⟨Z1156,Z5218,Z1156,Z1156⟩,⟨(R Z2080 u103 103),Z6022,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R Z2880 u55 55) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z2880 u55 55) u64 64),(R (R Z2880 u55 55) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4278,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1340 u92 92),(R Z5380 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2264 u48 48),(R Z6330 u80 80),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3072,(R (R Z7171 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4498,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z6542,Z2481,Z2481⟩,⟨Z3427,(R Z7428 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z913 u86 86),Z4636,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1905 117),(R Z5789 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2692,(R (R Z6763 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3683,(R (R Z7565 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R (R Z7775 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1179,(R Z5275 u106 106),Z1179,Z1179⟩,⟨Z2140,(R Z6110 u80 80),Z2140,Z2140⟩,⟨(R u57 Z2920 57),(R (R Z7035 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4306,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1392 u92 92),(R Z5401 u48 48),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,Z6374,Z2295,Z2295⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z7244 u92 92),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4565 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1744,(R Z5680 u48 48),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6597 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R Z7462 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z950,(R Z4660 u48 48),Z950,Z950⟩,⟨Z1947,Z5814,Z1947,Z1947⟩,⟨Z2713,Z6825,Z2713,Z2713⟩,⟨Z3721,(R (R Z7622 u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36923 ok36923)
