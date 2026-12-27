import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s23187 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8926462006) (lf 155653) (lf 155653)) (node (lf 131404458762415) (lf 139652339056726) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 1153024868766679062) (lf 6107603027) (lf 6107603027)) (lf 17114783975)) (node (node (lf 1812045835) (lf 1135032459349426276) (lf 1812045835) (lf 1812045835)) (node (lf 8120639541) (lf 1022401787740766228) (lf 8120639541) (lf 8120639541)) (node (lf 1549304248486510664) (lf 1153035866164822072) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3211529)) (node (node (lf 963857191877664902) (lf 11677859886) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 516157) (lf 1022420481854636088) (lf 516157) (lf 516157)) (lf 1908841) (lf 3457359)) (node (node (lf 7046766631) (lf 139646433427510) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 990893082486964236) (lf 15638012101) (lf 15638012101)) (lf 7449731119) (lf 3506557))) (node (node (node (lf 1335431) (lf 963883579015348302) (lf 1335431) (lf 1335431)) (node (lf 3959873587) (lf 138546787516506) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1153024869035114522) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2089211)) (node (node (lf 1215997189164187654) (lf 95668115734574) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 105016045559987) (lf 846759199962005526) (lf 105016045559987) (lf 105016045559987)) (node (lf 138553297895628) (lf 1153029269497610302) (lf 138553297895628) (lf 138553297895628)) (lf 3211543)) (node (node (lf 102265185853586) (lf 7896161325630509187124) (lf 102265185853586) (lf 102265185853586)) (node (lf 14161633475) (lf 1022431477239513148) (lf 14161633475) (lf 14161633475)) (lf 128108407095464) (lf 3359067)) (node (node (lf 15637881001) (lf 113263388508236) (lf 15637881001) (lf 15637881001)) (node (lf 12249124496039062568972) (lf 1153011674090078222) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 958515) (lf 1294469))) (node (node (node (lf 1351813) (lf 1026938371710943318) (lf 1351813) (lf 1351813)) (node (lf 103916265447603) (lf 138546787582064) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704470204565) (lf 1153049058962374692) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345000124)) (node (node (lf 1543675923) (lf 13825720398) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860085) (lf 1022435873004388378) (lf 68723570860085) (lf 68723570860085)) (lf 811043) (lf 3473717)) (node (node (lf 12819095695) (lf 1026919678603984948) (lf 12819095695) (lf 12819095695)) (node (lf 1630279) (lf 1022435876628267088) (lf 1630279) (lf 1630279)) (lf 1941675) (lf 3539303)) (node (node (lf 12684976293) (lf 126457662455886) (lf 12684976293) (lf 12684976293)) (node (lf 8707854109071898132620) (lf 7674539170375017906196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1859795) (lf 11678031918))) (node (node (node (lf 1253511) (lf 15436128358) (lf 1253511) (lf 1253511)) (node (lf 9002857885867424759956) (lf 124809334849548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384919) (lf 1153030368069730352) (lf 14564384919) (lf 14564384919)) (lf 17114718399)) (node (node (lf 117108257235091) (lf 138549069316208) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341879) (lf 846767996055027750) (lf 8523341879) (lf 8523341879)) (lf 9003056068993060733092) (lf 3408193)) (node (node (lf 30239724216359) (lf 14362001462) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528773) (lf 7010429357724455305228) (lf 4899528773) (lf 4899528773)) (lf 16980484325) (lf 3539315)) (node (node (lf 1062952877562298508) (lf 14227996756) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131405532684431) (lf 1153022669609173012) (lf 131405532684431) (lf 131405532684431)) (lf 16980549845) (lf 1026919677798285319)))) (node (node (node (node (lf 155659) (lf 954865384510095418) (lf 155659) (lf 155659)) (node (lf 8781505959783715651750) (lf 1035945569556414550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 1153012774407028762) (lf 14430150867) (lf 14430150867)) (lf 66528306077785)) (node (node (lf 11476770955) (lf 126452897808486) (lf 11476770955) (lf 11476770955)) (node (lf 12416614552) (lf 1022418280415428628) (lf 12416614552) (lf 12416614552)) (node (lf 119311374647496) (lf 140752253812792) (lf 119311374647496) (lf 119311374647496)) (lf 3326217)) (node (node (lf 14563877015) (lf 1144009971320356910) (lf 14563877015) (lf 14563877015)) (node (lf 4094107697) (lf 124809335210040) (lf 4094107697) (lf 4094107697)) (lf 62129454243913) (lf 3162451)) (node (node (lf 3825606697) (lf 116560715481146) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 1153024868095590412) (lf 1663051) (lf 1663051)) (lf 17114718415) (lf 3408255))) (node (node (node (lf 1597579) (lf 113258624057422) (lf 1597579) (lf 1597579)) (node (lf 12550824099) (lf 138553766936676) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 1044956070164627482) (lf 119311307530389) (lf 119311307530389)) (lf 14020088513050675347516)) (node (node (lf 113811198828687) (lf 12080889908) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015911276699) (lf 124809334931478) (lf 105015911276699) (lf 105015911276699)) (node (lf 138553297895628) (lf 1153030369411907652) (lf 138553297895628) (lf 138553297895628)) (lf 3178789)) (node (node (lf 221197) (lf 117659824472116) (lf 221197) (lf 221197)) (node (lf 97926090784102505085681668) (lf 124809335242812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 892971) (lf 3490139)) (node (node (lf 3959775243) (lf 126457528238156) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 1153022669206519822) (lf 112713566560397) (lf 112713566560397)) (lf 811059) (lf 10604306544))) (node (node (node (lf 188423) (lf 117655797940229) (lf 188423) (lf 188423)) (node (lf 103915996995733) (lf 1022398488668962828) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 7969840207837843128358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1720444884832141422)) (node (node (lf 10403094675) (lf 14362591318) (lf 10403094675) (lf 10403094675)) (node (lf 1024061) (lf 1022408385884373028) (lf 1024061) (lf 1024061)) (lf 1859747) (lf 3424567)) (node (node (lf 12013838499) (lf 98964100481076) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 124809335472216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859787) (lf 3359083)) (node (node (lf 11879620749) (lf 139651802185806) (lf 11879620749) (lf 11879620749)) (node (lf 44535523106831) (lf 1153012774004375572) (lf 44535523106831) (lf 44535523106831)) (lf 2007157) (lf 95666438012974))) (node (node (node (lf 1253509) (lf 1089656) (lf 1253509) (lf 1253509)) (node (lf 34638441930791) (lf 1022401787338113038) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134423) (lf 1153049059767681072) (lf 14430134423) (lf 14430134423)) (lf 17249059068)) (node (node (lf 954846693886673028) (lf 954858784151748654) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216672815) (lf 1022431475763118118) (lf 69823216672815) (lf 69823216672815)) (lf 108203214782563847118798918) (lf 3178821)) (node (node (lf 88859811120682653817520134) (lf 8053801014) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 1153002877862707212) (lf 5436416069) (lf 5436416069)) (lf 2072813) (lf 3424633)) (node (node (lf 26941189349391) (lf 9298185950421209350228) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 990896381558767636) (lf 62127843434573) (lf 62127843434573)) (lf 16443416757) (lf 98964099989511)))) (node (node (node (node (lf 548883) (lf 102263641997370) (lf 548883) (lf 548883)) (node (lf 8781505959233624260750) (lf 15435874394) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1153018271965249562) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466033208)) (node (node (lf 13624270987) (lf 1135033558861054054) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 1022425976996937748) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 990899682778054716) (lf 119311374549144) (lf 119311374549144)) (lf 3260687)) (node (node (lf 972878684850667668) (lf 98962086740020) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1441185969646010416) (lf 140749837393976) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 66527500738633) (lf 3490133)) (node (node (lf 11879653543) (lf 126456320278586) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 1153035863212032012) (lf 13893214411) (lf 13893214411)) (lf 62129722695729) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 14228185172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007239381) (lf 7674638258362913259556) (lf 134705007239381) (lf 134705007239381)) (lf 141304224719069)) (node (node (lf 7600842271574514024582) (lf 1294390) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9224227824150619963546) (lf 1022413882771505178) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114456223) (lf 8560262135479863541828) (lf 17114456223) (lf 17114456223)) (lf 3227943)) (node (node (lf 499725) (lf 98964100300852) (lf 499725) (lf 499725)) (node (lf 117111747289283) (lf 140754334220348) (lf 117111747289283) (lf 117111747289283)) (lf 811083) (lf 3375461)) (node (node (lf 1400971) (lf 139651667968076) (lf 1400971) (lf 1400971)) (node (lf 130306960662733) (lf 1153030365788028942) (lf 130306960662733) (lf 130306960662733)) (lf 2007267) (lf 139648581017726))) (node (node (node (lf 1237127) (lf 737287) (lf 1237127) (lf 1237127)) (node (lf 134702859493557) (lf 1022408384273760268) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106587207) (lf 8560118009296671146032) (lf 48934106587207) (lf 48934106587207)) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 1294448) (lf 12013723795) (lf 12013723795)) (node (lf 16980091067) (lf 1022424878559035428) (lf 16980091067) (lf 16980091067)) (lf 107598678076773038304280612) (lf 3359035)) (node (node (lf 10773348921001831055364) (lf 13690830902) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023044291) (lf 17181671523) (lf 127008023044291) (lf 127008023044291)) (lf 9224444023323630321834) (lf 3408241)) (node (node (lf 12684927117) (lf 8412679184486756958292) (lf 12684927117) (lf 12684927117)) (node (lf 14027448519) (lf 7674638249566820237332) (lf 14027448519) (lf 14027448519)) (lf 8121131061) (lf 1144009971790233646))) (node (node (node (lf 1384593) (lf 17046741118) (lf 1384593) (lf 1384593)) (node (lf 34638307581975) (lf 1022425976594284558) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 8560136028093227171896) (lf 16577650839) (lf 16577650839)) (lf 3162371)) (node (node (lf 1237015) (lf 112161863598126) (lf 1237015) (lf 1237015)) (node (lf 140200551768223) (lf 846773493613166640) (lf 140200551768223) (lf 140200551768223)) (lf 135805324288167) (lf 3342661)) (node (node (lf 8486285992611741450374) (lf 983094) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 7674539165976971395084) (lf 7047094345) (lf 7047094345)) (lf 8523751535) (lf 3539321)) (node (node (lf 34637770711055) (lf 1135023662652391508) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912791199944) (lf 1044956069761974292) (lf 114912791199944) (lf 114912791199944)) (lf 8121147479) (lf 102263507337270)))) (node (node (node (node (lf 1335429) (lf 13691297868) (lf 1335429) (lf 1335429)) (node (lf 97318457376912) (lf 17046683738) (lf 97318457376912) (lf 97318457376912)) (node (lf 48933972369429) (lf 990893083426488346) (lf 48933972369429) (lf 48933972369429)) (lf 1040507)) (node (node (lf 1155085) (lf 139646903238776) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 1044959918052671508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547386998810) (lf 1153040264479834172) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3195157)) (node (node (lf 102815008776339) (lf 102266661453876) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 1022424880169648188) (lf 13624713411) (lf 13624713411)) (lf 128108541542600) (lf 3227993)) (node (node (lf 12416524453) (lf 139650460008506) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1153002877996924942) (lf 13893197963) (lf 13893197963)) (lf 13577312605488510992432) (lf 126452897726469))) (node (node (node (lf 303109) (lf 116557159006292) (lf 303109) (lf 303109)) (node (lf 33538661720085) (lf 17046683760) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 1153024869706203172) (lf 134704738771093) (lf 134704738771093)) (lf 139104664395965)) (node (node (lf 11879456909) (lf 12483543098) (lf 11879456909) (lf 11879456909)) (node (lf 4094124085) (lf 1022420479841370138) (lf 4094124085) (lf 4094124085)) (node (lf 17047339166) (lf 140752254009424) (lf 17047339166) (lf 17047339166)) (lf 3522863)) (node (node (lf 12819095707) (lf 12080578612) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 1022431477910601798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 109412288176133264657432618) (lf 3408231)) (node (node (lf 12550758563) (lf 116562057658446) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 6493947549655459119124) (lf 130306960629901) (lf 130306960629901)) (lf 2023635) (lf 837765197128482862))) (node (node (node (lf 598023) (lf 15301640197) (lf 598023) (lf 598023)) (node (lf 103915996881045) (lf 1022420478901846028) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713788998) (lf 8560145030894435418160) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 141304358887615)) (node (node (lf 7748434236364146507923) (lf 1035953269224816740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341815) (lf 1044959919126413348) (lf 4228341815) (lf 4228341815)) (lf 134705543946405) (lf 3506491)) (node (node (lf 15369314469) (lf 116555749425206) (lf 15369314469) (lf 15369314469)) (node (lf 8486466154191170060422) (lf 5682263784414951669772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584194637) (lf 3359091)) (node (node (lf 846773498378748044) (lf 1026937269984641108) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 13893198023) (lf 7010591491709087449108) (lf 13893198023) (lf 13893198023)) (lf 7852564565) (lf 954862085975212084))) (node (node (node (lf 1646761) (lf 125352379449349) (lf 1646761) (lf 1646761)) (node (lf 1515577) (lf 1044959917650018318) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1153025970560024632) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 1252047979033059334) (lf 117659421818926) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1144019321196232862) (lf 1044959919931719728) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9076870068535266394310) (lf 3260743)) (node (node (lf 1384489) (lf 8053981238) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1153018271025725452) (lf 14564270279) (lf 14564270279)) (lf 7449927759) (lf 3391869)) (node (node (lf 105015240155303) (lf 126458199326806) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912791167120) (lf 1153012774138593302) (lf 114912791167120) (lf 114912791167120)) (lf 8523800631) (lf 1089590))))) (node (node (node (node (node (lf 286725) (lf 138547391594550) (lf 286725) (lf 286725)) (node (lf 131403519221903) (lf 8486529212276024311894) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933443) (lf 1153025968278323222) (lf 5704933443) (lf 5704933443)) (lf 17114783959)) (node (node (lf 1812062219) (lf 1144039658604183652) (lf 1812062219) (lf 1812062219)) (node (lf 11511308765289750364200) (lf 1022407285298987028) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1549304248486494280) (lf 990910677626060856) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3227913)) (node (node (lf 963857191810515078) (lf 11677925422) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228325425) (lf 1022425979412856888) (lf 4228325425) (lf 4228325425)) (lf 62129454243941) (lf 3490127)) (node (node (lf 3288670245) (lf 112162668904506) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1153022669072302092) (lf 14564335817) (lf 14564335817)) (lf 17114718439) (lf 3539325))) (node (node (node (lf 1597575) (lf 13825515598) (lf 1597575) (lf 1597575)) (node (lf 12550840499) (lf 126459138850916) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 1153025968546758682) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056379)) (node (node (lf 1216014781350232070) (lf 95668115800110) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 105016045559963) (lf 1022420479572934678) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832795852) (lf 1153040264614051902) (lf 14832795852) (lf 14832795852)) (lf 3227927)) (node (node (lf 102265185853578) (lf 116560312827956) (lf 102265185853578) (lf 102265185853578)) (node (lf 8338874188302428700867) (lf 972880880249536572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 909421) (lf 3391835)) (node (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 7674593210272011567118) (lf 121510062301387) (lf 121510062301387)) (lf 974947) (lf 1294471))) (node (node (node (lf 1613957) (lf 1026938369496236039) (lf 1613957) (lf 1613957)) (node (lf 101716973740197) (lf 1144052852273938544) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 8560081975002093977638) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445872513899808129212)) (node (node (lf 1812127763) (lf 113260301779022) (lf 1812127763) (lf 1812127763)) (node (lf 8389107771) (lf 124809334964250) (lf 8389107771) (lf 8389107771)) (lf 1876195) (lf 3522869)) (node (node (lf 855771350710796430) (lf 1026919679140855860) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 47834058006599) (lf 124809335406672) (lf 47834058006599) (lf 47834058006599)) (lf 1958115) (lf 3260777)) (node (node (lf 11476967565) (lf 13825343566) (lf 11476967565) (lf 11476967565)) (node (lf 8707854107422429315212) (lf 990876590349172756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859763) (lf 11678048302))) (node (node (node (lf 1384583) (lf 15435874311) (lf 1384583) (lf 1384583)) (node (lf 9002839869819446395028) (lf 1044959917515800588) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1153035865627951152) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099734106302)) (node (node (lf 117110136283283) (lf 139648580960368) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341871) (lf 1022420480646676518) (lf 8523341871) (lf 8523341871)) (lf 9003074083391570215076) (lf 3440961)) (node (node (lf 56628540203047) (lf 1035945568885194806) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 7674512144379207122956) (lf 5436416071) (lf 5436416071)) (lf 15906676941) (lf 3252619)) (node (node (lf 1062952877964951692) (lf 14228062292) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16040714383) (lf 7010609506107596963860) (lf 16040714383) (lf 16040714383)) (lf 16980549813) (lf 98963563118597)))) (node (node (node (node (lf 286731) (lf 12483354682) (lf 286731) (lf 286731)) (node (lf 8781442908838841073806) (lf 1035945570093285462) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916739) (lf 6789194537325686030362) (lf 14295916739) (lf 14295916739)) (lf 66527500640313)) (node (node (lf 13624254603) (lf 126451891093509) (lf 13624254603) (lf 13624254603)) (node (lf 101716906541208) (lf 846758100450377748) (lf 101716906541208) (lf 101716906541208)) (node (lf 977398781112287384) (lf 1153049060304551992) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162383)) (node (node (lf 12416393365) (lf 837768490630168628) (lf 12416393365) (lf 12416393365)) (node (lf 499769) (lf 1044959920468590648) (lf 499769) (lf 499769)) (lf 66527500754985) (lf 3375445)) (node (node (lf 7046832169) (lf 117660227125306) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 990896381021896716) (lf 5302231115) (lf 5302231115)) (lf 17114718383) (lf 3441023))) (node (node (node (lf 1335443) (lf 113258758275150) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 140752253567002) (lf 121510330785941) (lf 121510330785941)) (lf 1711436586065756220)) (node (node (lf 6420178585566483398790) (lf 98966650617908) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015911211163) (lf 1044959918186889238) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114521807) (lf 7969930296323065118788) (lf 17114521807) (lf 17114521807)) (lf 3195173)) (node (node (lf 499739) (lf 12080332852) (lf 499739) (lf 499739)) (node (lf 97926681079912863791333380) (lf 1044938474623098940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 909411) (lf 3539291)) (node (node (lf 1433771) (lf 13691125836) (lf 1433771) (lf 1433771)) (node (lf 121509793849485) (lf 1153024868229808142) (lf 121509793849485) (lf 121509793849485)) (lf 679987) (lf 10604306552))) (node (node (node (lf 319495) (lf 117656670634070) (lf 319495) (lf 319495)) (node (lf 99517816152213) (lf 1022399588180606988) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 1153024869840420902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902529086)) (node (node (lf 12013707411) (lf 1294426) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 1022418281489170468) (lf 8389107765) (lf 8389107765)) (lf 1876069) (lf 3473719)) (node (node (lf 12013854883) (lf 1135006070466347060) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1044959922616074328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1859755) (lf 3457387)) (node (node (lf 12685025421) (lf 113257751642190) (lf 12685025421) (lf 12685025421)) (node (lf 12322920481182758551622) (lf 6789194534027151147028) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8389599349) (lf 95666572230702))) (node (node (node (lf 1384581) (lf 983047) (lf 1384581) (lf 1384581)) (node (lf 34638441930775) (lf 1022413881966198798) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 7010609525898806263864) (lf 118211661586583) (lf 118211661586583)) (lf 17249059068)) (node (node (lf 7822230218758660702340) (lf 11677384750) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911243935) (lf 124809335062566) (lf 105015911243935) (lf 105015911243935)) (lf 108203214782563847118798886) (lf 3195205)) (node (node (lf 88859811120685952419553286) (lf 15301640246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 6493947545257412608012) (lf 5973286981) (lf 5973286981)) (lf 1941709) (lf 3449251)) (node (node (lf 26941189316623) (lf 116556286525524) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513254010252525640) (lf 1153025968144105492) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 2023543) (lf 1135006070465789957)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263507845178) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 917594) (lf 1450033) (lf 1450033)) (node (lf 963886882651390098) (lf 6936804518712649908250) (lf 963886882651390098) (lf 963886882651390098)) (lf 13872496543862660726840)) (node (node (lf 11476885643) (lf 138547391594608) (lf 11476885643) (lf 11476885643)) (node (lf 33539064487963) (lf 1022431474555158548) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311240331416) (lf 1153029269363392572) (lf 119311240331416) (lf 119311240331416)) (lf 3293455)) (node (node (lf 1269787) (lf 12080037940) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 140754334187576) (lf 1597507) (lf 1597507)) (lf 66527500738601) (lf 3424599)) (node (node (lf 12416524455) (lf 12483166266) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 1044956069225103372) (lf 13758980291) (lf 13758980291)) (lf 62129722499121) (lf 102263507337223))) (node (node (node (lf 1089541) (lf 1026937272199315540) (lf 1089541) (lf 1089541)) (node (lf 33538930286629) (lf 139653412798566) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510599237781) (lf 1153018272636338212) (lf 121510599237781) (lf 121510599237781)) (lf 141304224719037)) (node (node (lf 9731956877) (lf 10604118070) (lf 9731956877) (lf 9731956877)) (node (lf 9224218816401005428890) (lf 828747000475746330) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17047404750) (lf 1153049061109858372) (lf 17047404750) (lf 17047404750)) (lf 3260711)) (node (node (lf 10671579287) (lf 125356405981236) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 1044959920871243838) (lf 117111747322053) (lf 117111747322053)) (lf 811051) (lf 3391845)) (node (node (lf 11745452195) (lf 8486529206778466173004) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 1153040261392826382) (lf 121510062301325) (lf 121510062301325)) (lf 2007251) (lf 139648581034110))) (node (node (node (lf 1368199) (lf 125353251864666) (lf 1368199) (lf 1368199)) (node (lf 101716973625493) (lf 1022413881831981068) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 1153022671488221232) (lf 48934106587159) (lf 48934106587159)) (lf 17249067255)) (node (node (lf 14161207443) (lf 1294456) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 936838889090973732) (lf 16980091061) (lf 16980091061)) (lf 107598678076771388835266596) (lf 3391803)) (node (node (lf 88255274414891845003001860) (lf 13825065014) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 17181728988) (lf 127008023109831) (lf 127008023109831)) (lf 1941613) (lf 3441009)) (node (node (lf 15906349221) (lf 8486466160781729382484) (lf 15906349221) (lf 15906349221)) (node (lf 114912858267791) (lf 990888684977258516) (lf 114912858267791) (lf 114912858267791)) (lf 8389566565) (lf 98964972421172))) (node (node (node (lf 1646737) (lf 1035953267547095140) (lf 1646737) (lf 1646737)) (node (lf 93696104730989123407855654) (lf 936826794463068174) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1153024871048380472) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 1252030384766599174) (lf 113261375242286) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015844126878) (lf 1022420481317765168) (lf 105015844126878) (lf 105015844126878)) (lf 128108608413863) (lf 3162439)) (node (node (lf 1035920284480454790) (lf 16912449590) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 990876589812301836) (lf 7047159881) (lf 7047159881)) (lf 7584211023) (lf 3187075)) (node (node (lf 91277957943850287122169894) (lf 9372081013107238862932) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 941365585509941392) (lf 140752253517844) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121147447) (lf 112159112134710)))) (node (node (node (node (lf 1597573) (lf 1026932874152804428) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 125352379449434) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1153022670011826202) (lf 46734814781461) (lf 46734814781461)) (lf 1007707)) (node (node (lf 13758472331) (lf 1144052852743716988) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550600218) (lf 140752723279892) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 1044956072446328892) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277077)) (node (node (lf 102815008776331) (lf 112162266251316) (lf 102815008776331) (lf 102815008776331)) (node (lf 14161584323) (lf 891816086956720188) (lf 14161584323) (lf 14161584323)) (lf 128108541542568) (lf 3277145)) (node (node (lf 15637749925) (lf 1026922977675739194) (lf 15637749925) (lf 15637749925)) (node (lf 927853687049044106) (lf 1153003977508569102) (lf 927853687049044106) (lf 927853687049044106)) (lf 13577312605488510795824) (lf 9060614149))) (node (node (node (lf 565253) (lf 116556286296071) (lf 565253) (lf 565253)) (node (lf 93091568025198314593337380) (lf 16912449656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 7674701308757696561188) (lf 134705007206597) (lf 134705007206597)) (lf 139104127525053)) (node (node (lf 14026940557) (lf 1026922980225876026) (lf 14026940557) (lf 14026940557)) (node (lf 499771) (lf 1022424877887946778) (lf 499771) (lf 499771)) (node (lf 827491) (lf 1153049061915164752) (lf 827491) (lf 827491)) (lf 3309873)) (node (node (lf 105014031999119) (lf 138550545711156) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 1022435875957178438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1958125) (lf 3424615)) (node (node (lf 12550758539) (lf 117661569302606) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 6789095454835348815892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023603) (lf 927837189810274350))) (node (node (node (lf 598057) (lf 15301910628) (lf 598057) (lf 598057)) (node (lf 134702322458773) (lf 1022425976460066828) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384979) (lf 1153025970023153712) (lf 14564384979) (lf 14564384979)) (lf 17249067199)) (node (node (lf 1220629) (lf 125354929684580) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 140752723410980) (lf 4228341807) (lf 4228341807)) (lf 9003074085041039229124) (lf 3522875)) (node (node (lf 15369412773) (lf 116556286296118) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489772093574) (lf 6051198665889813790732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8389501029) (lf 3391859)) (node (node (lf 1062952877965000868) (lf 116555749474388) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 13893197967) (lf 7231952420594004721684) (lf 13893197967) (lf 13893197967)) (lf 7852564533) (lf 98964972716084))) (node (node (node (lf 7379454317793767374980) (lf 125353252028516) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825655861) (lf 140752723230734) (lf 3825655861) (lf 3825655861)) (node (lf 66526426865737) (lf 990899682509619256) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 711652314142883974) (lf 11677679662) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 139650795946142) (lf 140752723509296) (lf 139650795946142) (lf 139650795946142)) (lf 9076870068535266394278) (lf 3342663)) (node (node (lf 2751782949) (lf 138546787516470) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 6936804511016068513804) (lf 15638012103) (lf 15638012103)) (lf 7449927727) (lf 3416479)) (node (node (lf 97318524477583) (lf 14362214486) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912656949392) (lf 1153018271696814102) (lf 114912656949392) (lf 114912656949392)) (lf 7986798679) (lf 125353251864630))))) (node (node (node (node (node (lf 548869) (lf 139646903238710) (lf 548869) (lf 548869)) (node (lf 131404458745999) (lf 1026938370301657174) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 1153030366324899862) (lf 6107619411) (lf 6107619411)) (lf 16577781975)) (node (node (lf 9597722763) (lf 1144039658738401380) (lf 9597722763) (lf 9597722763)) (node (lf 101716906541208) (lf 1022408384810631188) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764553) (lf 1153040264211398712) (lf 119311441764553) (lf 119311441764553)) (lf 3260681)) (node (node (lf 10268893333) (lf 138550143057966) (lf 10268893333) (lf 10268893333)) (node (lf 516153) (lf 1022435875017654328) (lf 516153) (lf 516153)) (lf 66527500755045) (lf 3244369)) (node (node (lf 3825541157) (lf 113262180548666) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 7010609501709550452748) (lf 15638077641) (lf 15638077641)) (lf 16040911055) (lf 3359103))) (node (node (node (lf 1204363) (lf 1026933971449659397) (lf 1204363) (lf 1204363)) (node (lf 12148170915) (lf 15301738596) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237843) (lf 990906277566218266) (lf 121510599237843) (lf 121510599237843)) (lf 2072701)) (node (node (lf 1216014783430647814) (lf 1135002774213197870) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103916399648923) (lf 1022425977131155478) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913244372) (lf 140752253861950) (lf 16913244372) (lf 16913244372)) (lf 3277079)) (node (node (lf 102264984453258) (lf 954862085102796852) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 1022435875286089788) (lf 1613893) (lf 1613893)) (lf 893027) (lf 3440987)) (node (node (lf 3959808043) (lf 13690945612) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 1153012773601722382) (lf 114912724082829) (lf 114912724082829)) (lf 974931) (lf 126454441500774))) (node (node (node (lf 1105927) (lf 117656670568534) (lf 1105927) (lf 1105927)) (node (lf 101716973740181) (lf 138001326563388) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 1153018272770555942) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9335178535360133824700)) (node (node (lf 5570224147) (lf 14228373588) (lf 5570224147) (lf 5570224147)) (node (lf 499765) (lf 1044959918455324698) (lf 499765) (lf 499765)) (lf 1892579) (lf 3359031)) (node (node (lf 2617548835) (lf 1035926877858742324) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 1044959922079203408) (lf 56630687948871) (lf 56630687948871)) (lf 1958091) (lf 3309929)) (node (node (lf 12684976269) (lf 13825409102) (lf 12684976269) (lf 12684976269)) (node (lf 8707854109071898083468) (lf 8559982885914686996500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1728691) (lf 1026916381478387758))) (node (node (node (lf 1646727) (lf 1089648) (lf 1646727) (lf 1646727)) (node (lf 9002857884217955877012) (lf 140754333827084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1153040263674527792) (lf 119311441649815) (lf 119311441649815)) (lf 17249059068)) (node (node (lf 117110136316053) (lf 810743596478529582) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823216705591) (lf 1022425978204897318) (lf 69823216705591) (lf 69823216705591)) (lf 1892455) (lf 3522881)) (node (node (lf 88858040197222780681601030) (lf 117655797940278) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 990873291277369356) (lf 5973286983) (lf 5973286983)) (lf 1941733) (lf 3375481)) (node (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 990895282047123476) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16443547861) (lf 98964972896308)))) (node (node (node (node (lf 548875) (lf 1026922978548154426) (lf 548875) (lf 548875)) (node (lf 8781505959783715651726) (lf 1135024762163953750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 6936768489915630878746) (lf 14295916691) (lf 14295916691)) (lf 13872496543863466164312)) (node (node (lf 10403045515) (lf 126452763656294) (lf 10403045515) (lf 10403045515)) (node (lf 12416516248) (lf 1022420479438716948) (lf 12416516248) (lf 12416516248)) (node (lf 119311374647448) (lf 7674701321951836094524) (lf 119311374647448) (lf 119311374647448)) (lf 3211535)) (node (node (lf 14563877013) (lf 927840484519755828) (lf 14563877013) (lf 14563877013)) (node (lf 499761) (lf 140749837197368) (lf 499761) (lf 499761)) (lf 66528037642341) (lf 3391829)) (node (node (lf 7046897705) (lf 12482986042) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 1153025967607234572) (lf 6107537483) (lf 6107537483)) (lf 16040714415) (lf 3473791))) (node (node (node (lf 1597587) (lf 113258624122958) (lf 1597587) (lf 1597587)) (node (lf 837768498751226002) (lf 15435956326) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 117112149942421) (lf 1153049058291286042) (lf 117112149942421) (lf 117112149942421)) (lf 1711436586065690684)) (node (node (lf 7600770206283894702214) (lf 98966650683444) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227824150620029098) (lf 1022407285701640218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14430101663) (lf 8560226106682844512324) (lf 14430101663) (lf 14430101663)) (lf 3309861)) (node (node (lf 172045) (lf 1035926877187555380) (lf 172045) (lf 172045)) (node (lf 97926681115941660810297348) (lf 1044959920737026108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 909387) (lf 3318163)) (node (node (lf 1400995) (lf 13691191372) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 1153025967741452302) (lf 121510062301381) (lf 121510062301381)) (lf 111830139851395718072385586) (lf 138549069389948))) (node (node (node (lf 581639) (lf 737285) (lf 581639) (lf 581639)) (node (lf 103916265447589) (lf 1022401787203895308) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 6936804530807277813808) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1720444884832141374)) (node (node (lf 14161191059) (lf 10604118106) (lf 14161191059) (lf 14161191059)) (node (lf 12685107381) (lf 846766896543399972) (lf 12685107381) (lf 12685107381)) (lf 57731139018789) (lf 3522871)) (node (node (lf 8338730055520019054755) (lf 1144013269855305780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 140752723837016) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2056363) (lf 3285391)) (node (node (lf 15906349233) (lf 1135020364117442638) (lf 15906349233) (lf 15906349233)) (node (lf 100949364581849158054887438) (lf 6936768486617095995412) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8121131109) (lf 95666438078510))) (node (node (node (lf 1646725) (lf 1106040) (lf 1646725) (lf 1646725)) (node (lf 31339772698647) (lf 846754801915494414) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 7674692312553558081592) (lf 16577650887) (lf 16577650887)) (lf 2105598)) (node (node (lf 954862087049461892) (lf 102266258800686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200551866543) (lf 1044959919260631078) (lf 140200551866543) (lf 140200551866543)) (lf 108203214782563297027211302) (lf 3260741)) (node (node (lf 127005338427555) (lf 15435874358) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 6789095450437302304780) (lf 7047028805) (lf 7047028805)) (lf 1957999) (lf 3473785)) (node (node (lf 34637904994319) (lf 1135023662652325972) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513271052884099144) (lf 1153030366190682132) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8523817079) (lf 1135006071070359604)))) (node (node (node (node (lf 1138821) (lf 1135009369605242938) (lf 1138821) (lf 1138821)) (node (lf 7583703087) (lf 983130) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 7231952423892539605018) (lf 1744981) (lf 1744981)) (lf 13872496542763149099064)) (node (node (lf 13624369291) (lf 139646903238768) (lf 13624369291) (lf 13624369291)) (node (lf 32439015923739) (lf 1022435872601735188) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558312547387064394) (lf 1153030368875036732) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3326223)) (node (node (lf 3959644179) (lf 1135006070465806388) (lf 3959644179) (lf 3959644179)) (node (lf 4765294659) (lf 855787289937690684) (lf 4765294659) (lf 4765294659)) (lf 66528037642281) (lf 3178841)) (node (node (lf 15637749927) (lf 12483231802) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 140752253452300) (lf 13758980235) (lf 13758980235)) (lf 62129454063665) (lf 113258757996549))) (node (node (node (lf 106501) (lf 1026937269984591879) (lf 106501) (lf 106501)) (node (lf 33538930286613) (lf 983152) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771141) (lf 8560118002699601379364) (lf 134704738771141) (lf 134704738771141)) (lf 141304224653533)) (node (node (lf 11879456911) (lf 10604183606) (lf 11879456911) (lf 11879456911)) (node (lf 9224227823600260169882) (lf 1022418280818081818) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14362984606) (lf 1153049061244076102) (lf 14362984606) (lf 14362984606)) (lf 3309863)) (node (node (lf 105014032031887) (lf 126455917625396) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377247941) (lf 140754334236734) (lf 125908377247941) (lf 125908377247941)) (lf 1007659) (lf 3457381)) (node (node (lf 12550791339) (lf 1035940071998275660) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1153049057485979662) (lf 130306155323533) (lf 130306155323533)) (lf 2007219) (lf 810743599364210734))) (node (node (node (lf 1630343) (lf 8926396506) (lf 1630343) (lf 1630343)) (node (lf 134702591025317) (lf 1022418279878557708) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 1153024870511509552) (lf 65426915254343) (lf 65426915254343)) (lf 141304358953151)) (node (node (lf 12013756563) (lf 16912728188) (lf 12013756563) (lf 12013756563)) (node (lf 138551150198964) (lf 936838890701586468) (lf 138551150198964) (lf 138551150198964)) (lf 134705812644005) (lf 3440955)) (node (node (lf 10773348927599102173188) (lf 113257751363638) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7896134315035445444742) (lf 17181925596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584194661) (lf 3457393)) (node (node (lf 15906152589) (lf 963886876543598676) (lf 15906152589) (lf 15906152589)) (node (lf 16040730831) (lf 1153018271562596372) (lf 16040730831) (lf 16040730831)) (lf 8389566549) (lf 837768495663366196))) (node (node (node (lf 1384601) (lf 1035953267681312868) (lf 1384601) (lf 1384601)) (node (lf 93696104730989123407855638) (lf 1022435872199081998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 7674701319752812838968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675)) (node (node (lf 1252047976952643590) (lf 116559910174766) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 139650796044462) (lf 1022425978875985968) (lf 139650796044462) (lf 139650796044462)) (lf 131407143297191) (lf 3211591)) (node (node (lf 1035923583082487942) (lf 17046683702) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 8559982881516640485388) (lf 13490512069) (lf 13490512069)) (lf 7584210991) (lf 3219847)) (node (node (lf 105015240155307) (lf 14362034262) (lf 105015240155307) (lf 105015240155307)) (node (lf 941365585509941392) (lf 1153049057888632852) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800679) (lf 113258623778870)))) (node (node (node (node (lf 1138823) (lf 112159112429644) (lf 1138823) (lf 1138823)) (node (lf 3691421747) (lf 1135032458745249882) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 7010609509406131847194) (lf 48933972254741) (lf 48933972254741)) (lf 1007675)) (node (node (lf 918813498284261508) (lf 810743601041932334) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 94905178115550791936065562) (lf 140754333892628) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 140752253845564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326229)) (node (node (lf 837756402512576650) (lf 113261777895476) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624729795) (lf 1022425979681292348) (lf 13624729795) (lf 13624729795)) (lf 1049465172316979368) (lf 3293529)) (node (node (lf 12416589993) (lf 1135009369001164858) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 1153006176531857422) (lf 1679437) (lf 1679437)) (lf 974965) (lf 8926461959))) (node (node (node (lf 1155205) (lf 1144030862511161428) (lf 1155205) (lf 1155205)) (node (lf 93091568025198314593337364) (lf 17046683768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 1153025969217847332) (lf 121510330671253) (lf 121510330671253)) (lf 9445872513900345131228)) (node (node (lf 14027202705) (lf 102265185501242) (lf 14027202705) (lf 14027202705)) (node (lf 8389107771) (lf 1022425977399590938) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 1153049062452035672) (lf 843875) (lf 843875)) (lf 3375413)) (node (node (lf 10671546511) (lf 139650057355316) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172895966150788) (lf 124809335324742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941731) (lf 3457383)) (node (node (lf 12685025451) (lf 13825163342) (lf 12685025451) (lf 12685025451)) (node (lf 8117504253868195217548) (lf 6936669407425293664276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056403) (lf 954858787440328750))) (node (node (node (lf 1188989886728814596) (lf 15301640199) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 6936804533563976614036) (lf 1022431474018287628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384967) (lf 7969876242132420296752) (lf 14564384967) (lf 14564384967)) (lf 17114783983)) (node (node (lf 5704687637) (lf 125354929750116) (lf 5704687637) (lf 5704687637)) (node (lf 8523341883) (lf 1022413883576811558) (lf 8523341883) (lf 8523341883)) (lf 9003074085041039229092) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 1135023662652096566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 6493920523659648335884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315693645) (lf 3424627)) (node (node (lf 1062946280492531852) (lf 125358553464916) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 16040714439) (lf 990893083023835156) (lf 16040714439) (lf 16040714439)) (lf 7852433461) (lf 12080701492))) (node (node (node (lf 1138699) (lf 125352379449351) (lf 1138699) (lf 1138699)) (node (lf 66524279136309) (lf 140754333843470) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549287205854937160) (lf 1153029269094957112) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 125356003328046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228358201) (lf 140754334122032) (lf 4228358201) (lf 4228358201)) (lf 9076843046387410583718) (lf 3457357)) (node (node (lf 3288670247) (lf 139646433361974) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 7010591487311040937996) (lf 14027399365) (lf 14027399365)) (lf 8523735119) (lf 3441021)) (node (node (lf 131403519221927) (lf 14362280022) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 1153022669743390742) (lf 1728595) (lf 1728595)) (lf 7986798647) (lf 8926396470))))) (node (node (node (node (node (lf 155655) (lf 918836587491065914) (lf 155655) (lf 155655)) (node (lf 7010555477762724118670) (lf 1026938370838528086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102157552558725185994768402) (lf 1153049058022850582) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 66528440295513)) (node (node (lf 10403029131) (lf 126452763590758) (lf 10403029131) (lf 10403029131)) (node (lf 12416614568) (lf 1022413882368851988) (lf 12416614568) (lf 12416614568)) (node (lf 119311441764505) (lf 1044956072177893432) (lf 119311441764505) (lf 119311441764505)) (lf 3293449)) (node (node (lf 12416393367) (lf 139649654702126) (lf 12416393367) (lf 12416393367)) (node (lf 516145) (lf 120958627897400) (lf 516145) (lf 516145)) (lf 66528037642343) (lf 3342673)) (node (node (lf 7046766629) (lf 927843785336537146) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 990895281510252556) (lf 15638143177) (lf 15638143177)) (lf 16040911023) (lf 3383707))) (node (node (node (lf 1335435) (lf 1026933973664432206) (lf 1335435) (lf 1335435)) (node (lf 12148170899) (lf 15301804132) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1153035864151556122) (lf 119311307530437) (lf 119311307530437)) (lf 1711436586065756268)) (node (node (lf 96217938911371) (lf 98966650142772) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916399583387) (lf 1022431474689376278) (lf 103916399583387) (lf 103916399583387)) (node (lf 16913244364) (lf 1153049060707205182) (lf 16913244364) (lf 16913244364)) (lf 3326231)) (node (node (lf 221205) (lf 963869282344288308) (lf 221205) (lf 221205)) (node (lf 55531042086981) (lf 120958896332860) (lf 55531042086981) (lf 55531042086981)) (lf 893003) (lf 3473755)) (node (node (lf 3959775267) (lf 125358016593996) (lf 3959775267) (lf 3959775267)) (node (lf 121509793849541) (lf 1153018271159943182) (lf 121509793849541) (lf 121509793849541)) (lf 974899) (lf 10604290160))) (node (node (node (lf 122887) (lf 117656804786262) (lf 122887) (lf 122887)) (node (lf 103915996995749) (lf 1022395190134030348) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406036) (lf 1153022670817132582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 10134659219) (lf 116558836662356) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 140754333941786) (lf 8389107765) (lf 8389107765)) (lf 1859779) (lf 3408183)) (node (node (lf 11208532131) (lf 1035926878395613236) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 140752723771472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958059) (lf 3342697)) (node (node (lf 12685025445) (lf 138552290541646) (lf 12685025445) (lf 12685025445)) (node (lf 1695823) (lf 1153006176934510612) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450) (lf 1035923580733145134))) (node (node (node (lf 1187973) (lf 917511) (lf 1187973) (lf 1187973)) (node (lf 9002857885867424645268) (lf 1022398488803180558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 140752253747248) (lf 14430134471) (lf 14430134471)) (lf 17249059068)) (node (node (lf 810731505810817156) (lf 98967723868206) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705583) (lf 936839988602601510) (lf 69823216705583) (lf 69823216705583)) (lf 57731273252903) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 737334) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 8559955859918876213260) (lf 7047028807) (lf 7047028807)) (lf 16980484301) (lf 3408249)) (node (node (lf 26941189349415) (lf 139652204838996) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1153024868632461332) (lf 1712209) (lf 1712209)) (lf 16443547829) (lf 98964972961844)))) (node (node (node (node (lf 286739) (lf 102263507779642) (lf 286739) (lf 286739)) (node (lf 8781505959783715618958) (lf 15301640282) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 990888685379911706) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466164280)) (node (node (lf 11476787339) (lf 126451891093511) (lf 11476787339) (lf 11476787339)) (node (lf 101716906541208) (lf 1022424877485293588) (lf 101716906541208) (lf 101716906541208)) (node (lf 977398781112287384) (lf 1153025970828460092) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244303)) (node (node (lf 14564139161) (lf 954862082686631988) (lf 14564139161) (lf 14564139161)) (node (lf 466993) (lf 140752723574840) (lf 466993) (lf 466993)) (lf 62129454227529) (lf 3424597)) (node (node (lf 11342766245) (lf 125356808634426) (lf 11342766245) (lf 11342766245)) (node (lf 6107553867) (lf 990906276626694156) (lf 6107553867) (lf 6107553867)) (lf 1144045712428351662) (lf 3506559))) (node (node (node (lf 1597603) (lf 14228168788) (lf 1597603) (lf 1597603)) (node (lf 1482805) (lf 15436021862) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 7674593222366639472676) (lf 121510599237829) (lf 121510599237829)) (lf 14020088513050675347516)) (node (node (lf 7600842263877932630150) (lf 102265185058870) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029082) (lf 1022408385213284378) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114521759) (lf 1153035866970128452) (lf 17114521759) (lf 17114521759)) (lf 3162407)) (node (node (lf 499733) (lf 98963563429940) (lf 499733) (lf 499733)) (node (lf 97926681115943860034904068) (lf 140750105829436) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 909355) (lf 3514795)) (node (node (lf 1532075) (lf 138552156323916) (lf 1532075) (lf 1532075)) (node (lf 114912724033677) (lf 1153029266276384782) (lf 114912724033677) (lf 114912724033677)) (lf 2023669) (lf 138549069406332))) (node (node (node (lf 1171591) (lf 1089626) (lf 1171591) (lf 1171591)) (node (lf 103916265447573) (lf 1022407284762116108) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7674674293757002055728) (lf 1761367) (lf 1761367)) (lf 1720444884832075838)) (node (node (lf 10403111059) (lf 15436333158) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 1022420480512458788) (lf 139100906021045) (lf 139100906021045)) (lf 107598678076773038304280644) (lf 3277113)) (node (node (lf 1351717) (lf 12482723894) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 127558584336488) (lf 127008023060679) (lf 127008023060679)) (lf 1663147) (lf 3375473)) (node (node (lf 15906250893) (lf 117661971955796) (lf 15906250893) (lf 15906250893)) (node (lf 14027448523) (lf 7010555462912068419604) (lf 14027448523) (lf 14027448523)) (lf 8121131093) (lf 1135002772535476270))) (node (node (node (lf 1253521) (lf 16912523388) (lf 1253521) (lf 1253521)) (node (lf 30239992635415) (lf 1022420479036063758) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430036119) (lf 990895284463042616) (lf 14430036119) (lf 14430036119)) (lf 2105596)) (node (node (lf 954862087250813060) (lf 837765195719196718) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 140200551866527) (lf 1022418282294476848) (lf 140200551866527) (lf 140200551866527)) (lf 135805324288199) (lf 3293509)) (node (node (lf 783718705347707014) (lf 917558) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 6936669403027247153164) (lf 5973352521) (lf 5973352521)) (lf 7584211047) (lf 3506553)) (node (node (lf 34637770743823) (lf 1144030862041284692) (lf 34637770743823) (lf 34637770743823)) (node (lf 1513271052884082760) (lf 1153035863748902932) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 8121147495) (lf 1144013270325116980)))) (node (node (node (node (lf 1204357) (lf 1144016568860000314) (lf 1204357) (lf 1204357)) (node (lf 1369155862660497448) (lf 16912449626) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 48933972369477) (lf 7674674281662374150170) (lf 48933972369477) (lf 48933972369477)) (lf 1024123)) (node (node (lf 7453250302387237781643) (lf 138547391594616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558541550665770) (lf 124809334915092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064346) (lf 1153035866433257532) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3178773)) (node (node (lf 6107389979) (lf 1144013269854765108) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 882808887701962812) (lf 13356277955) (lf 13356277955)) (lf 108807751456828358694338600) (lf 3211609)) (node (node (lf 11879653541) (lf 138550948364346) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 1153049057351761932) (lf 13893198019) (lf 13893198019)) (lf 13577312605488510992464) (lf 125353386082309))) (node (node (node (lf 172037) (lf 116557158940756) (lf 172037) (lf 172037)) (node (lf 31339638464533) (lf 16912449648) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 1153022670682914852) (lf 119311307415701) (lf 119311307415701)) (lf 141304224522429)) (node (node (lf 14026940559) (lf 918836589168787514) (lf 14026940559) (lf 14026940559)) (node (lf 1548349) (lf 846761398985261082) (lf 1548349) (lf 1548349)) (node (lf 17047404702) (lf 8560262142076933308496) (lf 17047404702) (lf 17047404702)) (lf 3457327)) (node (node (lf 10671579279) (lf 12080513076) (lf 10671579279) (lf 10671579279)) (node (lf 7822338331541218279556) (lf 140752723673156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 614443) (lf 3359079)) (node (node (lf 11745452171) (lf 1035940072535146572) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1153003977911222292) (lf 121509793800333) (lf 121509793800333)) (lf 2023651) (lf 95666437537838))) (node (node (node (lf 335879) (lf 8926462042) (lf 335879) (lf 335879)) (node (lf 134702591025301) (lf 846753702403866636) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 7674701315354766327856) (lf 48934106488855) (lf 48934106488855)) (lf 17249067247)) (node (node (lf 14161240211) (lf 17046945918) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 124809335046180) (lf 1564735) (lf 1564735)) (lf 128108474179749) (lf 3473723)) (node (node (lf 12148056227) (lf 14227767350) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 140753059471464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389533805) (lf 3482023)) (node (node (lf 15906349197) (lf 14227816532) (lf 15906349197) (lf 15906349197)) (node (lf 14027448463) (lf 6936804515414115024916) (lf 14027448463) (lf 14027448463)) (lf 8389566517) (lf 918833288956182580))) (node (node (node (lf 1646745) (lf 125353251962980) (lf 1646745) (lf 1646745)) (node (lf 93696104730988573316399126) (lf 124809334865934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 8560145035292481929272) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 10256777044238822162438) (lf 9298113871936450363438) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 139650796044446) (lf 124809335144496) (lf 139650796044446) (lf 139650796044446)) (lf 135805189808295) (lf 3227975)) (node (node (lf 1035923583015338118) (lf 126451891093558) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 1153006176397639692) (lf 14027399367) (lf 14027399367)) (lf 8523735143) (lf 3375485)) (node (node (lf 97318524510351) (lf 125358687682646) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912791199888) (lf 1153006177068728342) (lf 114912791199888) (lf 114912791199888)) (lf 8523800663) (lf 116557158711350)))) (node (node (node (node (lf 1204359) (lf 1144026464464650316) (lf 1204359) (lf 1204359)) (node (lf 3959857203) (lf 8053981274) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 990895282449776666) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2072827)) (node (node (lf 1171471) (lf 11678236718) (lf 1171471) (lf 1171471)) (node (lf 94905178124557991190806554) (lf 1022418280549646358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053717709) (lf 1153049060572987452) (lf 139103053717709) (lf 139103053717709)) (lf 3162391)) (node (node (lf 86871821664394) (lf 927840487338524724) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161600707) (lf 936852083230507068) (lf 14161600707) (lf 14161600707)) (lf 128108541313192) (lf 3342681)) (node (node (lf 15637815465) (lf 1144016568390123578) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 7674584203072756809742) (lf 44535388872717) (lf 44535388872717)) (lf 958547) (lf 10604306486))) (node (node (node (lf 1220741) (lf 14362386518) (lf 1220741) (lf 1220741)) (node (lf 93091568025198314593222676) (lf 139654889193596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206549) (lf 1153035864822644772) (lf 134705007206549) (lf 134705007206549)) (lf 9445872513900345131196)) (node (node (lf 1204243) (lf 13691502668) (lf 1204243) (lf 1204243)) (node (lf 4094124085) (lf 1022431474957811738) (lf 4094124085) (lf 4094124085)) (node (lf 811075) (lf 140753059414120) (lf 811075) (lf 811075)) (lf 3424565)) (node (node (lf 12819095703) (lf 8486529193584326639668) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 1044959921408114758) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1941707) (lf 3506535)) (node (node (lf 11879669901) (lf 125358150811726) (lf 11879669901) (lf 11879669901)) (node (lf 8707800064226900869260) (lf 7010456383720266088468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056371) (lf 95666437832750))) (node (node (node (lf 1187975) (lf 15435874309) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759972) (lf 1022435872064864268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577667287) (lf 1153029268558086192) (lf 16577667287) (lf 16577667287)) (lf 17114783935)) (node (node (lf 10182981059645083369476) (lf 126454441377894) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309039) (lf 1022418281623388198) (lf 4228309039) (lf 4228309039)) (lf 8707908163813707907236) (lf 3375425)) (node (node (lf 1368103) (lf 1144030862041055286) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 6936642381429482881036) (lf 1646665) (lf 1646665)) (lf 8389501005) (lf 3473779)) (node (node (lf 1062952877965000844) (lf 126458065109076) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 13893165199) (lf 8560117993903508357140) (lf 13893165199) (lf 13893165199)) (lf 16980549861) (lf 1026919680013271092))) (node (node (node (lf 1006739467) (lf 1135032458745249797) (lf 1006739467) (lf 1006739467)) (node (lf 8120639543) (lf 1022399588717477908) (lf 8120639543) (lf 8120639543)) (node (lf 12691900403601495457864) (lf 990906279579484216) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3178761)) (node (node (lf 963853893275631750) (lf 126455514972206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228358193) (lf 846777891659677752) (lf 4228358193) (lf 4228358193)) (lf 9076870067985174806694) (lf 3440975)) (node (node (lf 3825541159) (lf 138546787582006) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 7674674273965792755724) (lf 14564270277) (lf 14564270277)) (lf 8523735087) (lf 3473789)) (node (node (lf 105015240155279) (lf 138552827412566) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 7969840199041750106134) (lf 5839167571) (lf 5839167571)) (lf 7986667575) (lf 9060614198))))))
set_option maxRecDepth 524288 in
private def p23187 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14407f410180a20402055c04f015502b602780ac81d700fc07540fb80a203ea077c03f01dd137626184dc89c3130c27044fd898a13f227dc4c509f513e626284f882bb01040ae433980860ce219bc043066d0cf6021833c8677010c19d433f80860cfa156c62305590abe31182ae8563188c15842b38c460aca26fc4c309bd138e26184e28c8b187c32246438c3e190a31fc61f0c7d18f630f863c9aa3014c6a846718ce2004a6e5c0ab011e372604885509b8f10bc6334dc586b2131c18f85c68823171c06c8dc48377152c0dd81b90b8e103e2078411006137162a58549012e34da6e1cc73061e31526e0c02d004a0e6a2bbc57709d536fe04880ac9b7b13242a5815d03b936ee6088db982522de26dbcbe1024e306a5f4c40908912e2e5c5812d17d136d6093812d16e536ce08782849b4b007400f811e8db71b6c3738da48c5f185c3174db1897a15ec2fe8db08f0b069417387849b63058c27547858afe185c3c24daf8ba6156c314c6170c5136b61c78cc49b5706946b9462b8c2e18aa667c1a5199d345e0de855096df101424b47858c52345c3c247018eae1c02368c127025a2dba317c62f0da136a63c186e50621369e10f823a9b4b1e446ac4da39aee368610e827b04e5367e0bd8aec9b3b30dc2668c7c8e77338436f46ff8e761dac37f47358eae1cd2051c04701451a0e3b1868300b92cd61828b3483f307e40b84d9b8e2a1a7e3b9869e9b331cf4393475b8ef61d6c2d64d97860e2cd234cc7750d313656589830f15f9364e06080f49b23042407d46c98ed61b223aec76b0eba16b238cc7630e311a2e3b9868a9b1f0c9420f4d8d80ba054435586809b17120c342c05d0d0a1c6a6c4c24f05a9361e38c87630e09330e0278210910b220c442807a8e53330c1884651821e01ea091c5f7080a125c394872f0db21e3c14d852f0ca1048609180250241337e2bf85f719bd127666285d50a4e189a226c29b1b021272222c4450b6611326c2c07707f1360e11582291a89354e310858b1aa5360636d86e70e5535fe31086010b06198a6bec61d05ca35923bcc7790cc51c4e3b587128e071cbc3814d7b817a01ea6bcc6e70db535de365873d8eae1cf268dc61d05ca346a3c2c7850da2192e30c864b0b4e0a5a6bacce10eed35ce30e82d91a3535c6311863f0b6a0ab2276c4bd09d935be05a80ac9ac70d142744d399ac634e26b6c68500b935ae0cd851e9a3b19f432447798b760ab23a5c5710c9114e63a585388cef19dc3bc472387d2166a33ec61b0f0a1e2433e86770eee1c8c68e85270c5935a60da85509acf0cd41dd47218f0e1c8269cc61b0932125c2968d388c9f18643274d658bf219326b1c6170f0a1e2433e86770eee1c8c24c84970a4e167c3134103819e040a6b0c5711abf17e4324448d8bc2111a244c48900ee12326aec40b081a00c21ccc57f0c3217e4174864a872f0e641cb80309ab7186431386b91ab318642fa85770c95355e262858506a6181427f4d55872234c26a9c2ed0cc5354626284c902e11d2633e87490a71353e29c87770f0e1d2233cc6790e5135362af8d4b8c3235243138cd78eee19f4390878519ad35261c7857d0c3216742cf864907ee12526a3c77b0e4535161ca83930061350e32483f787ee1c8a6a0c02d023d34fe2e38d3d812a0c8406b80309a770b442b481da9a7316943244d37898e13240184d358bee192237ec7570df934ce2cc87790ef61d42698c56b1a1134be2b88d2d8c32192a695c4c30bbe158426e4d298eee19f43c28648971b2fac0968b8c9a4f06d41064d258986159468446b99a2e1e1233dc67b0d71348e18482729a431dac39d4d1f834a07ca276c34509d9337e30d81a505ce045c66f86509a3b186c24a859f0c55346e11082968c9318643244d198e42345e3c387768d6f1d5c35b4d1580a605bc2c38cee8d0b1d343424d13862e0d5a133c041031e051c0ae425d84ba16d413340cd80a606440fc816e8197033406585c69a23088c156445b88b6117c2e34d0f807e042c03d4d0d89e60dec23644f5898a13d42a84d0b8322063c0ed43d987b20c741aa435d87b20d72684c623035e1542683c10f070e3402682c5851a070e442a8446d80a611b2680c053032601ea67fc0c901cd33f6064810b01cd11b60b9802f06b1119e23684670b8d33ee1bb83d107f133e602a837b00f533d601e8cf499ef131431086010b8d33d6064825301cd33ce2b581da99e30e1428f46ab8eea1aaa677c18f00a6051c0b946f38ee61bca317c67d0eee18ba676c6170da21b6433e86790eee1ca424b84990b3e149c3174ceb835e07840ed82b3010e02e404e4ce98c3e15842ef863e99cf0e1403d4ce599ca18bc3bb867d0da21d6414b85330b59339629285290b5a0a5c3ae876b0da9338e06380ec99c31e1c36843f78cee1e221f8c3f100e60fda66fccd10535337631182d10ad218fa66dc22304c9136e26184da99b31a8c3b1868e99af18642be838f0c92169424a46e58cf61b9266ac15b19a7130c19a84e2999b0a642d08ccc99a31e24369c77b0da5333e10f8296999b0a6c29486289997186439087230cfa19dc3bb87890c4e148c32442898c4606bc1564287851201d41434cc984420a72663c5d105021842662c61b08021252661c6df19831e1c3c2451b8bc219121aec31d06b9146628c80790a35) (ReplayFast.packedGroup 6 0x34cc3134e9f872e3a7a768cebf01861a3c35180f49d9f135c19f4ecd8e1e183a765c5e91aba1122764c5231a593b1e34087649d8b17fc3b4c2210ed13b0e2d382969d83042c127828e9d7f020c0514c5d86de0da462e4ebd86de2d1275dc10b04c93ae6356867e9d6f01dc03c828c9d6b141423c89dc9d6701c4037828e9d63041c1464eaf80ee0a323bcc3750ef13ab6387878a9d4f06bc7538cdc9d5704340774ea9835e0ac2753c5b505653a9635c862c9d4708ac1594ea18d7218aa74fc5850aa13a76043811e9d37023408f4e998afe34b274bc27b043a3a5606e823c9d27061c6b64e9185da06d46a985bb05693a3e2e5862a9d1b087c15c82989d1701bc10c4e89836a0ad2743c31f0825108e06e84229d0b15fc4804e838bda1932740c113056538de1768e369cff033c07e4e7d8b4a14b424a4e7b8ad218fa73cc5e90b8d39de0a784d09ceb1614302835309f139ce1c385209ce308743ae4e6f8a6e0a7a736c2c10e9938ee2f1863e9c7338e471d863e9cd717bc3ae4e698a520a72733c5290c5139960d5820c9cc706ac2a84e618802125a72fc15b04c906ee11181bb1a21397613f86109cb70a942e34ddb8bce376a72cc6270d72193272bc1e1076e138a72ac1bb0565394e29884948247045c0914df78bae37da728c5d7199634e207dc10501f5393e0ad84dc9c9b17f40b18db11aef35dc1394e4b8a0213ea66ac5e519a9392616585d70c5534966928d830559391e34087769c8b34646674e438a9e077a720c2210531040608481009c7f1b0c2d64e3d872212d271dc53b0a821d5a71cc5af0b6a198c2a382ac9c6f162c0da87569c6b01cc19c4d3f8cb2195469f8d089c670cc42214e31859218b2717c06f07f538b611182609c57074c2a84e2982b6389e2b284e29c4b01bc2494e238a4e189a710c58d0aa1387e38786d49c3b088c2e34e158bda385270dc7890cee189a70cc55b0ba6189a058c08f0161385e0d78d10893b100424e431b86360cda70ac5cb1c27332c24a85270a5a34a4313449d8baa127466584950f1214b43244e11804e08b2707c501068213e2706c679092d382e35c86289c130c5c1aa4e078c5235d414c4e058b0618041bc838709f1380e3ae8725092938062c1860109fe13e40ca85209bff10242214dfd81f611d26fdc19502dd37e66a384949bef0b2c3144df586521b7402e4df38ac2177c31e4df18ec60f926f7c72f0ec9374e2b08dd29bdb02340554deb8cee1d9a6f4c0cf020e03ea6f3c5cd0a0a183a6f2c20d041e06cc0b94de38216039a6f0c1b5055937666ec84989bbf130c19a84491bbb032c07347878aba1e1a6edc15b04bd376668c8628893b351c33b849c9baf0e843464dd58bca136a6e9c5df09b5359e2b18d669ba302340564dcf8abe189a6e6c5630bca0cd426d4dcb9a3218aa6dec5cb0abe333c6c9cd190c4d35962b3863e9ac7159c24f863c99d711742484ccf880a33361c684949993127c19d4cc5871e12525b7c38d09311e1e19384ce8ef7067c28f4779862e0d623bac38d19891dce09c811e889b1874226476b8c4633aa3b4c61719c91d8e0278dca8ec3130c6de41238c3a048a24ec61709391d7e30b8ccc8eb317ec6b147578c421de22bbc4bd0aed1d5609786d08e9b187466747478092364a0fcc05303f11d1630c8b6e8e8718646b2429b8c3a0a6a267c4bb099d13a625e84e882a300e40a841538072054a195c03b06550ca601d8328865b00ec19640f7809203da07ac04901e903e602480f881e7012407940df806e037a050c0470141029602380a482cf012c0b34169809605a20b2c04b02c90cbe01d832e82ab00e40aa416b809605aa39bc61d19910d260268348869701341a54347809a0d1a1a6c04d0699193630c864c89d712f4275470d8ef61c32399c77b0e651a063c386808e5f1e1c39b46c58f0e1b12009c74d00251bb63a686ec8d671d3435946f98e9a1d0a348c74d0d211bde3a686f88d631d8c35846a38ec61a8a373c7630ded1b3637386cc8d871b9c36147118e5e1c4229cc7570a711cb63ab87548e1f1dac3b446bf8ed61afa378c76b0e1d1b7636e86f08e3f1b743a347098dba1c7a383c6dd0e0d1bee36e86fa8dd71cb43a246bb8e5a1aea35ac72d0d691ab639686ac87431dd41d046af8eea1baa203c773080d19c63b986708d131dcc35745ad8ec216b2343c75f0b591a063ac85ac880f1c24203405d8d12017233fc68700b919d6340805c8ce719fc02e40138cea004a1d0c67300250266193855d0bb20e8404c81e1029e134a14bc61d052d0a7e30e829e8533187414c429d8c3a0a72313c6170c4d18b630b862c8933186c24c44958c36125224bc61b092d126e30d849a89a312ec26844d38976134a6dfc04f1b7d36460288d909adf013c6b74d15831e345228dc61f0a35344e02a8d129a7706bc69d410380a2040a688c6231a210d7602a835c87b301541ec4cfd807e33f2686c1951a1933fe01f8cfe99eb042c67a416f80a605ba0b8c05302e105ce029817282ef014c0bb435980aa0d621abc05506ad0d5602a835486b701541ad46638c42198a0bac05302e90ad631182b48c83187c320409d807a02720a6c4c902990c8e263832281db00fc07640e9807e03a2073c03f01cd02be02780ae8163013c05844ff898a13fa671c03f19c503f602880fc81ff)) (q (ReplayFast.packedGroup 6 0x26541698939022e2b14090868713fa12bc09c8a3d05ba2cca37cc2d912e11a1e10f84c3144e176c2628a2f0bf61014281856f0aaa186c25d875d0d0e1d4c39a84d1029e1e741688995022e1be23cec54b0ad23c940ed46f98e4a125a354c385017a0fe2342c5df0c8911ce2b885ed1a5911ae2f38e4e800f01240038b9a80b31a1423e40578a761504106400794f629f40258ba5009a2ec423584f708e603440038e871765001e3f484cb000e012c5d286a9175229ec53e804d176211ac27b847301a213cc5da84e500b2015c30585170df21c6c3ce886b01fd1fa6003804b174a1aa45d48a7b14fa01345d8846b09ee11cc06884f3176a099c5d0883b1766182c3f48f5d046e039c5cc483b80962e9453d8a7d009a2ec423584f708e603447434473809a2ec40258ba508d613cc5da84f7000e11cc53e8a7b0b6a1794354826717522e8441d8bb3084e10e45d78bad173111b62b284da88d7012c5d2804d176229f453d884302e600ac0a58eb108d611b407f4eb1809a2ec40258ba5108605cc0158e87176633bc5d0800708e617943548ba910762ed41bd851c9077179441d860b175e1fa4220823717313a1e0848ede9087012c5d28cef174201345d8807900ea210c5d9846506b200b407f484380962e940c98ba9032a2ed403a80070c161fa411b8b99069f031c0734007809a2ec4237804b174a01345d88007069e041c084846d17522ecc279860b1769001e239822f082a001c1a780e510d62e6438b869901bd0d3e1a784730bd2012c5d2804d176229f453d884290d711cc20a80590212120c5d9479d88e610540268bb100b2113c232847f17650d3e1a7804d17620de41ba807708e617a42248409081a03fa1a7c07708e617a40268bb114fa29ec063834f175209143ce434f88e601345d8837900f201dc03985e9069d20ee30584cd10f920d618b833a88e701345d8846f08e51366376871a88e7012c5d2804d176234345da8e87176611cc03b807906ea03fc5d780c71732107441d860b051a2ea2239ce87176601345d8804b174a34345da847301fe041c5d4860b10d511ce239802d018e2e6426c85e706762ebc20e883b106a182c2668ba904aa2e8226cc47300962e943548ba90c1620ec3f4841d046e2ebc5d084d906753a1e0268bb102120de42474bad846e13343f0447380962e940268bb114fa29ec239810908ca0de4421c0ff005a034427b8358869f012c5d2804d176229f453d834f02e600ac0a5879d88d603fa1a7cbb300962e940268bb100a229f453d84f309ee2ed4068860b01fe1e741a7807a88e7012c5d2804d176229f453d8bad08d6210c27b80d11d0e171a235c46b08e6171a5d6c04b174a3d8c0a58bad1d622ea25d6c30f060a2e9c0668bac9ec706440c98ba7061e2ea2421cbb300962e940268bb10ef22ebc6778d0d174213845da84cd106a210c23c887c88db01dc03a846c9ec3064c0b94f5f818e041407f4f5d820a041c5cc82371751358e2f08d629eb70574133819b09f506e611481b9055937ee27f8dfb09f13d66271819b09b53d5e2b581e09eab043467f4f178b9a3c5a7a9c40509353d462fc8d2c9cf313143028e789e9f11241db84469e9b0b3c71d4e79881239e27a5ce0b0c913d262028f469c2710142fb8e128eb312f43ac4f478c4e34646624509830e1422397c72f0eed3d163bf872d0b2d3d0e286860c9e83127c28d4d05898a341279fcd790f2234b2669c5e519a53cf60d782fb05593cee696852f052d3ce635f870f0eba08f420c86109e6f183c79ac70f0ea5369e1408da6852b14cc14a875a9e67182c20f4f318a721a1a797c281043e1d6c3b3860e9e5b1cd43934f2b843a1a02794ccc50cf21e043164f279a32125a39dc73b06213c9610985989e4715c42f6864899ab15ac66a4f219e221e3278fc2590889336e1118cdb04be042c0744f1d82b615940ed4ecd9d9a1e2a78dc50d09a21ccc3074f198812124278bc50d099d1cce39987669cef1cd473b4f15998234b2789c2c30c593c4639685988583175c16086289c9f159472741bb8c4606ea787c1f102c9034e07f80d181a603442e34f0d810a02cc04e80ad01563c2e1c8858d1df11bee37d86949e131074783c0c101bd0f1629d8545077d0ef61e2853f07793c161dc83ab0aa13c0e11481b905651aee27381668d53041c0c9828a89df00d4339446389de118c1ac46a78a82153c1e0467f8df61a9a287c41d062a0ca210bc67f0d76085a284c04b0072051428481670d121aa4339850f02a13bee77d851e9e0302f41fd4eff87660fea77ec0791df701d424843a5874a0fea745c0751d15003e079800f02c93be62b58e629b1b1b7434e4509807214242818d8c9def043c1464ef58d3e1d1a779c07900e20fe26c8c0cf1b2134ce2ab8d3286cf0d9c3414ef1817a0fe4777c07904313bb62ab8df69dd715a42f18644874b0e941da8550886b061401c80491ad903de060845701ed109e21384350b8d035606a8087054a0492774c0d50b8d3b9e0a4815c84b7066c01580cb04b613540ae4ee588c6123a771c18f02dd135e26b85209dc310dc0744edf88ca03fa76ec0c901d13b6e043809c9db3024c08f4ed7886603a276ac3f90c9701bc24840ad810a02cc05645a98c3a168c29c86d70f1a192a2d1c5a30b5233466968cd1052d3b4e0cb815c9a67) (q (ReplayFast.packedGroup 6 0x182c4cd8117143509860888f6310ba15a42d886870c8a152c0ef8abb04672ae40948a5882231a1c2a58569022208cc0f0819703bd08ce2b4854b0d0e0444685817900ea01c403184c7098616c4322815519923d8c11a863f098a021c76d883b1a6e0e7424f83b31f0e033c2498233032e2c847c08f7900961a0c38283eb078e0d5c7ba4233898a131c33689d106b212ac1ab4111898e130c2b485b10d0e19140aa8cc91ec621742e184c90222014402a805f00c208cc76d89d5093e0984249815d13a108ce02f801f003a15a4343854b0b86077c6d28125055a0bac10c4111898615a42d886870c8a3d8c42e854b046a170c2648b1d022201bc05c81e102ba098406480e908661f841858b2d164a0dcc54141118ad21a1c42e8b1d098e130c2d8864502aa33247b1854b046a01ec14180871db620ec69b849f019e0444244844f0392281c41d82330d9e2c02119cedb076620ec097823315320dc454946cf965a2a3458c8aa3031a0db40248ef50ce50a0e2b4868710ba131c26185b10c8a05546648f630a9608d42e184c5099207840ae822f04c20324082810d1a6e01f404687e106162cb458c8b2514de2a8c1b9818d0076182c02386731ada1a2c36780a105060794136817115c51f86580813114a908d6020803d03c105567b1885d0ad216c4343864500ca01b4039807700f20d7c5798b1d0fc22cb4580818d150607240438edb10762b3c69b83b71f0e08d40678b19154613340248154950706347bd8a59019200d40748d37082a10cc0468b2514de182c0238d8a8fc32c74098812f04660c2c52a42338b86130c2d881c91db620ec12f8a83076e3e1c54c8a89151e061411984cd0fc2055258ec54b0b86130c26485b103be076c41d8b1c95e721743438eb915e61a1c502807700e63d8c42e85690b6219142e18abb157204a452c81c904be039c07780251e82027255dceb9140a170c26184c70b6204c40958a4d158a0724501825f155a2aec3f48233099a2b0430589429d732c040958ab49d632bcc580830d15dd2bce185830f15e53abe26184c91da533266648338963b09840ae4949820a031c07449479292251a11ac235151a08cc5414235846a08dc567485d90ba131426181a11d5e1472568c3b301392b261438ebb051929fe0c381811591055675c8154940f00ec01c8ad0940b2814097812b150128165468127157127560648edb093e03a242ec5690b621a1c322854b10ba3ac40ed81e1033a2754085828c940710f41db833c93ab170c26184c70b620994505828f021e041c4e883b7067127462db85c108ea130c4e88a91153229fc5478a951506115c2668a03140e141c50249d18b8216c422485b708ea04bc5968b1d15462c645928457083a27444ea4eb18ad216c434386450b8221ac1298f771ef60ecc5d48b3307063ac27c3c03700762a3a7bbc86b04a61a1c7bb81c91ef53e0e0ff82189ef73dec52c812d15193dee0978f7a9eef21ac129819910ba1a1c26284c902e63dd65908f811eea13147bb812f15e62c742ca84e71459274e00e805f013921762b485b10d0e19142a589d310ba3e0c0ed8f8584a621aa7c1c5690d0e16c432289d310ba042c0ce828c93a701542a584c5098e0ddc1ac8b3303c2077c0208199017a29f44e9807a9f032b8c0978a849d6f0214057485d898a131c42e8eb706ad21762b486870a961314264885d15f3342c0b9485d878e1a1c42e8af89ef704c4524485d90ba2c847bd8a991eff04bc5964f7d9e6a16627bdc5c30b623df454681311ef629227bec371006e04b4097812714b22b8c55c80b903023b6c341839d0e0a0faa7bdc1c904ca0a1a57cc3c70d0e3b5457c8f7996420dc41b78b4a95f3217456e8f7916412b7656e8af902fa2bb256ec18b03022b727bccf75006e1a0c38283ed1eee16540978af29eef2be41868b2c90bb012c42e8aec9dab0de476a4f75951a0c345434b21964204bc5494f739522115c53f4a0b80ee3dca504c59515ed280e26184c51406282c2868a089ee701e41474f6f81ea366c23e4f69819203b24a4c50312912d3638d8482869f04141a74a7b84fe244a343c2d3050e1a1a435c4c3099229ea343c6871ed221ac16984c51ee618dc5a687e91ede24d41408a55025a2a227b7c4c31edd3dce4318f669ed33d8c7b4486b85a6072c143886a9ee33dbc511850d14593dbe2828507144921ae435863710cd3db6012809c9ed71bb43524aa5809a01245524f69969e18dc5ab49d3820e3da24e8c4c3098a274c28289d09ed316dc2e084c5098e11d41e883569ecf2d243058b08969b2d343058b0e9ecb0e1c28e4f638986131428c4f5d8cb619b2792c29d0a6e126a77fc19b03b93b7e26184c7085e0cea76ac4c5098e11741ac4da38bfa0b7c6d881631b453ac622484a29c9f0eb41be8338976704e40904bb1926209ec4b4483b807e20ea5d7c4b1095e0e0c76a4bad821603ba197c05d0dba0cba5d4c37d174b02ec1d783fa97431e243698298973729840968a9690870b74421486796120c3c57b486394c204b40948a971eaa2b0a42ec4c3098a2174431850310cd2cce05d8efe94fb043c03d819d0332077253dc19902b921ae587830f15f5210e170894e850b0684142483b8192021c69b47e988663aaa343c68714691e761c784988d0f285426284c30a3228bc513850305a2) (ReplayFast.packedGroup 6 0x13427e2c50d1f65391e2ba8e469f6717cc7d9425d808201ac01f8069051a09727e1c15702993f0679085ed06123ef27dfcfab1e053ef62868fbb9d9a11ca7dcc1a10a413c862b8855508e614347904c6b84f60b7c6354d75857a06946d78d751ae53ed615e86290eee338416e85f91ae614bc7054fa98eee14bc7d44faf86f60d522bdc57b0a06391a2edc5db0a1a3dd27d5c0270056047a6ecc38d1bb114e630c857f034a0b9c29c86d70e4e0a7c7d2c5ab09353cde79b85989f2b009c0d6893e9ae315a40d78d709cdb0ba47ba8ead08e5382e7058d2c85830b046ba8e6c9f17140c6d84f7584fa17cc3074f6b85763e921d2c0bb07493a7e2628e9e9cab188c72a4ddf8bca377a692c5571a49268e2ab89a29e03067c780432986d60ca212bc36104ad03ae08580ea9437013450d4dc580aa371270dc5f91c353d462f38fb489b30d9426c4e478aae391a07bc36501ed14d62f68f7481f7031c07d42958a6a0a5277dc3871df5168e29585a28ec314f43b04dfb8b0637ea7a0c3731f292bce1b68af28a1f0d9428746bb83021aea772c3871dc9379e2f78de69e7f0e547b54ecb81c63b2a571c10d15c5135e0cd84d69d73065475c4f178aaa3c5a367c53d0d9d1d662bc875888c70e1c2314ea785a23a9a2bbc5f50aed07e60c881f8811f02d40474007808e001a41ac37510693ade0598eb69dbf0dfc76f4e298bce38a272bc5671e8138261ba8e089a2b051c68a4d1386ea344a70dc2e51e7e346a6fdc6011bf536a615c82151f5d369e16382151b523bb2692ce1b1ea131361138f8a9347382c7a84529906220bc2a989e10aaa15642ab89dd134627942ef8da70a5226240d782d11f56278c7da8923058a0a0472b8159189a077c6928e8b051e3ee45bd4d25835e162c1768d249f733a2c0778fb7825a2f5a626c9e10aaa27742a985591346155c4f285df1b4e14a44c481af05a2395c0ac8fab13c63ed44918281058a187c26181c9076e3c1426d85830b16147c47a8a0b042a31327dac15b1c520edc7ab4fab93c215544ee855713ca177c29489890b2319b466e452993c215544ee89d7022e0aec29385291f560a6c36a86d919c21c3c33c86df0936167c2d2859113c6248c235850112ae3ece13f860e8b2327844f18281062216443074da793c215544ee855713ca1a1416889891f5627842ab89e50406248c2aa89dd1f66279c4f185d105021a141688989043e0adc2ef861f098615644d185530a520a5c36a8ce10d7e1b7c6d38311029e084c10a84e311ea162c0d58ef9075207727d9c9e10aae27942aa89dd1be63ec6323866c9f5f0b6c39d874c9f5b35e43c1862a9f570b644ab4fa999c20a5a7d3c117093138ee1698e3a9f4b0b7408b8f3f0535148e291852919a119460ce865089b30c5422b832d09b211fa7d1c75b0d8e09ca270c5e509c13e861c1848e885b10b422085c689fb181427e4f9f805603fa7cec181099a05460a281509b9302d4057808f1b913e6e05b83d71ba304dc6e84f998b1a0f92767c3811d9d3e5e0ce8e8b05193e5630584829e033c0466985209f2702ec1d98eda9f23380428c4a07833e281a049c095012615427c7c3ad085e36fa7c6c09507352b4605d8ad09f1708940184ee3833e14824e8c1471dc50c5e18b89d09d7702dc1f943299d760ca270ec6231c393e262c582f10cc53e1e1128227072d391e10a859899b337dc10e8e468c973afc0618cd8841f01cc3254207841e151c1034f8191723dee25889848d0b15843424f798ad60eea7bbc77f0e6a134a19dc4c709860cea7bac5cb1e953dae04d81b1012d3ba60748e7901cd035e06b8ee899a7158c6694ef58ac613720e1c1c30aa13bae01d83691ad93b861bc807a9daf020c58c4ad1875e0272142c0bb15a1078e087828483b307642a081e29d97009400f801700563b2a769c67f0695336666c80f281ef107418a80f71ed60cb275dc4d908f93ae627981729d630e1c2484e9388da057273fc3b7013937d60878ded870e123a6dfc31706ea0cda6cfc3af07e5122e1bf848a9b0b068403d4d0b80fe028a673c085016602723d9c0c701fd1ec63d987b100f533261c1849094df03245374367809a0d9a5bec017003e01ea5acc015003a01ea596c0cb01d1095612a82430b8d095e02683151be903ae075824504ae171a592c0d702492c861278cfc811302240458550963b07c40504b198792028a579c31509ce0d2209ac1351bd92b8e0648ee095b317843204acf87060fea3a6c2b905b61d3255dc2f102dd2aae2e586288e5317e4170827b0e5234b2101c2d31dd507de0fb82030aa12a8e0998e7e951f115c07a4a8d80de361226bc38109ad135626a8266950700e402483731d2529fe1ed8dbe94df043476b4a1b8dee35b40028346811f023c0fb80ae940f02f467349d580760dac6b649d186fa0eb421e83369337020c050494384ae10fc5d647558eaa2d640958b5e928325041858305170925065bd830116f908ce11981310256293249fc1db03c202e404e485d88ae2aaa3f0c08d1a6d1b3e2a581e11d5e077a343c0c101e50a0e26184c5127e250c283894084c329fc6cf8ad882231a1c42e81111d61055605980850155044613085c30a961a1c08882b3098e130c2b485b10c8a05546648f6310ba072412f8a051d722aec3f48b2d15722b3c58c8b25099a)))) (q (q (ReplayFast.packedGroup 6 0xb4c101870b11f5169e2e784010b4e0aec08b8bff12dd169e2d3827f080219bc31088b70b16159c08882d304063c2c0d589531ea23c142b9851512d6077c393850d0aaa084c78845a7880219bc31085cf0576045c7e9863717fe22dc2c5811103563d44782896b1eae14340a785a697ff18742f982d904423ff245bce0d11d51dbe70f81a88cab024c803426f8cde133c2b3826f0caa2632137c66f099e159c13789930cab0b3c32a465984fe25ba137c66f099e159c7e9826f04fe253c33786370ca909be267866f1fa618dc1378c190cde18dc2b386558bc618840888e171fda195432c82ef0e23024c63d426f8bc6159c13788b68e17162c0d58f0503bd09be1118de10e1609bc458842185de37ba137c2230802186c2e785f31cba1d9c6a3870d0842036c09382651c5a126c0cc89d1051a14c408781070eb631241378bfe8e1710042e7812f0256108438587110e421dbc7fd8e5d12a612c44584e9784fe253a60cc479131612bc45c48b7916e1c946d68f80916f173c38788b70c2a14344c744cf9fbe105425184cf0d8638fc48d8117050203741438c188d87173c49582bb05020a54361877117a627d425788ca9c7f105425182871176105415d81172012306439580dd1af206a448944cf882a128c2678a130c36100449b82c50502173c143896f160e17cc10e8e3f1d2d133e20a84a30cde133c48d898305023fc2267c4cf0cdd400e1688288899f105425188bb099e24ac4c68ff181ba0b141689002899f22ec143861b08022c1c26786b38b9e24644a78f2b043a0b1435e86b2899f15a445d828705a206bc3228ff10b6a3a042674ff18d0a31bc16289329fbf10542518fd3840619ba70fce1f1cb9176e2e78919131e253c2ed821d097617cc7ef48fd9f661db43b2872d205e40c479546079176140428685070c0e25ac47e89331446087410a82df0aea160c27d815f1f4614cc7e94de185da3782362c8bb0d8a18543b687650e5a40bc8188f2b12d63fc44754f2b8be63caa818c4bb0a4a3f8c47e502f91ce24cc7f8c5551fc51b16280850d0a0e25ac47e8933144617cc72e82df0b061d9427d86c51fe13b1e30e82210be63b1c72e502d8b0613e2731c5690222398a7f1c2151fc53c5e1408da89b1f116c2444d11808601042714a7b85da344245dc28114f522de2e786f10e1e185430885010b4a363c26d48af916e22f44578f17117539762f98e5c9efb08542ba8f7ca057283c4b390299e2e284a5eec0dd17b93cce1438c6e8f0f1e1c1938f329cd712f47354769857a0b643b450278d861e0a812c30f1825339615e861705b208842ff8ce4a047133419542b1836a0bac15846b384f63a5228ac1171ff5045613f85f3044206a46b98fb317a63db413a873b04e6069c28a811501ea1acc0b3502180a6015427f501f8a9e077280ec1650d671acc35247698be61da280dc5f3043a3ce2275c56f0a0e17bc27550198aca137a7b6c5070bde183a706c11705760a6c70686d897bb104c1438c1917ba044c07780ed170201bc7b6500d819603b2371c1170535100e296849a85370b6c0d2829a852b0a0480641a985b23902009c2bb0b9e09fc2f9822105b20c4437186e10d921c3c369827517a635cc72081a70352045414a80f50806004c3525017822e40246c0829aa02b351c36990138936404629b829a97a7173c5e94f259e4a1af2807c0910735403610f8e94a017021c0925009822e305a2d3c55509a23c6c39885a71e4b1c846708f24a00f035c092500580ee01d4290500398de2eb45f24ffd9c823ff436a9001893614c43ae4c1998323da45ee4f7d8aaa14347be85da9c971adc39681f30b32057c725473b834a085439d82969f8708947e14fff8b06180427d4ffd8c3a1c94395875d1af214cc14f4f398b9e3ce27fdc40112fd3f0e0d68fc29fef14fc2a781e09e5b130c2b28e291e5a3fda7fcc041007a076278bc5cf064e3f143998f169fef38a42358381066d397e2f38e5e9feb0e2424d4e718be639c27f9cbe5025a2e1a18cc31907352296470821511493fc60af8da09fdf042c76e4fed835e088c16682b29b47141c6d14def859a385a4bfc38f09351c8e2b987229297058c6f74915922a252c13d897e922b09fc48a4e8985da3a2260bc4011fd12dfe60b812916fd2e0660c812917013fae11580ed050e2f5a78dc5551e353fa61c6849a9fcf022404e493f927e021c0f04fe5856604e41564f2d863215422ecc53b0a8a0eea267c5d90aaa14342008327071a133c796849a9fc715d42cc4d41805235026f8c2eb1a21303e02e870707d52f4e2f884790c2126065e98127181d253660c812717b9104e209894d04f626021a8c05506a200c2641c5470a96153c6f84c7b81ae047a48bcc8317ba107463d4413850209fc48b43218642104a6b7c2091ade08427f0cd8300a6330a7accf590a3e136a6f7c5ef0ade141c2758def0c1d3f7e3b3861b08021d6a48ac281122913762b281c709ba138c1c0877a9fbb0a341314fdb836a0bac15a4fd99a6a10146fc87889faf17347e28e1f1c8139de28685cd0aaa3c8423982130f1a39dc0ed4fd5812a047a7e9c27303e61adc3654d11836a34427e8c2151e4103f606380fc9e6b174c7e78f351f893f3e2868e469f9b053c7e34fcb8bf233046708d2d0a5e35ca7e4c5ed0bf2256a7e3c55b0ba6) (q (ReplayFast.packedGroup 6 0x157414988e7035639dc49b42938c3206942bf85390b520a4c79846859f620a5215ccf39057224aa20fcf390026246c16980131e72246c15cc5e31f6239ea14ac41f052a28644cc82b905a63bd215cc013136210543368ce914560c9c2b4863f0bc624f414082b9116d176e4d884150d0a31bc5158a0b064e0cfc648429584de0a544c6861b0802176c48c8281050e2c3435942958bb61b0c14a80131c7d176e2ed82d3083d0a5600982951235176e20f826f19d222bc2f188c1131a176c4c94e0d92d639c449948c184de004c20a84a30576327245bcc731926282c19f48af883e108e1378013082a128c320441f8026173c21182b7083e26c450c8999147e18ac3bb87212011107e16a82b70b9e04544cb898d083e18ac3bb87211181045608a8973116e285a211c4150026128421189990cd228fc15e8c9c8847105400984a108460a1c45d8c6f0e1b3b1c48c82c7132d108e20a80130942108c2678301194a22bc386827f14f732247cb830d18cd22be3108013082a162c0d58f2d05e222bc15e88b1142e29ec514476985920aec4cb442380261054250866f1939004e21182c500261da470684231e9a3d5c17082b70b9e19b449b8ce91f8224ca7abc2c512253d36162893c8847108c70682d10ed222ec14380131fc1108e70687691176173c7ab85ed1e9a0b847ef8f39131a100421189929fc319b46394fdf923224ac11084010b593d363b489131e72253a777c2c9058a24ea706c769050e22ec009866917a710542528c888ed31da40098f4d17a609fc70682e10ed2004c20a8669094a3bbc6448fdf193a04bc0958bf31fde30aa7efc2a3049e3ed6615812717e52f4e3b4801317a63d362b38f4c97a738344b385ed17a538360098e0d0ace1da47a6c66d1e9938360098769082a19a451f84a51c193e0615b8bff8cda18fa298c5310eb91da67ab8bff0ed116b630c85ac8ed3173c3b4894f132e0b247c047698bda1da44b38bd3893a25ca3b4c5ed0b9e3ed4200876917a53ed611082dd142e0aec7d1c5231f693e063158777198235844c94f57802626644ba8a19116f0aec2e78401116d1da62e787689ddf10543348eee9e771e246964f159e2a1dda26dc2c90c55108e2f685670b9e11cc7de8fbb0f16263c28086f10bbe136c192842297ff004c3368bfe9e730b742f686190502087c15c85331e72168e36a85a28b5b14cc2d6875d1af2168e3c58f3a8a6714cc2d14f519b02126a792c2e311d93bd614a893c9ddf129465245358ae214d2763c2bd057224ea750c57f05c60b247508d2c9b1f3264649841d17cd23f61bf849290a332241878c66909b0b6c48346c58c42162c6b446078bbe138a20fc99713160ffc20f4515842a34ca128c0731ddd004e2e7826f04a2004c28a884d10a2186c2008ec70ace0a1c45d8b0d19121acc6c782d119ba33a463985af0d8a181c16288fd1225363e5878621082a162c6a982ed036a16bc2dd82b50aa2363c7b483a7190a2f8420e8c7c9d8f105449d84a51c470a0470bc0dd19122eb45f94851882a285c428892a909b105449b8a3713260a0406e82c510991456009826f0c421b0c14388bb161e1452009c25104de10540098e1717fe12944cb897304fe32247118905042a3e5c6334e23859a38da70fcbf3025a2e5270bca371326159c7a6401384a209bc2e7801308022f4c5ffc5671c752f4e5e9897280272ffc1288013142d2ffe2e78a1312de10045e9c11705762ffa128cbd3082a1894252826f0b9e045470b8e0d0aae189c3be870f129e0b2413f8fc51f663274644898f0a0209441268ef49c2f045420a8625094a09bc4c98e0d859237e61668c9c822b0af46fc877d0eee1b24387872119c2383408a8967022e398208ac5cf05b20452706c5cf14261da44b74bd391760a1c13785cf0c2e2c3470685571c2e1004313877d0e1e2f4c70f89291ce2258270fc5cf0aae22ec1438b0d1c2e189c3be84010c2e12bc4548e711161385e30b88bb12ce24ac2f9821d1dda0b1c79c877c9c1b185c45d893712de0b1c80d877d1bf3173c31548b7822e2ffa23cc2871176322220fc6250b9e262c23c841f116d31ee0d782b498930a9c2a848c1895e12ac6d688c08ed310043b44c1987220efa53dc4bb0802186c2e785f304fe3b1c16c822108f21a047d189ff0eca057c3018fb31bce140427d8a30916f265c4a7862b1bd6397220fc41f0e1b25cc15e894e883f173c72e87670e1a19dc20f83251c5222dc15e8ec7097628a245bc9971c32263a35ec4011a8e19dc60b849b1c4626ba137c26f0cde105435e892b0d86214614080dd058a21344c646bd84de19bc20a86bd126e0a0406e82c5052a264c426c2d1035e3fac1438a7a8d7b09bc267866f109a18840888514852b0aec08b84010b9e087c79282948a2b173c200811705762ffc48988b7052a3c2c35e89530e421452426c26f099e19bc2b386210222213460c81af10a208d42c58e6305da3f846f04c1991760a1c200861b12321acc1628afe90a322ec14385cf082a06bc42880dd058a3fac53dcbd71ed20aca428c1af046a1f7448988e7129624d42c18d091b06196c156484d91760a1c200861b0c6e0b4458386b28e17196c0a145318a6237e22d3c2cf14f509be33784cf04de169c509801392ce0aec428884d0ace188413f82d90442004c39d82130222) (ReplayFast.packedGroup 6 0x2ffa062c0c5057a16b2062c0c517a6069c2e685cf13d1069e3c5870f0d920b9411085f304fe09cc3c886e505760c440be82750f121b4c72080c30a662874668822f04ee1e3439a861d1f6639743ae850106e6114c2038417034d031617287890da6031450ec2bb0479031606285cd143a2f4e13f8cd100060aec3c886e50f121b4c1728d1b17a60c42062c78b19a210543878fb30a0211ac3c5870f1cba3ecc1b986c905ca08842f9827f04ea187451484bb0eba0314692845313fd34962278f6e99b706b40b74cd18006191c143827f0576199c639492f8da6351c4974bdd8bca11b253dc01313c9133e3b387650cee330426742778096012413b40e58bd2110c223833301c924be737849a925b057c10349278ba23dd2472c1571f2921fe2e68f428b471c3c2d147eb8c3e29ea072c0e500f51576192844a89a317342ae84d08fc715a471d475980262782105c58d0415000e00182b705ca17cc110854f0b4616b4364890504fe3f2c13986df02be0c441098759138e16340d5820b11a91e1e1b986828eb30adc172857d1a5a1e243698e41022e285a308c27f04e9100e6bc87910db219e420284031a5916b62f985cb18dd000e169800287ff141c3ac40038006174415b82e50be616b42978d2d0f121b4c1ff8e408b5b184468d43ff822e24aa11ec1171c81082e054820a800708f416982e5044209fc15b85f30b461b24139870f1cba09d42d6845300923ecc0c083730a9e0ffc00147318b1a082a001c47d00b21c7400187e30d6a3db40b3440788fa016438a8005080d18466bc87911af908f615b85f305ca08842d685a30e1e1b2435f83ff04fa3dd411e861104ea03041b984d388a63dba23dc1171fd10ffe15b82e50be608842e783ff04fe3f2c2d687870e621b7c3b283111cba3ecc23d84170a02069e11085f305ca168c3648275009209cc0be85230a9e33442698673042e1a242b88f6d1c36069c0b344d380721fac269846b10fd0ffe2e782b705ca17cc110827f1f9616b42a785a30f0e1d9420083ff0d923ecc139850102be0b4c472892f124e3db45ee892c99a317cc6374c918afa34b2637c22105ca3e8a609cbe7025604c45e38edb16d12dee5bd8129182529fe53f855097bb18142c384fa97a7068c5a8c2131e392c462918e0a8a4b100429241db84263f340ed4a7b8b1a398a511c1171195268e35c8e188d8712f451945258d8614942958f150c4d25ae2b889a2926704dc74d491b8aae189a132c22304ca032466d48c18efa392245bc051009e050a457c49308e91e1e13e82e5044217b430e85a30a66406a3bac1630daa1b24139475b88020ffc4fa47498a0e17cc690870f09d609a430747458716165c70783ca8dfb1df43bb875d0e42394a07fc10701fd1bc62b88d248d87185c3ad875d0f121df426746bd8e8a0fdc69a41bb8bc60b3c0dd46b381260492298c61b0c921e2c29887888d0b131428c8b568a9f0b9c2bf81a519a108362a7820c8c8316041c587488bb7198c2c484b48aef151c0ef44cf9d92189a250c5050aed11e66c98dac88471434511441f8cde35fa149c29312350a560a485c6852724dc1f4891c84df180c2e34115808600fc48b4105848e171a07ec10501f902663368ea6802702643238013082a0454251866d08f1045613780990c8e04540098415059e178c320426f8132191c08a8013082a1284334826f059a11e2137c29304de105400984a10132191c3348b510bda04542e78295035e133c6e7893b05020a1c6444295852609bc20a801309420264323866916a217b408a85cf035e37bc7f684cf05ae044c6e786bd0f1234b446a857f1be22412149c4150026128404c86470cd2045450b82c91bf2388c495426f8132191c33484150026128408a89af059232741668e231235026608a8013082a02641378293059e128c5ee893c85270a4c1378a190c36026415b81150026173c20a84a10cd228fc5a88dcf0efa0b3449e8281203625d2137c099022a004c20a8295059e09bc2518478852b026414a8287117609bc5e940998846026420f8013082a128c49e828100260b142ed40998846107c14981150b9e09bc674828711762c34588902b08020e340d785691d4e044c60b87270e4a1cd437e80991c19108e20f8013082a178c2118641894614e22d4c6051ca914e633686408847107c2f18422883f004c20a84a1083e14e414388bb04de322229cc669147e24f41638c9c899f100430d877d0eee1d74390821b1d02305a20fc293022a173c20f84cf147e157c31387771fda1c840898c16899f107c08a8223082a004c25082931bc214e42d484cf14f516a60098415094209bc64e45398802088c2e7827904fe25cc2af86270efe1df439a86f10f0e376c4b5441f8526173c50b855f0c4e1df438789671f6614042359029141d0a4e14980131362105414a891b050209bc2518e16852b0b3408a4293802626c408a84150526246c140829504de38dc67488f1134e25447be89aa852b246c25089af058e3cca149c013136204540098def05de22fa08ac1150026263414a82930ae2264a149c9830bda350c3ba4115852a17b416e8f39022a107c14982b70b5224ac20085388b530a4c16981148a73045c80b9015057314bc79d4293852a045420f8f3905ba17b42e782b908020e343428ce90ad218fc2f189330976))) (q (ReplayFast.packedGroup 6 0x11ee46985e903b6265446386790b3e11ea2f4c6f9080a17a237cc1db132a0af42f481db132a1be4762897092bb1314261851c920728d451e89710ae2155c0ed899505ca17e469687890cee076c789899491ef155c31448c78db228540ed89950576045c0d48970893b19e43c7872b1af20b7424e487f89fe13ec18e8fae8df3076c37c89948bc710044e8816f0326097a2bcc66d1ac513b62bc84ec83b7076c51d82d10bc521b60768f691d45076e469897110da28f40ed89390596175c31587771982358451a486d83b624e416585d7142a21a631587770e4212c44e286e10bd312bc4fe45e38bd2178c3b5c5690e6b19b4397c63f0c86178425145e992e2178c4d681db12720a1c13d82c511a612c44e283f1146a0fa463645e38bd2076c49c85e31cae28ec165866912e20a1c13d8c728bd3076c49c85e31cae28ec16581af10da21a44b8828704f62c042f48d83055a0bbc46945e983b624e413d856b0d8a240c51a82df1b4d178e0ed89390c46278c06e85e90b6a16ec2e1900d0bc517a60ed893913c603740d782b31ed2178e0ed8939058a25c4143827b17ad076e43688690802088c7f68def059a178c4d6856b0de2289c0ed8e5702221f8c2f482648de30b347f682231cbe376c66a8fee83b7285451d85e3135a15ac51a8fed02260b340d786230ba638643bf87770de21cd4390849b0a5a0e3c4e28d05145e140c0ed8d328bc7178c50a46f18eee33043bf873d146a37bc16b82cd044610041fe85a51a5e28f46f08cf712e2240c7c58a2e8bc728d46f782d71fda044c200838d0bc614f42b485651476289c2e98e190eee1c8424d83fd080a38744fe860312e21bc451e45e3873a28d47f68113059a088c0d786230ed628ec39789e3127e053c0ad8a271c321dfc3bb87350e423f1c7f48503080a178a3b5c401059a0e747f68def044621b443481110fc61dac2f4c1570e6619b22f3c0870061178e5178e7913f915562fc89708a47398424c89e3071a127c4d645118b5616942cf82bd05ba148c5888fa90c51134e2008041007e098a23cc40100d6010401f80691fb910064b48400884306bc1668cf2880311e430b84210802305c25d85e90b92262415e8daf0efa1ddc364870f19c2255c2f9822105b233647d9861103521d7428880c309a5145615e8cd888f3178c2f489e4884311e42f385e90842231a23cc401182e178c2f485c90aaa143423c85151fc625743a9451588f210042ba8c170a1a172428a447988f2179c2f185e912be23da23cc401182e14342f485c91c321df4387887f0bce178c2d7847892bf0bb46f745e792d217a42f385e313e627a42008c170b920b246d7877d0e1e3ecc4af49e9982e100428685e70bd2004c4f749cb84fe36724d1cc5f099a30ca250c77f0efa1cf438784a104d2379a4acc55b0a1a3864181c5710bda1dfc3be87770e5a1c3c66085990c1e0c0c23948e99312000c4ab487f9f6623a22f3c4010bce305c2ad85ed0b9221fc20085e7182e25644d18f2292b325a42f4895892f314344f845e78bce25a600984008bcf10042f385e30bd217244f489ed1c1e27c24b2cdad11bf0fdc70b487f85c239623a1c5ed1e463ab443f46b985c21d0a297c6b90c9d1276327864d0a5e3b0a200c49d143e354c20085c911be1bc44b448df85c225a23a5c50311bd127620085e91aa61d2c4f5849d0bf225e23a5c9650802354c60b85e91c321ddc6608fc90e9525962008d53182e272c6a98401093a17e45208965095a22d26a9c5e3147529062fb849c9397156c6a58e1913961ddc6608d6112a9100620088d288f319bc6a94401947a305c2f185e90b9228542588479139627ac52084011c37156c7a344798962305c2f185e90b9215544f18a3b08f2271260bc5e7144e004c2f385e913b91cbe60b8d1913b5133e17084ce89d7155c275872f0c4d385e2be864893e317b47668f2293d327b44f8850d13d125763878fb312b9383e13f895c9c1b0de41ac4df9842a069a6c2c3851b09364e1c68fd89afb0a042e8860e9ae719dc31646a387ca02a425b400f8d461ac40074d7180fe02826a1cc6517aa107462f4d3f85a2146a672c30718f133460938be0990f18dc643476f80de039a3b3c1b51c411b862028cc48d8f334c19a8f1e84eb053c2808d2a800309d400182bb000228fa13ac00304ea174433687e3127909d600182750ede286213bc66d0fc509d62b48d3f0bc23e02000c5cb04fe0b6411080130be6336466886c70dc21d9c13b827504e60c447d9817d06e63394000476f84fe0b6411080130c3a17cc50e81170daa1b643b786c90e1e19e413b827504e63ecc1b981810002101480040019ede000402c4d3f8006349600989e699cb114c6724d1b8a02249a668c2bd19a133662e58e5d0ece334636986771cce35ca342c4c30d092ffe1b6902297a70b8c7e849db8baa373a4ecc61f1cc51dd61688d708e67188c69f47238bae3362062c505018a379a28dc5690a35173e0a48f5a8b5b08843ba8daa8123024418c456187060fca299c601205913462b08d1088d701bc1f9440780e6389214bc1a5052d069e2ac8722818b1ccc26840039afa03140018569034e17247d8863e834f004c0d387890da61e2c38782e51f661404203846b143a27647e289da880f09fc15d8003050e3ec463941a7818a15a400186470bc2) (q (ReplayFast.packedGroup 6 0x280c1db8a99067a00dc20a8446846728f407089eb13da130c26387970a2608cc5a58a6314060edc54c833d067200dc20a8375167e0134223c05910ba179c0938ac4846728f407087970a2627ac4f684c3098e111c20a843d04662c1452a8a89076e00dc19c83751606013402c8457153e049c2f38ab4846728f407089eb088e10f411987970a2627b43cd80e1147a10f420a87988467130c2628037152a182c119479b947a038428984c3098a011c3cd860b10fa27c4447479b94be2e1453a479981c228f402e87091e822a5452f812715f62b02223ca3d01c2144c26184c7067a0edc52f844714a91e5e2a5853d098a13243cb818b031a061c0c08aef15962b7c0e38af88f2f05e426284c9161605fc0b98aec8a2703842898795947a04b40948a990f2a2b12289c0e1147a144c096812915122ad43cac43d01922ba2289ca3d01c204b42238a95087a0cec03b850b9dba04a456044478c16076a07eca931dba2afa070c5c10b6228f407e837d0676111c20a80e1006a04a40988b4915862ca44f78b2114ee2c24023850b169e0dcc305818d1b15142e2e085b1147a03f41be833b088e04a4561813116522c844bf886681c303845304233911627c443c40fd969228f426184c70a7a03842a483c106720dd41af833d082a2c0407e847d0e3608cc5308035167a01346b6818d030e2c247c28ad6846728f426184c70a7a15241e0833907022d3a07eca3d0986131c29e80e10a920f0419c837507020d7c03c8077067a10545808b4f01fa063458484c509923e140b98260833f293c7c28a5481fb113c0cf84c3099203f401a89b51f0a057412c8a55061629620cfc7b3154903f66b6871b090603f41198ec11ecd03f659e844f08ae2a8c55440e5889e115c553813d01f9038651e85c10b62038422384c3106a067c4af80e51586049c54b40e58b8216dc2f38475136e2d0c54b812f1652072c49789fa81c303840cf8a3d12be150c2a480e513de3b742f3883b082a015456d89d307ca0e742858a7910ba2cdc410450b80aa179c4f687950f360114383870907de2d0459c8aa708ae11f2022c0450986144c282850b0f2e0172289c0450986131443a87990a2601723cdc4c3098a143428388748f2b01544f687950e0e1c242418b4114ea2cec1e483ea8f2b15242a1805507ca014c02289ed098a28bc56e805d0f2a1e6c3cc8a6b13d128be2f381c915350396072828701ca093c561812b1651251e0288a2e81cb067c4a38b4e81c328f44af819f13da010c2e084c30992131c2d8807700ea0184037833b0672039420a844701c20d3c6f1815d169e3d9c54dcb4915ae2a6c5544af586de0fac6c3847c833f28f41c0895d0342067c4334a6b8b2a29ac1e48af495cb01340258ae4936f2c4459e49b5807200d452749b393be14144ee485d9696217459f49479ece076a4a2c4c3098a26d44db850d13650a0e2628283128e27c42868944982f030c7b74b85876e339a5a6c1a11a1d251e262894705052d1e51a81da966f2d141e48b3e8d271ad43494b119692115c5544b018b82130c26385b1067a0ce41bf844690d32d5c4348b4692bf130c263837d12bd2bee26184c7010e0edc71a8e7e8bcf014406785e695d30cec03b80e895b716dc2e0805100aa11d254dca83169912a61d984a8948304346644a3d966e28ee088866e946b130c2628f70945f031c69b4a278776339c1f24a1f886612924f7c04f13dd285623e80130901179e26484c7007a179a504c19103f6354209ac1ff026927f602581810ce927ce0bf826d02c927c628281da935b26b402985430a960bac66189ad8b8626b2269c4d30fdd27be01f84c9098e0234064803093d327a459c49ed93da0dcc1b88b4093db3af45a549eb8986131c72749e9968a139c57449e38ab6174c7bb8e18938b13142648f60935b3f6c08c811b1a6d26560968129150125fe0cf895c92e3130c26281a1070214724b4c19502e1257e1d78338927310dc463492f94122d3a469cadb161e08dc54d48c786fe0cea434c59515f51f8606787e090570e0c1fc48299a4a076a3c8c5571a951d8e633830719491d0600981da88e7101470a43098abe172c2838f451b9d0c0e030806509210bfe2c1860120410bf62e585570ae217b4181830905fa0bfc79b43098606172c2ab85710bda11cc7dd878d06123c42181c5570b960c0c55547398bf20b846d046f9905620a401846db8bae3a5481384da8cf7375c051462f8c6e19ba2fec1f70ec517ee1868307191d05a613681688b5b015477045558b02088416c85ff02c613b439c87410da619ec3668dab1a46347a201ce691bed0ae60968b84853f1014201892f05720a7a291c40512fd076e0ed8a1489db17ec276447b8bfa16b20edc55503b6265408b862f08f628ec46386790a4614e42f08e6113c515560ed8995022e18bc51e82dd0df227f436d8a2f0c0a21a449c8e8d0daa35e436487910aaa32444e283530b0a13fc0af8da112e121a623d82d314751b6e23d8a3b05a624e43178a3d03b6265416e81170db63a322aac62f0aaa28f237cc62f147a231c33c81db132a0b742fb84050576045c24d8403202118be31789c5118e19e437089fd095e234a317c4b111a517a625d855b1a9e36ba23dc8d3120611ec4d681db132a0af443485d70baa174c49c89e319aa289a2cfc62f0539) (ReplayFast.packedGroup 6 0xfc021838d0afa35347ec886f107e17845f4433d8082010c42d85e51c4d0a2e170827f062108e600d8647051619a400d828b0082334c034804300d608e419e84451102200c14689ca888b006c11c833d0082334c22284d30082334c20d44d38b96006c2f684d30ab639646a582e10fe9134e00d88271a96155c43b4445867a14040208cd3083611cc222884110ee39d4241c50710e51116280850d0a0a211473a8a2c883721542868852867b1404145804119a621ec44b85d3067a27c44468e751096384c42b433d8516225c0208cd310f620b42ad8d4b10ad08e6020806b00da334c290803f17ea00f40968b968037106c00d8239103e179c44c828b0082334c44185cd00d601b429088951132226c2ef803f008219945fa8c4112361df4387833d09a50dd6034803f008601b4222428b80d200fc021806d0bc2127c22242398836006c44a806b00da120c19d85211132177c1ba822f113201a401f804100d62014145827d186a2f7c6458239190e31c21bac41b00360dd22f3c41b0036179c44c44838906106c00d88951132226c2e585df1b9e1df438784d30bcf17cc40244d38fde100401f80430c1a183c23b82790892171426944838836006c44a88991136172c2ef8dcf0efa1c3c24145df80d2019c020804300d601b4280850d09c22212241c41b003622644938804888b111478c844a86eb0dd43f7439b89060f0a00dc01b09621e8200dc069007e0104021806d003621bc2ef8409092211141cd884b105a215c37086790f02386443d8cd3094d0e6e00d886f0b96177c2048041107e213c1cd8dbd19a620622efc5df00d200fc021806d0892124425787a08bbf006c43785c90bca1e84257839b907e213c411885b080a386a00dc7a10b1601a401f80150036010c03684af0922111424f839b13b1154e2a9855b0aae344443b4513880a3ca2285c55f1bb1142628487e704f62002284c27f05021f4a268c5c50895131e2d785b90895120e1c883f888ab2d7c0948bbc888f0a0448b441b8e8220ba1f7c80d067620521f6ca7b112d0fae3b2841b0d010e0641e801311310dd644c880508f20004111881686cf37ac30a433d846e183a19dc5df09a10ce608c822b1fb509867558401165908ce30f862305a9067e21484390b8d06761d984a6826b3b4c3a340fd8d563e72070c315068d011680e80f2800b28f40028edf12722e6c07080450bce049c07e4045947a257c0708037008a001476f81350d362d0c57b8aa900923b5459e83631ada062c0c48b4f12e22c2209ac0e1006e011451e8005118e105476f84c316862bdc55480490182037c76a822f167a0d8c09a8d6d0d4a1a1c1438b09046e09b456b826715d504d626184c902f2060c0ae8ad681fb28f40028edf158503961b18d6c81c328f400289391dbe2a5a022ca3d000a3b7c49c8b9b03962a5c51e80051dbe04bc5944005947a00141c0897f147a038400283810986131c19c83b70a9614f477f895c800b001411980fd000a01140c080e5026a27141194135950a04b4528404581ca00141198a99008a21ac1268f7e820f02d409a40fd808a07244e28adc81cb00141198f85008b27141304005846628f407084c3098e0014022843d1406042c2858a5e808b001454a8a3d01c2049c560804515f6297a022c005025a2a52002c233147a03844f589ed06ea011413c84c3098e00141ce833d0672105421e807701ca041c02c844f01fa29247b98aa3132903f6022841504f2041c02c8077024e113c07e812d14b6115c5518a4a81fb265452640e581c228f44f589ed04660dd426384c3000a0e7419e8415087a039419c8073008a111c13c85430a922bec673809d07ca01f407e8037024e1a0c55e8a690d1e2c6207ec4c315222a0453383c91dae1a3c34a87190d061c1c23e8483007220941f684550c123c6a072c045147a27ac0728a93006e0162002c0e1147a27ac4f68233088e0dd4002804504f2067c1b38107033a0174383812901fa2a4455e843d1fdd03f64f583eb087a3e14085833b01fa3b74039807907de0f245568a690b2a2ac45048219155e079428443eb878e2a4c54083ef079216545338a87016a37420cec04504f2041c02e87070e121c7c0ce4367947a27ac26184c714060edc5498a910792339c533419f81c228f44f589ed0466111c1ba8005008a130c263803700ba1c1c384871f025a06741db833d082a01646c580e507de141c4a2419d947a27ac2628a5d14b60fbc1e48595148e294c05a819d1412086450a8a35022229440f283450a12145c4f18a30800b011413c8a3d13d6130c2638005082a0cec19e8077076e041c02e870707d62974094812d01f9041e01b8039006a067c5244045938a2b92002ca3d13d6010c261851301ca0fac38287070e32120c0228005020e10f45488037024e017455e8047154a1f8453841078986131475a89de800b1b9c1b380050692141442c40e5889e28f44f580430a92152c26184c71672115c553810715462afc0938a931406251c07280968a2711f438d8af514362ce21baca3d01c227ac26184c5098e344c1ba8779106a0f1c19c844f082a10f41ce83b715ea29740968a92888f28f407089eb098613142638b45088e344c1ba8779106a0f1c19c844f082a0e7457a444781c2111c3ca8a62888f2cfc0268a3d01c227ac4f684c3098e))))) (q (q (q (ReplayFast.packedGroup 6 0xfa44c2403d8db235e433c87830936149c3164033943a36047f4401b8792029200cc4651d0e00b41ac401784d61a1a00ac0170036006400a87c4803300f400b801b0f721edc110803300320af42ad85d3046a381a00ac015008638a2019c03d002e006c3dc82d90f6d006e01e80670082019c01e8043002a38a4406801904ba0adc6d787830dca1df438786c90eee204c2e984bb0f26185c01984790fe2086c2f9827f0c2209cc7d98e5d0d020c440be837308a6006c02c40678032005415e82db00ce172c23c821b1f5a0a5a033c043002a38a443d80191aea2002020c2df0fe100fe6b98750807b0e3400a4019802a00f40218e29112600f400b87cf042a00f4440801700ce01ac0368521043200f4401806b002e00640b787cf0346226c7ff88910a06058c6214015802a206400b806700d6086401e828b022900561938823067600fc00b80150f920fa42b9803d0f9e157c11c801900d601043bf872d0b2e140413e40418abe37da01fc017002a1f241f485730f8e00f400b87cf06121f3200ac86500ce01b4193839d07ea0cec00a8017015e00f400c804100d60fa40b8803f15a62b545cf87ad00d230ec55d8c2f043207ac61840698ab207b40f781a70c821d3a01fc069002e019c01f806b043208545e840698472005c033806b046e01a410c8215189d01a6034806b051d05c62ac82390c2e175c31383e90ab216041c5806700da0c9c1ce83f50676005400b80af003201ac3bf87770e021cb42cd85970a0207a41e68a730682190429981e702e22e8a0f4c3e90ab2005c00c806b03d207ac320816f15cd0c9e193833b8346225401e889b002e1f4411c8eed0efe1cb472385010082010c19d888309c20e0219dc1a3002e1f4401e889b1dda1dfc3968e470a1a2262193c017064e0cf43e64327864e085419d433d8472174419d8327007a005c00c806b042a0a043e78eed0efa1c3c7b687c702de1edc68d8ffe867712c43d3432780d601a4147801700ce086401e85090cde314a11cc03d002e010402187ed0f6a1f942ab8575042a1f4c3f382390a1217cc79a8f370fbe140480c411585aa3fe201ec115002e019c01e804100d608640ec411585a6045217ec2d908f50b06096812716d509f60b78ffe846315a431e411584fa0cec00b801900d601b40b782fd022a01ac036833b0a3a01a414788650a12322c118887b13e22232118c2310905045600b806b05a201a4147806d0c6e18cc1ba84930582142408a87bd10721f6478b883685fb160c300852109f509f60d1887084631434282888683470c9c19e81a3046209f417e4231802e019c0358219064e010469d41a3867a005c033806b04320c9c0d1823100822f4c1cc8d3b07dd0e660d1833d17a60c9c19d8f1704fa1f7a19ec1a3067a0e64400433d864e005c033806b0432010419e8d3b10250cf60d183270f121b4c3a6827d0fcd0bf62f681a3101e1f9415fc2bf05f90c9e11888930346085411888970462224c0d1833d11020c9c790433d8462224c0d180410086159471484e309be1fb42e485011cda200a193c2e910050bf610f854e858301ac034828f007e010c40987d5088e202211ac1170f7d068e00b87c9002e019c0358219002e08c43e787bf046a15c401e80410ad234ec0ee87b903463daa145c01700ce00f4020806b0ad606bc10c81dc8463191c48180170f8208c42e5891b0eee33041cc87f88463076c2e585ed002e1f242bf82311a52373a11ac0170bda1f32118c28b0462010441b881d0fca334c2b588770ab60b0411a85ed03b50b0600b87c905d21ff211ac5d7002e1f242bf82c11c16203c15b81af04690a2e00b806700d6207410c8231106e010466988770ba610042a980170f9200f40ec8421056e1e1440742398b96175c3f342318462175400b87b705c620042f68e990f1219dc26d4231846208e43ed82c704f6087436d423985c217e42ea80170a4a087475087b4846317e42ea801704620e3475087b8846317542fc82bd18dd006e034803f008601ac20c8417051a2f6a00bc017003608e40ed86250c8e01a4021806b0cce0bf4118856b0aca207443b8327051a1ff413f8c7c84630bf400d86470472189433381ab002e076c2e585ed0c3200f402081dd046a084c15b823110ee36bc3c186e505161ff2118c069007e0104021806b09be38a4280828f0fca0a045f0860f161a31f461b823107d50bf60d5801b0472076c2e585ed007a010402185710aae0bf40ee823504260adc47b8e0b0efe1cb42cc85010a1a137c17087fa85fb006c11c81db0b9615ac2b28959002e006c11c881b13b61ddc6608d610ff5005e0ed8239002e006c0208043106e0bf4280850d203220ca13ec2d304b908e611c81db00260cec00b801b1f9220e441987f70b9a000c404838d0fb209f41708fbd106d08e61f6801783b6005c11c87f30036000c403838d0fae09f419e85cd12f2207200bc1db067a132c00b841b088908ee10e823a888b0cf426582390036191c033806b00da14841fd866d007a010c5cb8cb3073e32ea1c6c22308f1005e19e81db0036005c23b874310c9005e2e6801b007e010c2228823071a373c2398777107e330420484490b5e005c4308d5909421fe200bc069002e0d4c2568dfc871b006c01f8043071a17b443785e108920ff424a86790f1e193417087f8888b) (q (ReplayFast.packedGroup 6 0x1484048866f04060a1c4c086151852049c5f840918082075c38f86570ca6024433741c19c0a0cba048c5e11a7e1de2020c71f041e20ac32b86530cde178469f85690ee61de40488e0509220c7c03a85331c0213fc020840b09ae1412020c0910ca6195c33785e11c0a0c7c27f8e010922043c38f8d3f0ad21de43b9820f040620ac32d81c704a207ec669870b03b62e2c02088bb16fd010602082d91161024632986570e3e19bc2f08d3f0ad21de43b986211df6166c6e98d2b1b9a07042a884b501221c2a205c5690bc21c7c32b8621077a112c20584b50e161d9c2b4874f03ba27640d880ae8b3719bc2f08d3f0ad23bec32986570e3e1de41fd859a8ef3188432a47738bc21c7c32986210212034a282c5650a0a07723b3c1c1201e15421adc37906b51d960e08e2a8ec3109c1de4755821a3772128ce8b04a2124239dc27b12a902c60d580b08df71cec37d44f5810e2c92197c6211ffe14cc19784f48c2b1654187830718e90f062b583c08b3736d45f8403f807e166a309c6130b3a18520eac39707c9070e0ea81c2845b3704116474f8a7e407a2aec2150ab90c8e018844506451d2e3a58c75060231b2382ce930bca0572266c70509991d361c38d6a89933a4c77384c88e970c141858c8c8e8b11741078cfa8e770c1c1878c768a430e1c2908f9100ea1c8a399c037007200d45ad439b87060e6a394c8bb03b51c1e38388dd0a0e2362391c37919d51c7e2d883f48e3305542588eb68e0f14343a544d18b6a1342210c0d90841099e5ee826686cf229444e836711451c16187830717b11c065e5830b179913365e783051795132626485c6865f0c741aa4295807213341b6832e832f3abc0cb82951d251bfe029819100f5134e26980d887f70fec0ed46fd86d20cb20c9c10f03260a322d4c04f0b510f661ec85328c972eec1828bbe8b4b192c2d246fb98a20c1462c4423809e02cc03d43fb8a0e108a1cdc39b07f51bde109830d1b8515762ae88f0863f38241aa831f08951bc631084b681c3113c07046db8a7a15241df40e187923b5c37d80e08da3100412585c68d4710f40744695988e05f462940cd828e0332340c3b10a390d3622b8a8f0cfe0d3222ac45502621d52333c60508e90d9e2e582c705020d9c55544558da21152005c1eb00151946094812716d119365d383c918c1192e5cc83c917d919060c28189186516965f08b99178e2edc2d28bc886630cc4018462d880a0c9a312c24519f9184600a83988c1b111c698406b8b8601aa082c401020918262c389d8890b102424284488bd3032474e45e781860dbc60b8481802612022efc5490a860f922eac42b094917261db8eda8b5f02ec1be8d9e833f02dc027810f033d16b62c686a2853f045c14f45ab829605ca2cbc21f0b2d16a605a807a8b4b09b43254599944622e22cbc21d129d160610e85f90a6115ce029819500f5157e06b85c71c220492292cd6509450ae615c812f0a49157648083e911e5154e4c980418082260a2a7cc11184e1654616454d8a5e21344cc452f9e4a0b9c17288ea8a5b17e4139452b96b22df4092429d8da6351c08b8fa7092e14dc14e44e9858a1ca215cc2b917c5110e2e38443064a0012228c5f11a421c3c73584e908a21832157c22b02320aba292c13116c1147603b8e2e8a130f4425945058356336a12fc25f044a05ba19bc3af066d12062408d9b01e90fbe296852b1c0501162ce85a507dd003e282864d0c9e19e473e400b82fa003c34780a10012002c022448b821a10dc24545058f1e3a0c0ed450388ba12ca14cc5ab053113ee2f0844889e313c4677439387260c8a275c02d005e0c8c22280e889c30b6c39d429d8b560a720adc565035e0b347f6815b0de224fa0f6c1ed133504760648137023905de0ba817700f200bc1ab4015802a26b226fc0150b59136e00a85a8837700540dd4351802a0d4226ac0151f0d134e00a8c4c894300543284495802a281a241c01514f911ee00a8e9e881f00542074479802a1cca232c0150ec1104600a841088a7005469e4397802a0e5a223c0151a89111600a8d5c8843005469b441b802a340220cc0151a0d105e00a8cf880630054018407b802a01ea1fac5c10aba001215ec927057a1d92137c62104dd0fbe6e5849687db083c56743eb8a5e23da19fc015070635ea0acc079075e056419f43e388ae0f2457a40e5809a0392130c10d04c10f3630b85e8853f17dc14f43cb802623a2184c54d061101b61f4806c8733188c3b3438d808e3baa1c5c54510fd0e162e584ea81c30d84070401986f200621c0c4011c590dd62008e1c84bf100412f434785b23f5a19ec6170e450cee0498772864f186c37e43098a82320a132c40104c90af62e88f2a852f1744738428f8b9a3f12145c3851e01095e01d825684fb0b6450e426384ba13cc6e2425d8802135211cc06100aa014403285af0b66178445742358a7614fc1f241ef8b5e16cc23a41d38382074c0f4c3e307b615420f3c40104c5069e3a088c4833f00546c240a3821a067c130400d8d221bdc051800d068d068e1b4803b0ce905c621b810d11f901ce03980710a3d04562f88573068a141c27486ff079502962b9872d0e020fa43a2406d871615cc1e5406b802a16fc6c18d6880d32f9c0968b8880cf00a4016812480b30c3c67240438ad606c404d81dc8083) (ReplayFast.packedGroup 6 0x25c01784b50c42131c04b802f096a3bf41c88589000a358c232845485e73bf40538097005e12d40028621073607fc2ef8367098e025c01784b50722162400280a71dfa07fc2ef865f05e600bc04b84b5000a109a179c621084a0dd477c82f283ff1884786871903fe1e821b3c097005e12d42ef80050c420d9c263cf0b04a10d9e6b187970bbe0e442c4862108ee1d842c985951df20d9a213c7550f690e6e017809706b712d41c881b2835b0e9404481ad06450b0638085510762022a0e1c5410a96109c2e38425073506ce2b583c1085e0efa0c9c5d9098e198a017c02f014e0bc412840a79dfa025c0028d7f1df63734053810d051a05d61fd8ca7060a322a053c097000a35fc77d8dcd032500be5d78005005e04342198174805f001477e8baf0f42029c25880970c420b0432f866105e206cc70285ef005e1484669856313a20e2c0e183be8583029c5d780051afe06ce77d82c0814f2ebc04b80a7086e10cc1de81cb014e2ebc2198005021a05d67588420814f3bf404b80051ac605d42dd80a704a23a440d94209825a2dda0d9c2d5038e3bdc0f3419387f62fd40938c2c814f025c0ba860109620d6c32f865d0b7216ec1818efd000a358c2668de5027a029c06c83310366082467781930a3513360ba86010cbe133236dccb504ae32ca266c0051df62ebc2a786fb1df6153c77e814302120a342664175975e0c0c77e84b1000a025c6b186211f121b6c0a082ef04a20b543d08f3f08023354290802f06b605d47e184450662089c2e346db812e00146bf8efb1b9a198c7c48baf04a2153c37b86db0212050c37dc7190252041236dc4010a861884248837f078a1c6436d46f79df63bf46d983fb0df517f662284e718c111b62b581ad03b90f6e3308550812f12241ed8431012e001423645db8dee370c1858c528a931bdc63343db800a025c1ed446d9cf6129a1edcc9d025630aa160c54f0256049c5f34097812e12220a4c707197d025e0a48097021a12447028eb1087210dc00281cb08da0fec150cc2d02522e5a116c4390c95065e7138518829300141f68097021a3ac42448433084104165bc8b970b2a2e4204bc0050292041425a822d012d05ce2db85da812f04143cd8489086200140a481cb060610bc77e820f012e071c7138521032e1c1c150410582921e6c24485fd000a10bc25881051ba605cc0a080051afe072c1fd82a18ee615245e3422d8b123bf410786211f0607342ed85b707b504167b181cd020905ce77e8251039a06f42c582f1042207040a1817302123e7a0a4c79b0912188410780051dfa0fb43d085fd0c76052425a85891fce10c421282c11df63ac46bf8cf7021e0a843ca4149800a1e6c77e83ed0f4217f431d87b7020b12c4244842f084a10c431085211df6138c6bf85830c0233dc082814905de08b43b247b78f3617f431d80051dfa0fb43d0820f0c42153c160809d01120b4c3308db309991ece3d98bd4899b049c26645fd894e1e6a1edc3db0bf91e6e3cd81cb01151e6e3cd80051be60fb43dac52108411ece5fa859517dd1e6e002879a8f5b02740eb8088884332e46338595197d04064d18c68812f188410c81cd037a162c04b8101084215423d3c58b13b11e8626284c31eca21a23cdc4a71f691e665ea859517e91e5e5f78127184d1e563b0830f0b32306a3c9c54f024e2fba3c7c12717a91d865ea812718211b6e069814289ab13542188425085e1b6c2e344d58e3e1d82051c5df07ca13540514785811a177c04947558722359a2f9c395012d01060208b870252307a020c12b008114f667785ab03cd0b06160853d0b2a17ca048c3fb012117ce3b9854917890b063c782c102522d722f7ce09066a38022a4c12d16e914f629e8b6302522f0229ec127025a2dc21ddc53d0a920eea198c44706620c8a2bbc62101ae15dc32a44218b861704210426d8be217cc2f78962801709b40054533844a079a002c005091100be702802f0a650e6e1cd83bc87b3073468b41979c0a0f62045cdb5178604a45b24005800a1e1451d8197041e027404581b10c42195c2a885690cdd0ae62ab8512832f196c3aa8005032e3814248810f08660ae44a08301060a3eda3c7c2c11771065e77d81968f0b127c3374197800a1e3c32b86530cb61d542188433032e37bc33781110c6a1e120cbc0050cae194c2178425086218840cb8ff70cde2764128478f8cae194c3aa8005086210cc2cd840b0cde18d468487858ef211523b9c12702522d9a3aac62f0009119616a84651a611c064ca8a49024e293226ac4d50ea9192e32580a28acb15947ac464b84921d521fac701061e0c345eb4367842a0d9a020c13116e5001602085890c961dcc2d8853d0a92001476a83f5064a29045134773841e1624310866f0bc215a43228089038a340c04e464b8ca6188433785e10222080c3b987550c951dce0878a0b0921192e02084b10cde34fc32d81211b6a166432545df9daa177a28dc1e70a351d9e0c885aa8a3731ec16a40418082146c337402f9ffe0d54017816e8c2b06fc0e785508b3714f42a581de8aef0bbc08f4505810e032409244ff9ef20272205c53f1c850cbe29d8576863f3fcc098812f16c9024664d8131172501063108653008210e40868fd301ce28ec0654041841e20ac32b865b0c421c7c02081cb03ae0744044809d19a6))) (q (ReplayFast.packedGroup 6 0x1c7e5f3812718411c1e38682d50c950fd6045863708a90c361fa812706191c0647d892b12ce17ee10a84e881a716ec069459d85a23aa2173c98b1306333c4c6411d8c1e17ec2ce85f7023a262c17388f88bf7183c37d85571a3a17ec7a545d78bae25aa37dc5711d09193e16e8ba10c9d17be2fb85710d7a19242f78a168def06a447546db9b9a263a33ec1cb0172395c76d415785aa08940ab81e68b27164c64e464b85e62f9c31fc4331939183e4fd860f147118ae15d89928c1f264c5098cdf120117f62f0863e8bf7174c50745f39ee2076a2f7c5571d49179650c81171331176616087ac8b87328c1828c848b6305fc0c48c44891b1114246459b850209ec45a41d98b361b440ec44438b62170c2e0844286370df418d41b7836e17ca180c5fb18aa0c0462d430d861a30341858c0a861b0c34812426b84d603ca2d2c9f7141e16944d345cd888a38cc01845a5880a3fa22d1cd93135d165e4c189b1000625422cac1311729164e0978bf2898f131c47145778b9a183a2bac4050eb6273a2b1c5f70bf22582235c07708d515867f681391bdd152e2cb875c8a93262c4cc8e131319132626489968a8f02dc2b04541931a00044b3453583b6267c000897c89a7134c19844cf947224dc4b78a370bda175c2678cc68a3728e449b851b132514864cc800112e913262648a3e845b08b4755451b8bda0b7410f85a3198d145651b89930a2a25ba27fc99305ba28e2273cc05180e139c5fc44d18e9e07740d88322899b09fc140890c8993000c4b944c7917a0b9c450447985b6228214ecd4919ae18aa007c29d05ba003a21cc67d0d710b8e16e82e311dd003e3c4800e87f70fec5f044318b0e1952108c281115108062c581b50ece08420fac1f504021542214c7eb1d1508a63838c07045230b201fc557007d108659a8b12826b0d8c09a4411862a0d841a543fb825a2e0a1f5c12918210f2e5c1812918350f0e2d2812717ee306c5ce800b18110eee09b8ba6876b0eec5ea439b83a230ca1adc0c301e9033e0678e9c84533b445da411d8ae20faa08cc1190451025604a8124811b023408e4337808e13ba0bdc37d066d05460bd8150867715d472542ed855211e2128c4ad07e1092e0ed83cb1051083609c80588147316c5fd826b18a5016602c80a318b505de27981768413188c72d41ff895e19b20e0c56b0e9e0f0a0cbc58d041a3e620aac0ad02aa339c1c887ea8327064c0cb812b1785065e097819397ca049c60f41758aae14d20b9c05302960cc20a4cb95025230aa08fc4110db5025e16a81d103cd024e3288209178d024604885e105a9024611882d4810f32cc1cf8b96805f04c40978b68800b18840178093000a0244571810d0192039c0438a6f041e0c0c52084ff1076176429f81931bde1aca048c005005e024c537810d012e123c7d084c6800b00bc002820f1db500160178093021a3b741f6802f0126032408680050e4624cc25885890192188411a8785023d001601780050122130c2a185b71daa0bb43318139098613143838b568123024c21c843702921804048874d032d02460a4865f0cba05cc01780930c0229bc21b8bdd012105ce0178093021a032407383ed14de00143108def0d6607342104149812610a431084390b8e192c0498429087210dc017810d000a188477e8eb1096a04e4331853b0a8e37540f0824b0991024e01780050c42024c0a481371f363bf478681ff02e505260178093000a05240ba84b5041e3b6c0908f630b1235520c9c56b067505d609c8d7f1df505260178093010e00140a482850912083c73f842508623b6c1d583b9032605d40e581bf0381064e2c484b10bbe064a0e0c48917ba00140e083fb073505d643481750f6604bc1cd83b50b2a31520bac62101aa0b0432e85c682930524330817504a238f4244871f005e064e2b58d090241052624482511b9a00140ba8d7f029105d6017800502722ebc244825103263734002837f0922043c6bf817484a300bc1078edb012700bc0498f9b04a204dc1ad8488898f0dfc1de409384a200bc002862109123bf42638521070e3bec4ae85630bca35fc2c18601012615da263c005005e094424484c71c7a13340908d4109a20e0c6e687451c021356383846489a3162431083e51c1a35fc30082a909a9133625a84c7800a00bc12881391afe122477d8dcd1df60fec232cb97025a2fd2176c3871f21094601782ed176600bc1768121000a00bc1f682ed08ca35fc77d84b100ce3e3408287a704a10416082812d0f6511962538e1e8823190464542ed9dfa3bdc0028489082200bc0028efd041e109c15182ed04321522213cc89060a3292208c4a7086233721ddc12d16f108a608d822900610ed664b812f17dd0e6e64f812f17e90d9e5c8812d17dd00be017848885e7049c0978c20858315ac0e2855083870e447cc41ad8bfa31a206cc54f0f26049c3cc40a7838a3c12051c30518a5025e5208437077900be04b802f096a162431080a70cbe0c0c06c810d148210dc21c84330e46028c1dd8f0d077903661818097005e12d41c885890c420bcc1c18745092204240e183b317520ed438f84d1035a103406c41c385e60e0c04b802f096a0f5c31080a70cbe0c0c248810907360d9c3a2820f0722162420082c10386022c1138225075a3cfc191439b8b62170c2e0841086cf) (q (ReplayFast.packedGroup 6 0x86c08b829a8213005408482ef03b6048c4fd8a371426058c51681b31bde24da0d9c4bd0c2e10144b782971181048e00a810905de06cc0918a311bde076c28384bd142e186c4ff840512760af44b941238366076c00a810905de12c42ab85cb03e637bc09141f39dda1dfc3be873d0e1e0ad411d8507124d06ce00a810902c70bbc20f40a9937a259c0528927015226920abc5ff02c60b7c6bb84ec821304240ed8013131227844f282c30b9623dc3bb872119c2275c08b85750936255c29b8736821300540ab899712e612c450b811702121cac6bc827c82af00540d982f10ed2076c0ab85570b9607cc4c5898d1e923dea0f9c4b103b6107c2ab85cb0c521ddc670877f0e7a1df411d8231056a1d2411e41b3802a1da40d9898b132626342ab85131ef506ce0ed815703b6172c2ab86290eee1c8467081f3043608844b086e1096206ca15ac5570b9608c44fc8f49138108ee4b0895307fe25b211ac8f907fe23fa0f9c21b022e07cc2cf88f90a6e3d4a10dc8fb1b56259a0f9c1a51b56167c08b8966824724a44958f49123902a6280850d1b9a283a033c70f0ba2141c493845112c1005600a8067024615e44144067802a28fc0918a010152188c0d7856b00ce24f40ad82cd1be228ac4838a190ab6174c16486290efe1ddc39687210dc227246828a390af628ca033c1230ad602a40d780151402188c50c89750bfe101451f82cb1472155c033833d1a0a1b0a0efc27f058a174411d41238152048c168876a8247005450c89b1140228fc51c85591c8a38c2084c9ff142e148c4e340dd880a1b8466689a0810f19b46b240158152005404384010b21021e04380a9002a27ec494861905a206bc2b18961043a03744e7886d0eb60b140848d6081bb0b440d78961043a15a42b88e571ac20b8413d84e90f16084c10a86c903be23e42968ce705d624b2043c0a9010e00542fb89371426101430c896f043a03744f085dd07de160206ec2d112de395c4d586b907ee3332043c5710bee0054054862305a206bc2b4808710da03742028d350d7a3f643c681130a6e0e3c35b859d1e060ac415982d7043608ac29881230bba1f7448988e7123a08540f9847b02c624d2091c5711246255c2fd88f481bb15c44eb892b12ce1c0406e82c505c20bac5f140878152021c00a41098f16177406e8a8b0eb9005605485611dde08d400a89ff12c224a417085d6802b3bbc11a85630cd602a43118123002a0bac0844235946e284c21c896e8213158c777857102123c2c2594109894e042465282e112cd048e37d81231a3a28dc4b9893b0bf62412091c6fb0e02284a084cd1d0b4502a605481090e822622052c559014902a608480a91332262c2fb89930ae219243c48d470af20b9a084c1090576076c001896712c2210c091423193ea28441ff89bc843f23ec47c88f3041f045c291420b8b6e110a0d9c8f31b56254a054c1090152076a0cbc9a519aa283a084c52103b5019e51f82b9139100160338109032e0bbc2ce8067000a27ec509840503b617c423b81130962270c1c7849b0e4a1c4c387845906820d1451685830c0213e428086590c25065e03380050962270c4fd8a13080a264c08b838f09361cac6bc827d12dd042603381b305de065c084800503b606bc15a821b13f628dc50985f10b9618b474741579326284c08b8156832f019c089800503b628dc50982c9032e3a3a0d9c067000a076c23b8514836306a44b64197800a1d9c4fd415793f628dc4c98a130be2172c161840502ae24dc2858497135619e43c08daf19aa28920abc4050586087c6768327080504762ca8c9c815302a400184c90eaa259a054c98b132e11cc4c6406780ce122405480878bc21642033c4890152178403382b70a72083c054848900ce0adc72b84330cda1d32033c4890152178403384b30cda08c4244864b0866024c31d84890866358c1f6861f041e0c0c0ed8477013a072c013802503621f8c23d811d0a35019e24480a90bc2083c3368d6307da3b6c2598139026e019c31e8e1f046a04343914067841e12243368d631db60fb408985e10c3e10bc21986f700d22e3431d84ff010e375427181c700cd021e3368efd03b611dc7398157136228ac286808682af1d0c2d2849d131d019e2ef80671df6161432a8463032e1532084cfed1ddd02a608480a90ac23bba084c4890cca02a477e81090c96055c7da8ec103b632242b088ba82af04240ed820f0912199405484b30c463bf423b84a7086617bc1c8865107660ee430882190ac206bc68284cf023b3bec06c41098f0a076a054c66503b6122410783031dfa11dc2a484b301521e4c383864b02923ed420080e304b207140e58a41091604347138eb109be047465f820b0b5a17cc0b683968153076c332854909661224107830308ee129c212842f086617bc08987070c9615ac66a811d015206ac79f81b307062ccc1e8849109060e4c084815709a506ce259858d094e0e442448433041e06cc2ef85ad0bb21c8c2df810f012d04762f2860f023a1d0c51445e58bca1dca3c9c1db0a921e1608985ef8ee61e144ff85ef146d1e162f685cb1d1e332c3bb8d3919823c8c5094773940228fc50c8e8f0ecf1014793454983b613242e582c30a911d5623989608e9b04bc60946f7997210cc1b3429b85361bda3a2cc2502522e3a047c08f0285) (ReplayFast.packedGroup 6 0xb9c0d782b1022604e467f80c9023606e4156806106620d4408c821f062632141948c7c856306bc15882b31d1608ac07342e7800a12bc16542d785ae0fec0e58c7285bf08ec64442cb800a12b410082d505950b761d78dbe85af04bc5f042c58402083416242cb8e1a08ec63942c58402001425785db033b001415b8201095a08ec60d8129170632240ce8cd1051f08046408c1b000a113c1a78bfd051e179c64242b98402176a141cf93005d01a634288d3050500be0178068856b04ac5e34273873a001c2048415087e10f423386670ef6071c6e682730be632f46038bb507c632d2139cc3f195e09cc65d42af887a032404a83be85370fc45468d6301dd0a6654e8127158d0a5e2d985bd0b721704204900c851f0804002845f0fd22d4c147421d843a170c2a68c03182e308a147cb55045a3ed2107cac702522992104c36506d632a20cbc76107861e5a0b1c61f0222055e05c8162814b083c0528413032e08240ab427b8a5e104a0b1c1631fcd09d6279896884e7061c14a426d8812112a11fc3a90631087e20980a90bda17e410f423d825604c45b6423b814a104c0cb829d122908d63118c48835307140eb855082af055c0d48924840f06ac10381dc843f17d44bb40a9814a104c0548197832e133439d41b3816e06ca10ec21f043a32dc1b68caa80e713cc039421f86de087a103ce651a2a081a118c07701cd06ce1e981b2843f0da41b88cb0843b0dac1b98cac84371314218420f858a0aec48542098bf22592100c1df0cd907ce4ab82e113cd06c608881b083bf12bc00241bf88760f120d9c37707f106c60d78569065e102c2a841a984fe243a0cbc4cd123d05b621e83be82c706fc78240a78c42198409c80a70125055e13d828112b5003e15d800e8247024456c4117887a1292022c0451ca1045608982b082131dd409c8ea681bb0a1c02c40678a0e09fc16f806681b709fc06d40a5814a244413f893081b70b7c18840a991be1e72052c281176100f62be8117071e00f2036c559080a3f8c3a88d47199901ae5c48129184100f615d849d1f4a193a019c1170a220b7401e875f1a32058a00ac27d1b02083a002c01509620054084803305de1dd400a81090066001403582d10b160bbc6f082b1026e0804693406b800a076c0098123000a005408480331a7e0bbc24f8def03b602940ed88bb00d624044e18a2d12de24dc10e815680d7076c177806d01ba1c9c39e872d047601ac1ff82351bf226a2052c9fb13f2258447c8da3125101ae47989c11b462472002c1db00260054084803305de13142c1860105fe029405485a706720a1c00289cf12ae22ec06d81150ace01ac3628de11d120c843198208822b004c08a89b881b718d431b84a300d63782002c015021200cc05485a7050e0bbc05282ff098a076c00280db1a7d04561f884050c362c1c63f86e105260a5c39240db836a169c17786350c6e127c36281b905620fc41c484530226046c24c83190e4a13ec35f80db127e053c45d874b05261744162823e81530054084803305de0bfc2c181db002602a44ab88f5022a080c1438923058a0b446354115898a18dc25182af03721832054cd3f0b06131431a8637093e06e46fd859d1a120c747c640a58c02160c0ed89bd1426259c05489a500da02942d386c10eda24ac14781df124e09d450740a98026275c24f8d3e80db284c47d821512ce0b7c0ed827f137a0fc44d283e918ea3e5c62b4033802a12c401940679c9a16844a540338152042401989fb131627e44b0861d0ade08844fa811703b60aec13e82d904fe0d1c36a8ce1036627dc03386df035624a418882d316a100ce054810900da186c2028033132626444a78985097a0e3c0ed80130a0e04544c48553057a127c101891880670424054806d080a045c0ed826d057606c4019896f138606a413e4033897a045c202861b0a0e065c0b682bb0026045c4dc8953123a0b641a38033137e33544d041b1880a27040d881a9871e3d420b6c38f02d901b603681da832f1744797406d8be2004c5098a11137a275c1188507068a1cfc39e87030eda01b46be89a51256127c101416d893636641ff4123939e278429489b913be23d41ff85071a421d4c7f140a9802a02a44c589f50962045c4dd896104fa1b6433c879c81530054258801502120bfc30085830c4200140ed80130be2048c14d80a9080a065c4c98989130a08f439380a51306182424f85e1098a0e2c1ca816d088e032c24641978c36076c00984c5022e065c1c7849b0e4e1c943958d79035225bc052895112ae159c0ed85e1093e195410182871176244c55985d10a95065e08b895304fa1b6430486791fe902a6009898d1426275c4b389bd04fe088416c86090716057c13986cb0d9a02943b8828f0152065c495412380260a6c0f98405024626244768e970435048e09182990db219e410f41f3931a284c4b381f311f50a6e15b862b057626244c28e5705ce260c05287268533045c16d81a50dc6113436b8527071e270c10a833a8437101410d86d70e4e1b8c11eccc51309086e2f8821b0e4a1cac3878d790dc6264c4c280a51306127c11e8e568437101466686e1043508f611e8d7d0aee2464363898e847b140428686da843726144e189a11b52127c101891c83e7088413f84e08367262c4fc82fd11f1058e14c90128247)))) (q (q (ReplayFast.packedGroup 6 0x1a041f2404587620e8c11a40418c06102413781bf0cc500b603488ab119a238402288e28057234446a817511ad000e15c8069000600ac088870d0b322ae2015c02d000601a404885690056010433686570ca6069c30f8e570bc209cc7f34041805602442b4802d069e000c03486431cf617f40ce87e9128603bc03b8041011612d40f783570b06058c2ed408b80d2000c04885690c8600ac0168e7b128601040e785da808301a4048802b0ad2000c321872f1cf616cc01687e919d2055430f834f09723c2c0e0402b8122187c01680030572010404586310056024415c80030082022c318802d0c3e395c21e866d0ca60a1c6ee851d0421024633780690572000c3868599184100b600182b9140a000c15c819308aa024430f8569005a02a432b8157050e0c32054c66d0059024600182b90cde0a5a045c2b9000601aa016c00305720a5a015d00d0ca619b2001c00300d2069a001c2d5000618cc31b8569022208cc15c80690cda196c329865700560d3c11682871bba032c037802d081212ac1378dff08ea024404580b114fd02460d48089047d022e0348a8d00c2022c0738f3f0b9a1a9c745814b1add022e5c080a90e8900b616a81110466000c33686530c6600ac6ee806f050e195c31b82b900d208343948b808057000c336865705aa18cc31b8569022208cc15c808b0352022401584ab047e09b2015c2d50222000c32b8069057218dc045820d1d661ca44a6400385aa04441198069012218e40dc824b0006403407780ed175a128c0168025005612e430184b4805701bc03b811107223c2c21480ab05661624255860106b20f92001c24b012206e43f4834f05aa18e42b4811104660ae4034849f0856000c25c84b5050e180c6ee847500ee01bc01583cb01520ac2015c19d1fce160c1ab40038372024416a849f0c72044411980030b120a1c0e981cb0056274c0d48397019607a632f805883a70b5404881b9050e127c21e824b05720842001c3c70372024421582d5087a1fa41a78569057201a425b844f0402000c0e881550c0e086c4684003812206e43f4842b069e01a425b8201089e0f1c16a86390ad2044411982b903a606ac0f482f7040e000c26e821a83a702440dc87e908560d3c03484b70402113c21e841504960b542b4811104660ae417c829b03a60f7c0f4860706121464759821c853701a417c809103721fa4215834f096e080421e82d50c72070426e82b50ac9092e04881b905aa18e42b4811104660a6c1ea83cf13b21d941ec824b05360f5c3f4834f0a3a128c6ee843d0856181c0e0865f01b907061e382b900d2070425b844f0402086a108c0690b32076c10888bf16da2dfc1cf8c148373024416a8569022208cc15c8069057e072c0e881c503720a3c16283b71e0a181c16f85830a3203643ac81da85bf12e47858d0505f2146414980d9098d0b1604881b909450a3e1d9828e83730b5415f80910ad2044411982b9093e0b142a28fe71d6606e2165c2f700b10b1611982bf01220b540888569093e0a3c03481cb057206a4162858b0b1219843b087970526157423c8552858b0b5415c806909721fac17c854d052502a605481da857f0ae4049409185aa044411982b900d202446f982bf01de01dc802814903960714162859903b6153c3ac42c5874a0f5414d42bf9f6a0ae60348120856b282c02c42b385f20162158cb910252309a14bc71f05e60ad2147c0bb051e0f547f3429397d6049c611428f87660fc2140c6651c3d09ee332809284e701bc6ee41c180d2076c47185ed038100ae013802b0ede02720e7c5890956073a035c27300d5092e0348d63034d08ee090814884530484049421f887a306208bc5450782045c1e241a5917a233447088a11186236c0d2838f0799086e28c8228839f073c05c86f11fce38f430a420d83ae1bc40d48e3d1fcd08061a986668007076c45988e3000622f20e0c06911c6228445582bf1179039e10582011de62a340738ddf1bba00ac220815d038108061e083bd0e9e0cd468985cf0859048e0218124822b035c8054069850e01a2084c185031a3102054c2810525029621485da80d301a41008109014a08040348005095e12b408a823b0272044c30f85690222046405482d71c3e2e34106821f0c7209ec2f5821a8153044c30f82971ed233fc0918d630bc210f4235855f0bd602a45c18c8118fa076c1cf8596823300bc2fe8f68814b08040348005095e12b408a823b0266113c05c81cb0cfa14140e482d7014a046211dc23b039615a42fe824a84e704ac0988b7684771ca41e5420d81520fea08ac201041a080408a81b98e5236da0cec029005a039c076806f1ac6027208ac005040201a415c84ad05361ca41474069822a00142578133033a01a208cc593005e1c7c6008be718723e4c2e480490e8e061464b8c931dd61a9208ac069058a001415b84af095a080408a823b05ad04560348005056e12bc256820105be01a4162800505aa08cc15b84af095a08043f484a5094e08ec0ce8b0f026e33fc1528077151a09ca034c005095e12b4162820102320b5c2c9802f094a129c0e480b9076e0eac1dc840900d2334c1658623035e15447f285b51e9e121428184870dfe3b8c27e858f022a087a08cc2010232046e3948c888233001425784ad058a080422787e9094a129c20a843d073a) (q (ReplayFast.packedGroup 6 0xc62388f5e805b000c169866f007e188401881c500060b4c200802d008209242ea85c70cba02a2020c03103ae072c0e2803f0c4200b400182d3059a0adc2008041095e129c0538f050cba162c38c81150286034407f80588083188414780030242129c2528f0519aa15b42c1858b0b12146406c81a4807f00b400182d3006207440e582cd008200fc6c48249094e12941ce83b719aa00146ca8415000610042338e790a3217cc08f403f807e00b400182d30062072c20084a7094a0edc1d5809b07660a640218be908c2116c22e8225044e09040b98323009e065a021c00305a600fc14c802d094a129c01884b303960ecc66a81c503ae0b347858d050a32036417a829305c602ac484404180060b4c01881cb059a01046c482ca808300fc016800305a600c40e281d703960b3425384a50766335414c82de807f00b400182d30062072c16684010242129c25281390a0a03541db84f5012e112401f845b1b2e2bf201fc10f1dfa0a32016c0030062072c016824f10a100b601881cb1f6a00b409c8762805b000c0168fb4806300fc0e680410062188400182cd05a6100402182490baa171c67b826f0cbe19747af83d906ba129c25283911c7a0e8c1ca80e3055e050c45b8dc903f63f0c19840438062077c00182cd045100fe02080310c42000c16682d30802010c6c482490baa00fa021c003059a0ed4049812102720c1c5c640418062000c166814903be048201fc1e90b8d00c60218041037a07340e3800305a60114124803f041e01dc01884a7094a026466a8391096639e428c85f3054100c605e8cfb094e0e8c1d6855107aa3bc41fc8a8d03ee07d40db81fd00ca050c0a684eb018e00c203bc077094e129410f84b880ef083c25383a30aa20f5425c403f8086000c16682d3008a362402081cd038e084c15b8121094e129404680c902720e7420a843d055e001c1f3828b08421acc2b6807703b613fc01f84c880ef31e461e8ca71942042414a4045808601040de81cd00060b4c166840100ee022c09084a7094a04e45c68045014a09040588545012a0e441d386551d96117c25940b18006335404583bf06663b8c23280b1096639e42f940b1895a0012052c30505ad011605e83a3075a15441ea84b310562fa2021c00305a60b340a482811642011411d404180060b4c0208149059a09ec6c4824904b21d3c021827b0133129c252856b02d9010e107827b00061004253856b08da0eb40ee81ab094a038c15982f5116e134423385088083000c16682d30132129c02082590192048a020c003059a0264090813705a6001c09c84a5094e2e3404580a500820d9c1da8cd50ad61d3c02181dd0e660efc09281ab0666089c0f38fb908ca04140c5837105c6085c055c2db133d029600182d3094a129c166840107460eb40528765048e0f54259845b17d10296001840100860494765822701ae117c664810f03cd026600182d305022c84022802d0005022e54e812d14c9011609c84268083093402c402d859a0482001c003022200ae337800300d20a1c0228b0e8007000c020802b005a022c754865b1d4d022e0018041013200aa016c02b05a2000a015c0a50056022c020802d0006188c75481af0cc202a678284a6814b00ac020866900d20a1c0228c730256306a048c5b10d2900ae01681cb0056022c0018091075634c432b866101b900ae03482b700550246253808b8cde01a414380451911010601680030c4601a4020808b1d3a0b4404880a50c62194c06b40a58ad238e439783ab014902460348003005a010404582d11d3a08ac2b484b90e6a0eac1cc8f3c811701042b4800305a2191432185b51eba400a020c069005a000c0458e9d094e0ee41d5822b0082024414480a58c460aac1ed4091808201a4016808b1d3a000c11584a707560ee414484b907320bea045c069005a010433785e90b250106337802d0396000c15180dc805700ac0ed402d805a01a414380451702010431783ca80ef19b404940458b36229c13f88ac808308f45bd402d8006188c01685430b6e024402086cf054618bc33140418986131428c866d168e2d5a016c0030c4601a40548041005a18c431a866d0ca6195c388402d808200b40348003008a38e425c802f023233fc67e853f01490116020802d0152000c31182a9008a197c04585e10b8e10ac017404580060aa4020802d00d202a47d58da50c4612e425b802f0232032467f8f69087e14ec340893308ce0752020c66f01521294253802d00d2000c020802f069e032467f8f55087a10ac76c80450eae162454683c4808b0ab42dd84b9096e11d41ee8d54808302a4252802d00d2000c31182a9005e032467f843f08563f5449985c70cbe01dc17d402d80060b4400182a3054a02a403484a7094a19bc0558045008201a400180a9094e02ac02284a5038e334c337856b054e0adc08986231aaa34142c481170a3213540164045808a0f5425c858b1de102ae33780a9094e15ac252800305460a9415382b700d23eac0ee80ab0162010625c8041096902c633780a9094e15ac08980031aaa30642c4811709ae041401640ab85460eb402283d509723bcc6bf8cf10e0902a600180a9063e3da469f866f023902a600182a50546400c3378e1f19fa046a048c86304163da45cd408b9ed200ba03bc623096e12e423383990b1a) (ReplayFast.packedGroup 6 0x357c3c48d47119612e45b78097117d011e46888d70ae222c40f2821505f613a46f788a88033086400c401b850a2ccc0128230803300645bc813100e1006600c80791821006600c85e9008d006604f809100362e9c673801918ca015c5fd80751822179c0268c6280eb006c1dd401980362e9c0a0805717f604dc60880c300ea1a8407980a300323bda03ac01b174e050400c86af013a043404f80b30846137c1bf838718c2317c634831500ea0c0204fc01b174e04dc6dd409d80362e9c09b876080eb339c0e8839d17fe30ca02bc109003701e4608801b02662fea00dcc6700f2304400d8c6514de011e5ea812f00e1006e03c8c1118ce006c62980fd1f26318c034840100320dbc002844f142a1c5434f874717aa33d459086251591006e0348c6700f23044023809d003629bc632805718c63e4c5bc813118aa0964619864100ea1a9407c8091889e001203ac43513aa0d9462f831718c1015e1b78005089e03e4022cd9b1429006e03c8c11013a09e4034822f18ce2f541da80370d0e3e4c35086a518c61a643488f07082a011400d8090808b011c0728075071a31846df8c5e803701e46088c67076a3e4c63180690802027c00c8afd008a14f40f285870036318409c84f700ae349c06c409d84f203c409c80a280f304ac038c02d18a901660a38eb8803300640768c10803336e40388019009b0ecc633401998c600640038db900e2044c0bc8005089e319c0348761076e01d43f18a1f0e36319462e8a14803300646dc8071009a09e457e807900b23adc1f080dd0bb501e61d58c6680b3006413c8afd0152081402c407587660edc6318eeb18bd01c6026801900e201e40808007174e01d41e883f280eb044c0bc807500e201e463181051b7602740878025078e3afc3478683006e00ec6338bd50d46317a087c09d00520d54227810f08de2fea087c0c301ea1a94185843507363152082c36906de317c6328dc71b7d04066738db8809b319c02684a70fc601a2076c139003209e402c404d98ce03b45bc839d18c205e403a8079009a318c1d68c5f04ae04a420a8c111dba124c6a1404d98c201341b1812909de304434581011a160eea080c1370c9903b61ce8c61009a006413c817907660edc6318c5f06d200ec07681010ce630cc1e3864d0d12066c0c78eb7188a06b40f28141027a028c0b540ed98c20c5401d8369009a05e403a807100f2068c33986af0d122ffc6348573188a051408083c70c9a3adc0f280ec820301341b4803b02f2303a076c01902f227cc0b28bfb04d204ec62d401980ea01c403c8c53083606640d08c45186631a40a28019021e03b4631811118c204141ce8c67076e317c080831506561bbc37486b50de61aec57981e5078e3adc326410598c606840878199186601c403c8075083631140bc80711db6304401c804b0ce61a2c76b81048223314c0d08019021e0664619803900e201e403a841b188a012c0bc86750d56319c0888edb182204546df843d0f1d04566348c331f3a317a088cc530332068400c8c6718d204441db89a28223314c0d08019021e0664619803900e201e403a841b188a012c0bc86750d560542076c01900f203b2087cc6906e20db46318ba918bd00666298b79003204e41f540fd96f20ed46dd81311642315200ccb79033230cc01c807100f201d420d8c45028a06840bc8c5b00322e9c07e813d17f503f60bc807100f201d420d81a1033230cc622814500722de462d8019174e31a407e8c6515061a940658137182103f60d08c6900e201e403a841b188a06640bc83b5186600e4025817118be0db407e8674821304f45d34019988a012c634807f03e22c7434786b11e1e059c13884e5035a2fec00c878718c904166738ba681ff0f4470440ed9666319a06dc1a1082d032e061827101e5021e0c880ec807b0e0c24940138e8220c407f89890026279c04388c505de01a401e8004810f021c47a80cb042a2782065c9e50a52076c2e5862713ca076c07f898912ae021c47a877f0f061cb437280db058e248c0ad89dd1f9e2782009c8c500d203fc4c482230802231404388f50afe20c4002810513ca255c16785f905d234b44eb87891a8e004c26d86050226099406589d107fa355c24d838f1371004e04388f501fe26244ab82e90afe17e4696878d0e7a277c6d8815b0025041646280ff1312255c2fc8069010e23d40ad89dd0ba63a82043c08700d22312043c0ff1312088c04389e7005a3782043c0ff1312021c3238669094a231417581f31949021e07f89890b4e10041678539010e128a07fc0ff13ce255c4f08d610f121b4c13e89d681ff077c462403d8c0606ea000c4ad095e0a4400085410a4200f44a940ef8fc6129a076c9d104bd03ae3498d70801b0f2400640e7851a0e0203bc283052d00fe03b803e81c701dc36840df80ee3f9a06ec0770581036603b865481af01dc3bc40d580ee1832069c07704dd034603b8260819701dc1ba408980ee0222064c07704a902f603b80ea816301dc06840ab80ee3c32054c0771df1029e03b825a814b01dc176409b80ee171a04cc3150695025e03b86231bde3c2c17d409586f6098a049c3650699023605e83830941022e20e80de8027076c00989b2805b00b403bc1110cde2d1c342404593a214cc0b740439e1236342874041838612ca01fc40101a5))) (q (ReplayFast.packedGroup 6 0x5c5918b1f00622a84227845d00822c6a01ecb1f00622a8455b80c3009629b4041803c80972adc0048b170252295c05980851cfe2c9a022c42f164d010625f84bd026900f60048b1700622a8402484c1097e0e8401586a1078e0f2407a8b1b089e3822015c4c1097e19ea00bcb1f06de002c545805f00622a8402287468017004c0048061162d0026004800b164612ec25f836b002d008e547867f00b1002e0058a8b0046019458f4023897e12ec004836906560e7c52b800b15161bf420a839d080e3b6c02a400b897612fc004800b16560db400bc32d082a0cac1ce84a3164d002e086800b002e2c7c25d84bf001200f41964017802e2c6c25d84bf0012002c196841506560e74086839f14ae3b7455b8ce714da03846f64017897612fc004800b065a10540868a451dca0342005c05b06d20d8458f8b1b021a008c578800b14da067c03a400b821a008c578838700622a8400b80410ae62bfc0058ae0802f130425e80bb14ae01cc57081eb01d6059a004c6ef0dd21ad4345800906be016c1b5836906da0d845918b1f16562c6c00b8af100ca2a2c01580b7017629b452b8d711a1607940f583c702ee2b82015c0311542130425e810d008215cc57f816915c1005e004836116360db45958369163e0d7c374868b164e1aa459981b3078e295c6858a6c8013005c545803b0dba002459180311542012402e802b15e206240be818b03062bfc5708b2b159a10641298eb2805700c455080490dba00ec02e817900122c8c00b8a8b021a1abc0278b1f005629b42d48387165627f40c38ae1159a07ec4e8402b80122c8c00b8a8b021a1ba4379803b00562c6c02580b914ae04a455b8a6f164d00ae25f84bd00cd005e01d86dd00122c8c374869f0de600c45508049098212fc25e80c10ce201f43a3844f00ba014c0288a6d15e201fc52b80b9002e2bfc000802b163e0de458d806787920d2200bc031154206140bf8017159a2b840668b1480a700c45508747089e012402e805115e2014c58a810700a9014e05a803115421a1c060826b04e22bfc57081fb08322744595818715990146522818902fa062c0c18aff15c22cac56681e3028e09746fa84f10486007c04d40098dba1a740188aa100122a2c060808b045e000a004c4bd00622a8437486f300b22c6c01d86dd0d3e1a2c37786eb009201440858aff00a62cac02e818502fe06245668ae115e2051c279827503f207940fd8b1514da09ac00480a080b3115c208405180761ba436e805100b21054357871700c711f402fc44f0009016676e8ab680a31a7c0188aa10092130425f835b0186113c22b8671163601f4041808114da295c1ef80b3015a02bc0a08b1501962b840fd8d0d15e22cac0c5805c80971b740188aa10092137c0bc805c807b105401e403180a200c4545813300a900c6028804b162e291425f84bd0976031c7af844f08c204f409f8133006211a42378b2314da2c5455b8b1b06d6020c04c86f50dce1abc347832d133607b458e841503ca2bc45708ce3017a021a028c0fb151601445918d9100a9014607d8a8b00962c5c1b5841d00a21abc38b847d024e113c0818ab68097012c03380fb00bd01560938ab68097019c07d8a8b006e018c5788077163e37a46c8810315fe2c8c227818906de285438e871b0d5a1bac0728d6d00aa014c58d804b159a2cac02c8ae080f33e3c593407780ce03ec0328a8a80cf018c578813f00cd01d61878afe80cf0c1c58a4065825a049c52b8ab71f262c9a031c063151604b40938a57156e2c9c05c85c880c72524030c43d164d017e55b81271515015626084bb046e054a029c4bd0976182c0c683730a2d014625f84bb083a0cb2026c277080237bc3f182ef00990006000808c809f000419f404180022d32015c0010941008e000849480430004207401f8002111200ec0011a1d006603d80018f460004258805302720144015801f003a0084011801900ce1be2000c00100a6014417a40018f46014c09c802b00d2000403b8055009e0bc402084b3038603ba020c02b000201dc02a804f029201044e9405380a201d43d1405180da1e8a015c66d0cb61e8c034806100be013c028806300ca1c2c6f7852a800300042578046800319b4016802b008e00040ed402b80f200ac200806100be0154029801f00a2018c0328623044602440748ee90812147c06985610f521ebc3d587a50f3e1ec42ab85cb09ce0e141388d5a812301e4015806100c6039a03cc2391cf501de002805f00ca0fe4256804680eb018402f804f00a2018c032852b028501c603b859280db15840344005800a011a033c04f00a212c40a182f100d9006617f8019111220443d484af05e2019c4234019808e006417887c280db00643dd40678f9615543ff40018002202a00cc05f00c6079410a801880af077c023404d859e3efc2b48def1fda3694052404791a21e8c45880470c42232c0ed81a7000600b4200804d04463efc6f085e3113e019c467858319ee39e47ff840d1192140403680d5117d01360168047116222e4090859905b20aec610865b1839011e45888d111ae15c46af82e10f121b4c02388b9057616647204047808e227c0da86231162234446b85711abe1e2433b878b0d9201344548eed09d21ce446a821302be0b440d880ab0e6212e2026cfed022622c446888d70ae2) (q (ReplayFast.packedGroup 5 0x2e0038c0100022f9c060844f08ba03d464a86a506c60032004c07100030024000863f193100060048001192610f464e40018016002420a800718020c941b5800118aa02e4008801718e6042c00c80db192a115c18a8c17065230841ce8eda8033327c0c381811872312c1298266802f002c0c281c9187100060088189000231ca008c009082a001c600804913aa1c6c1b580628003062c0c1817d1872312c12980011bc5002e0048c9d087a324c5c4800b073a0e7c64b804704a20012005cc9d001210cc64c843d19260dac20a800718020014227832900223dba004c0091ed2100464e8525094900260048c2100d6327400584a90fc6006a005c0071802326464b805f0bcd00262448b3108be0342003cb31002e03ec4a4834f026604f4325840100d6001c64c8c9d087a00242158c930076006400584710e36038c04d8d6d187209140c28c7280333d7c00bc297005e04cc067400b993a113c64c8a1500130d7c1b78b33192d000664f84f1028e09740ca8b31017e02c460080090002026c2d581e31d72139464c8023192900060a38c9f032a00240ae84cb09e22cc412e80b11802029c5f38025064a2cbc00083fd0b8a10340108df5012a32646c78c9501ee115c26c82bd1241002659884f1014e2f9c12e80b1180202fc0128147029e09e4192822f0486032420680211bea025464c8d8f192a08240458043062a115c34b869b0d3a1bcc376870901320cb4062847e800300c4550800b151603040008b23003a03d43508009162e005c1be84bd00320f1c0498b1b006a2e9452b4019897e13040188aa100162a2c060801900920e840048b17002e0df42d78a5700fe2c9c53683ad1d75000600b8027000229b40048b170a8e0eb45934027802e00041eb8a6c800312fc26080311542002c54580c1003201240148a5700fe0e84350868d0ce200dc58d801700561d1c3438d71089e0d0c0f2833702f20584570816f13a2009c5668051030a2bc40008afe805700c4550800b1516030400c8049005200ac52b403780122c5c03c8016806b00c4550800b1516030400c801700920f1c1e98a6d005701fc015402980122c5c0228009162e005c0bd8029002e00245688b16803b113c00b8009162e00c400e8aa08033002458b80371516018400c401d88ae03fc58d401980122c5c00b8037151600e4566803514ae006459180bb075e12f442f837d00622a8416e815906363b3c58d801d0cce2cac22b8aff0c16212200cc0bb06fa043421b81590031005e0048b17148a12f400b8b2306fe00f401b885f1516043421b80d10c0a123a01ec03d002e2c8c0048b17164e10bc5378a8b0912) (ReplayFast.packedGroup 4 0x6015c0ed8007001226644c68047000a00043c884ad130900260ed800705860022001c021000500060028047095e011c034800d00160b2400e82cd000100360028047001614d416484ad1426002c14e8033130d002e006800b0026003c00b801080170054257800a802b006400a801780da002a00ac0150026006c00882e5003e0a7c0064015801612c400b8011003600540064009805a0022010cfed1bde04e4023401f8022088400c4007800e132200ec0070cd5006e0038a0c8033001c4bd4017800e2732009c00714850046003899c801b001c510400b91c2001e006801719ce004c02380030ad20b4c472820309461f8c200800b0c3e004413b81430ca6195c04480df003e01bc003809a802f000c3f1801707ea004600880030fc610042b482770ca6195c06b401780260044023800d0006080c25187e305a6100400585690c3e10ac13b86530cae12c406c80e303b23d7c04781e08027000c7ae87e280230134001400d805a395c009400b8006011c0ff87e2801319b400040078b7e00fa000c05f001232640038c0100022f9c060800b1ede002c0048c99000e30040008be701821202005c009193200041b78071192d00260068009192e2eac0058004801b00040238137052d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23187 : (runProg 6 (evenMask 217) (s23187,get4 s23187 0) p23187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h32 h46 h64 h78 h86 h91 h96 h109 h111 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23187 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4358 u91 91) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1164,(R (R Z5801 u48 48) u112 112),Z1164,Z1164⟩,⟨(R u57 Z2089 57),(R Z7256 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z180 1),Z4686,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1407 32),Z6106,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7722 u64 64),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3352⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5294 u48 48) u112 112) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6494,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,Z2666,Z3684⟩,⟨⟨(R u4 Z980 4),(R (R Z5507 u91 91) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R Z6835 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2822 53),Z3878⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4520,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1248 57),(R (R Z5833 u109 109) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),(R Z7361 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R (R Z4933 u15 15) u120 120),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1474,Z6193,Z1474,Z1474⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z7775 u64 64),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3424⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5373,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u65 Z1703 65),Z6546,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2718 u120 120) u124 124),Z3733⟩,⟨⟨(R u68 Z1016 68),(R (R Z5656 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1949 u46 46),(R Z6958 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2918 57),(R (R (R Z4094 u15 15) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4598,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1315,(R (R Z5869 u120 120) u124 124),Z1315,Z1315⟩,⟨Z2182,(R Z7566 u64 64),Z2182,Z2182⟩,Z3207⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5005 u15 15) u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1507,Z6274,Z1507,Z1507⟩,(R u57 (R u53 Z2525 53) 57),Z3568⟩,⟨⟨(R u111 Z751 111),(R Z5404 u120 120),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1765,Z6654,Z1765,Z1765⟩,(R u117 Z2741 117),Z3792⟩,⟨⟨(R u86 Z1107 86),(R (R Z5733 u48 48) u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1974,Z7062,Z1974,Z1974⟩,(R u121 Z2942 121),(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4654 u48 48) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1337,(R Z6014 u46 46),Z1337,Z1337⟩,⟨(R u111 Z2222 111),(R Z7672 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u111 Z3257 111)⟩,⟨⟨Z470,(R (R Z5052 u15 15) u120 120),Z470,Z470⟩,⟨(R u32 Z1560 32),Z6409,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2610,Z3615⟩,⟨⟨Z922,(R (R (R Z5474 u48 48) u91 91) u112 112),Z922,Z922⟩,⟨(R u4 Z1822 4),Z6739,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2784 117),Z3841⟩,⟨⟨(R u86 Z1127 86),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2022,(R Z7127 u64 64),Z2022,Z2022⟩,(R u121 Z2978 121),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4382,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1177,(R Z5807 u120 120),Z1177,Z1177⟩,⟨(R u121 Z2112 121),(R Z7331 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3066⟩,⟨⟨(R u65 Z207 65),(R Z4696 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6126,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z7729 u46 46) u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3359⟩,⟨⟨(R u68 Z581 68),(R Z5309 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1617 32),(R Z6518 u46 46),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2672,Z3697⟩,⟨⟨(R u4 Z987 4),(R (R Z5544 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,(R Z6847 u64 64),Z1871,Z1871⟩,(R u117 Z2846 117),Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4538 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1279 121),(R (R Z5841 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,(R Z7393 u46 46),Z2166,Z2166⟩,(R Z3180 u64 64)⟩,⟨⟨Z327,(R (R (R Z4945 u15 15) u48 48) u112 112),Z327,Z327⟩,⟨Z1485,(R Z6218 u46 46),Z1485,Z1485⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z7802 u64 64),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3488⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5383 u48 48) u112 112),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1734,(R Z6554 u46 46),Z1734,Z1734⟩,(R u53 Z2725 53),Z3739⟩,⟨⟨(R u53 Z1043 53),(R (R Z5688 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1957,(R Z6991 u64 64),Z1957,Z1957⟩,(R u57 Z2927 57),(R (R Z4108 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4609 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1320,Z5958,Z1320,Z1320⟩,⟨Z2186,Z7592,Z2186,Z2186⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z6350,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3575⟩,⟨⟨(R u65 Z845 65),(R (R Z5412 u120 120) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z6674 u46 46),Z1788,Z1788⟩,(R u117 Z2747 117),Z3801⟩,⟨⟨(R u86 Z1114 86),(R (R Z5737 u48 48) u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1984,(R Z7106 u64 64),Z1984,Z1984⟩,Z2946,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1346,Z6038,Z1346,Z1346⟩,⟨(R u111 Z2228 111),(R Z7687 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z488 u78 78),(R Z5212 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1571,Z6426,Z1571,Z1571⟩,Z2634,Z3632⟩,⟨⟨Z941,(R (R (R Z5485 u91 91) u109 109) u124 124),Z941,Z941⟩,⟨(R u4 Z1831 4),(R Z6747 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 (R u86 Z2788 86) 117),Z3860⟩,⟨⟨Z1132,Z5777,Z1132,Z1132⟩,⟨Z2033,(R Z7141 u46 46),Z2033,Z2033⟩,(R u121 Z2982 121),(R Z4303 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4408 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1181,(R (R (R Z5818 u48 48) u109 109) u112 112),Z1181,Z1181⟩,⟨(R u121 Z2125 121),(R Z7342 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z214 65),Z4702,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1447,Z6142,Z1447,Z1447⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7744 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3386⟩,⟨⟨(R Z595 u80 80),(R (R Z5319 u91 91) u109 109),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6531 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,Z2680,Z3713⟩,⟨⟨(R u68 Z1002 68),(R (R Z5567 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R Z6873 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2872,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4564 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1296,(R (R Z5845 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2174,Z7506,Z2174,Z2174⟩,Z3196⟩,⟨⟨Z333,(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112),Z333,Z333⟩,⟨Z1497,Z6246,Z1497,Z1497⟩,⟨(R u111 Z2447 111),Z7810,(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3501⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R (R Z5394 u109 109) u124 124),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1743,(R Z6568 u64 64),Z1743,Z1743⟩,(R u53 Z2731 53),Z3775⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5692 u48 48) u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1964,(R Z7021 u64 64),Z1964,Z1964⟩,(R u121 Z2932 121),(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4623 u48 48) u109 109) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1327,Z5978,Z1327,Z1327⟩,⟨Z2191,Z7641,Z2191,Z2191⟩,(R Z3237 u47 47)⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u86 Z1535 86),Z6370,(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2582,Z3589⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5447 u48 48) u91 91) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1805,(R (R Z6697 u46 46) u64 64),Z1805,Z1805⟩,(R u117 Z2752 117),Z3827⟩,⟨⟨(R u86 Z1119 86),Z5755,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u111 Z2008 111),Z7112,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z2950 57),Z4250⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4670 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1358,Z6074,Z1358,Z1358⟩,⟨(R u111 Z2234 111),Z7695,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3317⟩,⟨⟨Z493,(R (R Z5251 u48 48) u112 112),Z493,Z493⟩,⟨Z1599,Z6453,Z1599,Z1599⟩,Z2648,Z3641⟩,⟨⟨Z966,(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),Z966,Z966⟩,⟨(R u4 Z1837 4),Z6773,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2808 53),Z3864⟩,⟨⟨Z1146,(R Z5786 u124 124),Z1146,Z1146⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7168 u46 46),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u57 Z3002 57),(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4486 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5822 u48 48) u109 109) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2140,(R Z7349 u46 46),Z2140,Z2140⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z228,(R Z4726 u124 124),Z228,Z228⟩,⟨Z1470,Z6162,Z1470,Z1470⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7762 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3413⟩,⟨⟨Z637,(R (R Z5333 u48 48) u112 112),Z637,Z637⟩,⟨(R u65 Z1692 65),Z6538,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2713 u120 120) u124 124),Z3727⟩,⟨⟨(R u68 Z1010 68),(R (R Z5571 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R Z6900 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z2881 u64 64),Z3954⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4578 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1305,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1305,Z1305⟩,⟨Z2178,(R Z7530 u64 64),Z2178,Z2178⟩,Z3203⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1501 32),Z6254,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R Z7839 u46 46) u64 64),(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R u111 (R Z2451 u109 109) 111) u112 112)⟩,Z3543⟩,⟨⟨(R u111 Z747 111),(R (R (R Z5400 u48 48) u112 112) u124 124),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1761,Z6630,Z1761,Z1761⟩,(R u53 Z2736 53),Z3786⟩,⟨⟨(R u117 Z1067 117),(R (R Z5710 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,Z7056,Z1970,Z1970⟩,(R u121 Z2937 121),Z4198⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4649 u48 48) u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1331,Z5990,Z1331,Z1331⟩,⟨(R Z2210 u47 47),Z7658,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3246⟩,⟨⟨Z436,(R Z5042 u15 15),Z436,Z436⟩,⟨(R u32 Z1554 32),Z6394,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2606,Z3595⟩,⟨⟨(R u86 Z903 86),(R (R Z5469 u91 91) u120 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1815,Z6732,Z1815,Z1815⟩,(R u53 Z2756 53),Z3833⟩,⟨⟨(R u86 Z1123 86),(R Z5762 u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u111 Z2014 111),Z7119,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z2954 57),Z4274⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4681 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1394,Z6094,Z1394,Z1394⟩,⟨Z2245,(R Z7704 u64 64),Z2245,Z2245⟩,Z3337⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z5278 u48 48) u112 112),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R Z1603 u96 96),Z6486,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2660,Z3647⟩,⟨⟨Z970,(R (R (R Z5503 u91 91) u120 120) u124 124),Z970,Z970⟩,⟨(R u68 Z1853 68),(R Z6828 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2818 53),Z3874⟩,⟨⟨Z1160,(R (R Z5797 u48 48) u112 112),Z1160,Z1160⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7226 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 Z3012 57),(R (R (R Z4342 u48 48) u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4362 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1165,Z5802,Z1165,Z1165⟩,⟨(R u57 Z2091 57),(R Z7264 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z186 1),Z4690,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1418 u12 12),Z6114,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7723 u46 46),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3353⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5295 u48 48) u112 112) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1611 32),Z6506,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2667,Z3686⟩,⟨⟨(R u4 Z982 4),(R (R Z5525 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),(R Z6838 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2843 117),Z3879⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4526 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1268 121),(R (R Z5838 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),(R Z7369 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R (R Z4934 u15 15) u124 124),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1476,Z6194,Z1476,Z1476⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z7790 u64 64),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3425⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5375 u48 48) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1706,Z6549,Z1706,Z1706⟩,(R u53 Z2721 53),Z3735⟩,⟨⟨Z1023,(R (R Z5665 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1952,Z6965,Z1952,Z1952⟩,(R u57 Z2920 57),(R (R (R Z4096 u15 15) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4599,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1316,(R Z5871 u120 120),Z1316,Z1316⟩,⟨Z2183,Z7576,Z2183,Z2183⟩,Z3208⟩,⟨⟨(R u1 Z398 1),(R (R Z5008 u15 15) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u14 Z1510 14),(R Z6278 u46 46),(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u121 (R u117 Z2538 117) 121),Z3570⟩,⟨⟨(R Z752 u80 80),(R Z5405 u124 124),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1770,(R Z6658 u46 46),Z1770,Z1770⟩,(R u117 Z2742 117),Z3797⟩,⟨⟨(R u86 Z1108 86),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1975,(R Z7064 u46 46),Z1975,Z1975⟩,(R u121 Z2943 121),(R (R Z4228 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4655 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1338,Z6022,Z1338,Z1338⟩,⟨Z2223,(R Z7677 u64 64),Z2223,Z2223⟩,Z3259⟩,⟨⟨Z476,(R (R Z5053 u15 15) u120 120),Z476,Z476⟩,⟨(R u32 Z1562 32),Z6410,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2611,Z3616⟩,⟨⟨Z935,(R Z5476 u91 91),Z935,Z935⟩,⟨(R u4 Z1825 4),Z6742,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2785 117),Z3854⟩,⟨⟨(R u86 Z1128 86),(R (R (R Z5771 u48 48) u112 112) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u111 Z2023 111),Z7128,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u121 Z2979 121),(R Z4297 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4396 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1178,(R Z5808 u124 124),Z1178,Z1178⟩,⟨(R u121 Z2117 121),Z7332,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3072⟩,⟨⟨(R u65 Z208 65),(R Z4697 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6129,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2290 u112 112),(R Z7732 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3382⟩,⟨⟨(R u68 Z586 68),(R Z5313 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6526,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,Z2675,Z3707⟩,⟨⟨(R u4 Z989 4),(R (R Z5552 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),(R Z6852 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2847 117),Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4540 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),(R (R Z5842 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2169,(R (R Z7394 u46 46) u64 64),Z2169,Z2169⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z328,(R (R Z4948 u15 15) u120 120),Z328,Z328⟩,⟨Z1487,Z6226,Z1487,Z1487⟩,⟨(R u111 Z2444 111),Z7803,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3489⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R (R (R Z5390 u48 48) u109 109) u112 112),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨Z1735,Z6561,Z1735,Z1735⟩,(R u53 Z2726 53),Z3741⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1959,(R Z7000 u64 64),Z1959,Z1959⟩,(R u57 Z2928 57),(R (R Z4112 u15 15) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4610 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1322,Z5962,Z1322,Z1322⟩,⟨Z2187,(R Z7596 u64 64),Z2187,Z2187⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5029 u15 15) u48 48) u109 109) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u14 Z1519 14),Z6358,(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2560,Z3577⟩,⟨⟨(R u65 Z851 65),(R Z5415 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z6682,Z1789,Z1789⟩,(R u117 Z2748 117),Z3806⟩,⟨⟨(R u86 Z1116 86),(R (R Z5747 u120 120) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1998 u47 47),Z7107,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2947 57),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4663 u48 48) u112 112) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1347,Z6054,Z1347,Z1347⟩,⟨Z2230,Z7688,Z2230,Z2230⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z490,(R (R (R Z5215 u48 48) u91 91) u112 112),Z490,Z490⟩,⟨Z1593,(R Z6434 u46 46),Z1593,Z1593⟩,Z2635,Z3633⟩,⟨⟨Z942,(R (R (R Z5488 u48 48) u91 91) u112 112),Z942,Z942⟩,⟨(R u4 Z1833 4),Z6767,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 (R u86 Z2789 86) 117),Z3861⟩,⟨⟨Z1135,(R (R Z5783 u120 120) u124 124),Z1135,Z1135⟩,⟨(R (R Z2052 u8 8) u48 48),(R Z7144 u64 64),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,Z2999,Z4305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4410 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R (R (R (R Z5819 u48 48) u109 109) u112 112) u120 120),Z1182,Z1182⟩,⟨(R Z2131 u109 109),Z7343,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z218 65),(R Z4714 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1453,Z6146,Z1453,Z1453⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7747 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3388⟩,⟨⟨Z599,(R (R (R Z5320 u48 48) u91 91) u112 112),Z599,Z599⟩,⟨Z1659,(R Z6532 u64 64),Z1659,Z1659⟩,Z2681,Z3719⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z6879 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2875,Z3919⟩⟩,⟨⟨⟨Z35,Z4566,Z35,Z35⟩,⟨Z1299,(R (R Z5846 u48 48) u112 112),Z1299,Z1299⟩,⟨Z2175,(R Z7511 u64 64),Z2175,Z2175⟩,Z3197⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4962 u15 15) u91 91) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1498,Z6249,Z1498,Z1498⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),(R Z7817 u64 64),(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,Z3503⟩,⟨⟨(R u111 Z744 111),(R (R Z5397 u48 48) u112 112),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1749,Z6594,Z1749,Z1749⟩,(R u53 Z2732 53),Z3776⟩,⟨⟨(R u117 Z1062 117),Z5693,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R Z7030 u64 64),Z1965,Z1965⟩,(R u121 Z2933 121),(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4626 u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1328,Z5982,Z1328,Z1328⟩,⟨Z2193,(R Z7642 u64 64),Z2193,Z2193⟩,(R u111 Z3243 111)⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5039 u15 15) u48 48) u112 112) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u86 Z1544 86),Z6377,(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2585,Z3591⟩,⟨⟨Z888,(R (R (R Z5457 u48 48) u91 91) u112 112),Z888,Z888⟩,⟨Z1808,(R (R Z6698 u46 46) u64 64),Z1808,Z1808⟩,Z2753,Z3828⟩,⟨⟨(R u86 Z1120 86),Z5756,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2010,(R Z7114 u46 46),Z2010,Z2010⟩,(R u57 Z2951 57),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4674,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1363,Z6077,Z1363,Z1363⟩,⟨Z2235,(R Z7696 u64 64),Z2235,Z2235⟩,Z3319⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5261 u48 48) u112 112),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6454,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2649,Z3642⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5492 u48 48) u91 91) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),(R Z6775 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2809 53),Z3866⟩,⟨⟨Z1151,Z5788,Z1151,Z1151⟩,⟨(R Z2078 u112 112),(R (R Z7169 u46 46) u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3003 57),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4490,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,(R (R Z5825 u109 109) u124 124),Z1235,Z1235⟩,⟨Z2145,(R Z7352 u64 64),Z2145,Z2145⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u86 Z264 86),Z4730,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1471,(R Z6166 u64 64),Z1471,Z1471⟩,⟨(R Z2320 u46 46),(R Z7764 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3417⟩,⟨⟨Z639,(R (R Z5356 u48 48) u112 112),Z639,Z639⟩,⟨(R u65 Z1694 65),Z6541,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2714 u120 120) u124 124),Z3729⟩,⟨⟨(R u68 Z1012 68),(R Z5574 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),(R Z6916 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z2883 u64 64),(R Z3958 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4579 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1310,(R (R (R Z5850 u48 48) u112 112) u124 124),Z1310,Z1310⟩,⟨Z2179,Z7533,Z2179,Z2179⟩,Z3204⟩,⟨⟨(R u68 Z373 68),(R Z4973 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z6262,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7842 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3550⟩,⟨⟨Z748,(R (R Z5401 u48 48) u112 112),Z748,Z748⟩,⟨Z1762,Z6634,Z1762,Z1762⟩,(R u117 Z2737 117),Z3787⟩,⟨⟨(R u117 Z1069 117),(R (R Z5718 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z7057,Z1971,Z1971⟩,(R u121 Z2938 121),Z4212⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4650 u48 48) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1334,Z6002,Z1334,Z1334⟩,⟨(R u111 Z2216 111),(R Z7659 u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u111 Z3247 111)⟩,⟨⟨Z440,(R (R Z5043 u15 15) u120 120),Z440,Z440⟩,⟨(R u32 Z1555 32),(R Z6398 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2607,Z3596⟩,⟨⟨(R u86 Z908 86),(R (R Z5470 u91 91) u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1816,Z6734,Z1816,Z1816⟩,(R u53 Z2758 53),Z3835⟩,⟨⟨(R u86 Z1124 86),(R (R Z5764 u109 109) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u111 Z2018 111),Z7120,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 Z2955 57),(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4682 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1395 32),(R Z6098 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2256,(R Z7708 u46 46),Z2256,Z2256⟩,Z3339⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5285 u48 48) u109 109) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6490 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2661,Z3651⟩,⟨⟨(R u4 Z973 4),(R (R Z5504 u91 91) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z6829,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2819 53),Z3875⟩,⟨⟨Z1161,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1161,Z1161⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7237 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u57 Z3013 57),(R Z4346 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4366 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1175,(R Z5803 u120 120),Z1175,Z1175⟩,⟨(R u57 Z2095 57),(R Z7277 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z202 65),Z4692,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6118,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2270,(R Z7726 u64 64),Z2270,Z2270⟩,Z3355⟩,⟨⟨(R u68 Z574 68),(R (R Z5296 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6514,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,Z2668,Z3691⟩,⟨⟨(R u4 Z984 4),(R (R Z5535 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z6839,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2844 117),Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4529,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2163,(R Z7384 u46 46),Z2163,Z2163⟩,Z3158⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R Z4935 u15 15),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1479,Z6206,Z1479,Z1479⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R Z7793 u46 46) u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3427⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5379 u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1712,Z6550,Z1712,Z1712⟩,(R u53 Z2722 53),Z3737⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5680 u48 48) u109 109) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,(R Z6970 u64 64),Z1954,Z1954⟩,(R u57 Z2921 57),(R Z4104 u15 15)⟩⟩,⟨⟨⟨Z88,(R Z4606 u120 120),Z88,Z88⟩,⟨Z1317,Z5914,Z1317,Z1317⟩,⟨Z2184,(R Z7577 u64 64),Z2184,Z2184⟩,Z3209⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5014 u15 15) u48 48) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z6286,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3572⟩,⟨⟨(R u1 Z814 1),(R Z5408 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z6666,Z1782,Z1782⟩,(R u117 Z2744 117),Z3799⟩,⟨⟨(R u86 Z1110 86),(R (R (R Z5735 u48 48) u112 112) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1976,Z7066,Z1976,Z1976⟩,(R u121 Z2944 121),Z4230⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1339,(R Z6028 u64 64),Z1339,Z1339⟩,⟨Z2224,(R Z7681 u64 64),Z2224,Z2224⟩,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨Z482,(R Z5200 u109 109),Z482,Z482⟩,⟨Z1566,Z6422,Z1566,Z1566⟩,Z2613,Z3619⟩,⟨⟨Z938,(R (R Z5478 u91 91) u124 124),Z938,Z938⟩,⟨(R u4 Z1827 4),(R Z6744 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 (R u86 Z2786 86) 117),Z3858⟩,⟨⟨Z1129,(R (R Z5772 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2026,(R Z7133 u46 46),Z2026,Z2026⟩,(R u121 Z2980 121),(R Z4298 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4398,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1179,(R Z5812 u120 120),Z1179,Z1179⟩,⟨(R u121 Z2119 121),Z7333,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z212 65),(R Z4698 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6130,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2291 u112 112) u124 124),Z7735,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3384⟩,⟨⟨(R u68 Z587 68),(R Z5316 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z6529 u64 64),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,Z2677,Z3708⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5559 u48 48) u109 109) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),(R Z6855 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2848 117),Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4542 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z5843 u48 48) u112 112) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2171,(R Z7397 u64 64),Z2171,Z2171⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z329,(R (R Z4949 u15 15) u124 124),Z329,Z329⟩,⟨Z1495,Z6238,Z1495,Z1495⟩,⟨(R u111 Z2445 111),Z7806,(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3495⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5392 u109 109),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1736,Z6562,Z1736,Z1736⟩,(R u53 Z2728 53),Z3756⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z5690 u48 48) u112 112) u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1961,(R Z7008 u64 64),Z1961,Z1961⟩,(R u57 Z2929 57),(R Z4114 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4621 u48 48) u109 109) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1325,Z5966,Z1325,Z1325⟩,⟨Z2188,Z7633,Z2188,Z2188⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u86 Z1531 86),Z6361,(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2576,Z3579⟩,⟨⟨Z859,(R Z5416 u124 124),Z859,Z859⟩,⟨Z1790,(R Z6686 u64 64),Z1790,Z1790⟩,(R u117 Z2750 117),Z3823⟩,⟨⟨(R u86 Z1117 86),(R Z5748 u120 120),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2000,Z7108,Z2000,Z2000⟩,(R u57 Z2948 57),(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1349,Z6061,Z1349,Z1349⟩,⟨(R u111 Z2232 111),Z7691,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R Z491 u78 78),(R (R Z5228 u48 48) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1594,Z6442,Z1594,Z1594⟩,Z2639,Z3637⟩,⟨⟨Z956,(R (R (R Z5489 u48 48) u91 91) u112 112),Z956,Z956⟩,⟨(R u4 Z1834 4),Z6768,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2806,Z3862⟩,⟨⟨Z1137,(R Z5784 u120 120),Z1137,Z1137⟩,⟨(R (R Z2055 u8 8) u48 48),(R Z7157 u64 64),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,(R u57 Z3000 57),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4414,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1191 32),(R (R (R (R Z5820 u48 48) u109 109) u112 112) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2136,Z7345,Z2136,Z2136⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z4718 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1464,Z6150,Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7753 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3390⟩,⟨⟨(R u14 Z605 14),(R Z5325 u91 91),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u1 Z1663 1),Z6533,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2684,Z3725⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R (R Z6880 u46 46) u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2878,Z3930⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4567,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1300,(R (R (R (R Z5847 u48 48) u112 112) u120 120) u124 124),Z1300,Z1300⟩,⟨Z2176,Z7520,Z2176,Z2176⟩,Z3198⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4963 u15 15) u91 91) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1499,Z6250,Z1499,Z1499⟩,⟨(R (R u111 (R Z2449 u109 109) 111) u112 112),(R Z7832 u64 64),(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112)⟩,Z3505⟩,⟨⟨Z745,(R (R Z5398 u48 48) u112 112),Z745,Z745⟩,⟨Z1755,(R Z6600 u64 64),Z1755,Z1755⟩,(R u53 Z2734 53),Z3780⟩,⟨⟨(R u117 Z1064 117),(R Z5698 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z7036 u64 64),Z1966,Z1966⟩,(R u121 Z2934 121),Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4634 u109 109) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1329,Z5986,Z1329,Z1329⟩,⟨Z2197,(R Z7651 u64 64),Z2197,Z2197⟩,Z3244⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6379,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2601,Z3593⟩,⟨⟨(R Z890 u22 22),(R (R Z5461 u91 91) u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1813,(R (R Z6700 u46 46) u64 64),Z1813,Z1813⟩,(R u53 Z2754 53),Z3829⟩,⟨⟨(R u86 Z1121 86),(R Z5758 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u111 Z2011 111),(R Z7117 u64 64),(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u57 Z2952 57),Z4258⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4676,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1364,Z6082,Z1364,Z1364⟩,⟨Z2239,Z7699,Z2239,Z2239⟩,Z3323⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z5270 u48 48) u112 112),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6466,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2658,Z3644⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5493 u48 48) u91 91) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),Z6777,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2810 53),Z3868⟩,⟨⟨Z1157,(R (R (R Z5789 u48 48) u109 109) u112 112),Z1157,Z1157⟩,⟨(R Z2079 u120 120),(R Z7172 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3010 57),(R Z4326 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4498 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 Z1239 57),(R Z5826 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z7353,Z2151,Z2151⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z276 u78 78),(R Z4921 u15 15),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1472,(R Z6168 u64 64),Z1472,Z1472⟩,⟨(R Z2321 u47 47),(R (R Z7765 u46 46) u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3420⟩,⟨⟨(R Z646 u78 78),(R (R Z5366 u48 48) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1698 65),Z6542,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2716 u124 124),Z3730⟩,⟨⟨(R u68 Z1013 68),(R Z5582 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R Z6931 u64 64),Z1924,Z1924⟩,(R u57 Z2914 57),(R Z3963 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4586,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1311,(R (R (R Z5851 u48 48) u112 112) u124 124),Z1311,Z1311⟩,⟨Z2180,(R Z7538 u64 64),Z2180,Z2180⟩,Z3205⟩,⟨⟨(R u68 Z379 68),(R (R Z4975 u15 15) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1504 32),Z6266,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7848 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3563⟩,⟨⟨(R u111 Z749 111),(R (R Z5402 u48 48) u112 112),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1763,(R Z6638 u46 46),Z1763,Z1763⟩,(R u117 Z2738 117),Z3789⟩,⟨⟨(R u86 Z1104 86),(R (R (R Z5725 u48 48) u109 109) u112 112),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1972,Z7058,Z1972,Z1972⟩,(R u121 Z2940 121),Z4214⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R (R Z4651 u48 48) u112 112),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1335,Z6006,Z1335,Z1335⟩,⟨(R u111 Z2220 111),Z7662,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u14 Z459 14),(R (R Z5044 u15 15) u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u32 Z1557 32),Z6402,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2608,Z3613⟩,⟨⟨Z914,(R Z5471 u91 91),Z914,Z914⟩,⟨Z1817,Z6736,Z1817,Z1817⟩,(R u53 Z2759 53),Z3837⟩,⟨⟨(R u86 Z1125 86),(R (R Z5768 u48 48) u112 112),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u111 Z2020 111),(R Z7124 u46 46),(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u57 Z2956 57),(R (R Z4288 u48 48) u112 112)⟩⟩,⟨⟨⟨Z175,(R Z4683 u124 124),Z175,Z175⟩,⟨Z1398,(R Z6100 u64 64),Z1398,Z1398⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7711 u64 64),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3341⟩,⟨⟨Z541,(R (R Z5292 u48 48) u112 112),Z541,Z541⟩,⟨(R u32 Z1607 32),(R Z6492 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2663,Z3675⟩,⟨⟨(R u4 Z976 4),(R (R Z5505 u91 91) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z6830,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2820 53),Z3876⟩,⟨⟨Z1162,(R (R (R Z5799 u48 48) u112 112) u124 124),Z1162,Z1162⟩,⟨Z2083,(R Z7247 u64 64),Z2083,Z2083⟩,(R u57 Z3014 57),(R (R Z4354 u91 91) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4374,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1176,(R Z5804 u124 124),Z1176,Z1176⟩,⟨Z2105,(R Z7292 u64 64),Z2105,Z2105⟩,Z3060⟩,⟨⟨(R u65 Z206 65),(R Z4694 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6122,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2272,(R Z7728 u46 46),Z2272,Z2272⟩,Z3357⟩,⟨⟨(R u68 Z580 68),(R (R Z5297 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z6517 u46 46),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,Z2671,Z3696⟩,⟨⟨(R u4 Z986 4),(R Z5538 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R Z6844 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2845 117),Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4530,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5840 u48 48) u112 112) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,(R Z7387 u64 64),Z2164,Z2164⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z321,(R (R Z4937 u15 15) u91 91),Z321,Z321⟩,⟨Z1481,Z6210,Z1481,Z1481⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7796 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3430⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5382 u109 109),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1729,(R Z6553 u46 46),Z1729,Z1729⟩,(R u53 Z2724 53),Z3738⟩,⟨⟨(R u53 Z1041 53),(R (R Z5687 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1955,(R Z6981 u64 64),Z1955,Z1955⟩,(R u57 Z2922 57),(R (R Z4106 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4608 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1319,Z5954,Z1319,Z1319⟩,⟨Z2185,(R Z7587 u64 64),Z2185,Z2185⟩,Z3211⟩,⟨⟨(R u65 Z415 65),(R (R Z5017 u15 15) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1513 32),(R Z6292 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3574⟩,⟨⟨(R u65 Z840 65),(R Z5409 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z6670 u64 64),Z1787,Z1787⟩,(R u117 Z2745 117),Z3800⟩,⟨⟨(R u86 Z1113 86),(R (R Z5736 u48 48) u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1977,(R Z7067 u64 64),Z1977,Z1977⟩,(R u121 Z2945 121),Z4234⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1340,Z6030,Z1340,Z1340⟩,⟨(R u111 Z2226 111),(R (R Z7684 u46 46) u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R Z487 u78 78),(R (R Z5201 u48 48) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1568,Z6425,Z1568,Z1568⟩,Z2623,Z3620⟩,⟨⟨Z940,(R (R (R (R Z5481 u48 48) u91 91) u109 109) u112 112),Z940,Z940⟩,⟨(R u4 Z1828 4),Z6746,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2787 117),Z3859⟩,⟨⟨Z1130,(R (R Z5773 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2030,(R Z7136 u64 64),Z2030,Z2030⟩,(R u121 Z2981 121),(R Z4302 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4406 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1180,(R (R (R Z5817 u48 48) u109 109) u112 112),Z1180,Z1180⟩,⟨(R u121 Z2123 121),(R Z7339 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z213 65),(R Z4699 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6138,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2292 u124 124),(R Z7740 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3385⟩,⟨⟨(R u68 Z592 68),(R Z5317 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6530 u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,Z2678,Z3710⟩,⟨⟨(R u68 Z999 68),(R (R Z5566 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),(R Z6870 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2857 u120 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4562 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1288,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1288,Z1288⟩,⟨Z2173,Z7495,Z2173,Z2173⟩,(R Z3183 u46 46)⟩,⟨⟨Z330,(R (R Z4952 u15 15) u91 91),Z330,Z330⟩,⟨Z1496,Z6242,Z1496,Z1496⟩,⟨(R u111 Z2446 111),(R Z7807 u64 64),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3498⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R (R Z5393 u109 109) u120 120),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨Z1738,(R Z6567 u64 64),Z1738,Z1738⟩,(R u53 Z2729 53),Z3763⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5691 u48 48) u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1963,(R Z7015 u64 64),Z1963,Z1963⟩,(R u121 Z2930 121),(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4622 u48 48) u109 109) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1326,Z5974,Z1326,Z1326⟩,⟨Z2189,Z7637,Z2189,Z2189⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5037 u15 15) u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1533,Z6362,Z1533,Z1533⟩,Z2581,Z3585⟩,⟨⟨Z864,(R (R (R Z5424 u48 48) u91 91) u112 112),Z864,Z864⟩,⟨Z1799,(R Z6694 u46 46),Z1799,Z1799⟩,(R u117 Z2751 117),Z3826⟩,⟨⟨(R u86 Z1118 86),(R (R Z5754 u48 48) u112 112),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u111 Z2005 111),Z7109,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u57 Z2949 57),Z4246⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4666 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1355,Z6062,Z1355,Z1355⟩,⟨(R u111 Z2233 111),(R Z7693 u46 46),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R Z492 u78 78),(R Z5231 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1595,Z6450,Z1595,Z1595⟩,Z2647,Z3639⟩,⟨⟨(R Z964 u91 91),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),Z6769,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2807 53),Z3863⟩,⟨⟨Z1143,(R Z5785 u120 120),Z1143,Z1143⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z7162 u64 64),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,(R u57 Z3001 57),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4418,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1205 u8 8) u22 22),(R (R (R Z5821 u48 48) u109 109) u112 112),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2138,Z7347,Z2138,Z2138⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z225,(R Z4722 u124 124),Z225,Z225⟩,⟨Z1469,(R Z6154 u46 46),Z1469,Z1469⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7758 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3412⟩,⟨⟨(R u14 Z609 14),(R Z5326 u91 91),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1689 65),Z6537,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2690,Z3726⟩,⟨⟨(R u68 Z1008 68),(R (R Z5570 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z6883 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z2880 u64 64),Z3950⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4574 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1302,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1302,Z1302⟩,⟨Z2177,(R Z7521 u64 64),Z2177,Z2177⟩,Z3200⟩,⟨⟨(R u68 Z367 68),(R Z4967 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1500,Z6253,Z1500,Z1500⟩,⟨(R (R u111 (R Z2450 u109 109) 111) u112 112),Z7835,(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R u111 (R Z2450 u109 109) 111) u112 112)⟩,Z3540⟩,⟨⟨(R u111 Z746 111),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1760,(R Z6626 u64 64),Z1760,Z1760⟩,(R u53 Z2735 53),Z3784⟩,⟨⟨(R u117 Z1065 117),(R Z5699 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R Z7052 u64 64),Z1968,Z1968⟩,(R u121 Z2936 121),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4638 u109 109) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1330,Z5989,Z1330,Z1330⟩,⟨Z2198,Z7654,Z2198,Z2198⟩,(R u111 Z3245 111)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5041 u15 15) u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z6386 u46 46),Z1553,Z1553⟩,Z2602,Z3594⟩,⟨⟨(R u86 Z895 86),(R (R (R Z5466 u48 48) u91 91) u112 112),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1814,(R Z6710 u64 64),Z1814,Z1814⟩,(R u53 Z2755 53),Z3830⟩,⟨⟨(R u86 Z1122 86),(R (R (R Z5761 u48 48) u109 109) u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u111 Z2012 111),Z7118,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 Z2953 57),Z4266⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4678 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1367,(R Z6086 u46 46),Z1367,Z1367⟩,⟨Z2242,Z7703,Z2242,Z2242⟩,Z3331⟩,⟨⟨(R Z517 u12 12),Z5275,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6478 u46 46),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2659,Z3645⟩,⟨⟨(R Z969 u91 91),(R (R Z5500 u91 91) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),(R Z6778 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2817 53),Z3873⟩,⟨⟨Z1158,(R (R Z5796 u48 48) u112 112),Z1158,Z1158⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7187 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u57 Z3011 57),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),(R Z7358 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z281,(R (R (R Z4930 u15 15) u48 48) u112 112),Z281,Z281⟩,⟨Z1473,Z6190,Z1473,Z1473⟩,⟨Z2391,(R Z7768 u64 64),Z2391,Z2391⟩,Z3422⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5370 u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1700 65),Z6545,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2717 u120 120) u124 124),Z3732⟩,⟨⟨(R u68 Z1015 68),(R Z5583 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z6953,Z1937,Z1937⟩,(R u57 Z2917 57),(R (R Z4064 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4594 u48 48) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1314,(R (R Z5852 u48 48) u112 112),Z1314,Z1314⟩,⟨Z2181,(R Z7556 u64 64),Z2181,Z2181⟩,Z3206⟩,⟨⟨Z387,(R (R (R Z4995 u15 15) u48 48) u112 112),Z387,Z387⟩,⟨(R u14 Z1506 14),Z6270,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7851 u46 46) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3566⟩,⟨⟨(R u111 Z750 111),Z5403,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1764,Z6646,Z1764,Z1764⟩,(R u117 Z2740 117),Z3791⟩,⟨⟨(R u86 Z1105 86),(R (R Z5732 u48 48) u112 112),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1973,Z7059,Z1973,Z1973⟩,(R u121 Z2941 121),(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4653 u48 48) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1336,Z6010,Z1336,Z1336⟩,⟨(R u111 Z2221 111),(R Z7666 u64 64),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z464 u12 12),(R (R Z5048 u15 15) u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u32 Z1558 32),Z6406,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2609,Z3614⟩,⟨⟨Z917,(R Z5472 u91 91),Z917,Z917⟩,⟨Z1818,Z6738,Z1818,Z1818⟩,(R u53 Z2761 53),Z3839⟩,⟨⟨(R u86 Z1126 86),(R (R Z5769 u48 48) u112 112),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u111 Z2021 111),Z7126,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2977 121),Z4290⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4685,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1401 32),Z6102,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2266 u12 12),(R Z7719 u46 46),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3351⟩,⟨⟨(R Z543 u91 91),(R (R Z5293 u48 48) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1608 32),Z6493,(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2665,Z3683⟩,⟨⟨(R u4 Z978 4),(R (R Z5506 u91 91) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z6833,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2821 53),Z3877⟩,⟨⟨Z1163,(R (R Z5800 u48 48) u112 112),Z1163,Z1163⟩,⟨(R u57 Z2086 57),Z7252,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3015 57),(R (R Z4356 u91 91) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23187 ok23187)
