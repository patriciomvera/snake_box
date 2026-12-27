import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36740 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457327) (lf 6789194535126662774806) (lf 90119)) (node (lf 12013854883) (lf 117656804573262) (lf 12013854883) (lf 12013854883)) (node (lf 4094042145) (lf 8412697177994545545262) (lf 4094042145) (lf 4094042145)) (node (lf 9076870068535266394310) (lf 124804636835862) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1384601) (lf 3408225) (lf 7969786161343779700768) (lf 1384601)) (node (lf 11745452195) (lf 918821190502809630) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 1135006070466347060) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 999902478013808700) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 86870344433694) (lf 1044949473900167206) (lf 1812111379)) (node (lf 3557187619) (lf 9371927861033094037534) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1026932872743518284) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 1044949472155336716) (lf 2007221) (lf 2007221))) (node (node (lf 10738679948) (lf 1035923580733145134) (lf 936853188714676284) (lf 10738679948)) (node (lf 34638710399003) (lf 1026938369496236076) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376054815) (lf 9298194966416557129828) (lf 6376054815) (lf 6376054815)) (node (lf 2105598) (lf 1153049057485979662) (lf 2105598) (lf 2105598)))) (node (node (node (lf 1335431) (lf 3506491) (lf 936857584211116054) (lf 1335431)) (node (lf 810740302977712260) (lf 981902375571374166) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 11953940561512599404548) (lf 9372080992216517935150) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500738601) (lf 1022421579755667488) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3178857) (lf 855771896305139744) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 783713204097630238) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 102262635085882) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 124809469624414) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 963857190736281630) (lf 855780692398161968) (lf 1237015)) (node (lf 31339638464533) (lf 810743593928343596) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1144031961552699470) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 675618015605342222) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 34636696870935) (lf 98964972896308) (lf 972891881472720958) (lf 34636696870935)) (node (lf 9224227823600260169882) (lf 1144039658134208556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612319) (lf 1022401787203895308) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178765) (lf 140748628738068) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3162439) (lf 936845489851465754) (lf 1613957)) (node (lf 15503581351) (lf 125353251962980) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 918833287546896436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 1044959919126413348) (lf 893003) (lf 893003))) (node (node (lf 43433863667727) (lf 3359091) (lf 140748226527264) (lf 43433863667727)) (node (lf 105015240155279) (lf 837756397344473118) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027423944) (lf 8486529196882861523002) (lf 14027423944) (lf 14027423944)) (node (lf 974931) (lf 1152999579327774732) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 95666437472300) (lf 8560262124484747264048) (lf 3825410069)) (node (lf 1098981675520925860) (lf 981883680853491756) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384921) (lf 1144052852273938510) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675216444) (lf 1153009475066789902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 105014166282391) (lf 1026922978682372154) (lf 1044949476047650886) (lf 105014166282391)) (node (lf 138551150198964) (lf 810743597954924590) (lf 138551150198964) (lf 138551150198964)) (node (lf 843875) (lf 1022405085873045518) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 13959397396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598033) (lf 3424599) (lf 7010501426313609642016) (lf 598033)) (node (lf 15637749927) (lf 9060679792) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 9371909858729212428340) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 1044959919931719728) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 3375485) (lf 114360215896100) (lf 3288473615)) (node (lf 3288719377) (lf 981871586225799198) (lf 3288719377) (lf 3288719377)) (node (lf 14698602707) (lf 981896874993238092) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1153011673955860492) (lf 1859795) (lf 1859795))) (node (node (lf 10671579283) (lf 9060614188) (lf 1153025970560024632) (lf 10671579283)) (node (lf 855785096216887446) (lf 112155421147180) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1126021967331868826) (lf 8486529214475047567450) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358953199) (lf 936853185627668494) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8191210140627843104918) (lf 1144016568994218042) (lf 8560289168072744091736) (lf 8191210140627843104918)) (node (lf 105015911243935) (lf 918829989012013102) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108474179749) (lf 124806918242324) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 936833394954944534) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 8191147084731138834454) (lf 155659)) (node (lf 29139809902627) (lf 125353386082382) (lf 29139809902627) (lf 29139809902627)) (node (lf 1441185969645944864) (lf 8486529190285791756334) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1908841) (lf 1022407285701640218) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3514795) (lf 1153018272367902752) (lf 1138699)) (node (lf 12550758539) (lf 1026907583170314270) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 7896125300132025040954) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 114361960783934) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570256915) (lf 783713205641134110) (lf 7969822198936891752496) (lf 5570256915)) (node (lf 1482931) (lf 9298185920734395400222) (lf 1482931) (lf 1482931)) (node (lf 103367511405016791359471638) (lf 9371981929517390020684) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 1153043559793541132) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 95665565057031) (lf 1153030368875036732) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 1135024762163740716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938767) (lf 1135032458745413732) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227907) (lf 1044917583901540372) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3375425) (lf 140751448227862) (lf 1597579)) (node (lf 1026919682362613892) (lf 1135024762902249558) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125907840311491) (lf 8043618184630142189620) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751456828358694338600) (lf 1022439171941974048) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 1153029267484344352) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 6862999530218191224862) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 8412679170193105797178) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 17181925584) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777031044749778950) (lf 1026907585519583262) (lf 936856486444302384) (lf 10256777031044749778950)) (node (lf 93091568025198314593337380) (lf 963865983540641836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 1144034160575987790) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024123) (lf 6493947546356924235790) (lf 1024123) (lf 1024123))) (node (node (lf 52231030431771) (lf 98965107179572) (lf 140751448555582) (lf 52231030431771)) (node (lf 8389107771) (lf 1144040757645852716) (lf 8389107771) (lf 8389107771)) (node (lf 1144036915530088606) (lf 1022413881831981068) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293453) (lf 114361020842004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3342663) (lf 1153022670011826202) (lf 319495)) (node (lf 3288670247) (lf 125353386246244) (lf 3288670247) (lf 3288670247)) (node (lf 963880284776317062) (lf 963869282075787316) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909355) (lf 1022425978204897318) (lf 909355) (lf 909355))) (node (node (lf 81605370723245044590043142) (lf 3506547) (lf 792723700545093668) (lf 81605370723245044590043142)) (node (lf 105015105904783) (lf 8486340030305348829214) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027391120) (lf 9371972912422530613306) (lf 14027391120) (lf 14027391120)) (node (lf 679987) (lf 114358604693516) (lf 679987) (lf 679987))) (node (node (lf 5973155865) (lf 102263507337260) (lf 140749300269104) (lf 5973155865)) (node (lf 12819308711) (lf 1135006070465789996) (lf 12819308711) (lf 12819308711)) (node (lf 51133398278171) (lf 9371927891819419615318) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224653501) (lf 7305658328797149446158) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365609119) (lf 1035930177937129530) (lf 1153043563685855302) (lf 122608365609119)) (node (lf 8523341883) (lf 837765193437495342) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 114358739558414) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 140751984590868) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 8191093047033168429088) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 139647037456496) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 981883682867068980) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 114361558130744) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3473789) (lf 999889283538714660) (lf 9731956877)) (node (lf 62125695672337) (lf 86869472296990) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1135019264605536332) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 1153018271025725452) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 138547525812268) (lf 972891881070067768) (lf 12550627475)) (node (lf 1107989974287171734) (lf 1035940071326973996) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6241869901) (lf 9371972930014716657754) (lf 6241869901) (lf 6241869901)) (node (lf 141304358887615) (lf 1153029266276384782) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1318945) (lf 1026932874152804428) (lf 1153049062854688862) (lf 1318945)) (node (lf 17114325167) (lf 963865983540903982) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 13959454740) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 6125039690877872898070) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 8560117995003019984918) (lf 548883)) (node (lf 55528894341157) (lf 9060614222) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 9371972905825460846638) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 124804905271322) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033271307) (lf 3424613) (lf 8560118000500578123808) (lf 5033271307)) (node (lf 33538393350181) (lf 1134993975837818910) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688581) (lf 918836586618650682) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211047) (lf 124808530018374) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 810734803405406238) (lf 1153022671488221232) (lf 12013756563)) (node (lf 1532083) (lf 9298194927933650157598) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 1135019264605880396) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 792711602964168718) (lf 17114783975) (lf 17114783975))) (node (node (lf 52229017165851) (lf 837768495797583924) (lf 140751448539196) (lf 52229017165851)) (node (lf 105016045559979) (lf 119854284357676) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909873183) (lf 1144040757645934694) (lf 52232909873183) (lf 52232909873183)) (node (lf 3547567) (lf 738678302235164692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 1153049058022850582) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 119855693824090) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369609413) (lf 837768494790950964) (lf 15369609413) (lf 15369609413)) (node (lf 128108541542568) (lf 1022413883442593828) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 972891879459455008) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 8043591150937750011934) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 9298122885732774887482) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662171696) (lf 1044959923018727518) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14429708439) (lf 86870345056286) (lf 1153030368069730352) (lf 14429708439)) (node (lf 103916265447603) (lf 95665028186156) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798001593970114710) (lf 126451891093582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1153006176531857422) (lf 2072827) (lf 2072827))) (node (node (lf 52231030431759) (lf 1144013269854748679) (lf 1153043563148984382) (lf 52231030431759)) (node (lf 4094074925) (lf 138546787581996) (lf 4094074925) (lf 4094074925)) (node (lf 6376103969) (lf 1022425976460066828) (lf 6376103969) (lf 6376103969)) (node (lf 3244303) (lf 1044936275599491092) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3490125) (lf 855768597770256410) (lf 1368199)) (node (lf 3825541157) (lf 1144039658738401380) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575395639430) (lf 98963563331636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133264657432618) (lf 1044959919260631078) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6420178585566483398790) (lf 3408249) (lf 8191183121224739258404) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 9371783745845017919518) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151171) (lf 9371981919621785370682) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 7305586270103599759372) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 119852807585797) (lf 7969840217733447778360) (lf 12416458905)) (node (lf 16577405079) (lf 963872580610506796) (lf 16577405079) (lf 16577405079)) (node (lf 104576584825608357357961242) (lf 9371972927815693402198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910140) (lf 936845489046159374) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 105014032031887) (lf 102263641997370) (lf 122059750096988) (lf 105014032031887)) (node (lf 34638576082975) (lf 8486340039101441851438) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 1044959917650018318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244315) (lf 1044957166320730132) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646727) (lf 3440987) (lf 936839992695898144) (lf 1646727)) (node (lf 3154485291) (lf 139646903238776) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 1026919678603984948) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 1044959920468590648) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3383707) (lf 6789194543922755797030) (lf 10805715085)) (node (lf 97318457376912) (lf 963857189192777758) (lf 97318457376912) (lf 97318457376912)) (node (lf 14497235140) (lf 963882477960216652) (lf 14497235140) (lf 14497235140)) (node (lf 8389566565) (lf 1153022669072302092) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698373275) (lf 810743599498428462) (lf 140751448506424) (lf 14698373275)) (node (lf 8120639541) (lf 1144026463994478636) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846287716428) (lf 9371981937213971415130) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 9445881521099734106302) (lf 114358739501070) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 270353) (lf 112159246647372) (lf 270353) (lf 270353)) (node (lf 4228358201) (lf 95665565319214) (lf 4228358201) (lf 4228358201)) (node (lf 57731273252903) (lf 127558583386132) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 936836693489877014) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 936853186164539414) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 138547525812302) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 95665565597742) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1022408385615937568) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3408231) (lf 8560136014899087638560) (lf 10403029131)) (node (lf 90671650296583557193433100) (lf 7527055295275178770462) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458639373) (lf 981886979388588090) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 118761215254616) (lf 8523735143) (lf 8523735143))) (node (node (lf 1243006692703223812) (lf 86866653331461) (lf 8191201142220318539824) (lf 1243006692703223812)) (node (lf 12550824083) (lf 1144001175227334686) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 1035945568885194830) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023655) (lf 6493929531958414721038) (lf 2023655) (lf 2023655))) (node (node (lf 34636831121423) (lf 98965106835508) (lf 1153043563014766652) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 1035953265466703916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418591) (lf 1144052852273938544) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227913) (lf 972865486348091412) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3227973) (lf 936836693758312474) (lf 303109)) (node (lf 15503532199) (lf 1144034161046044762) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 7896125296833490157620) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108407095464) (lf 114360215953444) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13758505101) (lf 3457393) (lf 140751448309792) (lf 13758505101)) (node (lf 105015240155307) (lf 810734802398773278) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920480632667160590) (lf 981886980865081402) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958563) (lf 140754334580840) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 1134993975837704199) (lf 1044949474571255856) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 837768490630152236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901705) (lf 138546787516494) (lf 8120901705) (lf 8120901705)) (node (lf 2072701) (lf 7010483402019495477262) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615247) (lf 102263641718842) (lf 1153043563551637572) (lf 88521357615247)) (node (lf 12685107381) (lf 7527082325669036064814) (lf 12685107381) (lf 12685107381)) (node (lf 1585318752055656480) (lf 1044959917515800588) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3195157) (lf 114361960480788) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204805) (lf 3457359) (lf 999913476821073946) (lf 204805)) (node (lf 7046897705) (lf 1135033558995271782) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 8043744285419708792884) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 114361021259824) (lf 1941707) (lf 1941707))) (node (node (lf 783713206178758790) (lf 3506553) (lf 936853187104063524) (lf 783713206178758790)) (node (lf 1450033) (lf 918821192918990878) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 1135009369001230394) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 936836692818788364) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 125353251864620) (lf 7305766438277950718008) (lf 50031738740763)) (node (lf 12819161239) (lf 102262098051116) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066955) (lf 117655798153302) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902529086) (lf 8191183109130111352846) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122608365592727) (lf 1135009369605242938) (lf 140752388227166) (lf 122608365592727)) (node (lf 11732696719070832476190) (lf 9371783754641110941742) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 130307766132933) (lf 124805307432980) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490079) (lf 6493947550754970746902) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646725) (lf 3244381) (lf 6936768493214165762080) (lf 1646725)) (node (lf 3959808043) (lf 1144052852877934716) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 1035926878395613236) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 891816086956720188) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 3506559) (lf 8560136018197622521894) (lf 14027071633)) (node (lf 97318457376912) (lf 8412697169198452523038) (lf 97318457376912) (lf 97318457376912)) (node (lf 16376332484) (lf 981896876469731404) (lf 16376332484) (lf 16376332484)) (node (lf 2072821) (lf 8560145011103226118156) (lf 2072821) (lf 2072821))) (node (node (lf 10805797005) (lf 95666571952174) (lf 140749837140024) (lf 10805797005)) (node (lf 12416622761) (lf 8053702700) (lf 12416622761) (lf 12416622761)) (node (lf 8523604059) (lf 1144034160576233562) (lf 8523604059) (lf 8523604059)) (node (lf 17249059068) (lf 1153040261392826382) (lf 17249059068) (lf 17249059068))) (node (node (lf 2617548835) (lf 1135019265344110668) (lf 2617548835) (lf 2617548835)) (node (lf 4228325409) (lf 8412679163596036030510) (lf 4228325409) (lf 4228325409)) (node (lf 131407277777095) (lf 1022407285433204758) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 8560009908611962896406) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3506479) (lf 7010555464011580047382) (lf 155655)) (node (lf 12013887651) (lf 119855693643854) (lf 12013887651) (lf 12013887651)) (node (lf 3825606689) (lf 981880383795314734) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394278) (lf 1022439171270885398) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646745) (lf 3440993) (lf 792721501521838112) (lf 1646745)) (node (lf 12550791339) (lf 86866653446174) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1144013269855305780) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 1044938474623098940) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570207763) (lf 86864371630087) (lf 140751448358950) (lf 5570207763)) (node (lf 3557187603) (lf 8486529181489698734110) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1026932873280389196) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 140751448145932) (lf 2023543) (lf 2023543))) (node (node (lf 12617777306) (lf 1035923580867362862) (lf 855787289467928636) (lf 12617777306)) (node (lf 34638576050203) (lf 1035945568885194796) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523604047) (lf 9371981942711529554020) (lf 8523604047) (lf 8523604047)) (node (lf 2105596) (lf 693636807732150292) (lf 2105596) (lf 2105596)))) (node (node (node (lf 1597575) (lf 3522875) (lf 114359276371990) (lf 1597575)) (node (lf 1026913085091496068) (lf 1035945571099918422) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953940561512800755716) (lf 7527109350565335220276) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642313) (lf 1022425977802244128) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3211625) (lf 8191210140623480274976) (lf 13624270987)) (node (lf 1433647) (lf 783713204634501150) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1135009369000886330) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 127558584238184) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256524826167014998022) (lf 981871589111578654) (lf 8191210149419573297200) (lf 10256524826167014998022)) (node (lf 33538661720085) (lf 837765192095219756) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 1026940568519524430) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466033208) (lf 8191029986742780477454) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 52228882915351) (lf 98965107114036) (lf 114361960726590) (lf 52228882915351)) (node (lf 1548349) (lf 126451354222636) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 1022405085738827788) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 828759092217905172) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1153018271965249562) (lf 1105927)) (node (lf 8486285992611741450374) (lf 125353386180708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 918833288083767348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 140754334023716) (lf 892971) (lf 892971))) (node (node (lf 81604190059559036492267526) (lf 3391859) (lf 1153043561135718432) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 7896044219945569435678) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912656949392) (lf 1026922977138868282) (lf 114912656949392) (lf 114912656949392)) (node (lf 974899) (lf 720652908340871180) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 95666571690028) (lf 1153040263674527792) (lf 5972893717)) (node (lf 12819308723) (lf 1026919677798285356) (lf 12819308723) (lf 12819308723)) (node (lf 119311374549144) (lf 8412697199984778100822) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050138345532) (lf 6493992582353198022670) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 122606352326807) (lf 1035930175722176517) (lf 140751448621126) (lf 122606352326807)) (node (lf 1564735) (lf 810743598491795502) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 846754801915494414) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 122059750096916) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335897) (lf 3473751) (lf 7305649331493499338784) (lf 335897)) (node (lf 11879653541) (lf 138547391594608) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 8412697181293080428596) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 140754334122032) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3391869) (lf 999913477492162596) (lf 2214731789)) (node (lf 7583703087) (lf 1026907583170592798) (lf 7583703087) (lf 7583703087)) (node (lf 14430134467) (lf 1035940071326990412) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 936839991353720844) (lf 1859763) (lf 1859763))) (node (node (lf 10671579275) (lf 8926461996) (lf 936856486981173304) (lf 10671579275)) (node (lf 1107989974287270054) (lf 963882476215304236) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1126021967331803290) (lf 1026940569324912730) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358953183) (lf 8191210130727875624974) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8191210140627843104910) (lf 112159112151116) (lf 1153043564893814872) (lf 8191210140627843104910)) (node (lf 140200551866543) (lf 918829989548884014) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307497435301) (lf 103360737280020) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 8191048005539336503318) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 1153018271696814102) (lf 286731)) (node (lf 29140078338083) (lf 126452763508814) (lf 29140078338083) (lf 29140078338083)) (node (lf 1441184869865881632) (lf 1026916380069101614) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454243941) (lf 846761398985261082) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1006739467) (lf 3539297) (lf 7010591498306157215776) (lf 1006739467)) (node (lf 837765199679471754) (lf 1035914782559272990) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698504331) (lf 8043699252721969889338) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 124808529952830) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 810734797835190277) (lf 828759094633889840) (lf 10403111059)) (node (lf 12550840499) (lf 9371972897029367824414) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215052822) (lf 112158240014412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800679) (lf 1153049057351761932) (lf 8523800679) (lf 8523800679))) (node (node (lf 18144022454295) (lf 1135002771930857477) (lf 114361826508860) (lf 18144022454295)) (node (lf 94905178115550791936065562) (lf 1144031961552699436) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451415) (lf 1144039658134372452) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260675) (lf 720660604922314772) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3408193) (lf 8560262110191096102934) (lf 1335443)) (node (lf 1368103) (lf 1144031962022789206) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 8412553066105004310580) (lf 15369543875) (lf 15369543875)) (node (lf 128108608659657) (lf 1044959918857977888) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155085) (lf 3441003) (lf 936857584882204704) (lf 1155085)) (node (lf 26941189316623) (lf 7527082316872943042590) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697860) (lf 8486466146488078221370) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856913457) (lf 124809468690524) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777031044682629126) (lf 1035914784774340638) (lf 882802290162434096) (lf 10256777031044682629126)) (node (lf 93091568025198314593337364) (lf 981880382318559276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 125352379449422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 7010456380421731205134) (lf 1040507) (lf 1040507))) (node (node (lf 34636696838159) (lf 1135006071070359604) (lf 1153040264614051902) (lf 34636696838159)) (node (lf 33539064504365) (lf 8053981228) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790238) (lf 1022418279878557708) (lf 139652943790238) (lf 139652943790238)) (node (lf 3326221) (lf 999895880608120852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3375437) (lf 936852086921330714) (lf 581639)) (node (lf 3825541159) (lf 1135032459349426276) (lf 3825541159) (lf 3825541159)) (node (lf 1035937878814244998) (lf 981883680853704756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811083) (lf 114360350171174) (lf 811083) (lf 811083))) (node (node (lf 81605370723245044522893318) (lf 3539315) (lf 8560081973902582349860) (lf 81605370723245044522893318)) (node (lf 131403384938639) (lf 837756399626174494) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912656949392) (lf 1035930176393625658) (lf 114912656949392) (lf 114912656949392)) (node (lf 111830139851395718072385586) (lf 999876089398591500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 112159246352428) (lf 1153043562209460272) (lf 10805780631)) (node (lf 12819308695) (lf 1144013269854748716) (lf 12819308695) (lf 12819308695)) (node (lf 51133398212635) (lf 8486529212276024311894) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975724) (lf 936839991487938574) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 87421577519247) (lf 102262098051077) (lf 118761215197272) (lf 87421577519247)) (node (lf 4228243487) (lf 7896044228741662457902) (lf 4228243487) (lf 4228243487)) (node (lf 1859779) (lf 124808529559566) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 122052099670036) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1187975) (lf 3277145) (lf 8560027928508030550048) (lf 1187975)) (node (lf 15637815465) (lf 138547391594616) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 9298140896832749518900) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 124808529903672) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 3506557) (lf 140748494962724) (lf 10805715087)) (node (lf 7583703081) (lf 1134993975838097438) (lf 7583703081) (lf 7583703081)) (node (lf 14564352197) (lf 1144026463994495052) (lf 14564352197) (lf 14564352197)) (node (lf 8389599349) (lf 936849886958518284) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698111123) (lf 139646903238700) (lf 114361558073400) (lf 14698111123)) (node (lf 1107989973884518550) (lf 112157702848556) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8389369947) (lf 1035947768579670106) (lf 8389369947) (lf 8389369947)) (node (lf 141304358756543) (lf 936857583674245134) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214846489) (lf 1026932874287022156) (lf 2214846489) (lf 2214846489)) (node (lf 17114325151) (lf 981880382318821422) (lf 17114325151) (lf 17114325151)) (node (lf 9003056068993060733092) (lf 15235416084) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 6789122477532624715798) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 1153022669743390742) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 8926462030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1035923579323858990) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 1044959918455324698) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812062219) (lf 3457381) (lf 1153022670414479392) (lf 1812062219)) (node (lf 26941055082509) (lf 1144001175226777630) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 124807858061382) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 837756396002066439) (lf 7010609521500759752752) (lf 14161240211)) (node (lf 1466531) (lf 9371981904228622581790) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 1144026463994839116) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 140747017977870) (lf 17114783959) (lf 17114783959))) (node (node (lf 18144022421519) (lf 918833288956182580) (lf 1153040264479834172) (lf 18144022421519)) (node (lf 105016045559963) (lf 119854821228588) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451359) (lf 1144040757646000230) (lf 69825364451359) (lf 69825364451359)) (node (lf 3383707) (lf 828750296124751892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3547567) (lf 6493974574551758274586) (lf 1089541)) (node (lf 10847144907794660253702) (lf 119855828041818) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8412634141899923931268) (lf 9297996781644673400884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 1022418281489170468) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270329483268) (lf 3375473) (lf 114359947460640) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 8412526032412612132894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027648652) (lf 9371909862027747311674) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657386792662138928) (lf 140752387334238) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7895918115861830975622) (lf 86870479274014) (lf 972891880533196848) (lf 7895918115861830975622)) (node (lf 103915996995749) (lf 95665565057068) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 1135033558256894030) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 6051252710184853962766) (lf 2089211) (lf 2089211))) (node (node (lf 86441664369572614550798358) (lf 918836587491065914) (lf 1153049060707205182) (lf 86441664369572614550798358)) (node (lf 8389107765) (lf 139646433427500) (lf 8389107765) (lf 8389107765)) (node (lf 6376071201) (lf 124808529543180) (lf 6376071201) (lf 6376071201)) (node (lf 3260687) (lf 140749836845076) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3359055) (lf 8191210137324945391642) (lf 1630343)) (node (lf 7046766629) (lf 126452897808486) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 98964100202548) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 140754334040102) (lf 1958125) (lf 1958125))) (node (node (lf 711647915559436422) (lf 3424633) (lf 8560118002699601379364) (lf 711647915559436422)) (node (lf 8781505959783715651726) (lf 918821190637289502) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151123) (lf 102262635364410) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 936831195260567564) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 119852807585799) (lf 8191201146618365050936) (lf 14563942553)) (node (lf 12819259559) (lf 981886979388424236) (lf 12819259559) (lf 12819259559)) (node (lf 104576584825608357357895706) (lf 1035945569556414550) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054703804) (lf 8191147080333092323342) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122606218076303) (lf 102263507845178) (lf 127557308317788) (lf 122606218076303)) (node (lf 69823216705583) (lf 837765195719196718) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 140752723230734) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 140752387293204) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1187973) (lf 3473755) (lf 8560036935707285307424) (lf 1187973)) (node (lf 3020251171) (lf 139646433427463) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 1026919679140855860) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 1130531062167699512) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 3408255) (lf 8560081975002093977638) (lf 11879456909)) (node (lf 11879694504) (lf 963857189729648670) (lf 11879694504) (lf 11879694504)) (node (lf 16376332498) (lf 963882478497087564) (lf 16376332498) (lf 16376332498)) (node (lf 8389566517) (lf 936852085981806604) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073901723) (lf 837765197128482862) (lf 8560262128882793775160) (lf 120409073901723)) (node (lf 8120639529) (lf 117653516173356) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 119854821408858) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 999913476015767566) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805829785) (lf 112159112495180) (lf 10805829785) (lf 10805829785)) (node (lf 4228358193) (lf 1135002771931119662) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563847118798918) (lf 138004279394324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 7969714098252183502870) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 8191210135125922136086) (lf 1597573)) (node (lf 125905424130211) (lf 139646903238734) (lf 125905424130211) (lf 125905424130211)) (node (lf 55530505150531) (lf 1135002771931398190) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227529) (lf 1022413883174158368) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476770955) (lf 3424615) (lf 1153024869437767712) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 783713201815928862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601153092) (lf 1026922976333381690) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449927759) (lf 124809066971224) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836929063844724740) (lf 86870344712222) (lf 1153024870511509552) (lf 10182836929063844724740)) (node (lf 1482805) (lf 1134993975838441502) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 117655261069390) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023639) (lf 6789077437138304417806) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165839) (lf 1026919680013271092) (lf 1153049060572987452) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 125351842578476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364353055) (lf 138001326563388) (lf 69825364353055) (lf 69825364353055)) (node (lf 3260681) (lf 999887084514967572) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3260741) (lf 8191075029336124031002) (lf 565253)) (node (lf 11745419427) (lf 1144034161180262490) (lf 11745419427) (lf 11745419427)) (node (lf 47834057990211) (lf 8043699249423435006004) (lf 47834057990211) (lf 47834057990211)) (node (lf 909421) (lf 124808529739812) (lf 909421) (lf 909421))) (node (node (lf 918813498284261508) (lf 3482023) (lf 8560262115688654241824) (lf 918813498284261508)) (node (lf 97318524510351) (lf 9297969747952281223198) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920488879339945998) (lf 981886981401952314) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 958547) (lf 5903597691702104670220) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 1134993976576671774) (lf 140751448440880) (lf 3825410071)) (node (lf 1098981675520925874) (lf 918833285130780716) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120901657) (lf 139646433361998) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 936836692953006094) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014166282395) (lf 963872580610506759) (lf 972891882009591878) (lf 105014166282395)) (node (lf 139100906021045) (lf 810743595673223214) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520355475488) (lf 140754333827084) (lf 193520355475488) (lf 193520355475488)) (node (lf 3227925) (lf 1044939574134423572) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335877) (lf 3490127) (lf 1044949473094860826) (lf 335877)) (node (lf 11342766245) (lf 1144040758115811430) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 8412679166894570913844) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 124808529838128) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 3539321) (lf 1153025969217847332) (lf 1187857)) (node (lf 3288719405) (lf 918821193455861790) (lf 3288719405) (lf 3288719405)) (node (lf 1794259) (lf 1144016568390189114) (lf 1794259) (lf 1794259)) (node (lf 2056419) (lf 1153009474932572172) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707979) (lf 125353386082348) (lf 936853188446240824) (lf 50031738707979)) (node (lf 16577454247) (lf 102262634922028) (lf 16577454247) (lf 16577454247)) (node (lf 122610245066907) (lf 1135024762163953750) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902398014) (lf 1153022669206519822) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122608365592719) (lf 1135009369000722439) (lf 140753059315816) (lf 122608365592719)) (node (lf 12819325103) (lf 918829986730311726) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 124805575901204) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178789) (lf 6789095455934860443670) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253521) (lf 3342685) (lf 7010555469509138186272) (lf 1253521)) (node (lf 3154468875) (lf 783713199668428830) (lf 3154468875) (lf 3154468875)) (node (lf 5302214723) (lf 98964100481076) (lf 5302214723) (lf 5302214723)) (node (lf 8389501029) (lf 114361826566204) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 3539327) (lf 1153024869840420902) (lf 14027202705)) (node (lf 11879645328) (lf 981871587702292510) (lf 11879645328) (lf 11879645328)) (node (lf 1761367) (lf 981896877006602316) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 1153025967607234572) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894363) (lf 963865986829303854) (lf 8560289150480558047288) (lf 12684894363)) (node (lf 12416622745) (lf 138546787237932) (lf 12416622745) (lf 12416622745)) (node (lf 6376087583) (lf 9372081016405773746266) (lf 6376087583) (lf 6376087583)) (node (lf 17249059068) (lf 999877188910809102) (lf 17249059068) (lf 17249059068))) (node (node (lf 2886000675) (lf 1144026464464650316) (lf 2886000675) (lf 2886000675)) (node (lf 4228259873) (lf 8486466139891008454702) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777063) (lf 846759199962005526) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522861) (lf 1153009475603660822) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286727) (lf 3522863) (lf 936845489583030294) (lf 286727)) (node (lf 8338730055520019054755) (lf 119855827861582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969646010416) (lf 981880384332185646) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076843046387410583718) (lf 1044959918186889238) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646761) (lf 3473761) (lf 8191147090228696973344) (lf 1646761)) (node (lf 11745452171) (lf 963857187447603230) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 9372080995515052818484) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 1044959920737026108) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 86870478651422) (lf 1153043561538371622) (lf 1812127763)) (node (lf 3959840803) (lf 1026907583976079390) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 9371972922318135263308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 8560262104693537964044) (lf 8523817079) (lf 8523817079))) (node (node (lf 12617728140) (lf 95666438012974) (lf 1153025970828460092) (lf 12617728140)) (node (lf 94905178124558541550665770) (lf 117655261069356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6375989279) (lf 125352379547748) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 720658405899026452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3244351) (lf 999913476552638486) (lf 1204363)) (node (lf 8412526037914533249156) (lf 117656804786262) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490495683) (lf 837768491972378676) (lf 13490495683) (lf 13490495683)) (node (lf 66528037642281) (lf 124808529707040) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3342697) (lf 1153025968949411872) (lf 11476885643)) (node (lf 26941189349415) (lf 9297942726354516951070) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 1144016568389845050) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 138004280246376) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 981871589245796382) (lf 8560145030894435418160) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 918829986595848236) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 119854284357710) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 1153003977508569102) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 34636696870927) (lf 98964972961844) (lf 999913479236993086) (lf 34636696870927)) (node (lf 4094124085) (lf 126451891093548) (lf 4094124085) (lf 4094124085)) (node (lf 139652943790294) (lf 1022407284762116108) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244301) (lf 855780690384781332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3260743) (lf 936849887898042394) (lf 122887)) (node (lf 1384489) (lf 125353252028516) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9298077846437966217268) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 1022413883576811558) (lf 909411) (lf 909411))) (node (node (lf 81605370651179753903570950) (lf 3424627) (lf 1153049058693939232) (lf 81605370651179753903570950)) (node (lf 105015105904807) (lf 8043618172535514284062) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912656949392) (lf 1026922977675739194) (lf 114912656949392) (lf 114912656949392)) (node (lf 811091) (lf 738667307118788620) (lf 811091) (lf 811091))) (node (node (lf 3825475609) (lf 98959536521221) (lf 999895880608481328) (lf 3825475609)) (node (lf 12416606375) (lf 98963563118636) (lf 12416606375) (lf 12416606375)) (node (lf 1794139) (lf 981902374027870294) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 936838891976294414) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014166282383) (lf 1035930177802911802) (lf 8560262136579375169606) (lf 105014166282383)) (node (lf 4228341807) (lf 9297969756748374245422) (lf 4228341807) (lf 4228341807)) (node (lf 811043) (lf 1022421578547707918) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 127557308317716) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598041) (lf 3490135) (lf 936838893184253984) (lf 598041)) (node (lf 12416524453) (lf 138547525812336) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 8486484157588052852788) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 846777891659677752) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 3416479) (lf 1044949473765949476) (lf 3288473613)) (node (lf 3288702993) (lf 1035914782559551518) (lf 3288702993) (lf 3288702993)) (node (lf 14430134419) (lf 112157702864972) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8560036924712169029644) (lf 1728691) (lf 1728691))) (node (node (lf 12550660251) (lf 8053424135) (lf 8560172056890246201400) (lf 12550660251)) (node (lf 1107989974287270038) (lf 981896874993221676) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1126020317460381850) (lf 1026940569861783642) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358953151) (lf 1153025967741452302) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8191210140627843072142) (lf 112159246368844) (lf 1153049062452035672) (lf 8191210140627843072142)) (node (lf 140200551866527) (lf 9298077843139431333934) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041039229124) (lf 124807186710548) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326245) (lf 8559982887014198624278) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 936849887629606934) (lf 548875)) (node (lf 29140078370853) (lf 126452897726542) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294659) (lf 1026916380605972526) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1022425977399590938) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812045835) (lf 3375461) (lf 936849888300695584) (lf 1812045835)) (node (lf 26941055131661) (lf 86868935147550) (lf 26941055131661) (lf 26941055131661)) (node (lf 981896882577490058) (lf 8486421110491804434490) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 138554371768524) (lf 124807321190462) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 12013723795) (lf 810734803271188510) (lf 8191183127821809025072) (lf 12013723795)) (node (lf 12148170915) (lf 1035914783230836766) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 1135019264605814860) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 693632409685622798) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022454287) (lf 1135002772535476270) (lf 999913479102775356) (lf 18144022454287)) (node (lf 94905178124557991190806554) (lf 1026940568519524396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938719) (lf 126451891175526) (lf 52232909938719) (lf 52232909938719)) (node (lf 3416479) (lf 1044919782924828692) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3440961) (lf 999881586957320214) (lf 1597587)) (node (lf 10846892702916925472774) (lf 1144031962157006934) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758963909) (lf 8486340042399976734772) (lf 13758963909) (lf 13758963909)) (node (lf 128108608659625) (lf 140754333990944) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9887652990688889487364) (lf 3457387) (lf 7969885240535582031904) (lf 9887652990688889487364)) (node (lf 34637904994319) (lf 810734799580200990) (lf 34637904994319) (lf 34637904994319)) (node (lf 936861435992506508) (lf 963872582355566650) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792662171752) (lf 127558583386204) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671546515) (lf 86870344990750) (lf 1153029268558086192) (lf 10671546515)) (node (lf 93091568025196665124454420) (lf 1026916379263352876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 1144039658134208590) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 936833394418073614) (lf 1007707) (lf 1007707))) (node (node (lf 52228882882575) (lf 1144013269854748677) (lf 999903577189875774) (lf 52228882882575)) (node (lf 68723570860085) (lf 138546787516460) (lf 68723570860085) (lf 68723570860085)) (node (lf 139652943757470) (lf 846753702403866636) (lf 139652943757470) (lf 139652943757470)) (node (lf 3162383) (lf 140749299908628) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171591) (lf 3391821) (lf 1153024869035114522) (lf 1171591)) (node (lf 7046766631) (lf 1135032459483644004) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 1026919677798498356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 124808529756198) (lf 811051) (lf 811051))) (node (node (lf 96216999387275) (lf 3252619) (lf 1153018272636338212) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 837756400163045406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 1035930176930496570) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 1044912086343385100) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 8926117932) (lf 1153049059767681072) (lf 12416393367)) (node (lf 16577454265) (lf 918836583665713196) (lf 16577454265) (lf 16577454265)) (node (lf 52232909840411) (lf 1026938370301657174) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872513900345131196) (lf 1153012773601722382) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014032031895) (lf 102263507779642) (lf 999917878491463768) (lf 105014032031895)) (node (lf 8523341871) (lf 8043618181331607306286) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 124804099964942) (lf 1859747) (lf 1859747)) (node (lf 3162395) (lf 127550328897556) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253511) (lf 3359067) (lf 1153011675298037792) (lf 1253511)) (node (lf 15637881001) (lf 138547525812344) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 9371927873127721943092) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 972878681226281016) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3539325) (lf 1153043561404153892) (lf 11879456911)) (node (lf 7583703057) (lf 1144001175227056158) (lf 7583703057) (lf 7583703057)) (node (lf 16443449541) (lf 8043744298613848326220) (lf 16443449541) (lf 16443449541)) (node (lf 8121131109) (lf 8191183108030599725068) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627467) (lf 139647037456428) (lf 999913478834339896) (lf 12550627467)) (node (lf 1515577) (lf 112158239719468) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 1035947769116541018) (lf 68725718605901) (lf 68725718605901)) (node (lf 140204310257855) (lf 8191246159524894654478) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 270367) (lf 1035940073407561804) (lf 270367) (lf 270367)) (node (lf 140200551768223) (lf 1035923578652573742) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074083391570215076) (lf 15234465812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 7010483406417541988374) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 8560136009401529499670) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 9060679758) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1035923579860729902) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 1130531060154433562) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2885902347) (lf 3506533) (lf 7010609512704666730528) (lf 2885902347)) (node (lf 33538393350157) (lf 6641611579735509680158) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688525) (lf 9371864826031473524794) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 1022439174492110918) (lf 7584211023) (lf 7584211023))) (node (node (lf 945853788618670227) (lf 837756401169678366) (lf 936852088397725744) (lf 945853788618670227)) (node (lf 1466515) (lf 86869472575518) (lf 1466515) (lf 1466515)) (node (lf 135804653084887) (lf 9372081008709192351820) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089207) (lf 5682272792713718054926) (lf 2089207) (lf 2089207))) (node (node (lf 34636831121431) (lf 918833289090400308) (lf 999902477678247996) (lf 34636831121431)) (node (lf 103916399648923) (lf 1135026961187029036) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364418639) (lf 138546787582064) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 855771894291628052) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3178821) (lf 6789122479731647971354) (lf 106501)) (node (lf 10847144907794593103878) (lf 119855828107354) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 9371783757939645825076) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 846766896543399972) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731940491) (lf 3408241) (lf 999913477223727136) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 8486313008707584557086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 8412697184591615311930) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792527921200) (lf 140754334498910) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1253401) (lf 1134993975837704197) (lf 114361021202480) (lf 1253401)) (node (lf 103916265447589) (lf 1135002771930857516) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120901719) (lf 1144040757645852750) (lf 8120901719) (lf 8120901719)) (node (lf 2056411) (lf 6493974567954688507918) (lf 2056411) (lf 2056411))) (node (node (lf 86441664369572614550798350) (lf 918836587625283642) (lf 1044949475913433156) (lf 86441664369572614550798350)) (node (lf 8389107757) (lf 1144052852273938476) (lf 8389107757) (lf 8389107757)) (node (lf 6241853473) (lf 124803965747212) (lf 6241853473) (lf 6241853473)) (node (lf 3293455) (lf 114361826246676) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204807) (lf 3408207) (lf 8560145018799807512602) (lf 204807)) (node (lf 3825606697) (lf 126452897874022) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 1135006070466002996) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 828759095103651888) (lf 1941731) (lf 1941731))) (node (node (lf 783705509597364358) (lf 3449251) (lf 936852087592419364) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 7896125284738862252062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586627) (lf 1135009369001164858) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 8559964867118130970636) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 119855827861548) (lf 8560136028093227171896) (lf 14564139161)) (node (lf 12819259543) (lf 1026922976333217836) (lf 12819259543) (lf 12819259543)) (node (lf 104576584816600607743361050) (lf 1035945570093285462) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 1153018271159943182) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592731) (lf 102263642062906) (lf 17181573212) (lf 122608365592731)) (node (lf 69823216705567) (lf 837765196256067630) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280612) (lf 140754333843470) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359007) (lf 140753058463764) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1253509) (lf 3490139) (lf 1153012774809681952) (lf 1253509)) (node (lf 3959791659) (lf 139647037456504) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 9371972909123995729972) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 855787289937690684) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 3441023) (lf 1153018272770555942) (lf 14026940557)) (node (lf 97318457376912) (lf 9298122870339612098590) (lf 97318457376912) (lf 97318457376912)) (node (lf 134154915823812) (lf 9298122895628379537484) (lf 134154915823812) (lf 134154915823812)) (node (lf 7852564533) (lf 1153024868095590412) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073868947) (lf 918829990421299246) (lf 1153040264211398712) (lf 120409073868947)) (node (lf 8120639513) (lf 119852807864364) (lf 8120639513) (lf 8120639513)) (node (lf 6376087639) (lf 1135026961187209306) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099197104318) (lf 1044949472289554446) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10805829777) (lf 112159246712908) (lf 10805829777) (lf 10805829777)) (node (lf 4228358177) (lf 1144009971320078382) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563847118798886) (lf 17181925396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 720658409925640214) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1153025968278323222) (lf 1138823)) (node (lf 125906229436579) (lf 139647037456462) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953832472922519257092) (lf 1144009971320356910) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227497) (lf 1022418281220735008) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624254603) (lf 3457383) (lf 936853186835628064) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 7895990176750040891422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 1035930175722340410) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 15235416156) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243022085866012676) (lf 86866653331463) (lf 936853187909369904) (lf 1243022085866012676)) (node (lf 33538930286629) (lf 1144001175227400222) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 117655797940302) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 7010438366023221690382) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 52231030448159) (lf 1026919677798285319) (lf 936856487383826494) (lf 52231030448159)) (node (lf 9224227824150619963546) (lf 125352379449388) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612375) (lf 124803965157388) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 1044923081459761172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3293509) (lf 1153009475872096282) (lf 1155205)) (node (lf 127005338427555) (lf 1035953267547095140) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 8412634130898297126964) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 124805576359972) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3506545) (lf 1153040262600785952) (lf 1171471)) (node (lf 105015240155303) (lf 9371756724247253647390) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920488879339913230) (lf 9298140900131284402234) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 958515) (lf 6493893502061884063756) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 1144001175697211422) (lf 972874282710007856) (lf 5972893719)) (node (lf 1098979476296319140) (lf 98961281417260) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900403601495359512) (lf 138546787582030) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050675347548) (lf 720654011879129102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122606352326811) (lf 981886982408585274) (lf 114362497597510) (lf 122606352326811)) (node (lf 16980091067) (lf 8043591159733843034158) (lf 16980091067) (lf 16980091067)) (node (lf 193520355442720) (lf 124804099375118) (lf 193520355442720) (lf 193520355442720)) (node (lf 3277077) (lf 140750239547412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3539279) (lf 140751448260634) (lf 204817)) (node (lf 11879653543) (lf 8926462064) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 963869283820683316) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 114361021456432) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 3187075) (lf 936856485638996004) (lf 1140973581)) (node (lf 62125695688749) (lf 9298077834343338311710) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 9372080998813587701818) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 936838891842076684) (lf 2056403) (lf 2056403))) (node (node (lf 10404224882845061103626) (lf 8926396460) (lf 855785090444673080) (lf 10404224882845061103626)) (node (lf 16577454231) (lf 1135009369000722476) (lf 16577454231) (lf 16577454231)) (node (lf 122610245001371) (lf 1144031961552912470) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544365527102) (lf 936852086116024334) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7010483411371519295630) (lf 1135009369739460666) (lf 999917870841036888) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 7896125293534955274286) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644037) (lf 124805710135316) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195173) (lf 7010456384819777716246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384593) (lf 3318163) (lf 7305703374689027883040) (lf 1384593)) (node (lf 3959775267) (lf 810734797835304990) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 1135006070466281524) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 124808529936444) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 8925839367) (lf 1153025969352065062) (lf 1204243)) (node (lf 1466419) (lf 981871588239163422) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 9298140910026889052236) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007269) (lf 8560181039900245147660) (lf 2007269) (lf 2007269))) (node (node (lf 12684845197) (lf 981880385204600878) (lf 1153043562746331192) (lf 12684845197)) (node (lf 101716906541208) (lf 139646433083436) (lf 101716906541208) (lf 101716906541208)) (node (lf 6376054863) (lf 1035953266137808996) (lf 6376054863) (lf 6376054863)) (node (lf 17249059068) (lf 140747018567694) (lf 17249059068) (lf 17249059068))) (node (node (lf 11208532131) (lf 1144026464598868044) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 963865985285799982) (lf 4094107697) (lf 4094107697)) (node (lf 128108608413863) (lf 1022425977131155478) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359023) (lf 936838892513165334) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 548871) (lf 3211569) (lf 7969786155846221561878) (lf 548871)) (node (lf 1351717) (lf 125353251864654) (lf 1351717) (lf 1351717)) (node (lf 1441185969646010400) (lf 9298140893534214635566) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9076870067985174806694) (lf 140754333909014) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379454317793767374980) (lf 3490145) (lf 8560081971703559094304) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 981871586225520670) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 918836583800078394) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 140754334220348) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422740499) (lf 783713205506916382) (lf 936849889374437424) (lf 3422740499)) (node (lf 3959840787) (lf 1026907584512950302) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 1035940071998275660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 140746884349964) (lf 8121147495) (lf 8121147495))) (node (node (lf 12617777292) (lf 95666438078510) (lf 1153029269363392572) (lf 12617777292)) (node (lf 94905178124558541550665754) (lf 117655797940268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523603999) (lf 1144039658134306916) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 828744798566531092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1044949472826425366) (lf 1335435)) (node (lf 1026919682161262724) (lf 117656804851798) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758931139) (lf 7896044232040197341236) (lf 13758931139) (lf 13758931139)) (node (lf 108807456308923179341512744) (lf 124805307924512) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3359083) (lf 936856485370560544) (lf 13624369291)) (node (lf 26941189349391) (lf 9371729702649489375262) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 8043744288718243676218) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 17181573219) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 1026907585385365534) (lf 1153025970023153712) (lf 10256777027746147745798)) (node (lf 93089501971846011145191444) (lf 95662746484780) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 1135026961187029070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496542763149099064) (lf 5903651735997144842254) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 52228882915343) (lf 98964099989511) (lf 1044949475510779966) (lf 52228882915343)) (node (lf 4094124077) (lf 1135033558256893996) (lf 4094124077) (lf 4094124077)) (node (lf 122610177982622) (lf 1022408384273760268) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260685) (lf 891809487940616212) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3293511) (lf 8560117997202043240474) (lf 188423)) (node (lf 2751782949) (lf 125352379449351) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 9371864822732938641460) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 846767996055027750) (lf 909387) (lf 909387))) (node (node (lf 81605370723237347941498886) (lf 3473779) (lf 936845490522554404) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 8412553054010376405022) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027423888) (lf 9298185936127558189114) (lf 14027423888) (lf 14027423888)) (node (lf 811059) (lf 792710503452540940) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 102258474057733) (lf 1044931877553274928) (lf 5972959257)) (node (lf 12416606359) (lf 98964099989548) (lf 12416606359) (lf 12416606359)) (node (lf 52233044189211) (lf 9298140915524447191126) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304224719037) (lf 1153011674090078222) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606352326799) (lf 1035930175722176519) (lf 999907975236386886) (lf 122606352326799)) (node (lf 4228341791) (lf 7527109347266800336942) (lf 4228341791) (lf 4228341791)) (node (lf 1876195) (lf 1022425976594284558) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 17181573140) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598057) (lf 3178841) (lf 738678305993293856) (lf 598057)) (node (lf 15637749925) (lf 139646903238768) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 981883682330198068) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 1022420481854636088) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 3441021) (lf 140751448342564) (lf 3288604689)) (node (lf 7583703085) (lf 86868935426078) (lf 7583703085) (lf 7583703085)) (node (lf 14698569923) (lf 112158239735884) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 936845488911941644) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698143899) (lf 138547391594540) (lf 1153029269094957112) (lf 14698143899)) (node (lf 1107986675349635222) (lf 1026932871938015276) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956382669815962) (lf 9298185953719744233562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358887647) (lf 936856484162600974) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191210140077751713934) (lf 963882479503720524) (lf 140752387293276) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 9371864819434403758126) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229092) (lf 124807857881108) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 1153006177068728342) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 8191183113528157863958) (lf 286739)) (node (lf 55528894308389) (lf 8926396494) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 9298185929530488422446) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 124808529657882) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2885787659) (lf 3391845) (lf 8191183119025716002848) (lf 2885787659)) (node (lf 24741897609229) (lf 86869472018462) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 918836586081779770) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 140754334236734) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 810734797835190279) (lf 8560118009296671146032) (lf 14161207443)) (node (lf 12148170899) (lf 1035914783767707678) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1144026463994773580) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 720654007852498958) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636831121435) (lf 1144009971790233646) (lf 1044949475376562236) (lf 34636831121435)) (node (lf 105016045559987) (lf 1035947767908483116) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451407) (lf 1135033558256975974) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 140747823333396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3473729) (lf 1153043560464629782) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1035947770123173978) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369576645) (lf 837768494254080052) (lf 15369576645) (lf 15369576645)) (node (lf 128108541542600) (lf 1022408385884373028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797105876965343236) (lf 3506539) (lf 8560181050895361425440) (lf 9887797105876965343236)) (node (lf 34637770743823) (lf 7896017198347805163550) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062963875027697804) (lf 963872582892437562) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992432) (lf 17181925468) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429642899) (lf 86870479208478) (lf 936857585955946544) (lf 14429642899)) (node (lf 93091568025198314593222676) (lf 1035923578652311596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 126451354222670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 8191048001141289992206) (lf 1007675) (lf 1007675))) (node (node (lf 52231030431767) (lf 1144013270325116980) (lf 140750239793214) (lf 52231030431767)) (node (lf 68723570860077) (lf 139646433361964) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376104025) (lf 1022421578413490188) (lf 6376104025) (lf 6376104025)) (node (lf 3211535) (lf 114361557778452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3457357) (lf 936853186432974874) (lf 1237127)) (node (lf 3288670245) (lf 1144039658604183652) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575462789254) (lf 1035926877187457076) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 614443) (lf 124805710577702) (lf 614443) (lf 614443))) (node (node (lf 96217938911371) (lf 3375481) (lf 828752497564123172) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 9297996769550045495326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 9298194943326812946490) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 140746883760140) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 9060335660) (lf 936852088934596664) (lf 14563877015)) (node (lf 12416508055) (lf 102259816349740) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825608357357961290) (lf 1026938370838528086) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606975676) (lf 7010555459613533536270) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 122606218076311) (lf 102262098051079) (lf 140751985573976) (lf 122606218076311)) (node (lf 8523341855) (lf 8412553062806469427246) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 1022439170734014478) (lf 1876069) (lf 1876069)) (node (lf 3195163) (lf 17180622868) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384583) (lf 3391835) (lf 6789149504627947126816) (lf 1384583)) (node (lf 1400875) (lf 139646433427461) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 8486529193584326639668) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 124806918537272) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3359103) (lf 1153049058962374692) (lf 14026940559)) (node (lf 91882494582086001678942224) (lf 8043744273325080887326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134154915823812) (lf 8412679180088710447180) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121131061) (lf 8560117989505461846028) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111115) (lf 810743599364210734) (lf 1044949475108126776) (lf 14698111115)) (node (lf 3825639449) (lf 1135019264605519916) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 9298194960918998990938) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 1153030365788028942) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 270361) (lf 112159112429644) (lf 270361) (lf 270361)) (node (lf 1144019321196232862) (lf 95665028448302) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 124809468690452) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 7305631311597431685142) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 1153024868766679062) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 138547391594574) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 9298194936729743179822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 1022407286104293408) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 3359079) (lf 936852087323983904) (lf 9597722763)) (node (lf 33538124849165) (lf 6862972508620426952734) (lf 33538124849165) (lf 33538124849165)) (node (lf 59929625468997) (lf 963872580610670650) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 140752723689542) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 918821194462494750) (lf 846773493143404592) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 1134993975838375966) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 981902372551442510) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 5903633721598635327502) (lf 16577781975) (lf 16577781975))) (node (node (lf 52229017165847) (lf 98964972617780) (lf 140750105575484) (lf 52229017165847)) (node (lf 103916399583387) (lf 1144034160575987756) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232641437727) (lf 139646433427568) (lf 52232641437727) (lf 52232641437727)) (node (lf 3211529) (lf 114359946969108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3195205) (lf 7010483408616565243930) (lf 172037)) (node (lf 11745435815) (lf 1135026961925505114) (lf 11745435815) (lf 11745435815)) (node (lf 47834058006599) (lf 918833285265195060) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541313192) (lf 1022420480512458788) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 13758472331) (lf 3441009) (lf 1044949473497514016) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 810734801861902366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879339946054) (lf 8486484160886587736122) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 974965) (lf 140753059471464) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 1134993976442454046) (lf 999913478297468976) (lf 1677910037)) (node (lf 846777897163571364) (lf 1144009971319816236) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526426882121) (lf 8053981262) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056379) (lf 6789122473134578204686) (lf 2056379) (lf 2056379))) (node (node (lf 88521357615255) (lf 102263507501114) (lf 140751448604740) (lf 88521357615255)) (node (lf 68723570810925) (lf 6862999539014284247086) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520355475544) (lf 1022439170599796748) (lf 193520355475544) (lf 193520355475544)) (node (lf 3178773) (lf 140750105313300) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335879) (lf 3440975) (lf 1153025968546758682) (lf 335879)) (node (lf 7046832169) (lf 1135033558861054054) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1144013269854961716) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 846773493613166640) (lf 2056429) (lf 2056429))) (node (node (lf 783713206245908614) (lf 3473785) (lf 1153024869706203172) (lf 783713206245908614)) (node (lf 8781505959233624260750) (lf 8043699237328807100446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586579) (lf 1144016568390123578) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 6493974566855176880140) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 125351036813317) (lf 1153024871048380472) (lf 1269787)) (node (lf 12013854871) (lf 1035930175722176556) (lf 12013854871) (lf 12013854871)) (node (lf 104576584825607806998102042) (lf 9298194958719975735382) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 936849887092736014) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122606218043535) (lf 1135009369000722437) (lf 1044957173300133982) (lf 122606218043535)) (node (lf 69823216607263) (lf 9297996778346138517550) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076771388835266596) (lf 124804636262420) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408159) (lf 5903651740395191353366) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384581) (lf 3539291) (lf 6789194540624220913696) (lf 1384581)) (node (lf 3154468899) (lf 1144052852743716988) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 1035926877858742324) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 882808887701962812) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 3473791) (lf 8560118003799113007142) (lf 11879587985)) (node (lf 11879694480) (lf 9371909846634584522782) (lf 11879694480) (lf 11879694480)) (node (lf 16376283332) (lf 9371909871923351961676) (lf 16376283332) (lf 16376283332)) (node (lf 16980549861) (lf 936853185493450764) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618172539877081226) (lf 95666437734446) (lf 1044936275599786040) (lf 8043618172539877081226)) (node (lf 11511308765289616048152) (lf 125351037091884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376087631) (lf 1144034160576168026) (lf 6376087631) (lf 6376087631)) (node (lf 9408965512754617893054) (lf 140751448162318) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521290481808) (lf 1135019265209892940) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228325425) (lf 8043744282121173909550) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 1022405086409916438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 8191075027137100775446) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 936856484699471894) (lf 1204359)) (node (lf 125906229469349) (lf 981902375437156438) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 1135002771931463726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 846764697520144416) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403045515) (lf 3506535) (lf 7969849211738563002400) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 8412499010814847860766) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285601153036) (lf 102262098214970) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523735119) (lf 122059750137950) (lf 8523735119) (lf 8523735119))) (node (node (lf 1243022086067363844) (lf 86870478929950) (lf 7969849220534656024624) (lf 1243022086067363844)) (node (lf 33538930286613) (lf 9372080983420424912926) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 1135024762163740750) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466164312) (lf 936831195394785294) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 17044242358287) (lf 1035926879402246196) (lf 1153030369009254462) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 1135032458745249836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245099679) (lf 1022399588180606988) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326217) (lf 140748226035732) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3342661) (lf 8560036932408750424090) (lf 1351813)) (node (lf 15503515811) (lf 1035953267681312868) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 8486421107193269551156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007725) (lf 1022439172210409508) (lf 1007725) (lf 1007725))) (node (node (lf 43432789811215) (lf 3539313) (lf 999887084515459104) (lf 43432789811215)) (node (lf 97318524477583) (lf 7527109338470707314718) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 9371927876426256826426) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974947) (lf 936826797213990924) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 1144001175831429150) (lf 8191327243009885143088) (lf 2214797333)) (node (lf 1098981675319574692) (lf 963869282075574316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564384969) (lf 139646433427534) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 8191075022739054264334) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88521357582479) (lf 1026922978548154426) (lf 999913479773864006) (lf 88521357582479)) (node (lf 16980091061) (lf 8412526041208705155118) (lf 16980091061) (lf 16980091061)) (node (lf 827491) (lf 1022399588314824718) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 114362363183124) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3359063) (lf 1153049058291286042) (lf 335889)) (node (lf 12416524455) (lf 8053981191) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 963869284357554228) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 124806381666352) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 3219847) (lf 1153030367264423972) (lf 2214731791)) (node (lf 3288719401) (lf 963857187447881758) (lf 3288719401) (lf 3288719401)) (node (lf 1728659) (lf 963882476215320652) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 8191093036038052151308) (lf 2056371) (lf 2056371))) (node (node (lf 10404368998033136959498) (lf 7516553223) (lf 8560145035292481929272) (lf 10404368998033136959498)) (node (lf 16577257623) (lf 1144016568389681196) (lf 16577257623) (lf 16577257623)) (node (lf 1126021967331868874) (lf 1144031961552978006) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457101795695841518534718) (lf 1153024868229808142) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191075032088930599054) (lf 1144016568860000314) (lf 140751984623704) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 8043699246124900122670) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 124806381305876) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227941) (lf 7305604289999667413014) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646737) (lf 3375457) (lf 936845490254118944) (lf 1646737)) (node (lf 3959775243) (lf 837756396002181150) (lf 3959775243) (lf 3959775243)) (node (lf 5302214667) (lf 1144013269855240244) (lf 5302214667) (lf 5302214667)) (node (lf 7315693613) (lf 972880880249536572) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 86864371630085) (lf 999913477626380326) (lf 1543675923)) (node (lf 3959857203) (lf 9298140884738121613342) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 9371927886321861476428) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 1153030365653811212) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684894349) (lf 1026916381478387758) (lf 1153049060304551992) (lf 12684894349)) (node (lf 1531963) (lf 981902372551442476) (lf 1531963) (lf 1531963)) (node (lf 8523604055) (lf 1035953266674679908) (lf 8523604055) (lf 8523604055)) (node (lf 17249059068) (lf 1153043559927758862) (lf 17249059068) (lf 17249059068))) (node (node (lf 12013838499) (lf 117656670355534) (lf 12013838499) (lf 12013838499)) (node (lf 4094107681) (lf 9298122879135705120814) (lf 4094107681) (lf 4094107681)) (node (lf 135805189808295) (lf 124808529625110) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408175) (lf 8560036930209727168534) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p36740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3e38d8132a3df1c648f7528d8a1e1454373528ba51641dc12c9086a517095412b9090a51307f411152878e020cea941c05325054a0694090b6a50b42ac22a90a6a507104c224528188ba429a93fc24904ae41ca93ec05104be021a93dc55d0cdd49e623184c8a4ef014c2338086a4eb172439987110dcd49ce0bd833ea4e305fc19f47dd91be1f72937c15103ed210646e8840a4db206c47287d6a4d71ca440c88210f261e3c47088750aa2154c35d86410e8906d61e880c1036949a639886870dee1d32933c471010d49964708793103223041c2864d0d95498e31e86430d960e1446288d51039214642886510f1e22ba930c4e10e6a159c244844aa4bb23c440c44c78f1a23ca260c4c100fe131a91ec13103cd487e23b849ea4371b942b351f1a3e2159a908c5bf0dea19fc91e51f986160cfa8fbc7310ea535f65d1921f1b1e35f43c9887f1b22486c58691f723f248446b581670e6249742cf8d530b6e14d46c645e58b8e1792908d2111745497e1cd839d0da6196c3a952119b22487c6c791f90af2484492f8781232d497e6c8921f1b1e47e42bc92110e621e041d8874f0df631da92ac7c7119a1ec2929c71b0dcd484639583a3077a0efc6658c7704ea0f2417f8385103620843c6878f11e621d43ad875d0d8249528fcd21f1b1e1cc46be8793119e486c5868d910e5648446b585790ad2341c34586f90ea60e8c1de83bf199631dc13a83c905fe0e1440d878d11e647e2908c7310e56059c92e925311e61e3440d91f50e62196433086f90ea60e8c1de83bf199631dc13a9211244d497626d8560a43f35f43c988e124362c346c8872b243e21bc3c688f3240615ac2b78d6b1a0e1cd40b39253090a158a90fc6831b2235f43c988e124362c34395921f0ae60ed439f87430d7615ac2b7925d1ad6341c92dc4db246b1cd42428564a43f487c479878d103636446be879311c247dc6c8872b249231dc341873924be0ed41dc873f19961af413a83c90709487e6c8872b1afa1e4c470924918ee47dc91a921f07720f24665521f9b22486c586925b23ee1ce492f4d7d9b2221b44778d7d23ee487a92fcd8f0efe0ed48cc521f9b22486c5868d8f24b61cac697869f0eba1d5c1e186c124ba1dfc1e483cd1d6a332c6098311243d49760ab81671ad615ac2a8525b8ae6494c6b5856b1a5e4966395869f08fa1d5c360854ea4a715cc395859f1aa634bc386925aa3ef160c6974d7d903236443958d7d07460ef41df8ccb18ee09d41e492269afb364439888ef114e486c58692531ad6059c6be87530da247dc2b985609afb496468386850e621cac32c865b0d0e47ec6be8ccb0b7e34bc13a869f08ee19428fbc72b1b1a1c148fb525b8d3e1d5a92cc7310d1612143a986d10ac9494e3988d9124a6341c92bc68b24014956323854ea4a715e4477886d0e5615a423c854f0d8247de8fb8756a437486c6c6525191f61024418c7911061493e902887ea49b1d0c3218384a497171c21885eca4931bcc34183b70e7d491e39b924586220e62921c72b248548e639592390f262384914881b0f1a23cc921c75b0eba1adc31d873ea4530e1c35e9228a48323cc91dc8e5103548e6395881911de0e1c361875aa46b1cac8fc522785fe0e1290dd2271b1e1cc46c89235199648e490d83c307ae304c18882830731486e91a8ccb2472489c6c78731247631dc18586fb2486196c1cc839f24364902921d239244e363c39887810e9949060b88d6aa47f16fc91ec2110bad48ee6c885870e0a1cac3ad88ef0f2620a40f68371080e0ec45d15239a44e0ef46c75235a44e363c6c887050b0e1cac1ea875b11de1e4c414923507460efc63b923783da0dc420352359b22161c382872b07aa1d6c479878d103648d491b8157071209d45d15237a44e363c91b8781209948de39881591ad61be43a9865923e948d69138d8f24660e9463b52338df648b6398922ca4631cc4917c6f9245b1e043a752279b221c142c3872b0dd6489c2b5856f1ad6341c39a848509b615940ab817119960f543ad88ef11e61e4c3c688e1103648a41d78ba2a45714cc0f485bca4530e24321873ea44f364438285870e56489c470879311de0f3c3ad52278dd63644395873d0d062e8a912c46d0c6d488e395886d10de1e4c3c688e111e61cf431d8756a43f0a0c1d0521ba436341c911921f1b22161c382872b07861d6c477879311c206243c083ef0e6e48946c786f90d161d2a912d2031745488e2b58d8f24431cc437c868b0f021d2a90fcd910b0e1c1439583c30eb623cc3c6886f10360f6c66581590aa6154432786c90719486e6c885870e0a1cac1e1875b11e61e34437856908f2154c0ac8ccb07b6364438283c31826486c5d1521d86220e7a90dc72b0eb623cc3c6886f08f21a1490d86c50a9d486e39586a104e21d6490cc65111e6485e47288a8a42b1bac340873ea42715ac2a9521187861cc41df8c77079236448f685a31aa63634907c5350e12483637783710e45482e39681590711482616d86a1079a10143ac92079052481647888eea4071a0c1da8742a4031be43a951ff90da1e4c43f85baa3fb05c48fdc5650dca0e7a8fcc75d23ef1a7c69751f589b615928f9c56523e3139c2748030a3df172435382410c0d47b638a8776a3d715f423b843d096d18c603d808105f518be31780850c61) (ReplayFast.packedGroup 6 0x11d424a8c4325ca10c4258521da43a4c6c350872b0e6e4b6c640931f0f1a22a49b3531f879a1a84395817526c14b6e96d921d02ae0f3435081750e56221c3ae52db879a1a843958175263e19c49b28c810ada310c3448b4718e61bc43ae88ef0f26238496d5365a63e0f34350872b02ea4d9445493698f1a4d86479875ca63f1cdc98f920119014c7e991921d8e6e4c7c64092010e6e196c90e531fa6d24d8498f536f876a4db616d8408a6d711b40435369a6c231a49b48c81168e1a0c9808c52a6d305d41e686a10e561d74479878d11524d84634873726cf48049b2c6710d161a1c6218b4718e611e413885bf0ca14d8e3a18681188612148fa53619352269497dc73723e60e7c8fd831706324bea9afc755245f0ef439b922ea4af0ef439b92568f9b23743e6529ba53601a28f9c7370cda0a1c14491f28b1b1cac2c6535d84ce18da9adc8a911ca215240bc87d102d4d662678506a6af1c543b753558e6e0f8c3ba53538f261fca9a8c6d907314d3e3498756a69b22b4328534b89b6157a9a4c7130edd4d1e394870d0eb54be639b86e5062e0c6497c8566a68b1cdc2b086e507414d0e3c688e2a58f0c4496352d58e5a11e434092d4a6831e4c470873ea6231a0c1da93110b194cfe141866ea6774bdc3375333886212aa996c16525454c9636986e509e54bb639b828307c61aa41cc86d90eed4b4e4148408a4bf23c4436458d82ea4b4c2c650e98e5a154c2a8864725d916360ba875d0eae0f0c1e7870d1572163462f47538e561d721c8d3250e6e0ef41c88c6902e215842b186d10cb21d4a1c8d325077a4cb40ba872d2666310c23c933d21d20e442a9815724bd0e46996839126762ae299ec3bd0e6e1d3e37c874ea1d34ccc62184790e5a4c941de932d07222ae40ba8737134a4cec2a981570df21d4c8ca865b0d0e0e7c5a38317044e43a414891450f020f8c179533b82ea4ce6436879310fe4cde0f685baa66b0f6c5e153338e6e4c941de9256a6631a7c3ae532da64a1cdc1de932d02e231a42b4925718854cb69928737265a0e7c36986e50ea615843458c69265f15a4621532d8cb6480292fc73724bd4c9639b8c81265a4c8c992532d8f0605d48f3532b83da2ae2994c7290d060ed416d874308124c9e47188e510554c962b5931d0ac631a298fc56b18d13d8e0608f62910f1ca447788f30f261e34470886f263d1e3e3c78886a64715ac98d531f8aa6154432086bb0e794c762b5856f18d21214621439187224bbe0b292d787ba1cdc97752b58df213ca956c73706224ad21c8c16507224a8e39b831107ba0e6a1c8d2a30722320c1418bc30cb605d41e691b10efa1d1c96b52a38cc61cdc1f291eca5431a0c9888756a437137426f803085ef1cdc1f2877682eb05d414482870cda15cc39b89a9134a0bdc634817123e10bde17b85791905163618892e085ef05d4331873707be15cc8f642f385ee01f417941758e6e4a8c641932318be163498e8c6902ea0c5c629859715720f94956458da4364c8c62f92a3190615cc39b931f18d2163455c83e50eee1b64950531f8ae61cdc992921b2546320c2b987370dae4c7a90dd32318be4a8c64185730e6e198462985890b2e31a455c817307ca486c1d053238ae61cdc98e8c6909c24c8c330932582e2159a991d2a319061c4c2b98737263d4c7698e8ab926431644629531f87be1dda961d2c30e854c7618892a319061cdc1f292a0a5c31c6c098836aa5474b8439b831107424a8c55c8593263705c463452a38e6e4b84951452f91661ac2294c52f0dae14a298cd2c5262f1cac38586990eb117de2e085f6a62b0b8c35852e1a5c24c4e2cd8c52a6234b143a1417598a61224245866d0e6e26a44d2817500620c641d085830b0a320c1f28ab8a61f0f8c3b8530d87d21dc2985c26104b6179a984c5c90b9a090a983d2190ead4c163c988a70ca121d63c78874a5af1cdc96b53038d0215b4980c58f0e564bfc39e88e10f2621b44779258a5ff163c23e869f0e561adc35d8757098e153a97ec8e510dd4bee24592f882eb029c0ba92f9891200c297bc487090600c2263c4c710dd4bd618c8030a5e70b9c35752f1a58223d2977c31107414bb63608756a5d7172c2e68030a5cb1a2c3448c8125ca31ca974c4e10b3e159a969c72b0eae1d7438583cd25a631e2973c70d0b2a1d5a427c8bb109d4b96378873ea5c7238c47288b4a5c30f7455c52dfa40a22ca96ec4d90a594b6e1da873ea5b311e439592d4a5af0ef43a952d591e61e3443788ef0f2623842b6873d0d76153a969c24117854b4634992cf8e561d62966c2e70d614b2e188873707ba0a0c95052c98b8e1bdc34385e6a58f1c6c0988364a58b4a7447752c3876a2d1a402c6e50a611e463c88804a583235444d52bf84f20aca95ec27105ba0aca90bd2170ca14aee21e85f6a573056481d52b7917622b295ac3dd07314ace321864f0d620a9c25d52b18c9e12ea957c4e10e36167c0988530a55b05cc1d052ab99061d5e3958756a5531be43a552a78a9e127c43688f110954a960aa837ca5470c4495048a190822282950c16507414a7e436929d91e22382400c8bb10014a6e458879aa5330c54373810f06c94a5e207844aa52b010404e84a301750d0601f825b03fa089219bc3370da60d02949c4e10ac1016e02f805b011a02b2948c30b0731)) (q (ReplayFast.packedGroup 6 0x31cc2df8c7b0e5e19c49728c8321da314c34a9306a1db11142b9849119021a2c6218479168e09d43438c730b7e31ec39786710caa194c304860b18f21c44300843518a6216e34a865126b612da425c88910b511162488c810d16310c23c8b4704ea1a1c63985bf18f61cbc0ba86710cae194c425860b18f2111462f92e519061c443b744458922320463d868718e6212c3058c790c121a2c0ba86570caa194c4d293490e2e320c30186010682111c2228c530866163c8dc85d121d9212e2488c810d16310c23c8b4704ea1a1c63985bf18f61cbc0ba86710cae194c4258c5f2692320c34993078ca2229c47888b30d59212e2488c810d16310c23c8b4704ea1a1c63985bf18f61cbc33892e51096320a972c6930b161c3498352b781f6021a922c833104512462488b4691df11bc294489d91762272425c1750cae194c9ab4491892223c447083af0e5e19c498e92e50ade310a3c6c651256e207a248c275075e1cbc3fe881911de1244634884b19061e3455c83d5070a1b0c989875a8f1b1ff42488c691096320c47792450b3e4cd43c68c5ea48b124463481670cb2195c9b4484b90964d9455c484b84ea05d432b86530e2a1dc41e183e91786314c3aec6a301820b6c15a4491903209d41d781750cae194c3ae8ab9241612441e18c830e2a1dc23aec86d0e5e1d7464193231037168c62f8c530ad611f498a475d84ea1cbc99a88a70ce21d74621868918e616fc92286508ebb4c0c629417582ea31ea248c3d5241505d60ba8c830eba12442bc8c688ebb05d464186930b1a30c4395881b07921d7240dc17519061634618872b0ce223bc47888e11036310c34592e5168e0ebc640481b91ee22ec456817519061a4c2488c690b1a30c4395867108f24b64640868718e62d1c2df82750ca112460ba8c830b1a30c4338849110361a1c345874918e631ec6218b470b7e1a4c13a937111e2212c4598c4318f6314c23b849f0d620a54260918aa6e31cac45386511d2f11dc629481b99022d1c0ba8c830b1a30c4248931d11c223c432c8657075e09d426d8e971036317c90983d51572167c2af521391de20643acc72b0eb21b0c1c24e9782ea4cd4641481b91c223c4477817519061e362c68c310e561c341e487588923136c63d86570cb215940ab855f0ae605d4641858d18621cac33886930ef21a1c3458c7318862d1c2df827502ce2ae41ea875d11de23dc47988f11176239444688b3115a206c358865107120e3424882910d7a175a0bac6590cae05d46188e9718d21e34640868b0e922d1c1d384db0abe1dac2d084c115720f1c8c0478d82ea30c439786710cb6194c9b8876b18a61e342b78c430d122d1c6398c7b075e1a5497288e9117622e435886ad05b20b743058bc3242631e23c6ce9718d24dc42b9817518624d9455c878d26394dc674b8c690cb2195c9a5536989b6159a9b3d25d11c14d962d09322a6571abc16c82cea647195c32983eb23d94c7639786710e860ebc5a35315899e15d42a752c38e5e05642bd85529d2f3a5c3c1817518621a2c3a48c7b168e0e9c173918b222e47f607d84cb23eb021417d4e978ad615a4640868b18851e4e1e3920a82eb196c32c87930aba3204634856b0cb615746348c5308fa19643c98c810e520e443b581750ce247d474b8552a3eb196432d879319021ca42ae8c6902ea19c432b8157073a0e8c3a188e111c623c4472886d1102153c2dd84cf18be168c9954e9790da23c496147938aba31a4396858d19060e440ba8737077a1e4c3458c4308f215a499e876b073a055c0b2855326722ae23c9c3bd0b1a320c1c88737267a1dac3b3866f0dc60e622aec79319020e444d489a51d2e15741de92fa9d2f1e4c8fe8c8090a7239444047938e6e4d9474b93150cb21e4c99191f48f27163464183910ce2194c39485a1157205d463d879318861a2463986f10e7a1e36471878d11024cda3c9c58d19060e442ce8c5f18a6168455c817508ee4d9c3c98853096e47ac21a8c790e224c729b3c72925872384961531d8c02182435688b30f26214c25d80c123de2f0a74bc58d19060e442ce8c5f18a61cdc4d485c90b961b8c63c8451087a3a5c3b583a126463a4a98ad3650b1a320c1c8859d18be314c2d08ab902ea1cdc4d489a525ea2f0c060931d0cde1a9463d8c790cea10f425e88530f2622cc98a531d8e520e4462981751352269423a931d0aba121497d8c4307461a043a1936309754bd639b83e30d524bd29b2cc530d2a31ea97ac66f0aba122c24492f507414d8e47092bb91e2214a454c5c125751636629869f115221bc3c688f30b194c4638586990ead484e12082cea1d303b406948a98e564c441d1921321d24d8c6348175248a153c35d88a919021d04470879311de496462952f5862e4bd29b1c8a919021cac39b93350b1a23bc3c988e126c54d8633286e10ac94cd634f8c52a1d343a463488a919021cdc26d931d0ac94c7e21e85f2a1d322a42b58c80910f221c8745311a622484e0ab88a919021cac0ba817118d24914909531b884e00c2922c47d18a522a61de88a917860a0c39b924511524cd2988c8a917860a0c39b83db073947f61de873723f94b6e318921d84d20df2454c72b02ea1a841e69369243a0e8c350872b0fea22a447183bd19022d1c138868305b64c4414e873f01561ae4378865118e6) (q (ReplayFast.packedGroup 6 0x10fa3adc72b0eb517d62e085f48feb23943fa484d91ca2132444c8e5111d1e7e478879e90bf23c444b484591e2217a3eac8f10fa9004e4588012907722c441d47ed91621fb23f0c8b10fc11e9e45887a6901322c440447b391621eca41cc8b110891e2646687889067233441c47eb919a1faa3e3c8cd0f8d1eee46687ba902b20cc40a47fb90661fea432c88910c91f6644487d8917322ec9a648a5917622e2448c8d511a5204646a881090f723544484827904e21ea41fc827107d21f641388a49093209c424480b90fa202a3f7c87d0fdd1f8e43e87e28f0f237c3c3483791be20da3e7c8df0f9d1e1646e87848fcf23743f346cb91961b2a457c8c90d9522ae46386ca8f3f23043654651915e19423cec8ab0ca101a63cf80688f2f1e7403447958f2e01a23c5c79500d1004e3c580128f131e2400947878f0e004a9e3c59307aa05641c386c90e560e2432786c30c921d7c437c8f311ca21bc2ab53318e564cc21c2c72f07090e36397838c870f1cbc1c3438b8e5e0e2a39ec7290e791d1639487448e871ca43a152158e5248523afc72b0ebd154e39685528aaf1cb42ab454f8e5a153a2a8c72d0aa1155639685548bab16fc2ea45d78b7e175a9dcc04d277143a602690e8a553014c95453558d524d529a4c73326914a3e027928e8e9f1cc43a7530b8b8e4c2a94bc053252d4b9e34f92e6a5d31cd497452938e6a4a4a948c73725214a2612d928884870144121444d80a61132228c05308a1112e029844a8893014c224444f80a6113a3b9c7330ee51dc639987708eeb1ccc3ba476f8e661dba3bbc7330eed47b639991ec844700fc11145638e6a158a2b0c7350ac10e8639b83a08acf1cd42b3455f8e6a157a2b2c7350ac94d2e39a934a840b173410244178b96105a06ac04d01a9036602680d88c0f17243034133809e04ca06bc04d01ad034602680d081a7013406940bb807a02ea2f3c5c70bcd17ae2e385ea8c0b172430246038b92180a300c5c90c01088601f8220845300fc1144225807e0892113c03f044d10ce020843287331cdc1cc439b8e6e0e6a1cec73707390e7e39b839ea4931ca492445e98b8e17a22f6c5c70bd91d4639887508e9b1cc43a6474b8e621d2a9d7c729275d4d8639a9360a6130144984535ba6b61942770c29505223b823c2c78500254f16051866e822f01a408b87b90f2d4f0e9e182e305ce2cd29e1cc1b05b62eb29e0c44d0b96105437353bf8dce04549de44e389c6139401853bd8cce199405492eaa6cb4d941b153bb830e060c04c80baa773028c06953b785060f6c16953b5809a014416853b38cfe084414d53b186220f7497053af8e5a1cac6bd53ad80a614a29d5c477097545f68be840321854ea6385870d1aad43f67b282ab21f94e9e26c84f4a6a7160c2bc8d26a0d3136c3734f9ba0d23e6c190908ea6831ca49a048e387a64d4a429c85311c54d4e35092138e52484a40cd35310314e96378867b0e7f1ca439f5319879e4c629d1c8130ff322ec3fc53a180ea01cc0fb529da40e101a3a0c7290e81489e13c9226a4271cfc94e921290b322ec42c539f8b161d5a9a0d34110314e76476883108094c6639493190e7d4e561089394a7370bfc1945399807e0c2c1dc833ea72f0ca4449c8931176204a9cac6f50b7e19fc16d82710762175414d9393912223543fb53919002207a787cf3706423c3a3fec8f10ff94e3e1238e50a6ef01a49bb80b2a71b4974414538b808213da9c4c4db09ed226e44d88d510ad4e1e039807705e14e1645d88929b77398c72182931b754e0e34c85f28f3323343cc8068a703224446a88e6a6ff053404342bd857a090a3e1c8dd0f854d460a893509187239446186caa60315ac980537d8a0228023cdc79b00d14dee155850112f51ee646f87b8a6f301a405693778f461e5a9bac0ff024934862ba85770af23482694cd171a9215f46944d178afe160c68b536987924da29b9c04f00a20daa9b8c6f5118b235446286ca901f239440747ad91ba1eb29b4c3c518411e8e46f87a2a6cb07641b3535782a64d4607b8086a67b053c1b3533581f2021a98ec7a311be1f123cdc79b023222c43de47df919a1f7a989ca4f14a2021a987c0ef010d4c1e9038404a5cb055404352ab84ea0ebc1c452018e62480240dc3891036155a954c4e1082a11228dcc36b06c6042c0a6813289f3093c10944f189e21b4427c50ed882a103c2774e9781f207dc436c0830991218618c831725ed208e39986a9261d206e411883310ed124639987110d4a1dc2222c73525510e4639892a882eb05d42228c3107224cf46404391892231a42b58c7b10c22d1c1d1849118d21cb42228c310b1a320c1c881750ce21d0c47088f110da206c55c82e703da452486088ad8c62229e07b81f690c31114618858d190605d432d86570ca60f7c42dd3510ee1157646a886089231114618865b0ab911162488c810d16310c74b844518d2196432b885b0ae64d2a42dc491190231ec3438c7318a61a5433885bf168e09d43978651114e23c445986ad0c1631e430488ad117623dc32a865310b610d430087030e224aaa222cc5321da317c2228573092232043458c4308f22d1c13a868718e616fc63d872f0ce21954329869510b6194421a88a711e222cc35686090c1631e438b8600a1db1244640868b188611e45a382750d0e) (ReplayFast.packedGroup 6 0xd5c373551b8f4a02b2a8cc0ad29760462a8bc1010231545646587c52a271ee408c550981165422a88c7a30f5d543e08d94c30249543604580c6aa130314a8487aeaa1704140af81250f8e1f42a84c7a3015d541e04680ad02be1f343d05505812e03a40694759a40a49743ac5503905620a491d92050eb1540639794ff1172207c47b8758a9ff1afc36394fda59e53ee9208384a9f31c0419d833f04ca088aa7bc0f724dd53d60c9813929c204143d887c7024953ce0fc82170462173c2f78634a6d701049b554f198660e9c5a44b5d87620e945ae54ef812e02eaa6cc8910e414bc697894d8a9db1c2429a85750a0953ae1da8b50a9d31e7c46754e78d860e12a72c1050245538e07080df20fd538604980c4a9bf1c6430354dd83f208c2a6dc26905e153661d48b5aa5e30ed41d38cd891931c2c98b92f11191535e13c82b4a4c7118493154d5912223d2a69c1f9042553461da83a907662ce2936c3d104f206d49368388a99f493c2dd54cd886a1432a65c6830e85532639b831124a552d618894b4a98f03ac7ae54c58236530e3dc87c49e73067c79c54c190220caaa44c283291152fe129929aa97b0f8c14188230db20e82a4fc31107be527ca5054bb8f4e1ef2a5cc2ff074a0e1aa5bc07b05f152d61ed8283074152c694d94b0a9671c143ad546787c6519aa58c86b0a7952be120836aa8db0564a3654ad8d021d0aa55c10b026552a636086470a9d4ca61e59328a94f0f2c1389474a94b05641e39202a94709e43c9546d87520f1ca3654a18e2a0f7c3b8549f8cc60e82901c3a92405527618886e6a9371c04373546984221bd42ea43d787ae51a2a4cc3ad119951a635087528e9b1bec3a6485ba8d2216c3a648d38e2a1aa446954978626090aa3dd47b0715525637f86e6a927038c059549182b20e2aa47c211065152063409480a91b19ec3418b9aa9171aa41f18776a9130ee4948547d877251f2a43d0a5072640f2a42c479258551fe379868328fd520e341873ca9031a0c5b5547f876e1d12a3ec30b073551ee3278552a5431a8c95054798e0213d2a3bc6090c0551d606086a3056951ce06086a3275551c637593d8a8df11f406086a3097551b69358386a8d718242f3485b8ca6196c42d54698d9a1b4c3b886630731519e354828310b5519603f8432a8c701fc0fb54618e0213caa2fc64f0aad517626c84f2a8b74a7c2a951c7a05a14048e35459884e13baa2bc78f11b1515603d84caa8a70c2c19d54518e261ddaa27c59b079e4cc2a26c7b90f29512e0b892faa89305c491a5447874e09d41c4544591222072a21c17b23ed510627b8153287f11ac2a1543d86161b9aa1dc371065550e633d86f10e79028605080d8a86f12149a554358e221a943b754338d060ed439f5431a446153c32086470e7a4b143ab542f879e1d6aa16c5350b7150ae902854f0c8e1d5aa14d3850ba5509e30484350c015096299871ea847136c2775421a58a1cfaa0fc1ff0441507607782d2a837103c224541989b6505e21884f6a82b15bc9ec9383a70623aaa09c56f23a94c6e186931b09ed50469b38386a81f1a94388846508e61802a06c6a50e22181c30082610c71502e20c93a6819b0a1406682d2a813042c94744239066108aa03d2fd0a9d501620e883f00d1500e37685d2a80347ac38f885f90be233a457c875115d4fae34393ea81a3027c06853ffa68623427b6c0c11ed94ff60aa8542a7f709b431953f98dda183439053f784da18da9fac89110e1227e1dc839e913311f42678899113e4bf442588650aae12fc0cf850ca7e714142ae8870a7e30a0c1cc53ef85fe0e1a9f6c09f01b14af634492bca7d71bdc2f253338d124cca9f4c09f21d14f9e04f80d2a7cb19643a553e3890a157a9f0c68707214f7e2b4847911754f763549348a7b715a49a853d98ade4f5e340873ca5b31a2496c53d58d160e429e9d29f0e814dd637586810ada4dd494f873ca7a303bc06b53cf90b221ca9e6c18d0b754f2e3458750a793144c2a153838f1e16da9bbc68b0e954dd6267856d26a311e42a7534d9e820654792531f83da16e298ac26304514c361358632a5eb11f42a752d98dfa4af621885e4a56714d438f438d84f20e32955c26b0c6d4a9e07680d6a54309c445c5263881e1132930c03526ed496614192f490371cbc40d524d8d464aca914c72d254d489e39492a0a4131ca492651b9a6e646e28f8c73523e118fe31f9262a4071ca491451fb8e5648228f5c70f263d216e399885a91e319d496c48e580a6498246fc73723f523762c7925891ab1a6c8f548d38e664c32466c72f244d232e0239374919317049c142bd80a20af2463c26926a1230639792aa91771cb498a44f9807213e2458c7292405225e34b92bc911f03cc17d43898e5e0e222e9c5bf0ba517ce2e085f2842b00e410a42178072085a109c0390425108601d8420883b00ec20e441f8076107a058c035016102b601a80ac815f00d405740b3806a02ca093c047024d049602381248257011c0954129808e04a2091c0470245046e01b811a8187011406140c7808a031a062c0450189032e02280ca81930114064422f809208ba118c049046108b6024822c846b012411a411f806e047a211c03b0845086601c821884670124119411d806e047208cc0370231110602584408887012c221443f8096)))) (q (q (ReplayFast.packedGroup 6 0x15e38080491e9a012c7b78dd51ba6149402b814d029e54747ad8f790bfa1c747c040578a4a015c38080491e9a012c7b7804f1baa0d7c1ab834f27823d6c2fe8f810e3a150c7bc452580ae1c040248f4d00963dbc0278dd506b20d7c1ab8f6527820904248852480af012c7b784671f0211947bc831b00923d34001805500ae3c4c08d87bf102e0d3ca9c8f5a948f1c742e88a4690d720ec435498980923d340258f6f0bfa09047c0871d0a4b29cc1e689888a43148429286e6aa3b020c226841506be5472b05d28f2a3958260fe8220a9db133ca7656078de61bc45df4399862e0a1c1cc56058bda099c2f255958dda5652b01c0f1095d5806027804d03cd57fe0b992f902e657f41d052f98dca4be2afec66d050e0a248f855fb899e155aafcc3df23d957de136815106f9561eac388ceabeb172438b949a8e9b0eec3a6549b89b2526aaf9c70d099e50c2af8c55710ea23e497355efa8421d5aaf4c4cf2bd150c62b59430a3d717048f555ed829604caaf5c6e50ab647cc1d055e98ad64a7e39e929f25e9579ea1992e325e55796384856b0a6a1cf49ff871eabc71c54a4e53cd88fa1a5433a856b0e7a23a447088eb10b2497c3c784bb279a154aaf0c59d0eed577e83f95dda13a0fdc84654018d2a17043089400abb723a445286aca5f3159c24592f8a73f1c349cf55d98c321c7aaebd2c52661527639b949cabab23d4448871ea4971bf492555998cfe0dc41089598aba7182c34892f2900f095c07280ad05de1e8c40355d1ab261c7aae7c71f10be17caae6c57b263d572e96786490709572639095c7912222daae2c2e705354e6e1b8939aab871c5c30052f38cf24bcaae0c495053922ae45c88aaab7f535496755bd86e20bfc46188d10e4156ee1338228ab731a4c1e49500ab6f23dc42c84b6ab6b15ac97a95b390ea23ac3a155b1a71a1012ad7c7330e2a56b618486e6ab5709d41c255a98c120b6435755a78c124b62ad2c7190dcd55f634987050c3255f496755a3890a12242195589ab1223daad0c1570ae648e2acfc4750abd222644488b4ab3b536447a559b8c3256662ea95930e414af621892bd09e213dc239959789b2150aacac6190ba5564e44488d0a85350a446b559182a6563e07c81f6ab1b481496748f18d2615e44788756ab17136ca305589914a1abaac3d2050ead561637983ad0e7d560e0b9925aa5bf4b7c3ab558182e2496aabfc4e1246955f696f86acaaf70fac0995579856208b2086c10f021a1b9aabbc6a7059d55d60a7851b026512ce07f811a895b12cc32c84acaae7115420681192aa61072117c5f1045d55c601380baaadf21243f8556d81c600d402380ff0f35557632d866d095d45f623884ca9e1311cc31b46ff8dfe17b2405c6a50eed1dd63cb880b05dd02c63ba80b1218607b4784914b05c60b9c1fd91b111a645f2784cf09010a01fc46982f89e1302c48ec80b11e12452ca98c0fb09913c263ba80b1218607c40f682e305ce3c223edd5310fb51eae20e883f0f552c9e31b8a9d8102150a058c0b12aba0b8c46987150ee60fac593858515393c262648f0909812a76593857d153955ae38a83eb0ee555a689884b51ea9559e07d84caaacb01ec2a1556181ea1322aaed5612ab952de04094b6aac7048c007822caac3234c179555d8eea556684485b122912c9e5f48581153523be2bb950a8eeb2c9c3ba95592ab91dd6aae8b270162054caa6807f010a07dc3ba82f922760b8c477955f89b6059c2b0555d964e4762aadc6cd0dae13ca3bac6a907da1dd2aacd1cf0b5e4752aabc6530cc212baaaac1a30a8e541aaa9c83f0f8155360a98542aa93050ca8b4b27964e2fae38a8772964f0fac74b48ef91de15d42be8bea91df2fdc2bb8be881631c4c3b980b1164e3a5c07c81c10992118c4774b278162553417382e326921984389877327ba47640f48b272a9215dc53d8b2b03764ba2aa7d25d2a1b20a420340b18162553417382e30e261dcc9ee90b903da45f61f58a7a8163553417382ed05c61c4c3b993dd0982123c8be90c32a9e132407780f51e823b6c04580b10f421eb406185852a19553e861847108c611bc8628527217a14a4270834b21261c74602857717e154a60429528a2fb553420181ed09820b9c17682e30e261dcc78484c908c611bc294834b22fa16cc8ba4f0981ea554caa7808b1e11554e0778f7f0b623df2aa7c0f5091e030c3d787a301663c2678485b11e0d5536389877327ba13ecaa984c12a9a123c8a5954f228611bc26480db01f203bc07a90891eaa3ba40f681ef011602bc3d287a10f8e1eb406284b52262146c094900aaaa74f74179913aaaa311643cc554f8a6616cc8448e9701f2070426484630a51553607d84c92a97021417c5549831216148618e9723b1551e33a86f307661cfa402c71b0262201497055458e321a9c1208602aa87102c3579541914a20baa9fc6fb23ed0da61288039008e04ec94d436186d21b641b0553d84da54ee2398638aa731c741bb553783f2017402f87ef102e1f8c11883770c1a085aa9ac4eb09da1b9aa99c029017554c63f3822ea9df03a4a77552f81ea1294261552d8f761ec2a95c1110dcd54a603e84c8aa4f03fc08c55258bc218e2a91c06500c2019c10987e30f7e1ea4a90c11b001202b2a8cc06500c2002c0079518aa3f0d441a386e6aa3b) (ReplayFast.packedGroup 6 0x374a84422f849a08ba9fcc70727f151ce2c29472adf71c44b7d553f877e54fab37c1532cdd54961339524ab2b19ccaca51eb8d3647aab87c2630445520633a9480a91b19d4a4648cb826e232a15ec25d05795c36134888e80af011402b4e5181d23942405c71110155c2e3459200a52f118494b5289807e4a22b84c3a505c65c127acc193032e3d62b83c3df248d5b6e18796daa7371bbc9cd5705878a56c4b21546f8b2251bab81c1f503e6021ab80d25d07095bfe2428562adfb18ec32194fcadf7168c40552e584d24b92a99d53308655be613182faadef098c11056f584d618e2435c13d081a140420f886b0a795bce37e85eaadaf0e94b6b56f188c6113ab77c1cb27cd5bb6ab88222add71c5c302421583f20852b74c00d018d0b2e14282cb27895b9e07781d327cd548ea8c9522adcb0c8408f56e389325422b70d40d0c5d5b7e0c6962eacbf0194030965ea4cf09ac93356dd814e029433756af81ea5abab6dc30d00615b6604e80baadaf0bfcb21961506555b5634084790ada126a99ac14b266950f639b943cada71aa41f68770ada30ecc1b893a527fe4fe20b4c16d02d24baab67c47709355b3617394332d974b8c358556585c61aba16ac07f2ac90b3616a866305990ad634b82b4ad931aa43528becad8f0f74a3e56c58b821a4498249898d0e2622b61c8fb0ea55b062b1856509c216b2b5fc31127e15af6270859d0abd5aee37595eead73194c3bb56b78aca06f42af56b58b421dcab13c0ff2c4d549e09b9526a51f4a3c28f86e68a47148c09956b38f465a52b58c08100fa07daa89d513087d5abe25280baaa27544c421552b8f6258ba089c1132a555aae04596aaad5b18bc925c68924955aae06e80aead5307e411654f5881a115420e48ef8126037c09c818b11de53d2b53c465010d5a96025879aac97054cb2555a58056090c18a95a48bf717ec31b48698a7a544c43456a388c61122b50c1552ce15a7e0aa969d88e6150ab4dc0eb01a5177e38085dead331b341a8833aa92b0c24a4a569781fe04dc27d9514ad2b0234057569384da021ab48c4db0ac95a3e0a980eb03ed5a360a981f6ac4f04dcb13568b88de1322a55c1b729555a2607581b927cd5a1e0de81f6ad0b022c06e80c4ad07054c07c818903ed5a06237967f81de1322b3ec10d026559ee1aa835d0dcd589e08c87b70f86589ab3cc465089159de1a6967586861b9a93bc26724ed59ce26d8560927b24fc49e8086ace309b41be566f88de150aaa8c04b2aa1596e00a801d010d1eae0e7965a8023004400484990f5602bab36c499015d59ae03d807f2b2d59a6086963aaccf11bcb32c0f90985598e2088432acc3012c2069404acbf019c1499519042a1f7c3f087a50f7a02b40048118acbb04fca8b409d81360274337565b8a2e593ab2cc79900060462b2bc2b10185595612d9608aca7067ca70479b806e1e6ab28c1d101a1593e0a794aaac9b1364298564b807a03c4043564981f60beab23c46f0995591641b8842ac870e941e288ccac831bac39f563f879209d43ac42bb85760b0c337563d820255ca436c1cf29550a8603d886c85330a6432182a0aa4b11b4a9245df8bbe0d02b1dc14f0a2e04cab1cc039027a011c22f94be8a3f147c0878132ac6f054ca31d4632a9958d612381f9042d58ce13682650bcd506e230941aa4cf03ec9335631857e090c01380d4ac5f024c0614e67813e4baa18ec31d1c66399c1918de0ac5b037c6e5562ba40a1d6ab14c1372c4f03fc091538f825a4ef2717ce2f271e3902a69c32329a558963de8118ac47038cb10c08d015954860708dca9bcb071c16b431daa42379418e8ddaaa430c7c1908e369c5f094c1268e2e9cc31e643ca87a50f725482728c09701a939167228e6104923942722c257049a3912a9cc4652a71587e3e48124ac3b22e440f838aac3701f403d837cac33020c042837caafb19ccabe561798e2183463b4a478b8e17345235615a4ba2032b09c139024958463b58780ac1f171c2e68267044958362ba84cf0aa154e62e485cb0a261132a97c36d080954767208df1064239c27c0c5a31ef311bc7b7d56509913da60ab923b29713d1e234952e9cdf23cc91d83869c4f389c73784031cbd375607a84c29ba71f9c3c54a4784ca08924d3c1d705ad26762e385c90106020431949898dee47da2ffc16f02d600c22fed38d081114963498705259d14862bf8ca680af011c02b8f248473194c32d82d280af374c6ea80491e9a012c7b785210bfe26742fe80570a4a26247bc8357047254d4b0485ea931301247a6834f1eb614841ac8f6509222622292c05700923d341a78f5b00963dbc29085fd1f020d047a38525134e3de2292c0491e9a015c1a08f471ba637540258f6f0a4217fc2fe8f8106ae14924cec04b1ede01247a685210bfa3e042ff80571baa374c36986fd069e0d047ad8f47134e3de4292d5350a4a3da2290c05700923d340258f6f009e37546e9835f06ae0d3c7ad899d0a3614847bc86fd068254747a389a71f0126767ad80491e9a012c7b792631ed2291c37e83411e8e54747c085258ba214944ce551d84c25472523c04b1ede498c7ad80491e9a37549e0808508ca119c7bc96091f023da47a385eb148d54762338634934f1c744d3852586423c4a02bc0491e9a012c7b78dd51ba61c0402b83570a41)) (q (ReplayFast.packedGroup 6 0x60b635495e0b0574974b8955e18e265782c14c3cd3049529e16d94a6a47b0f9c91e54998d025262365c72b0d95609e1de932ca59b19e4966562bac56233ac12c6a1259d139e9b084e70ac95cde1f39736a3f70ec48fd5823903a608a365c6450d962314922982391ea572a322c64d0c8960861dc96be83c307940f0809f01a9607e34183b528415b1e0b296c6b03b0974178581b8b8211f4bcd58198e661aa499f581782e251f2c0ac5a13001552e03f954aad6b1c541f596b4b027168c3b9581182ca169ac07c6fb26ed60360b891f2b01716749a4580987d6601e38a8770aee716841f281732ee560161e3838485ef1c4c2d182f6af4b1684274c1672dfd139e27384e92f4a19bac01c30b07724fc240dc47d02b20f1c2c8881ab0030fac8f657ff87d6168c8f657fd83ba1dac0ef54c581fe04dca62576baed6102abfdcb9b0c1a2e8abfcc2db2e09225e2028897105d5fde1de96beafcb0dc4bf253f187c64fc2bfac30906f60ceabf9c6a50c015da6171976890a32144b6757f1878a0e941b8954f2c855f7e38986a92fbd5fbe4528884ae971a4430887072e955fb61e288b5116622fc91d87fd10625ecabf5c6870bd95fa617197e8ae130dc4b8457df8b465f7abf4c6970d615f9e020803f0bd95f961d8959aaf9f0f94be757e38e26149abf0c6a92fbf0fb43bb57dd87d604c42d181e4afb70f1c1e28aa6afb3121425757d782e20a0c44f57898d0650cc16d82712f1223a2beac5c10d3611f445c44e5825e139408a57d380261ef2be8c14d24395f3e0b2947caf9b2dc416d8be6af974974be357c9adb61b9abe3c64d0d8e0e123d4c3770f5202babe2c7850f4156a6090822b06d508f611e95a8af875e8488557c1807a060244fc30b113d4b5e0b992d68f53205c3d457bf87c20e72bdec47711715eee35188b8af73081c14d57b78c125512bdac05100a6181a3f6c22d0fda1f22bd9c2e30d2e5e7ca6b818d08115dde3489776af631f3c0ae57af951a0b6c55057ad97820b6c5a257ab97220b6c6015475879651d2bd0d7a122415ea61fb840321415316a628122af4f184438387208bd31a242f457838b825e0ab97c3132e5d5e96142828100615e8e1f394aeaf430fe4841579f878a09e41c4579d89c21b9abcdc69b26095e6601784292e855e5e18a8030a73709d41d2829b27464e6aba5d74b25e55e5638c8604af271a543565791874a4e6ab9ed5452e7a47babc7c68b2a7d5e361a482d2a1330ff42019098af17020c0408638af131fe414e559b8cf2084430c959b0baa1b0c9cb57878ce618643565785ab2a222644486acab630e9cad89712a8ef097c16648978d2e2004452889728ee4bcabc1c70f118951de11594768567207c92e880110520acc202822b06da0d8abc0c6a50e22180abbfc2e708110816140823d04095df635483e923d9403e01681769feb044c0bb4f5981e602ea79ec68511711236208848c9e6f3cf47fa81ad217d3c6e78d908f1fd606b479b4f1b9eb2403c0cd8f1aaef71a543585779916a11f490b57778c221ababbac3e305060e72bb9c3a10cc619b43bb86d70acd5dc625184a90cdd5dbe45286b0ab3719ccacd576d8ca61984255576b9062236abb4c6970d5d5afe1ed96beaebf2c741b88abcaeb35d7cbac8baeaecf014c2238030aecb19842b35763a5120b3c16b82632e91574e339860b2ba62224a345761829e04caabbc2412aed5d7e17382db183952be38c94aeaebb18446c1575b809e01340f25345a68a19b42b1575985c62cdababc2cf21d20b5abaac6370bcd5d36b2a974c8bcb581431b85e4aea75d0c042846d2ea54c2e9858242aea708842f3485f82ca0e722fac7070d2218442fa885f0e415d4633c829c913312b4257804125ed17de34d843d113217daba7d30b2e9b179c91285ecae97571c38f574981da0beaba3d5f90cc64bba97cd5fd25f20e82ba2c2070bd55d0e2f6960504414d1e1e78599268d5d0614183e10741501e9cf84cf0b16501c479573fa60a22cab9ec26d08ce18e2b9dd0db052e3beab9cc14d02655cde12087192a8a0d8c304836d0e4156a635382cf2b52180ab9ac6090d5d4a461419290ae670b8cac457318c325592b97c28104760812954d54523de119c95492830ac95cb633d86f10ba9559634b9564ae57122c018572989ce12242af545b88f215b4a2d9438ae4f1864b92d59d0a495876397961cae4709b431c55898d2619cc29286192b115c861d282112e2658549cd571d874a19ccb8e88192e255c7e1d882db04e24ecaa50d4a10cc65c1ab8ec21104ea5712995c6a72a8a0904304932aae0323843249700ae37164c0ac87530eb6192432386c110355c668f795452e2f119c22455c9ab921abab8ad3b30ff71fec4765421a8424b3aa4cd58526ce5262b89c2ff075656aaa79c24729e521a60a18868acc31154b3055b58aee56d2a00c70f2801566637a9598a57b1bf495e48998b2222629e0c053278148a623c9228ae0b0e94b82486b88ae21aab71c0dd2dc55b3633a96ccaacb19d4ab2563f874e58faad2d3092b495aee38296ba8a4315e4290556d827255b2784c26d1e112c9e2398b26a79b16149e654ff88d2130a322c64529fd4bc639c92f0a8331bf4a0c56e582825b9299ac04f266952562e394948bf709842fd54d3848e534ab18c0ed2c615c4609f8118aa13) (q (ReplayFast.packedGroup 6 0x32acaaf85a119a24b9c47b88a516ae641e9748ccab0e714d490652e985ce62e2913c57f0e1a4d3a4e1d227191a4f546659873199a1e0464e869525d22f44655857d0e1214d442292bb24be489c0c489c713861cb426794ed08fa4d6421d855709760414049978f31e230b42e283010dde1e7ac39cbd1195661ccc82c535199961ce64688cf17a232ac6658ccd0e12576466092d9164e63b2913cccf320a61cc6688bd119561c342bf8ccb16ae1a4c1da9226b20b15bc2b58c8d196e640e0b3925ab0e7333cc39985987d66162c39cccd0dd62f4465587090a6a61cc2b985a1193a32dcb96887110ea497c44888eb10fe1c8c3a083ff0b7163f647498f9914a5fa2c39c56f0ad64ba46465595a8662d5a974d7a5196d1d5e382875697a32f446688ccd25d2333c64e98f909f606242c187050eae23d44489853196e136437c9595191a5e3c61686ef06e21c8cbd8c53309e556562c187050eae23cc97e847d11f21e3c47b88590ad24eacc47988b0aa612dc26a84d70a72024c22197b110854ba69748ccca8731cf433a8ccaa5d32f4466898f9193a160c382875711e64d0c47a88910dd64ba464684d92b2a167c65b856b2872640aacac6eb31fa19ecc8152e9a5d22f4466852e9993a4c0cc298cb6a4570b8c2044bd187d63274665922b191a130433b84770b461c4c64e87770cc25f7c5e898f92fd222cc9749873196d4ba695d872d0aee469474f84bb055e4c12915d22b0cf22d5a915c5a30e2632743bb86612fbe2f44c7c959525d232dc23e85772fd222cc45e92bb0f1e12ec25b80bd086a13640f1922b2fc5640629985bcab2b5f7c5e88c9d199a055caca9901199d5656c2d8cb708fa15dcbf488b7116a21ec44892fd0aae133435d86c10df25654c81d8a3198164062d18ccd31f21bacc7e88e9114a1ab4c7fc6090c324b6466058fd8e7a15aca1b8cb6b1f71aec39e58f999961a4c34b8cd12fbe2f42ab1c7c70fd6558ac7bc08b018563d62358041009a03b49725429a7f21834a14580d87f6458208bc1430202045a457c72d27be133c45748dfb01a237ac79c535282963c600987d302b95efe14181652f7d63be380833ea8a70db4a29587da8fe0edc108987d11cd514e1dc870128a55cb6267858925e94e06b969381287163b621884f0b1d7081c30492c8b1d313c426e8432b1cf03fc3cd58e588f222e2c71d2c92caa180a9ffd3ff2749633e1df874eae370f54b8d47db848e1f6ac2ec67f30b961c62e39870b0371cb4c0d58378e6260dabccc6892f315cce1e69732abe715e4af958878e1a621ac09c713302551a633f946891bf0ef40b8839f0da6633c46f531b8da64c6ac70c07d0c71637e23c8569093d625e306989727f14e5e33f946904224e5aac9c67f0c1a51a4ac993f8b1bb04fc3cd58db87465c2ac6cc65326915fce38897f28c9b21c443b88c5248a19341c558d78c22183463858d5a5fa22ea284c04b008e1422c69c6872fcd1bee37d83bf30693d8e2c28f62b1a320641c248518d0a11dc42858cf8cb247dac66c8a52f25632e33998c98c325764c63d5c72f25631634886aca6b711dc9ad58c38d4a180cbf9822b086a0adc25e88039096200ac58c0933161630620c860927d562fe3c093e0aa1f03fca8758bda47662ee13c8384b17319dcbbd57878d2a5e1aa08c3a928221d02c5bd34b0cb24802c4bd593312d62d61d28328b167103c2194de583923792c58c19f2a1562be36293dab15b1aec9ed58ab8cee1ac2c54c67716dd629e2c185bab14b15ac2b78b64b1471bf496c84310c125096a1284eeaf7b1a04bde58a18cc212c2c4fc72f0d4209e445c589d8e5e09d433c88b8ab2b5654aec84190a6613baaecc6ed2bb1626e4489822b13311ac27b58978dda19f42ea5895a5fa154ac49c2d52529624629a85b6ae374f1c920971ab11f15e49ed588d8c2247aa3edc1f90fb6085ac45c5830b6d622634f858f0ebd4f962b085630da24f92c43c69f0b2a1d7ac42c6930d3e2b9a20bc4e325ee105c0185883816e121c25758818cd60b4ac25d84b30155086b7e9420ab871a9cae1587f870a4d9c3a257858c325e12c3ec81106510e76bb3860685ef0e7433182f6b0f3194cc3c587b8cea1cf2c3cd557096261de23484c8a9835304473542788ee1ab4a1384b6847b0a0411e587584f26182ae8c6192ba2565242dc3bd10b5217e1de885e9e7b11dc79e587382ce60ea9cfc705269d131e263939eb0e317243178eb6a7274e4c9d9586f85fe0cb2c36c893065961ae34591f6a9fb0f4c350827929f961a605e82d6911b49744465867abc21984b5e5865850a0b5ac31d23b2e256186351847726095eee23e97ba885308ec1b14417aece10a420b572bae525cac2af55cba40a4974ae5585f8d3e166c3ab579b8b825e6ac2ec60d28d1238e1d782750d06238ac2dc4852d79616638a983eaeab0884ba99754ac630974b1858578e361384098859f0a5561562ce977caf2f0c4cbcb585382ce610ac28c3c92471613eb5e8661301561368c9919b0e3a455ac25c661307561260b99842b08f1c4c3735845ac7e1fcac21c59f252547ee1b8870523f554063429500b08348ecbe39216b07f1e0c3b9583d900251d2c1dc4e10b3a159ac1cc03f067d540634f84772a0160de37d95acb06b47dc32c96bcb0670c4cba158318b425df2c17c6fb2b5d) (ReplayFast.packedGroup 6 0x4b14cb159698b463564b968d36b07b0f246cb56e991a6306240dc0690f3221243d896e9088106d61e38591036a11f413c81591036155c200983d10e5659e1d7827507a61a8490959658d8a4bd2ca5c56d27ad3db660c8d37162a4fb42cb8f6caf6321d44758877248a652ccb183a3248e5ec2cb1d9630e85652e13782831756334c34183af32955916b228442b2c71a0c5d55961b2c20f3460c5961879e4b2c58a595fa66234dacaec5830b0e2ba2cadc8113045656635e873e91531c3c45457c98e021cd4332848b2f91655e9b087350ac21594244848b0b5a5e5c38a86e6b127624c0c054df8d4a08fca6f5887ae264904c435955878a449abe5c72f0e7e23a447097cb320d4d069a0838ab2a717242e38634b2a31c04a7dc3bf2459484e90999510d7a53eaca8d2cf0d6e484aca7c4910485653633a873eb2971d1435e838ab29321d447c8877248a646a209c6070c06104cb8b59478d0e1e0a4e4c6fd0b8e1c54399865b050a486cad786e713925d0aca2c26704450c5e18b82870741563632d9200a6df1a849b7932710521adcac65943a02e064c7af48a98d3622a2a35c74928d61abaca0c09900615e7639a979cb27f0e9c1c2593d913612fac9dc6c90d821aec1d4970187925bf4a1097010e7d64e6380803f067933369448607199a180ac9bc2e714f55506aa08408b26b1eec3c48055023564ce2d18783286964c638398caa8db0564a365765aeca1ddaa48c15929221b242a8592f875e23049b393a4a6b70f442c281ed03691f5e2df867d26b64eaa1c6c6c90aad06d60ac847d036a1f5c97e923b0aae1b241c655cf8e1210f434d95cea64f50cc993936eb25b4284860876b217d64ae47093a4a5671c24959592987465afac3ac72f30e9649e89685d12199607607682bf303964961d48388b247182421a97f291cb615c957846511c9573e30695ce9933160c64c59218d261c1447488e711c2229444892050d5e1c841fb852499832294660591f853e039414d57378dd21b4cb9b542ba4be50aac8ec705273e5354aec542f8e0a50bac8dc3c929cd646635083cd0ea5645e2c383d6b2274b143a955a984e2485aa73c7530eb61924a73450dab521432c87c5a12fc1641e13c97baa8db1544364946cb20301fc04181f6b1ff23dc1eb47a981c607bc3d454f38fde1f8ca7958c58b1e4cc2bdcc60b161d5ec61d48cd2ab3b1a4c3a9559bb1fa4f5aacac60b318950e633983a931fa4e92668ccd10eed4ca60f69328a47f60542d0976499a3059cbb24ccf87525e7c9b39640999b119c133863899970ea43a04cc187fa1aba65bc58715f132aea5b88a68bfb511c1d382db0bf932760ab9202991b1c14ace939e985b1a5434b8bf496af23a44529564959306647be49c588ca11324e1c1ed0b0a16ea172cccb196e136c17286e91386333c3788cc109ee2d5c2188683076a32342b794390e85270e1728ccb196e136c4e2853313863234bc798f3185a10c437a8cc0938b1ba491f49c3993a27145ab89c3159207b4bd849c59386271456442e593862b2417289c58b0a3272172c2e51956333c4e28c8d16ae1be44e18ac903da332c65b84db193a5654c8084f2939310acbcb49c58df21c0c6658cb709b61cd44e289c924b605ac0b798f325d6109cc874cab85ca332c65b959b191a50dc66687050e1233442ce8caaab370b94340856f27b223b441894390e721c0c4e18ac903da1c046168ccd07660dc4382840719a20f0cbdc983e85cb270c56481ed05ca3234c7f86fd0df23304667867d0ade32742c2959aa873332ca1c8cb6b1ff0b946468ccb196e136c2798b5713862b240f68533193a1614bd8c5bd2b2b22144529906a47f332c65b89c789b613ca44ac1ed0b790b964e18ac903da332c65b94370ae60b942188cc1138e5ec4aca8ccf2f1e30b45ab867f247e16f43c78894ab2b10c466089c9199632dc92d89c5085a10640b5816f25d650dc26d873531fe30b4ac5931b251a565433d88e9270a175c10393fd067963fe21898ff19815ec66658cb709b65ec2c7fc67b07664e9447493853225271e2b989c3159207b46658cb70e021be46168ccd199e0dc41d9867b253a590466888e70b3a2244c398caa85cb332c65b94370ae6270c56481ed09b6271c5ab98f3199e0ed4a1988e711d623b440888910f1e20c4c7f86fd0e0233046168ccd2b3208441b8920d0c3e18842058329065e14ec17283030f3563fec8084eeb1e71be427b57b98df2333c66686e9199632dc2b9859d31e632aaacfc41909dd50e6475878f11d2213c26d84f309ee14cc20c85b7093615ccacf4ccb999650e46468b570ad2270c564857b03da0b9c2dd8885114a62e464e559b8de2645439e4ff5adba3fd2a1cd4390ad6333cbc78c2d16ae3334b8583a3199619e4acd529d879e4a74a59559b8dde0dc44e18ac903da0b9cc7f959b0816550c660882f0c92492c3fc97b8a873270c56481ed28725c2cbc783a3185a2d5c6658ccd05ce19e4c7f83712a861a5464e543993862b240f6857b199e50e4c8ac8eb0f1e16eac89d23f16ad644607b82fab21f5e5c373590da976549ac85c09f02ed50e6a1c86eb199964262cd9330a47f1064218923f19815a4e2389692b20b3dfc0c9902e97a30dc43778720938732744e18bd1195615f4c848cb727be15a492f887f320a16dac84c9c317a2))))) (q (q (q (ReplayFast.packedGroup 6 0x633447b49c1938214cc66889e119820b944e8993113a933464e089d50ae614ccc8e89d099831a9438897b4993b064c8594c7b8dd619d4349870518f632741f883f32b91327663d86eb0cea1a4c38285252e4a330447b4c7b8cea1bacc90964098330b8caa097e897571a0cad44b15807e49da42ecee31dee0d24775400f8236003c10b47918afe15e46a245638ac61e4442e4a61809e014c2984a5d9422283c018485d94ba21742c18ae694bb161c42ecb190b0a34ea3c8c85d0ac615cc0c48a5d07ba1e4252ec85d02e615cc52e96012bfe160c5074a5d87ba21762b18cd70b06327a3ecc71b06261b9a2b1c56307d621741ef85638fb2297453081710ac5298653085850afa2bc2530cae70b02346a52ec7d910bb2b2c2c28c9e8fb315cc26d8cd10ae61f5c3898cad0afa327a3ebc1732ee61b6437297648f23335c58c8a6914ce57fa3aec4810aad1a7620083fb23090ade02996a6802300446b982b719a612f4ac08d0a897b0adc66980111ae6298452e88df091e36543c18790856f12f415b8d97002235ccc298b150b0e0f54caf875d002235cc15b8d971b2a1de434e8b150b0e0f54caf88f324764d0c3c88c9d24b51e4668584c128251a7625e801130a635ca25ec69d1b2a12f43aec75d056e365c1df8bab243231ea3aec6f9056e48b234ec4bd11e64d0c34e83af17551a760088d7332c64e942b78d852832342a25ec2b71b2e35649738d36856f1a7415b8783097a055c0088d7314c229743ae85a109b61be4cab475d897a055c00896731ae51a7625e8157002235cc2ce92928ac760ec33095e0897b1a7460c80111ae612f42b985a1162a0f4469b80c10ac64fb415b876b1b8a156c3ae8782897b158c0088d7302ce1e446ac8d37097a363421e85630d3a00446b98f6d2e52114225ec69d1832202c1e184bd162a07b42fe8baa897b12f42b14791802235cc2b1869d056e1e443b481671a6e306458a93ed07a23d8a3c8c0111ae6138469b85630d3a306415b9815162a4fb43c185850182373c3aec1ed305e51fc93645638eba1e440088d730ac613023c8c0111ae6416469b85850afa2c546ac84e1247d158e24285628ebb1a7460c82b7002235cc2d0876b162a34dc1e880c11e564f44827469d856e00446b9869d0eba16843b58b150f22496c2604791878e413a3aec0111ae634dc3ae8563090a1e422b1c0110ac635ca3c8c4c120b11d762be85851ab25f7c58a469d802235cc34e859d1ab20adc3b58d37097a2c542c28bab078e07b4a2383a7103e208492e889d0fb220a40d9840702420db41b0822b048222a46c6469d9a6e12f458a8585056e00446b9943709821e0c0f6934b0df242d432c9442897b00440b38d72856f5ba415b881f10024ca458a83d104f234dc3ae8baa856f4ca458a83d104f20a8c39780111ae612f46c687110d4a50d4c0585731a6e1a8c060946d1a16130423b87d72756630c6c2885510ba18ac3c882b70456181c224802901b2372490b8685175512f69b29329162a00446b98d3704f2030434e85c10e5e356421e84bd10aa51b46858477242e19c434084451b2951b69948b1507a209e40088d7324b64f540ab99251b2912f62c284bca6cb0044c278d72a6530044b5a8d72a57b08acc344a5f829a21b2008cbab14be334c0088d970af24af41e4995ea57b297c66980111b2e4ca490c995118f54866479923b232b0f24b894a5f8022365c9949961077a26246c2867f14be306435082710df24ca44c48d850b7e00446cb85790e5a61ac68584792432657a52fd7f726510046994801119a61e761de92010567196cb834011a6521be45d58275074e004460c82f3078a0b6c3ce8c7b2c862064bfc925d1b0a0db4414868708121c540f481ed162a0facbe18d370ad21a8c68582b3086260ca3ced3292f1e0efc6858569222d004699480111b0a1a1ca9f85c70d521be41bf946d0e62151438a83e90f3a2c547fa815903da0f1c82890370ad2342c95e843102a613c23ced77d0e2a168c3ce85691a165e6492584312e325954ba185e5062658649b2479daefa34dc2d18d5932d221cc92f8859113a21fc3ce8d0b2f324b64b8c860923d636323cecd371ab223542db8d8d0a6615468f7832da1da5c62008c6a9265252445d583a70df251b42e7801118f65e3c1df953f1a16196c2b491950ed65d8c184833e802319fc2df83a704ea1cb452f82ff0dea00443c99713162a5df42d18d591a6e133c23e832d0fee1e749d9869b07ee3634bdb9396865b1bd443d978328d25edc6c6401184221bd417f867f074e09d440f881d10424e143fc881110ea51a42eb991f053e62d4196825908ba0dbc3cd810109ae00442a854919756633c9f08c7b1b0a5ba440cd64310325c7aa3fc3a518f54ca6994946d8aee34da994cbab292231ec6ca856b076e51fc470925f0f065ec4a3697cf162a4ca4b7457cfb2d20f945f5546d9b2a1e0c2b58cd3078251b48cc996916295ec66cb996b32c20f2466954919b2a15ac5d5949119a65ec4c0197cf18324ca458a57b18ad6365ccb083b532d552465d58d9532da60f46ca8bab32da0f0c1d782750ad665bc58a83d102b2306493597b1292165be6ca8bab32da0f0c1d782750d0615accb188e124be65a44058d8d303634dacb6c3af04ea15accb188e124be49741c286c925ea34dacb5cd9732be) (ReplayFast.packedGroup 6 0x12bc31980f1148e37fa18ece6b1d46171c2e48e9b0e3a34c4acf8d2a818f1b842e385cb0d9e11a407c8433091e031ca8481891b65031e9b080451b72116418e8da901c2095c06387b5029606dcac747b5a6c2367c6ce8633826e639a063c0e108d24d840208da1018e367cb2987b10f762672063cda10126095c070845901f2011405e804f266a052c9de80fd1b3a1e6c0a08dab24fa09946d38da5055607e4063822f073f1fbc3da431da6c236e42348041063a3684049839f0c66017406287b10f7626746cf804f118e36ac0a08d9c8c674d846da80f9008218cc15193d11b4e17c41588daf273a36841cf8093017a1b5437086e30db617243678d9f1a2e36dc0e4892b277d345e2a385032a150c769b086d50cba1994370831d2d6e06dc0de81bb1b6e1ddc68b4633a6c202f40208da1073e024c06587b10f7626746cf804f277a03f408c8d9c873f03e40d2819f1b5e4e746cf431d81f237e2064c46d01920374070839f26c253046d440c98b8e172c2368433091e0c743d287b12d560e7c07c9361298236a431980c9031237e637086cf1b6707dc6c5c15309e518ce15182ab1b16369a18ec5c70b9611b4219848f063a0624a848632933b549c6ce431d8f76171c2e6899d0012022c049839f26c236840bd8d9d1dc60474ca2831c933b26742e385cb08da10cc24780c70f5e1e8c0578633873e4d843dd85c708da172431993fb04ce36ac6d296e51b390e7e6d986670dc6171c2e686cf02f237e40bf9945073e0cfc73e8deb2f6238ea4cec5c70b9611b421982a31b16267472682ab1cb609ac3328655095e03c41784e1b81f249ba4cec0f9133a07da70cc5c70b92172c712846926c210cc6d1848f006a022c06e80af0f4a1e843d680c7054638746c58e1905564c3470d4e1d8f76011471584591bb2549c6fb8e211c3a050412c87989c430d3c70c82b1069638823a2c3af0e895ec61918c2518aa0ebc59e4e858dc2171c2e586cf1d0a10cabc4c5170b4d4d862e385cb08d24d8268bc33b0daa1b842e492970a62348468b54ab829652aab5ac04f02165ad2bb9c6e10d9e13cabb2c4b51d215d8ea8880acaebb04140925741b14a2dbab74c5f105c95ad62e685cb007a6502984c25d057e4c22b53c08d01ca02b2aa8c2572aa1594604580acabff0b04b2855e18f725972ae6c1012b993b8e1368ee2abb706fc0fb40d183960342aeac049049a1e52ae6c13f023556a6125822ca62f058c9755251a4a24c5aacfc60d0c160042668c58319a11abe35792e332995506c9c89aea89b047c02584592899536e13a987ea9b33a4475185f11c9905a633386e302d153260e2926e911b51a44469712a98309acca9549586e25c1231ac5c70b9209b42368634a9231c1cb6853d184ba4c229d8c2d107dd4e760a58a46a6c312942194eb7876a5e2271fc5c90b96146c2264e3d8d0215bc3a14e37a73a4e920b4c169073d38ce2b48d7a9c2f15ac2b78cfe8bff17342e585fe9c1303a40434df98caa1b3c0bf91f69b17098498445d3ab3e174a19dc33b0f0261c42e48d8a8bff17fc9b04d938dc21b3c27b4d8b9b1618643058d929b17171c2e4975d1b151d362e385cd2e1d0cee6fc8c7f0676335c2e38d870b92364432a80110c1a4f443c0874c9bf30cec66b8df90efe0c6c2e38d870b9a2ebc11383b104220ef471b4df9a6ca3ada523c1c103ed0cee19d8a4706364ec42e38d870cca1b842e68baf044e08447198e371c7a51fc70b817b1bb615947048d770a8e056471f8b192c4e070c6fc547f84ea0bfc20183f931a24eca19dcc7f067651fc75b83bf0efd3ade2e38d870b923adc6c8547f98fe291c36786e3067a171c2e6994486771b3c52386e3067551b617f86f504ea08449d993a30651510e37086cf1d0b11ac2794e4180125c42523c5c71b0e17246c88e850c5e004430685c71b0e510c5238c7f1c8208445d75443877e4f463bd98709d0b4ec42e38d870b923644008860d0c5e3a129d8c3a7175d399e0858e669d6f00443068eb6a6cb171c2e4862ea653171c9944ee388e2654a144cee305114ca626c86fd29914c3e07b94daa58f11bc9875293a9b2239a836d06d1db60a4c84452778d065902929c5832621486617191269edb3db48a450ffa276439c1498f029edb46bc1fd90c09ec7168cba34ef789b21be4a644ee380ea4ec41ee92c704be5b1c1be4dc585b60b9c4c24d9789b24ad2144d3b107ba4b1c12f871b06224dcc09896c702ca5864b0d974107425c0c14480d503b93656a6087449b1b0ea43a14d85af2e494a6b9c6810dd61844aed93d69ab33ddc25a91c29a1746fc87f85f10c6e475a4c8c06d00e2150c4c88053009e13646854d3789c2342e38d853099a715f421e91be93bb1c4c2708a6093a31c4c26c8a60932326444dc49c1a5fa4d0c9ed86bb3295264603680710a86145428789d51382274437586ef13ba2644398949493a301b4038854313aa27042b9853313a22774a0a89b525b2182466989e10e0a57543ab4cd38c122754660859d0b460b944de89150e0e15ac38f94572b99274603680710a862754035806f19a6278466085a305ca18dc4e884c9122a07dc30881ed216d334e4e085c700da01c42a186fd0e624a3434389d50ae6008403785330e0a1d5c47a88910e3e18249649201066608823abc69f0ead334633d93110c16)) (q (ReplayFast.packedGroup 6 0xdac1f385918b22164c2cd8a048b23247c2c7892488c3014c02785730b22165c51d8d3714590af607782bc867f1184c5942bd88c61312117c3cf078e2f62112c61918f507ae206843e822b017409140c98fda048a063cd93018e045406486db26c208ba064c0c703d604fc01b81151b265dcc742846b03d201043328655019212bc4cf87c5044a4d9475682bd1c4e05544ce85431c9e13ecaea88cb08b2380471f8e92857b08946c99773018e3a1424781eb019236d419f8e1100820af4700804f0f56399c755819b1b990af611293651d5a0af40648db503d6031cab6819708b218d215ecd93022a089472f86551d0a199406484af0d9e1e847718eac844b031c06481eb027e04542e385cd0b6218d415e82450d9e199c3d287bb023e549c18d822526ca38bca8e834f1c091b3e122825704a636ca31ac0c903d6364cbb98e85091e031c31a833f1b6e54e46d84635818e364c064899f0f8a19547428665095e07ac24785c90d9e18d407f952703261ef4b0987a709f65aac9318db08c6b364cbb9846b0c6a3a5471f8e028c6b54e46fe87ab1c190af606385b11b265dcc064899f1d0a07ac09f8037091e012c21a879508b218d419f86670f4a1eeca9393651c263ac43d582bc8ccf031c6c98e85091e07ac32a8665095e18d419f85b12d564d947098dd12dce3ac231ac5c70b9218bc6dc40c9818e07ac08a8d932ee611ac9b086351c7e5ad47488e0f009659743de80c91cb518d66c993611d3a364c9b08a470f7a031c08a97730b62396c6ff8ea1008e54e474880c98192031c0f5813f006e364c31a8ea30cce37da523c1eb2a4e37fa4cfcd9303d6031c3dc965d1d0a123c4c19527133e4d8470796b51bfd267ebb980c71b6a36846cf85b10f5636da4c1c7a30f72369a3d0c2451b265dcc235825532a639c2333c1152ee6364c32e86670b9217341228e45148e5e3412146d58f765962117c115018e039c72d41ebaee607ac0638ded2a7216c46f741eb9bce37ac06381151bbe07ac6f88ee3080637820f5cd932ee64d846ce8035018e012c08a8ddf01ce3a14247846b0082095c22c86d51bc205544ce822f1bba03bc6de96ab05561e943d087990f5a07acc7b46d5822a377c20180c6845f116408a8d932ee6377c12b93611b3a031c02580e71d0a123c0f4804102aa08bc6de804d258e09946ed829324c2060409c8e671bad08be6c9977308d60554020927d1bba17c46ce81151bbe3a14247865d0cce172405e96ab05560b443d289830fd6021c117826503f2376a367d7731b26172436a92970d9e383236acdc72a72373a367c5c9252e5b9c74a433f81c65974a5d9694822b19546c997731d0a199408a84af01f611ac26441159b264d846f580c71b264d8408a962d027e0cfc0be85cd0b8e5c3cbb9846b1d3a38ec6e58e0f0b620114750953929823a44751825308b2369208ac0c7027e0cfc0be80f31b264d84bb9846b00821b84371804d012e4c2497580fd022a053c71f80870daa3a44122826b1bb21e6c22c8ea2867f03cc2e685c72e1e364c9b0977308d601046df8dc131ea4b94029804f018e04fc36786e3067e17247488e3b1cfa372c6ff83230326543c4cf843d133137060638d9326c237026fbc459253537660f880c69b8339ac1ff8e7c9b7f364c9b08dea9b67171c2e682231c6136be92a96289b5703b4aff4da9ad661e526d3ce41015d3696080879a9b1709b49b5499d8cba199c2e485cd04be090c93e834901f6507236dc0e701c636a236ac04b009239222e5c6ed285103262018e6a818f364c6d280c72ee603ac0a980c903ed0af670284591bf9032602080eb08d63a1433286550192132425740c79b4a031c6c982bd0dc21b3c6c542bd8b9636f40fb8189057a013cb138dbe857b172c0fb80410daa1b8437186db0d9e0af44ce817f271e4efa4cec18526c2372a2e5c5c70b9601fc4ce4da59b26031c6e08e251b4711a4b3f4a47809a010433285c70caa172c235815508663824257499d8866199432a80f92c0503262e685cb009a025c064474da52e14c2064c0310dc21b8c0df81b90229031e6c980c70e9a03223dac6732f091d366c9874d0dc21b3c27985c9252e5d9475080410cca171c32a85cb08d610cc25781790dc21b8c33285650f6a045432a84af01e217342e5988300625a3436a86e303924dca463c1372a1d0af615e81f68f6b070cbc4474d9b2611a418ec0f9099103262e492971c4612d47128e290b8e172c2348433091e4d846d196ab0f4a1eec37086cf1bb213cc0c095270f5637da063cd930b92031c06492971c4503266c985c70b96032423493610866123c18e8db12a12062407c874d1bfa052c0fb474dad561e943dd95271bcd0c76234936101f202f4020831d00a61b5437086e30db61b3c2798e3f277d0c760298df9057b058498b40c99b26172494b8e90818f364c70c80c9018e3a8c22c84350cba02f433385c91bd60af4745831d0e9a536472682d705622fb23a6c34f1bfe06acb13431d9d1639ac18e83f71cb50c767358deb1d461b8c2e385c90d9e1d3471d833d0642313c626860d18a50af66f586e30b921734367831d057a53643da8e6b0e9a38ec19e8321189d1ed62e48a0d0082510c463431d9d46011405e8e5b2a42095c18e8633069637fa18ecea304ae19942e386550b960c7423581530866) (q (ReplayFast.packedGroup 6 0x17ac338973492630bfca7e44f58d9e266a24ac475007a01042588931092a124c27a4931877e264a491c9230c6a238c02d898d077e248e02d898500b625bc471898d0db625fc49182111281248e02d807300ee0be402d88e3131a250402d893d12fa00fc1738931219215a44ba45e9807e01042f448e38e721d54039807911c6123c26587792825238e498804109e214cc471892313e61bf438289e93196278a471c0110dd6238c9ec88e1240a296c50749ff8a6648324f6c70d0afe57ba471c95d00b600fc4f68701130a27bc9258a410de2238c4e691f906160e8cc9c82db079a1e824fdc3af242527b602d803f130a27bc4d0827124960ecc92482db2e2a29024e0c7012731265e9a7894da58a61ea48dc4b52a11240692e92050b0e0f54a7347a186da38da2b6c03f00821a242f644f5808244aa230c69325e50a3e0238632811f4bf49ed40758de24f6202dc56d12620a3c3d0870500b601d4304808f14b6278a03ac93100b60a3c3d0856d0e0a01d4039807700f21184aa289ed0c1a023c988405b9472016a20dc36d18f5016e14787a100b6183430489fb0c1a18242b6947111c2481452d890084e7296c962947080b7016c2b687a10e0a0a3c0478a5b1406253449e8a170ade13d49c087010422265a047c6ed008223d44488d9d0e3d016e23c828f0cfa1e842df856d0e560a8c01985790ad2246c4e085330a6a14e429d89ff0d3e1d5c47b88f311f2213c42c88b925fa1e3c90f96cf096e12ec047988f0aa6629c071841b00965b7c26b87b10f5e1e243cc87a304e6016a4ffc041142e27fc37c93a6938315b43d08579123615a44db8a39142d26dec45924f0ead246e147856d0af2516c0ab89c111a21e8438286ed0ad24b549889223260611e450589b712365514b9b860909e926de96194b5136d1e862b6875514721df44988a3914d627cc2b7803f21d60a3c4b182110f42269225ec6c1269d0a3e51e89310ada1d543958073007a00fc0208079140e29144f986db0dfa17b43bc8671097a132c1478962940f281c37e8922851f1a4c78190e7236e3a9c3568493051e5cfa27ac70500821baca3888e711c2224492f871f256614cc27a84cd09b61364c478a1e940f24c42b689e91472292ca3888e1240a296c5034a718af24e7a51ec609008200fcb798a45126227a451e8a39149528f6a3888e1240a01d4039807700f211842b693112a8a28f252dc5830ead27eeaa28a56935f160c34f95ee9203551450547a18e02248a2b6c03f00ee01e44808a7114ce37342b689fb2496293c31c86ed0f4228e453b89230e0226bc3bc8fd521de0c8c1909293274928e603a804100f21be46df456d920229c42b686db149e1bb45338a392fca25aa51cc901135e1b3c2b647a1920229c4383954514b515b648080410f4226bc380856d271228e22b6c7a11202299c5388a770dd6373403a807300ee01e423c856d3296239c470889124be372c36084610a9d372e4d7870100821c7c390853306da13d437295408f4324045338a7114ee1bac6e6807500e601dc03c87a1147211e42b6994b11ce2384448925f1b961bf42308a4f0c72153caa286c12da2296a6e6c07500e600fc020807700f2182430c96f32625372e4808a710dd601d4039804100ee01e4230854f099a1b04a1247a192021e826e3c4991e0136fe2788db3ab2e13da491c075008201e4491938a8f431e8453b493d89b60104c7947a1920229c4a3888eb0f1e01d4039804100ee01e43d0893d30a636fa3d0c56f0f4201042db8d9d8a6613c2498c073007a010403c84c90959249e2df9370920301d402080791202248e26c8dbe921b14d4384872292034e2c6e88dcd1b9636cc03a804100f21ba438086fd1b8e24c4491891b121a249c6ce856b0cf64a7c364890106e261f26e8c04109e201d403c98550a85373602086f927121be40208dcd1b42373e26c84f69b9b01d402080791b8d372e6d98075008201e449b8dc7afbe36fa6e0d1ff27bd36fe2a184f09b7b19d43a14db9834e067c7fb4db79e7e068c78b4db39b665df26dac6e509ed36ce0c4804109e24e846d9807500f2150c0c48017002a16740bb97c09b671aa403a8073002e0054020807905060f8c2788db3291658ec2a184d901a613dc16986d30e0248741b24db3808236c636686d709ed369e37283649b43169cbbe4d9fa06e3ce47f64d9d8aee16144914d93935e0c24aa04d37937e1b6c4ec4c7b861264e2523c67b0d062562516c6eb2bc928ae34194da9437022c06e976331ed1fb62df93050fe64eca230c461010e286c523857308c2021c00d87ed07ce28ac0988a2d255e112c2e49545133a59c2515ca1b08c2021c2c1857f13fd286e23080870ae65df450d8c7b0afa28aa63dc461010e15ccbbe8a1b0fda15dcc298a38948f15e42c18a02945b1c6c1b283610dca09042258530933f51a41d593928fdb118404385732efa1fb449e85831235267638d870106125e723f6c461010e15ccbbe87a18b0e161450d46db8dee634a367c3bf0c69199e1ea82ff075a508231ac701061260e2230c5732efa18d450e80530ae65df431a805108c224f41f388050afa28b2332c051009e1b9436b836a8c6b15cc31a866507ce58042c18a010b16059c50246658cca24842ca891e8ccb16642cd8a008c6b014c028804f0ae61c6c29886e509c2) (ReplayFast.packedGroup 6 0x115420f485d83864a3a3f6c737061657d2293c71b0a4e14b409885aa8f4310f4a7646ff80fe01f431b46db8e121a5421e86110c6b17cc44d84b68bd30d84a4b83648adb161c0f694cf2b39106e0719694864b053c288854285eb00dc01a8ec2855f19cc384853531910a9638485352bb10a7634a88a510b2509a109c4770d2a12da08dd3df0aea497c43f989081971bd41d58275133e4e5c1fb888c80f3005436f8861267d01de13a83a7300901ce1d3971306e2553a02dc05b214a0fdc849405b88066032020c039297d00fe09e8124807b2084922887511da1554019c6410e85006e15895790016032a00bc015009e4dfa00ac01700e6016c019897307520054184993906da261c01e803f12fe006c71b403f802e00f4039805b006625cc1d48015007e010437f867100361b6c14e9640807b01cc02d803312e601dc00a8a39007e01041e38907007a25fc37f86530f06602201ec0170066016c00a807312e6261c184993906da01dc1e3890712ee0ea4380867b274a239c44893f913021a9493a9815099a56d44be4033806601cc03c8948806701e44b1803d00f223f4019403d802e005401f80410ce21bfc5234033802e1bac1e283a904f201e400a831b007a00cc01f9641199e239c47088ed053a224492e883105c20b7c1c282fd0d860c14183993906da101c390872308be051c94d87970f2a1ef43f187a30236084cb118ec480f3005c1da807300f20a941e289bf274a23a44e988a52e622732152c07905b6005c1da8073002a0a944df841b1c6d0a9603c827105b6005c1da8683053a59049d28a44853b005447088ed24ba20c41c2840505fa0db4c9c4079853a0f1403c429d807e010400a87010bd618242b6827105b6005c1da868300e61ca44e689b30d2e24f4af388b50d724d0c3fa8bab2b821d0a03cc01505b6005c1da868300f20a7439f88ed061220c4a979938853b005c375801080f300fc02080150e0217ac30482db002e0ed403c407780e6005c00a8701053a016c01f8041131e277c1d483c512d60b6c03b8a4f0bd6299c30480798d2e24f4af388b50d7a62f203bc29d00b6263c03989df078a005c1d4801506361e846c940739382005200dc05b1b8a25644ae40179472006c00b805b131a01cc03c8a6309961e0c171913a802f28e400a87010ada005c531401b80b64e1a00bca3900b626341718a391496016c039807700f229ac31c82f90f0618d200aca3900b601cc00a801b007e01dc03c896f01aa268415282f9055e182400b898d14c6285c4fb85e905c6292c4b3860b0422206452b8f4313b25fcc06084491ec624da00bc2a5002e27bc02d89750cea0bd44b74017855e182402d896f0bd2291c00b895d12820bd6c7e9546802f25bc379805b002e26144bb80198d2a5b3200bc729055e18242f48a4712de0edc00b86970de65b3200bc271055e18242f4805b00e601dc17c89a1002a03544b780170032006c01f8a5d14821a8c6e282110fda3d0c23e80c114625e9449642af854a25bc01f82af05ea27bc4ae93952496290217ac2af054a25bc51c803f05ea27dc4b393952496292a17acb572a8d0abe02d896f147226344c289770de61a54af38940854b016c1528977141e1a5c51c8a170d0225bcaa382e32d950a96152805b130a1a544b78a39131a1bccb668940854b0a94039805b00ee0bd403c848f098a005406a896f007a0c9416e82af0526217475f43258d0a09c4039805b00ee0bd4351847700f2123c262896f147200fc72e8fa9218e39641928323242e3cf445a88e90d621cfc53142a594722574152896690bb00f401f8ec91dba3b9c19082ad05562172157ca3914c61a044b786f30e521a8c0398079091e13144d0801500b6035401e803f008238e486e8f451dba030424c892d27ae23a447097bd30ea0abc4e683e521b112e633b82ad055e62e4c3088b2854b19dc0398079091e13144b7803f00821ca437982a50e7e1cf425c849921ba0c8c7df44b9807a00fc76483231db90a9633b86a308ee01cc03c848f098a268400a805b01aa25bc00c807711d2238442c88a50d621ab430489a50972372421a98612fe60a941218f4a934b19dc01f82ad054e0aacc308e4b1d1237a471c8349064239a24d0c29d14ce28e453b805b131e25bcaa388e9114a5594304803f00822684b798a4e93430a7402d898f147229dcaa388e90ff25c7c4b5496f9342016c4b782e300e601dc17c8a3900f213244cdc7832275264e17f96432c2a62d214bd11b1dd20a5c866495980b63714171894092470c441b548e38ee2194c3a548af8dea523a36dc05b04f209d44a046cf8e1222ba31ac619229913d633f87ec892b590cc7c881e853b264c14e84f5092a1b3c4d5449589ea0a744c9892312ba47ec24a89a089eb0a744c986db1246238cb9984f51a6e25648fd8495133513d6491829d2e66264c36d970909e90a764918011079a0a74ace858314250a764c986db148a248c47b87f9053a274c4b1971f134a12561dd8634853b004449182e313261b6c522805b00e601dc17c803f008219cc47b88a52ed2649c479923b0ff216fc13c9643313e269431a896307461d2424a829c93571c1449189cd134224c41d5895c9327238c531892305c6238c53589670e0a238c53189230d425ccc8fd9829149626ac47b8701114a24f601f80412fce)))) (q (q (ReplayFast.packedGroup 6 0x611a17bc16507ca0bda503c2d52c8d280ec89994c84871aa4352824293fb234cca749f7802a11bc95b49f3a69a06ac0cc8ffa93df04ec09149e98aea57a24f2c0373269278e340959a92bb05444ae498381c6260a4f0c3a728fd277e37695ce8bfb0f142fe49dd8e5a641a44dc04b1135046e2b4811a93b30eaca3647458d061d124eac0eb2991104e33084128fb317343ec48e58b3e239249fc6ed127d274e3809272896704dc25944978d52125a0f5c45503d527361da92769383091cb5449bf81be5b7a3aec4d50eb91f5e1f287d6936f1a4c61649b581ba63da272c31509c926ce38097f493571c04a1e49a58e0256ba19cc701067126862ce89dc933f0f44bd949998cc261e24c7c70124e1263617f98b4930f1bb4ae849818e5a5eea4bcc6ef2fc925de33c95c492e75ea4bd049598e0a5c9249fc7052e4d24a623884c8922f00ecb3048958af250c243cc01508e609ac9ab40c5835a04dc07f8503018a587a419c833214a430c0d88f40906720cc8d881991efd20ce0ce819b1ec9199e9a1923b05fe561432183848b231c34b80449786260fac140823b12b20b5a1eac36b06c6043cb9c41fb802a05c4af592f8817f07b40394075877a2622021c043127e164403a8a79136627f424280bf2666294205fc043127e01d453c89b313fa010c03a8a79127e164424296c112da055c0b889e1078e64ba03ac04314ea287449f806b003a01bc0388a690d2a26ac1ea89fd017662fc52886390c32371c3da40438cce1644011807100ea160c02180bf0866136c0fd91d10b5a25dc29989b7126507ee48b8071004610cc2b798f3127502fe3338043125201d42c883d5127624bc668892b017e16b4a1b40bf80a6014403780710c725baa021c0710cce008c0218433135607ec2c8804f092e02fc80f449780e2199c01180430866125c0fd80750b061644029819303564cc447c878f0b7a14cc4bb85ad131e279a05fc54500a6013c8149021081a11543be841d0e7220cc43c85708087199c03a8497112a0f5405f80428c6706640d58ff08087014c0288043009e01bc03886390ef2476c8e19029220611641268632912b0f543bc8fc6892f013403a85831ee616b42c8944f11f21e3c02984e1112907ee03a85830d3e199c395805300a2008c0268071091e11dc21989ab12e64eac7b98f6b1e9637247b3885510b216b424b840d08aa485c47b84fb03f6645c98884432ade08d24b9c04f12e619140f68ff092e726ac247806d00d6064c4bc8973093207dc853497980d6007405d497380da01ac0fb8ed880eb199c2c8802300e2247c504807514320f5421984db31e50f562c884850d165b04bec817d2e1501d64bc88f3268601d44f284db24b6055ca2489b9129e0f54c97466792e62634333891f133225e447993432492253a4bcc58700a6645c9888a0d23de25e2333c9a10b0601b4035898712e616444c6899f134a1bcc4d0869f130227d43828667265226d24d2c981132926864cf89a10b21267e4c68973009a013c2b790231ee2267c48886f327b223849028a5b1265267e036806b134926364b985c70b22267c2b789bf123e160c4c691d0937f25cc4cf89b38ade26ae036806b009a013c8118f71134b07dc64e499f8b22267c4c089e4933f16444cf89a19302245a4cfc5830b2201b403589870b8e267248ac06d00d624524b9c97312fe28642c185c70b2224ec036806b03ee07b485a898d933a16b24b9c973126625cc4c6898914d9263e28091be931b25cc4c68a6d074616441de89d51352160c035806f07aa0bfc99888f324762334b898387070a055c13796c10cc2250c17d93b4931b247c50c858713120e8c50883cf03da567447d883108122616173894e92e71644029804f130a247c50c899913120e8c4c7898d0a6a25cc500498d8e0a26342c3801f003a00840119205273e29724c7c06d00e214cc2a18705265226e4480898d919e48324c2c70514b623d44488985122227fc2c1859100a6013c4c691cd12e616b24c6c053009e14d4490897389c225ca4c2c5830b2201b40358985130f16b448ac91503ee42d24c2c4e114b623e43c7858300a6225602788950a6625ca4c0c485266525fe343953e92fb051c0a2872292ef1384029804f28461b3429649738e3614b2482c501239916462d5859112e51916036806b03ed16462c8806d00d619140fb91d1216a241448ac04d009e3dcc0c99024920b24942b5893a8c8b1644036806b03ee19144ba89248c8b164400f801d009a013c322891f03da3cfc85f8db90ad240ec4f2925702ed1e361de92008c8b013402791d10ad242d47b990250326245cbc7868b08fa1a7c395802100de48041d183bd0442492c4ba8911120a245449483c9232a09d4322867f0f1925d60f690b492e716ac036806b003e007449f8a3b143a15dc8e885690ad627f453c970b077a07dc0bb89e103da4ae24b7ca8b150610f4542496ba7be4f3c46a496786aa1b9a19ec7010679258e04980df03221edc3d687cd29c215dc0af495dac3607da28fc14d0a3e547a4acd77d0e2a075c1b54949802a4a6499d49418962368c25748fd861223f249ec69f0b0611f425b4937852a5a9a496c5830aee2c02483c0152d2523f638d949a91371164020443f806a36a2092c18b024903163d98839018a003421f488d849e0aa4b544861881a) (q (ReplayFast.packedGroup 6 0x16845c08b8d0e1214d42b58569173e2d9cb85978f07462d0c17f86ef06e261cc46888cf101e2114195962726b134de5ce8d37173e2e6c6f38b8d1b1a2dda6f3c3c703da15a40ac8b672e165e3c1d18b4306e23786aa794b89b1b07b42b9859d17021c2429a85bd110a220c44e8891311a61cc5cc8b430b92136c4d24d37878e07b45ce895b0dd60ea42b58e091c0a2e3441585ff080e0dc44d28b4292af64546c6485591a62cb45ce885516aa0f7c2488b9b05e618bc69b8b98836b133c0da48559bc22e7c4698b2d078a379c1f58a89173a380c0b48b8d0b3a2ddc5c088552476590c4ab48558e122154468947330e62d9cc078b429bc3234c59683c51bce0fac5448b9d07521bac0f68e0510563782704c56b09b62e32702d23b268637f43a04e03973a50d45cc977d165a2e6c31782f31a6f1844171914c91770f5c5c68d3707ae22ec5c64d3787922e042bc8d371c0356745cd4d3791ea22443aa8d970a662e743c08705241a255ec678b4287af0f5c4ab985317010f5e6fc8ba1173e256c6ff8b77090a1a7c5b3856f1a6e2d540b99849147a2e041d183d69a6f34dc3828b9c92af255c32c8dff82ce5a424abc957174237e62d0955e92af48041de8b55079237e21ebc3bb1512255c47993430e861c3431d86410d0234dca038b6716aa560c5c643bb8afe1c341e7875b11e648ec9a183d7173e0eec6fec56f0ad62d9c5c6925b2b02055c9018b5487770f5c5cf870d0afe0f3c3ad88f326860eec5aa8d8d0c7634da1ebc3cf07ae37e649e83bf16850f5e1e78755127a48cc5a143bb8e1a15fc1e7875b11ea22443aa8b9d30e60f5c5a18b9f0e020eec9164defae162d9a49ec70d0afe1d6c47a889130e62e7245dc3c90e1a15fc3ad88f3268648ec97e93df16ce22ec2b58b9f2e165e3c1d18b43278e590c17f8a89165a5bf41c2826f0c922e6c386857f0eb623dc45283e726562e6449e8b7691774f7c5b388bb0c9e19046c68b9f2f1e2d0c6f6c2ff074a0e1263dc48918f537aebbe8b2c90a716ec42987429bcf0a8c5cd82f32431377e33b8c1882d315ec6ef8de716ce11e42b4933925862d541de81689bbf377c6f4cb671bcf5c2cbc783bd16862e6cb848b549bc348ac5cd4ddf8af615a499c93da82d3256c0b484cf1dee2e024abd2e716ed0f5e1eb88f32686256c38286eb1bbe2e342b595f3112a1d045c084cd0e36255c1d98b429bbf51c46eed58116cd0f5e2c3818907ae4c445968dd11731376e90694452971032e17f80ca8673081c1b683389bb319dc35a4dd78d260b9c6e9d63f0a5d3746353828307b60904a5a9757013e0b5a6e6c08328a9372e133826d067937261b6833c9b531a04ad993de9aab116c20f494d929a489a69dc2ff124d2796c4c84f2800b0cd41104001800e0014001800113ca546a69ac03501ca4a6a333c3ad0ccd34c6082819f02bd34be17382db17c126de382870d0e1626da064c5791a321d6c3a988752951030e12495630f62030c004800b0191298e5319476927b3464425843d127934662bc88f9296656740084ca5985e2d64a348cc297eb1b241c34ae584ea1a4c17398452ea126de58782891aa9233638098370caa47da20bc3c5082d153635e994c882f0ea4be541df8ae615d42bd857703be105c2e486a5300257e456f8ac12efa2a6c3998ae715d25c2447e8aac882f15cc0ef85770af615d4bbe87331a322fb45729801051219741728d2f1a625c2447e8c4e86770ea46d442b5a6160d820efc1df0af215dc69a41df97ea15dc2bd85791a422bb46e486f90af215dc2b98d210af62bb415a8d3b05c60a8c4db8dc90e620a2465283c50262287438c833b119a15343ff882b116a4afc2048405045607a41b681df0d620d9c08981630ce619dc1898d2d082e33aa466c289194a0e9c5be42b5817a15e42bb8d210af62bb46e48731051232941e28279067634ec17182b50ffe48ecb2188fd18ad153691d82a3136e0f1413c85770af22334be38c572f3e15dc2bc872d0a9a485cbc7867719d537261448ca51a8215ac1d48da91a7500f61d4979f248a00f447686bb0e81371eb42808b2ec53716204938d119936fe51c86e697eb15dc2bc8d350aee15ec2bc8d2115da28745fa83e7026247bc12086a7295e111c53b80cf30c9278637a821113c227644c683fb305620326d4c67531fa1d0a6cec72d31c9364e85585b52379251e37989469b0b00d401c82e7053134de1d483c9259e23cc91d93430e82282e35e920892af0ee45054947807200dc1d6986e8baf00e401b894512ae251c37a82ff30da00e401d86f50bad223601c80491ba62232668c3b30752308a64ec1050342057208ac19f020a1eb43e181152c5d005600a92c682d300540b445ff802a17fa4e4c015139131ee00a97c8985b0054b8142b7802a0ada5d5c0151b092d5e00a995694f30054a2548df802a237a20bc015082d0e7600a839c94ef0054bcb4a75802a5caa273c01509cd29b600a976694d7005499a4a67802a5b6a531c01525c9295e00a95fc94a300549334a4f802a57aa271c01509c5292e00a931a948f00549dd4a45802a47ca520c01524b128f600a92fa9477005497b4a39802a486a518c01523e1287e00a927c806300540184087802a021a50bcee7226a12648944a1397ba0b6c5b14a0f9dea0a4c86b4a0b802a05a44d54a098e66) (ReplayFast.packedGroup 6 0x4054024822d02fe1e54a8c8ed49cb70c2494383bf02fe05ec3bd8f0b2c42417a727ce711ce6457c808835d83821c0447e835d197d392e18d83f71c95393638a830906c5392e17383f305da45540bf817b1dde411cb1081010f4a1eec08e441d9f3a0a3c7fc4007827e59746d287bd000e20ec20e4e49ad2e150a465c8cb2986549a722c4650a36053c2a14e418e6a0f5c75a4e3f9d5238ee39887330efd38e63b5877c9c6f38dc71c8257049243da71cce3721e209348874e378496096412a90f29c63093412c906e9c5f41cc12590909c57554c4304e29829e0ada713c42b0061388e8f79719283600bcba14e219fba40dc0c98f2a85570aac0d2818f03423c5a155cd9f031a062c78e40c38556030a4b3c51112cd2e366db8b8d031606447914db79c422e346db4e219e4e3f5c0d6903a9c3b64340564e1982821e6a709c19f2c4d031625a80c4941f46dc781849923a91dbe3b781c90ee10a5e14b8ee1141d38462d1956a9c1f15dc2db88831102224497e98ad0e4538362b494849c131824bf94e058e5e09e434b973f2fd1380e34182710e5211f43518e03117221cc47492f50d76520a701c6c50d724a7a700c69508fa15ac25b936330f5179645b979288cf18bc23392970bc917ae21585ea9bfb133c9f9972c9bdf0ebc13a868332b20e126f5c15924be4974a2f920a9bd319dc452884f0936630435649078e02172438c95ac8dc7054407c890680f31b8c03c49fb84ea27ea6efc68332cd377639684790d6222d497e98af242d00560268014818b03740624dc5aefa1e026dcc4692acd352636986e509dd003e0a08321001d34de01b8e609a5303bc0268155120d17862f09288997f0434af64bed8a0203fc4344ba1a96a0c4414183e90e2a1aa41b582cf05ae03b4b77459185fe0e943798590973f136c16a89e52a9a291a5cec3c5074a37125cdd88b249e296a5c6c18d1b712e06794903303263f625bbcbbd0b422a525b3cf3b20e20aac83f4b55a1c60c848b64659a34e43642e8919c840308043034445888a1964b484b43996615d465f4b2d8bc256ea544cecb1dda0c8476f49d3809e01441b0499f90fe16e24adc05104c2021a466c1ff044d22ee34b86950d222fb2449c8af1126484244ac8950b0e16042bd8d48912b2254580857515ed22562bf857915dd221e7bb89b51e051cee2c385830afe2b7a32acd211a5115b6845906106423e521ebc5830af2161c57043bb9fc6064c79742878c821aec39d854e82d319541eb8b9f050e2e341dd8b550ada0f0c0b48ba112b605c4ac09673147a2d9c2b983a30d022ddcaeb87428cab0f5c5cf83bb1bbe2d521ebc28707ae2e32143c3bb16aa05a4143922f173d0a1e0b48ba10ada0f0c68c88750af20eec5aa899f110e055c32a8b4306160a1c44f465587762d544cf856d078605a45d080c911e61bcc1d98e0487af34dc1ddc3bb151205a45d088bb173e0eec544816917420f5cc9d8b8d173a1c143758894877705a45d081ed0ada0f0c5cd8a0b11f620c41dd8b43074a37721ddc16917420eec5c084d913a62e7c398871b11fa233432a83a3165a2e724e9c169174215b41e18b9b141623cc9a1923b1bfa274a596c56d078605a45d085871c0223ec41881ed080e0dc4a9f8b429417161cace456d8ada2e7c0b48ba114162d544e983a9079215bc2b58b67171a50dcad0925a941715b45cf8ddf02d22e8450583cf079a2a249658b2c9bbf15bc704856b16ce51245c64a0b8ada05a43be91ae93a705a45d083a90792274c479923b2686282c70249d382d22e84700858316ed24f633388f28adb15b41de8b5502d22e841d1893d171a5c6c4e9493d82d22e842b683bd16aa0f241df8b43127a2e041d19853151207b448088291bbb101c1b88b9c9b1b122424580308adb37bc39881691742480432a86590cb6491c5cd8b5511760f24544856d0776161c2b48b812b3a2e3447e88f32d223da45a14ccb861a088a5ccc1573129274e45d8a8890ab055cb3945ff949663ba0b4c5ff16aa274c5968ccb10aa2e6c1798b9d05c636345c6816915120f94701880b173218bc30891469b1b21542ff8d3796aa256c46f428787720a1ca7c4ccb8bfe2d544cf8b8d19962e7c2b78ddc999717fc5aa895b133e237c5c649d38bfe2d54bfb88558f0621524cfc56b0ad22e7c92b8b6691171aa4afc45ff93a62e74399895b0e2a5df4596888b171a2e6cb848b430e020c242ff90689117274c4cf888b173a15ac2b48de9173d267e1e28dea9117222c4cf83d7171a15dc5bb499f9116267c1eb8b8c933f222c4e9985913a6222c4cf8ccb165a0fb48d64ccb97022e7408d8de8933f5f7c59682f317360b8c8a2488b93a62e7442a8a8911162e343c181691bd5222e4cf8b810b02222a4cfc1ed133e6154596985b1736377c5b3499f874a0ea45a186fb173d222e0f689d3173a2e043848535285a2214441888111162004448923b268620c4c398b430e02332c5cf8b9b133e0e8cc3591dd140e47424cfc99f1bd5274e5ce8d371c062a244e98b8d16ee36345cd4ccb8dd6332a4e9cb9d1a6e380c54481ed10aa1d8c3b58733151205641e38e0d21423a34828915d12ba0c2447e89d3251246e2706c36d06e22d0c184836325120cf2701c5730b4616845c08b8d16ee14d4b968de7a4be21fc2db4d378ae62e7469b8a890b46))) (q (ReplayFast.packedGroup 6 0x52418d817d0132518427884dd09be1364738941b02c208b485c8fc71b26470a116c16104ae518426c955b09e2506c0a480ad0636297c73e822d08b2364c7f882ed051d364e01b825701ce04fca26422d9b2646ea0b0c22d02923904a3084d92ab613c4a0d80ad02c2297e1a58a5f085d39f67cb84011f6939ce0e9990a82c30584200918e9ce301442f94e4181ce42da0a4c14901f25a2c730814890db18643058ba48a330a4c059441d8c3634da1a8c2e702d1094e07080e51d750526056814906620cd41df82d92a52094c2378155002a132406d80f503021e0c1a8841d0a323fec8368edb0bfe3d0228cc7830e02031c18d813f023e1edc3e1886d082a13ec28c949b1c0e049e07f812690db0c6c09f811f0f7a1e0c06d80c710da4ff475c88fc90db00dc12b8057015e4a6c86f8eff0c36597a1a8c1550e02031c16c834b0f562fac1a783512cd6150c72282cd100a1b9c7209758883b055406387830a8637d447e425389824b6424780ad02920cd41df831b2b16518427884df09b211a47a3941b0992060403d80db10da107405683bf2b16518426f84d9030201ec43680db066a39c47c88f851f323b0c7ce82530526011c22f813d24c139c61df87831f9216d47e7486d826621b43c198590caa479c735d1e30b6a430a734c459051d1056a0d8449082a13da20ec0371cd2095c735841d023e1ef405790ad1fde58e48314e6b84ae00dc09f811f05ce1ef40b487a7015e186ca49828f1da139a6735906b1ff242bc85d824f1cd139ae09f811f05ce0bac3de87a729263c1477e8ed51cd3115c1474e67afc20352726c2952ca117fe0458e1c8be7299c01881fd31dd10760a181371fe5058693f90bb215e115c20e4149815a05240a880f91bee06142f9846f143e132c93781bb037a058c0b0966f09b2393403782650bfd393615b88048be703e40a8946109e21b9423485f329fd250e17382e3128537de07c81510e0237dc23784cb1e8e4b6427b86e531de53e413280212c9537dea3084f10dca11a4c7782651be3596cb574149815a061c07a814908de055429b84cb0dca17ce96c98ef29f209940108086845b4314200919a8293061c0c180992d5e13c2056c149015a45c4077cdbf06ed02be0258df6815b052418d80ad01f203bc7d991791c2a05fc0bd8ef120920394080808d023a1ef43d380af2cda123ca7f916681df3934056c149045a095c18d85f31be2424c7d9917901ce04fc08f87bd0f4e16d48ba846f05ce399c7789493015a123c04584cb01de3d6a733cf4701ea05f48b384cb20921174247800692cb123c260431d9e06464449b905c82930c740a481410636047c3de87a70f6e1eb4733896502a60b9c17182ed07ee0ff47348e6b077e05ec3c1905d2c423c0a735c18523023bcc0dd80ad03ee022ca634e6982fe05e40789181209607dc0e281892c5e3d724b2ce67063a05240a0831b023e1ef43d3946111921b94943817f02f63c0c4b2905c9ccf0c7407c968b063a398607c8e5fb0ee13c272dc2e702d2182c3da8ba49c9b03e4b4588c892cb03941739620863b100c18e89649be736fc0c34965a17236fc6f948c9a8c21b943c183bf250d0c760a48403045a17cc1df8e4d05da0c6c0a0811f0f7a25943d388c909d61e0c76d90c12152126418e4e4f88ba0a3a464c1410636047c3de87a70e0213dc4648edb05ce02b4059808b091e3d0407794fe9a6b186c10c496584ae1e0c76d90bd08be1c7469a82e712c939367a380f52d1613c26f9c3fd212d0c7617380b282930bb472683bf02921e0c7e341499be639340bd817f045a03e47278ecf1f1e00d4046831d0dca136419e966f09e23f24a7f814908be123c96c80af25121e8caea8fa09c9f36fc726cdf31c2a0ff47da4e4baf1e2624a994e15a50e1b9418ec70113ca0c726f9c4031f3e3e5c6f8c5f31b7f0efc3c148c98efe205e06389a48be74a1c37285378e02061c7a384f688733f042d88fc2845b08b421c83bf0a6e42448bf83fb22be1dfc3b591770b6245ea29bc439077e08b42018783218910e61168439212210048aa4439845a4262217c7830f025ae4900422d863608b47d8837702fe05ec777904722ee0394080808d023a1ef43d396952cda123c8b2916f01f253fa1bbc309250d08b611680510e020ddc184833d250e07f41df817f02f6031c17382ed07ee10bca9387bd0f4e10e41ad85371c3a58840448e151b7d14de3c18f0a885f10bc7668f8d1f9a3f5429b8e391fa114de082955486bb1c044f2835c885f0fdc7dd4377845a0c6c184833d250e07f412d817f02f6088c2178141023e0fdc3de82e70f4e10e41ac837688733be4b539054885f1c0406380511be63e2447e835f197e30b421784f108de3f121bbced52d4e3f921aed64b28c108b6116835d1ce639c40908701061223f41b386d713ca5534a30435d845a048416c8e37063604ec1ae952701fe1edc3df87c30fce205c17382e305da0fdc1fe828f1be2049c1bb82330e1e10e429b86910be6232444e88d70e3e1bac1848367250e1c541df8bb49be343e40bf817b1dca40fc0468e1c86bb08b4090830906ce4a1c38a83bf0ef63f52116c22d1f1237cc6f8835d1c9a1e047ea422d85b238dc18d8e4b1c9e05041fe811f05ce0b8c17687b70f7a1ee43f387a71cb61ccc726822d018e0d72116c0371ffe) (q (ReplayFast.packedGroup 6 0x17ce08b8dbf0be503be23480ee9137047c44d87bc90bb038c06f8ebc8ef73eac7638f1112363e9a35ac2ab170117cea3086e509e2061c0c198ef013217cc37086b500fe10b452346e1804201aca7c92d9148d1ad626e8087147202e410e84328be7061c278808300f6392c3c145db9f5a402c7748e1d01163d5218ec48f2d550526b1a90f4822f000418d831d022e09b417985db09b217cc0a881491f5a5a74278914308da54940a190cd023e1efca7990f5227603e450f41498f0636fc4c4953d029117ce2ed84d9063a0bcc08b80010be65a7c359d089229216d48a145f39b7e17ca2fcc6b50c761aca2f9c5db09b2045cb4f81488bb70c741798117018e0004a30953d1e1225fc4d289070ef6398a08bc31d018e000418d85f3077e0bcc08b86dd0dca137426f84d91b960cf4a9284f108e618e431b85cf0bb60874aa687db0ef644447d6912d0282047c3de883b10c244c402985f90dc11f6e66086a50dc33a8c01846af8cea1bac3574605a22242241fc9126863b0c7423986050dca13646e586390c6e1b849fe833c8dc3136423985db043a55347524605863a11cc1518701018e0c6c27b9525022e5c8c9fb85cf12fe17bc4d2890704821dec72987db1c8517ce3809287066e1b94302431da8c213c437284dd09b211b46e597190c6d0b4617382e31655086676d8f9f1c3a3fea077c0f51be1000600085f304321364b4f80ee840b169c05840ef8432136c26c84dd0dae00042f9826d01de633c2788149083211b491283a32e4663b410281510dc24dac07c82d11d2a4f0a168c44923dd081627880010be611b4b9185d9029263b41d1826d244a549420c821909b603bcc67820527860c742b78e92840b1b941028ea484330c242f98219000203bcc6782d90e02518427b953d1e12549421882d1131e4f0c48387351b7662947574219800251842f9953d0b9e3c240778701063613dca9289071bea38b4721813f049e047c3de87e104310b4600085f31e121a9c16c8907048219ac1688d291c7d17ee2b588528be738a400084d90be611ccaa685fa8dc321744a145fb9c521b9419e80011b9617cc2398639043a176c31b84d90dc21b5c36e8ea5128628e47558181013a02d42fd933d010d3aae23981632c9e5b742fd83669d4b1b8436b86dd0d4e217451c8ea3813a5b740c044af8cae19a42574e9b85ce0b8c59941178e02045c27b4e95863a504c749cd2f31493a466978e8d85c62c92745c2e7151d38a618480010e02181419e4d9380d6299a2ffcfaf1dd63d5c2ff900c9a6f3ecc8098ef10bfe3d6a42ec6a72f691816a9284f68be700042f986e5067a549427845f38002045ca3c44f9a2e2100c85c4117aa4a045a077cdbf000203bc27c8149000113e6a9e842593121e0a18ed3c30cea1d0c474884f05ce0b8c59296d516550a467868f8b03263e0a116c285278a0b420b0c0e11e750526a3084f10dca5494c77411786120cf2059c30f0dca02dc52540ad8c6e3304043400185b20c6c05681490166058482e80011f8e3c0c08080e5023a1ef43d3831d2c420cd487f4001829202cc0b0905d015a00040a8831b02fe03c411682571f8e00dc080811d0f7a1f8427c9029026e045c1488265056e10948e14291a3223f1c38098ef0522439a08bc22d02c205247e384f92052011c01b82570166417418d91cf08be0bb408b44f9863608b40b081491f8e02cc82e8101023a1ef43f0800102fe464407880ad009e17cc27c8265069638a41ae947d2352470c36b834f0702440c30296e889f346447e384f921cd17ce7548701018e0544ac594610dca137c26c885d2bda55ac32a91d885231b9414894d313ca287c88144f98522534c1a79102845b05248ed8161845a0004380817f01e20582212c2ed015d1076bc789892dd908b60598dbf030905863c1978f131202ec01394f90dca13dc4f28e4a816702b40008151029205ec0bc80c70166476c12b8fc71e063aa48c880e5052a0584814828f1c3a114c22c861b0116470cb2f8f7700a6439c0758265010d02ce000817902f602b40a4822d016610743c187812f1e109406d80e101ca49bc0dc8ebe884b262412b82e702d2186c30c860b051e2db45d28ed320461264bf9833f203d1076059800102f205ec0a48fb51f823b2414a87830f025e3c4c481690c32182c5b68ba509325fcc19f8fbe816700040568149016508b671d822c81673f140bc817b02a21c0418d8ea51e02463c8e9822d01ca0a5481395271c3a1ef4044800b01161e9c3f084f91eea02cc872804d01d612641328087236a114c4f28425051e137c2f98249220108b6063816191fa52aa000c14902c2000482e90b901ce02b418d91db04ae3f1cae687bd0fc208b419a90e7083a40a4147861b04330b9c10c441d87f60d2c8d4422d8292058411640018292058485c80e7015a0b6418d8d931a6e095c7e38f03027e047c3de87e1030e0cd487390ff0432000420e4d37a1720c6c11683351a6d364e0a4816102fa08b269bc0e71e163f5409f82e705d6000469b952321dd08b66c990b882c305841164e858e6655ec3b2810c82c305846f94e7da3a616c48eb4e7191fa150a720c26531dd0586063809902c21e0c71d978f017623f416a41618292297c0b08df29b2710048c841618292058452fd0b9239e16d48ea416182c208b66df818282c3) (ReplayFast.packedGroup 6 0x40222f9c5f30bb33ea4724900488cf031c23587332a66176423396d8913753bc27580011c6203cc16a889b1b960b54389807d08d600043c1961b085e48044c48513047250342f44dcb8e261dac2988425067d226e00085d11c6203cca778f4708d605f42f98df10ed603cc03d961b1b96392444d4e3189da11ac002c0050f051e661f58176871f1ccc3b2838f0dcd119e3b086a50ece2c9c23385308c2b42ac7f88f971cd242da2e8c0010ba25a842e88783018e13b423584eb0c2a01f403580b505aa18e4504842b14ed1856a9280c708d61ccc05d8a472a6600a401380250e921f6c04e974f1c6117463c194ef1e8e13b423584eb00021854002d571148e54cc2e88749259258cc0024615818e11ac03e82d51412185419f941f2591185616a871300f614c43b58ff11f2e3cec71f8e488ba3031c39980bb148e4a54a99809b0e924b2433796551c61146612280ad0c29108e22e85d10846146201dc257049e095472590d2801b4a2c006813b09824232006c047001a1304859400d80761e643d284992cda0034a024d359c9634d22e6c8cd044e17343734e4b848a582471b4d3584a2096486547e1a2c640348b7845d04ae0a3a1b4d07f25163fc47cb90b720ca0c84b7287bd05da0b9c3f08d3506d138ee1f483609c631da41b04e2f894612a417986a91be538567cb8df7a5020a3c7f84df38e6619bc15c83608f7f506c7a390ab1fe23e5c84690b720ca41c422c9527051e0c84a9b87be9193011c4644dbf80a209740434d2987260f0230ac24506ba185268bc2f3111e0f04354825d05060f8c16b4a6781d6052caed4a4bac4e40124f9cf552086067c805442388461e924cdd0891eaa064c805498f9e3238a40ca876b1e9d25964f98f65214a064c80e48c9808a3c5a36fc0451e3d1ad6a9689be8d1b0ac450d4625828204fc09b8fea8c2b38c471745f38d6a1dac5c040b39f5244e48949107016640122f5c6250c3a18546bf441d861263ba10ccf411db6022c10c435d80a2021a187d13908ba44a2059c2591c9d001e1558e210332065478a4001861e001c05980eb1cbe0002187c001000e02cc075968a800300041ae913b061e556c00380b301d6232493789d5038e36fc217435d800e02cc0758eab05f5097e8ed84592385087e0d18d168167001c0598e61022f03e4b4540b3800e045cc8880b30002097c0c2830f28c21b949438ee71f52000489d800102a2518426c94ab0636087c3db87bd0f5a1e9c7a896ab06ba07dc0c481bb2d0a26d472e8e59097244721aec07f0636000410f87bd0f4e518426e84f12d56123c219897f0f050c3e0008007022e6444059825f030a1c0418781bd22761e0c900932324590c3e0008007022e644489d800702a607dc03f80c71c7639c212fc007022e6444757421faa4e047c0a19006822f54a408b41499eaa54247744117822e0c244c7411d84c609a419b4117800236fc755913a8167001c0bf8117016637dc70a40b3800e03c40bf80b3023a5e3c20e80bb31de0074372835c823b001c05999110002266a059c00701e205e40bf80010e020c6c042806f131e1b9405984f72a66392c2e7821f066e097c134878320ba3eb4080811d0f7a1f840a44007800e54a41874411a0fe038c773430f822e001c4b28187077e17cc0c0809f1d5e01bc38080c705e6098c69486df0dca0c3c5258a6709ee17ac208868d057517ce4b285f31be63ab40c38181000236fc74a4df3800e54a46f9485d90ba3cd406e8ed69be725940008df31d493aee75d8ebc9be725946f94ebf9c7e3cea75eced901ba3cea75dc0e301be3afa44dc89b1f453ae688383f922393ac6724900a9d5f00046df913a92cb00040038ead12ca44ec04080850be61c047a38db292cb001c6df89649d5b001c755c3091a513aa60c9818b1e593a8e81e8f41033e3fea148cb8d0521259603e806f131e02cc52340078002001c0c089651be63a8cba4913a9d475924b738e929c8344e4057912e92cb001c0008e4112ca3a8c752d13b1f8e42e417982a306361b8409f811f0f6e1eb44434ea392ca390400381810be6000474a82fb00fe053c2a180c71d5223f24b2ce41000e59240008ea32112000418d813f023e1ef43d38f551dd22594b554ea380023eb274ac7ab1d274224729d1491c8716c48a54e41800e37ca71fc633213938b67d783f91f7138a60c981971ea5387688783f92249372e80083f92005226e1fc8fa48dc33ddc0c990288a6f3dc42d88f72867b051409c8f8684470fb40f24007800e00042f98dcb111e44ec074968a800f000408b85f31b96223c18d800702aa088c19a913b01ea0adc8448fad229a3d548669131027e037c44d42238be6001c0aa8001022e372c447913b0a6e03d423786e50dc2021a003c001022e17cc6e5888f044605f489d85f3022e00043808f4701ea11bc27b84cb0dca123c96c833d251242247d6914d225a410c7aa8e3708ba037c0034dcb9b7e372a6f8d1350b6244da6e5c0c70f0638ecbc788fd1b770b545234b81971a2e026c9c73302663a1438a92988447060c04c8222861b538c7a842238e020cdc94386e5061a13dc11192d90856364c52346b3a26616d489a45f3a8c21b9400085f3131e0efc69487830d6505260a490cc9a53098c134833c931f390494345f3800217cc35985f32c92297a48dc5b52291)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae23dfc62f251641fc30a863381ca3b62164c029201d0ae617986a90eee1c4c135c2d5044747d42a141df8ba200143c187bf044611cc31c862f00fa020413585c90bde5a7427d84d90992077c39980050eca1efc37c8769030e13dc3a482b91fea06240e88ebb0c660b243f0c40305ce17fa164cdf10c65077eb39977d07d6035c0ef8df108060b220efd07f05a2077c85a47bf877a061a3ccd78106a649d2111c7830df21d943b485d1000a1ccc0c380c703021d2408996dd04461e6427b84d909b659ac0bb81d12fc25a2c2568ebb0cb202ca3ccc181018e1cccb6e811309d611ac3cc82b9ab46157a111c0c70e6636ac17982b9044619bc7fa84db286e2794b3184f68ec30bac1fd86148e9b00041e045d18ba2202c3a684eb00f61e0c59392c88e9b202c37e96f30bda2c9c32994508dbf42748d285b12345174637e85d1328e17b22e8c7650ed2171c0028733085654d40c087830d0e5b742e8806d14ed196616882e305ce2c94594811b166517463b485c7000a060439987830d0e5b743b29535085611ac27585d10a8518ce7f88e491f2d188e17382e316422cbc5998b230e0e376a252c4a5160e1844581461388ca4f222f9d027032a469a2ecd0272c4e3f12298c5c70dfa5bcc946969c8a330554784969d0a26181a254c61b0c46184c6bf42ab8f2a0a3c36f4007800e0aaa252c6192f71128e3698db4889700ac0bb42c588de5582145cfb92c4e4062101c5690ade2bfa0a2ce9d0b623a8205bc139028a403204dc7150bd100163c186f9000a000404d961902aa36ca04ec35107f6196204dc09b0ed61e0c37c8763000a369c27b409b800a000404d96190f06055437c8db28137026c04e817d015f5c2c3c1409d813a00146d880e8813b5ff404d80b9000a1e0c37c868b09ee02bc05b968b013902de27b80af09b2080c05b847308de37c414884a2816f02e426484f7016e13642a1806d1472000410180af0dca36c42558df125063a2c1b394df2caa2c9cba78e7d0c320d42057c4d9040613746d880010516150c057808125162c9c31c86a5249659542248606851711cc237828a815f136410180b90992232425581611f2e4a0c9428625015d080e4478631010a150a04dd4ef013503a607480971cce541204ec20303160644812409b800a026c03f808508e611bc3c1888f01760a2c04c97fd0e66060c0638749013a1aa43b482c50895128e20187e11f5d119e0cd8f14889737c4186c2e3326d02be3cd828f02023f5a04dc0050f061be404d817d09ee59ac523409b8f061be40028733013602d435280ae859345b47ab904511de403205ac6370c5e099cbf5409b8f061be46ea809b000a0b2418682c510161ccc27b86e50dae13649e080b4861b1e0c00287330ed202be37c80c7015d0b260028dd501360a2e0b0928b1c2902be6e782d52db21d240c1409b815e026a12ecf1f0c66406204dc88f05e63d6412e86a901360b5a101d059032e3f82057c765111e18c47ac826b04ba00a4bc0844b2c9a150a002c0af0ed6001421380b7017211ac00087bf000a02dc0638733015e1d9cbb884ed09d61d8c37382030f0661ac1de828b08621dac28c84270952128c252846b059201343b082c7006203f40f695050b46506cb708e37061a039c5258fa8861b0cf40798fa9006e046472087bc8593001405784ed0f0661ac0be876b0a325ff4003925b094a11ac2d3854105920cf42ec42c988d6031c92d85a70a8202e46df8e2e8523039c18640af800a109c05b80b909da11ac2758001015e055444d80c70e661d94b3a40af8a32001421380b7094a10c4276846b09d61e0cc35817d077a14c4040806d0a8218c431c80af05210b1621285f285230cf46f840af81e6129406387330ed21d94bb886e704060a2c01882a32fc20b2416280fd283638dc2338b8d17020a44073803702321ef47548fdf015e3f92233c0f31be2039c7458467023214dc3db80450f5a1e6c4df862320b514c6063846b0e9a150a28cc733018e13b427585310ec61b9c00287672ee2080c3b584270952128c05b84a5017210c423580010f0661ac0be83bd051614643dfc155113514663b5851903125414155cd9f05563c9c0d58fd68a331ccc06384ed09d61d8c3738203119a1d9c2358519010201b409a85410c6218e4018928b01fa24443df97fc92233e5c94589110f7f0b1c3df491182c2232483f879b1d16188c85b45198a8614642d185132a0a5b8448881610c2924466df8df291370df450f871506d601bc53b476185760bca298c005084e02dc06384ed09d614c43a6c713141217465308a768a63001421884ed08d613ac2a1808102aa18e42188001010208a4298416182c20c32298c081016e1e0c318986b077a14c440591ed0ec21aa42f44531a516031c39987690eca5dc4373820305160b143df4425831606540cb905283cb24cc4889709121102d60f28df108060b9c1fd896f22b101ee389880b0e99001606384ed09d6001416a8a09016a01ac03e807b0ba211ac000961b084a18e421585308be70aac71081991e2914c606384ed09d629dc504446788063eba212c7830002507c3898f4725920cfc298876b067b100c1fd915a800b13b423584eb0002119c00240f3827e0cf203dd4ef1e8e13b423584eb1136119c03e807b01e618e42f9817d0849263e4c78e290336) (ReplayFast.packedGroup 6 0x3428b969d0075035ebf786b0813b0da48ad83f5229d00ee0008005001a1eac3b1851701d25bcc3b5814f0e66184c2a182d50f065fcc042846f0df20bec063803b2cd2075caef8291013a035a074c14f287d02d60a78543010a5954110802b2af607fc38a8362801b03a40028001001a131405a814f08e6583c13386390dfa3a1426c81e4816b00040748005001a1314b2a978101690036074880b04c600320b0d5df067a3ae2006c80b01d2000400680b481af0c3c7d4912f0896410205ac7830df202d415a400d81d200140a7800109d613b406381610f06364c28d851d14125954a0f82b9085e01f41229529077a5df406b800d0332058c1738df082c729f45478a7b2e1229fa0b0c005051a10c421585ed018e058a006c00d1f2e42dc5b3908d21563cec2f4816120e200dc0a084590be2206a0b1c04f0e66058c38a8a772a690a36074800109da13ac39987150b99043614682a7143503a6002810d01d2053c25484d9087213da254c0c71d0a10e637c878283c745bc87283211f8906c6190916a821b03a46d887770d52198432984a3000a1e0c37c934b09ee0ae426c966b064a02142378363048612ac01380bb0f7e196483f40e9800a053c299800108d6131440587830572150c28e8777085e1aa41de810d0dfe24a4254818101d2078c21c81b12bba07b41738a7c8873146421c8b550b6225cc8b544a98002055c0d886232bb906c675c907e821b0ef40a7846b0a8614743bb86a909da1cccc338e450572202c275853300024b240868181058a03a40f18537036212a229bce7d216d06c630a85e2821b0e8c34786610ca61064063810d0002055c0be85f30866123c4cc894101b604c4b058e37001a06c4254856d06a219cc3da86ad17862ae4bf68c30895312942e38537079607b483d41b1895207b40d8456d9c3a421a254c4a90ada188c70e456d8ada421c1fb909089531b7c25486150ba25f0c3bd81ef0b621e544c18a888c2b0d4417382e30c322cca2f9c131059117b60c094ef03c5146628c8f968bd342d479d84b52155178e7d491070642431a2ecc6750cf262a20d8c56d1f3606c47878f328ba315b47cd8ed720fa3cd425a81b12a11171e29b82dd02d218645a34537977e18645e14519a11a0c8483244c5818e13b40a787330eca259c742444b80960d9e09f8da4808b1bccca6400d809601240228f48800b0004006800502aa09941be400580020034002876b06cd0e3e013844a800b0034000800506cf59541b042b58df208a427b80850102565a131c47326b902d69f58473016907963b287330b8e1b9c0ff8783028b1a1cba14005801a00143b28001094659541b34005801a0004275846b000a01ec0a28543010208a20a2c00d000a1c542f1880b018e13b439987772a6a1aa40ff82b4800b031c006873300021d94a9a88cd001a54940008005030e05140c080c709da1ccc3b2811309d60e3ca9a83531c6e0facbbe81ff0ed211ac218842b0bc65b74018804d00d629844c881e5098a174478d8403131d051606387332df2098c076965504420bcca0f82810d5254d43b282d6801b0004006814508de108eb0d84c8828b108c002800d028a1d9c3b187330a6e14640aa86132a7a5fcc000921d0ed658642a185a312de14c60f684a4884700040068145000a14dc211451982aa5bcc29883450a31108e2568155243a5a84211453782aa1d9c3b1873309d611ac27680c7030e06043738543072a168c2ce87830e923fd2208c4110c290da61fc83ff23010b1e0ca81931ec100360068005030d0a2e28982d524f104d63128f8502763e4a006c1450ece1d8c3b580050f061be43a483bd026a17b4059889b0019080670e83fb0806457a059c4730c725b840408612801b001410081450ed61d8c3b387830e920ef409a86f9000a0514256800d08221d8c39980c7030213dc08984db1ce602cc20887e0840305143c187490df200143b587630ece0ef409a8733040109aea949648844718c413542018c62031c25184f7251a59ac11141358df21ccc275846b018e060437381132dba077c16a8543010204d4318941b09920a2c31c8b27085608043ed428b8df21ccc06381132dba077ca0d86df25925fcc1b48411058e5f647398ff503120a2c2ec82ab0ec23ea2163c6df018e598c33785e906c20b1c71682ab0be6589c81342ab8bd612a414782ab201a1ee431941df8b4616740bb414583be051448841998a6e06640cd91a492df469c1fd91388847130430a907f216642dc76c9065214e12642114911800224440aa96192c361c5450f84a306d505160ef873300020554b0d96190f06150c37c84d92cee5a2c0a28e249223055439984eb08d613b4063967700f6150a01dc62f007523be84e908d07e2425a01dc03b0bd6443c01d8d34919301240238fe88c67549cb728ffc8823039c20846158c6610421b4c3692119174675d85d10c2a13ac276879924c5174675d8f97216e423412c8df683bf1e0c37c85d103be226a311c3fb0c45226e23784f72cd613220efc1df0ba211bc275807b1edd1b7e01b8039006a3b122e8c5d103be202c31780050f060ae436f84ad113600323dfc4ad0f7d226e25686f91b6213dc3bb84d909b61aa43dfc6591be10036940907f214e3b647f880e500191b7e15c84eb00f6202c93187bf0dbe0fec6f842b98c62)) (q (ReplayFast.packedGroup 6 0x198c256842709da12bcaae80c70152184cb008baa8c2719740e8863727aa198c00095570c26610c8ec83e109f244ea1f0c3e10781198e0c485170185197608b85f28c27168c9a445f3830207462f981cb037218dc0e881890c2517ce0b3817d02f614fc31b865d27c24f5437c84d909ee10cc0b286630be60864749466382ca00040c487ab03aa3db411c85ec8cbb05943a64149a29655a40a4460583aa016e02d86048cb31d1c3c14637800a1e0227cd7590af20b42129c0931a6108e61e0839127aa08e427c421984a60862061c0c31f8d175644485d48c671bf4a0b4625acaa507c1b1462385c60b9c59446158f5e1f3c3d887bb020204640af81410a8e45aa2f5cd8d2d21178e96f86b08bbb19cc33c816885170a2c8de45d1840647522e4c19b032e3c922b6c0f12d1914c66ac91d8894b1974a9a856c88233fec86181ad1e810d4e4368168851f0a3c70c9012861f3dd4813819f20b50b16699847d1add0a3633a96cb3299094e129885c851712d47b842239eee069c8ec4201a722535a04dc09b000a02c20eec46f0959074eca1909a8137001404d828d01360b14002809b03ba1eac0bc8fc70bb6030eb1390288167476c2ed84a48137077404d81d305aa4f9a04dc09b03ba001410080c308e61744aa684910d4a1c440c3839304460a2c05986070002097eb2a924a8447174438886a50b921ccc05984ad0d121774bec8ff481873de404d81dd04be061c00293d5000234a4111809b095a109c00281dd04be1eac24889c512ca030a12fd54d08d612b2111d2d90135080604d800505aa2664c0440c39d76030c2f5825e818740c4b138fd48137281c0ee800505aa000404d830f0df20b24006822327c2104410080c703ba1ccc3b68a07000a0b5416480b321721eac00680f30b4e4f9c2ad86e70f320d4c2988f77204e44e48808193018508069f080b3217212442988200861f000416a85e307820c3a04dc001056a07743d5800503aa1244006809a8c27016c2f645e383ba05c42f185a68bff15bc2b48c0684330b9c10c45eda01617a6b138fac8bc705940ee45db8dc242e22e8c4730c6e099cb5645c7890a169a28cc5c722990a364698e5083bb0a3492d81dd0b4d094e073825283bb0fac000828d1f0200149ea85d108d655342a181830302053c0ee85191ca11746bb68db10ee1171e87a85f1226115b632998a0895312a47f08f2d0356413a254c56d09523c7a2b6c1a5033e4062146c28d03065534a0782b505aa0004002800d2d1a070c0e4809a8acf2f942b58bde8a6f0b049534519a97a0f0204dc8d30135113e1f58490851b0014227828d056a223c0c0428d8a6e1aa4146444f800a113c37c93e10e96194c29b82d50a321b5c6d889e52a66060228cc44f000a111450385a70a32475229bd54d05aa11ac6d8876f2d19113e0008005089d1466b6984f922750636751818d1e62064c7f341b1a1c206c47e0418d831a062c792420384062b742b58ad689f30b442b48e9084bf40a47e3825f051d131627c913a8433176c10c84031a6d12a60d08f60889f527c1e04291818e0a42199c333283d112e2b58da8887342747f881a1207107360e6964e885f026405d436982e26042054c48701510d46925833726650cf69dc8566866f59542094325a50e332c19b430f830e0614164c1532d0d0786354876903c10ae6b9482c8848707f412142b5810a2a72006c1550019027604e88ee826b2694b0d40f381e604d2155c465089d0a46a9a84ac851b52dcaa5854284371c9435b872683c709d4b0e41998b7e17046c140b5a7d6086c71340058002001405a96190f06257401d954d07d61be426c85a300f613da05ac1e30a7e02d40cc800502a6031c26c81f70f0603c437c89892e1660d40c284f708663bdc16441e3800a054c0cc9462819b31142b58c3a816b00140a9819903ee03ac07c807d00fe229c0bd817f016a00040f187832d3a18dc31c966b0df21a9427b8b2d0856036c03580c70e662eac0668291051a0a9e17382e316410a462f182e705c617fc1b88b32819b0fa406641e3800a054c0cc81f701d603e406d807d018e229c0bf80b500021c5416a84d90f061be41de8a0909ee507c20c92c90dbe0a9c94b964d0ed6078c1488fb922b6469c0a082aa85230a440f2916f07ee44e2148cab9078e30c20f1c1e30522178a153d7f30f32144c40542918d56396a0ccc0050332168c3b1876b016a553423584a306c90a367d490411ea2384c80241ff9b7e37920ccc19909b21e0c05a86f909ee0fac03d4199800a02d4aa68085281e5df41f5809a816b00140a981990a2e02d4a3141e5b1ae18646374199800a054c05a81f700fa01fc3998e450f060b54b3586f90a3a0794bbe8199101618da0f2c355018e54d427b419983ee03e407597f311761e0c37c80f100fa229c02787330002619c3bb842f0cc6198432e817b0152282427b8bab283e106421581990f6a0d442f1913931ae31ba0ccce9b226a178c82091370a8e31a20b1c2e3173902d600281c303820ae40db96731c8a06fc0fa81890e2a5df48f68131085e5534b37817f08d6266432c9129226a44bc7a89137016a3b9a006d6190a85001600680050002058cb0c8783064a63ca0b1c73309d613b4074c0c72a3d02d625a96e28077053cb0c81310a8500360008005001a145c05a8005029e) (q (ReplayFast.packedGroup 6 0x47bc09094ae871b65241c689228aab1b1435f86c70c9a15524dad1ef05c9269638298249337207c0f34999913a1574286498f8dde56f24b3c68912cd143628688a89307133427949738b861344462496f89ba51624b3c43112cd048609094cc92cf1bf4ba1429d8cee0a7227cc43d09f11936397864c889343b42244949a74a1cfc34181688d5f184435749418e6a136c483492d8b4259ca491c3c91cde1d4a42ec655233106a642e81a92145206e0d19037035e3f5a34ec81b0b5e1a72488ca39256923be5278564919b3734ac748c7b1d24ad245dc2650441226e5ad853516a12226890918307fa457221cc89b087121be04680931d8121760d4886e8d3b21748a241a9911210947f1819d1fb9068e0d181a91fd90fd634e911b07ea449a44dc89b031e062c80c489ba09e06547f04889831e062c80d488786465312437d03b03423fda290c521168521b6267847d2be1217689f85b52109206e8a2913d0b66420a3f0c6d709dd1ace359907e8fb7121426047d780fe63823dfc61105c91e6612083608ef746848d185b521391dde38095ac8caf1c14ac38720898f1a4c26385568c6f18dc32b477382e628f23b7c56908f2501c349876d8d3e327a3b4c72f1a751d4656883a715251d2e1e48aca8e4f1e043a846dfa9d261ca32ec3ff07ea58ac39145ff8bfe1972334d23b268637ba32bd0b323a216cc8e546378cae18da32ed0c123be16cc8f3456189b616b42b046378c6e42d22ffc5ff1cd5195e2d785b1216118de2da91cc8c2b11f443798888bff16bc2d890bc8bd716948f345d18d125d0a05fc3c7017d172638283c905fe626c9064567ae264904a59451d862214741b2453782aa487228ec1552c36586450f8922895f47248f485f1220912b62ff856683bb11ac0ee44a5846e0d82233d2452d8510460f690be87c30f3c0f6890125a500ce2b5803287770eec2bd85851a490eee57d857715cd0e561f2981287271614161c6810ade214a160c3c9079a2a5a143c743050e1d020e8c56b03a100cec9d83c90af20324ca488f30a9e4d0c01941ffa4ba079e1e298ba83a34bfc3a088e124be481446e40c38b721e3c68c40b391e6032201dd8d90e95009e013803b05e618dc059981d05820efc96d8631072a030c28b8360818700ec32e88a7037e030a059c0270c6e1be43a5865b0ca614fc01d93e12dea4f5426c863105e60e5427b833f2b86074428b80b301ee07fc45340b38166030e0c480c283a300ec013863727aa14fc9f086f909b213dc21980291eb20bcc1df92db054618c41ca865d114e05ec0c48466816f5aaca8889b4804f1e0c1ca803b03a214540f380b7009a14dc87493e905861dc401380250bd616aa05bc03b072a07440f383d70a2a145c2a080010f06136427d80b705e60f041c98171104625941dd40b787ae000490e8783031a0f8485c8f7720ba40a405b80932a1615142e843e187ae48d42d58d170301079e0c485170f06030a0e8c1d10f0600ec1eb83950cb9074600083950dbe06243c1841103a200ec000813103ce0f841794467a3b23ddc7e3905d110e024c30a44118f061972161c2c3254d0f5e0a988a6877716ac1eb91d8872f1c4c3b94395807611bca9841179e6e045c81681931ef50ab6369836285534e0c3a14239a1fa0aa41568f4c8447103422a844284331c9c6db83bb032e119a092c1050249080e18d88c68077031c01d414988221724c82403b8432145c0a4863723aa476401d817b0cad00ee31b81490432145c8ec91d5072a144401d856120ba195cb4782390446080a11cc2190a2e052401d863723aa476428885610cae5a3c000851d0e621be41de8967047244ea1cac219029218dc1ca817f0a2e18dc32e4395a7aa147425684af2a6a0c4447e83c0829313042379561043200ec31b85170cd200043b481492b225a041e083931065052610c803b1c8a18dc28b86690ed21474000848f2d0205241e0873707260e541cb84a505a60c323b4d5910301086610c863709f640a47e395270f6e1f0c09342198076564400085410ed205f4237863709925a04b0d876d0432266a3b6c2191d623eb23b4c46f2ac206021ebc92d07ae2bb23b2c69314050f5637283d48ec30a044e4472782ae2e32392c72d2fa91b8633b8dd6824b04e4092468d8cea5e4a2fbc70f0bed091e12394dc84b70f349b74127826e049a10ac2470429090e12d82428cc716843eb46598bde342a31ac9d31291184e37b946a89f31a6c31a443f81c610fa273c6f31b2913163488d72873b1cd4273422f8e2e0e720cdd127208606a48a54117832e066c79040a98d1a449a03dc3cb045d00ee054803b0a7e045c0aa81892d020004309403b818e136432c878109ee168c5048331068600ec03d4117815205540c4853f098a18dc0bd800130a600ec08b8fc71c92198c8ec956b247a13e480546638a7e06242b98662822f045c262c0a9098a1b84000853f02aa0624309c03b0c251bfe6fa88c71c0d1b8629f95610002131433481810dbf05941e04669a7aa1302262d7dd0f0102a6054817f0989198e7e391d91c92145c81444c5898a02a429f95608cbb47548ec86578b6242e2262c637098917ce32b8669096102a6098853f0c6e17cc05496650312150429f86139f8e392481440a98be618dc0c4865d015207460df80c2815318dc26c865d03a2) (ReplayFast.packedGroup 6 0x2dac5b6452785ce2e6c5a683c90b3e0b8c59283e716c213042c1852723492e6e17382e3164a5fdc5cd4ccf80022cea5cdc59f00320b9c1718b2516de17640008b3b0de60ecc1448dd115024c645b4459f89f60b9c91388f326862a640008b6f2a8e2cea293c2e716c20b8c59280192fbe2dc42c186950b3e2d9423e84d90f022db452d88f710b212dc21a852714b623dc452978702d214cc0138b9b24d25d02644c3bd0f0249a254cd35f19122a641df87010eaa48b254ccccf00322a64620870d25a223dc4528b3b0d264b32667ca9900321c3437c8ccf130717242998982999f2db4c438ce693070bfc1d286ef13061b2a644ca9900321c342bf875b11ee22946478693259a2d3254cc019079a0f3c54c83c9191e0f245a6922718731a4c5eec67905ce5dbc47b4b638c1218442124a99877a4cb4bfb8a9881470e9c70c40199c3a30e40518cf50de62d8c66f801919e1279e1e59326814730e44f380a319ee33c45b182e707621afc64483bd11be609cbfb8ad5912a16a417991188d7f1a4c2e7c2e70cf2374a051c5cf17ba1aa40518c8916c60bfc1d286bf15aa07b41e3807724ba20a466746bf99e61afcc0440a3877a5efc1f180a315a9333ebbf8cf09427282c9038e18933f15e44cf45cf99e6173c6678ced14261afc56a83df014533b666785cf0f065282667c5cf19e633c434b82e307460ef467a86eb0519173e6798cf1054632242e7970918720efc6788c89078a0a8c2e782e31c520bcc889911b07d61dac56a9119316e15ec6764a13877a52823efc3df2149173e6448bdd19ea173c677943919e1173e5ee8c8919e6284c2e794951871173e67a8cf30dd6173c64483a9078a09e418d8b63139a1a0c75b932711d223844768ccf08361fe492e88310f4a0a6c0f384050fbe094418282168a9b48ec9a1854d03cd1afe3c18cf11c4e322435f8bdd2e123892713c3e510bf217c1de958c8d7f1aa43c18cf1302a337c676869508fa000435f86ef18711afe397800118722d8c13a82e70cf21ac445983711c4e1afc9824e2796c60b9c4bc867919de5724c75939a8147387461c80a31c4e06240f69095119a4602714c3a716c5389e1e383cb19125afc5ee40a387622d8a050c0a101460362712c00118713886a51881f10b251ba70ec00119e138660f6977e9c2b1364373433991da20c447487f905360ce42024e138ad60ea49e9854e9c1f136c3bb4e078cea27a211cc239224d3806341873e9bfb0f0c9234ccd8d2a4c12665cab72e422a32309c977040e184a329c6530d0e1d2466698ee982b052c6654c099812567c6098619182930266068c09181537de09e80ff2a2934bea628fd2835359e48c4419d97ce311c682971f16e106460d4819d032119be17382750bf20a6c304974485a30b44bd540a3814619ba530cd2f1d1a29826fac6770d0a2eba6f9cd3905c62fca6f8c4d92fc5068638784f8818f031c0d04d35818e34d23bbc0c70eed3796063967c826b031c09a422d818e08b265fc0c7197d147e063851e91fb031c47e4635818e18d2504c0c714112676063899c9757031c5d54ddd818e3bda6ebc0c72f39375606396dc9b97031cc0c42cb818e0b2a4d5c0c713550aee06382ba9b8f031cb344113818e044a6e2c0c72ced3706063949a9b7f031cb054db7818e5272520c0c7148136d606392988cdf031c33746e7818e1b9a6d9c6830d022dc26d5c0c72bc530f635b987a946300a401784891461206e37986f118791096aa282e4832306a40c8881b084a3f720cec19d10352e36063967a96d70e945c64add8ad22daa263c58b098d298e3508adc8d3b14cc34e48ef91de4d1205ac06f0169068e0428a62832306440d14da981ba371a6d3c3a930a100ce1d480328b930e942e44ae5874e2b921eac6d707a936962b48e0e9b3f19dc6ee40b5816a4b22531c06f14c507863b381e09b2b16246fe49fb8d0627ea007c251001d2fb622b8bec9b2737141794d8d80d601c42644a2b875e28aa5aed4d116ba53c2265c07100d6132a6b9c4db2882271a2f3d7d90bce10ca6acc5b522d10c3618697ae96ab1bac5aa41a18e6a49ea0cac5ab2afe16b20c7c18f0342065481a418f9fd6063c7ed4d3b81f249e269bcb05151a564c5864d35ab4a582a698c027013534a638295bf0e45345eb19975493bb076402d452d93ba207a277c239224e43d41588f54867f14b419f84ee9997332ca2e4d0b9d360042665c6cd0da214aa637c5771c013026308861918110a9e15397ac977f585c008488d84922232121c24306d505ce0b992d6853f084433f829e90bb169442e4b8d8e0a0dc417f83c92b9654325c0c06f00da0df44e94b6b8aea370206bc2e70cf2035a4e4c3cd1392481cc1240d781ae16ea2f2d2c10c821792286c6e5099a10f4387855d258214324cfd42b133d2d9e13a872f2f352d56308987b25c61a32516d2b3145a234432098d49687648c9594b278c1210d4bf982e495bb0f4c23398ba953b18243464a578e0a1bac4cb417382e6295a2eac6730ba9131e26784c694f7586450f4a619a5e2daa527c2db1709292e5958c03177a30144bc8c00947b188c5fe4a0785b609c414d4a0385e6449a25fc69b087a216444e84bf257a22a24ccc43d11d2266447349c9879a4db24e2d3eb1991193634386f71c450e362c7847d0719155635c85548243)))) (q (q (ReplayFast.packedGroup 6 0x1f348a5815d03b26552046cfad005e422404695e10f8902360179089031200fa042c03f2015020601780852111017e0179089137e1ec43dd8084807f04e4a72402f8312006c805802f0f621f1cb148fac805f062400d900b0102452c0e381bd20860724893803f005e43d402f91431eaa0ac4b1780db2d1644ea02fcf55056213ec09e850129ca44c43e587c90fde1eccb17805f046644ec2f796f0805f00bc8a18051007202a4616402f807e13ec00d900b0a0244c409e8081229606f482181c71eaa00e40178463227500be08281c9031200bc4fe81230f8a1f3c2d2854504a500be017823f089900fe040914b0312006c80581bd20860414046803f2285023600d900b0102452c0de9043020a072489381c71eaa07a401c81891cc614cc0a980a9227603e4043835d21ea0b34158897b022a04ac2de85150a1e1edc4e992e105121ddc3e5888306da0bf44c889710fde20441c0952713820c9a040c039011a450c0a980811eaa005489d4081811a450c00d900b00720204281913100a611946164081811a450c04080a988de44ea040c039185a02a400d900b208604140c48053226212d404087c9025502063d988392d0a07ac0408ee8815344ec0dd912703723d54046914302a615cc00d900b007203e423782b706ba021c89890f5059a140c158880512f50236046904303e602a2046c01b201613fc0c48105007f00fc04687c4815306ec89381b91eaa006c80584ff0a6615cc01c8fad01fe44ec07c819b010e0d743a290f5059a0ac44bd4039807201f493c913a811b1ee4aa48fac810b59747d64039807201f404284c3227500e6046801b211200e48a4836d0b6227748a5408da29244c404690891c86062401c836d091e402c09d90890152410c05e8f5503b6016a05ed00b048a037c05e81250f8a44ec3d18917083644b47a38ee8817b402c082804b048a0b3c3db8fad0f5a0a3c21b94e0815300e41b695590c0a452a046c039201604ec8988189011a3d540549043037a452c28184b502521f243d9968516d102a60468f552016452424791310072062408280930152072489389ef0f8a1e8c3e796ab12fa2e6c77440a99eaa024c01c900b0276087a046c039201604ec8a4848f226206240e381c50372452c8218503020a04a43e287cf227602347748f47225a58f47d6408da086023405e4039a27600e40429560810344ec7a3912c80734444054908900fa02140408a1f21ea0124136914d1dd200e40d581d72296075482181f908be117422c9143225a44c4289941a83f3091403e8085087e44ec24784c283af444405495588357422409c834b201500e605490891dd20994866803900fa02140408a1f21ea07e4136914d048a062489381ab1eaa0fc480581d70396452c82185b32286103c15e813f1f59103e22e8459225a44c4207851b2cf10af60d58f5501c643d4024878b087e1f9c247823122760af428c43f1831217a20d5c0e321ea022cb2b87b10fd655e2054c07d010a020450f90f504ca06240d581b902f206ec0bd8f551dd20a5c05441ab834a006c805807d010a020450f90f50312410c1f8817f1f5a3ba48a48137011a06ac8a5854702be1f443e394e48357006c80581c703923d5489380dd03550fc600d900b04ca43340c4911b110e3eb210fc21f2295069600d900b01fe3eb20cdcfad08a611bc2348463228644b48988143081a12d427e9512817b410c8a5819b0a8e057a00dc14b003607045d0401b94ce3d548938fad017a2fd40c481b7038604c4821914b0202024c64e911b07020fc40d2815d2222017c3e887d3069e1fac3d990f5059a006c15892a30afa2f2a64ed043012604040c481f502fe3ba48a485472276057c3e887d30f761e9caa496ab2286123cb2341a5834a0e041f8815d22221f4c1a787b32cae43d25fac14b1743563c89d495b88e2256a5cdc17f22352da60bc8ee8859f549c7d64033879200cc6798a990e1a15fc688875b11e648ec9a18def16d900ce5cd8b6911e648ec019899d174100ce5cd8b6911e648ec67d80331a220b3c5d0cc43232a2db25cdc58319cd2da61e4933119cd2d860008010964b0f2c91547718d521dc24cdc50309fa40aa4bec381193906ae0d58daf2cad22ae1738352915318443058cc490b725f41ba84068ff751145e8429b8d0638043fd829a8e8b013c9d646b989b21be45044201878a08040f346af87ca216a309c3b12e3e4e8c45745f789762164c7f4195832a5bfa2cfd25d02b20f1c5fa8dea882f0ea413c84170d721af44c0899a8a9310c49d34527874a1cbc13a82e709e9138e3fc88a50c25078e34d85c108fa1cbc341827503c62d9c45588e10a921d12167c73111f908ae34886ae813f0b9c1718b250a4e2dc404f97df00320fb4354894b05b25df4c0a857316c22d9423e8b6d055e1b6c0b48b690ec255da04fc2e715020b8c592852716e21aa416c82cf169a4edc5d094b51ba2027c1158b6909c600642cf817116c9167e2fb8b6089c72e8411d82832e0e0fa44698715129660b42718b6516c236dc3748747279a2dba167c2e71502333c1e382e70a4e2dc41718b252efa15cc1f486a905b20e942cf94b91bda056413786490c9e2d94abb82d3059e60b45b480bd045600645b0843d327a22a22cfc2e724ba20a491b8b6c8a4f0b9c5cd8b4d00022cec2938a8103da) (ReplayFast.packedGroup 6 0x59c0909903188652b4470920524ba031c4968c82818f029c0638c30824302bc634856f0361031e0b9991a815f02bc64180a71862031c55c812118be5f7c6298011178619d420b4121814e30c41d4856b002236f4470925f2e5a314a064c0a7186201e4bcf88d31785031e0538c3107520564990859f11c252942b5926a815f02bc5e18739014e30c403c83a907925c6c55c83e707824612057c0a71862377c5a340a780f205d44d480a7178616346419355297a519c4118a411b9605941d183bd0e2631a46408c5f0b8e112c62140a7814e320c35083cd245e32040578ab9018e31a42b580c911e64d0c4588b46818f04844799343018e06c6c818c42818f15bc06341738b06314a090c9a90ea615cc0b940c7935252b41d18772815f320c0f6825b168d029e0ba878d00f232040538ab9072a198c62f8c69168e15d42b58e0318a5029e03c81ed07961f7c0c482a300f200441718cab002901e65a380110f0207ac0d88679024230c40638c6902ea26a405786a91b960f8c9f8977525da11d405383990da61b6403c81570ae6310c246855318a65d0c439869518e6229414e86ad0c1631e2057c1eb0362048461880c718d22f0c138869705ba02bc55c83e502ca0bdc1cd8c5f0da615d46cf8c531886380cc358c80815f2f0c16e80c718d209c434b857b1b3e310c05781eb824230c40e7c3bd0f0506c60908c31018e31a40ba856b0f1a3202090c0c718d206c499781211902031c63486f92e16076464180111a6225bc5a382750cf20b9c0e783c7078a2ae45e197df18a65c640ed8c78839f048464081b1018e31a4b8583a3168e00440e782e70cf209d435888b524765f1c396923b242e152c1c441db8d22606c29741d98eaa1e020ebc81f11ee539a0e7c69518a507162bc887311ee12f42a741b1818e31a40d8857718a506c60638c690e5a2d1c13a80110cf20b9c629847d0d2a1ac445a92fd32ca485a090c7390f05031e0d8877d018e310c62981b1190215bc0e28ab9024222144e141218242031c621857303623204340856f038a2ae40ba89a910b251cc5e18a41186207b44ab4121836232040638c430ade071455c8c530b0a47446e6958f0821031ea1b81b1190226a40e78c3100221de492d8157038a2ae4c2d8c5f0b0219d40ba87630ed61d9c62980c704de50646398b470de20ebc700992f2682239c1e886c905fa1b0c2ae8bc30242266463c41cfa89205c40fd8e392dfd07160d8877d0b4261620d8c0110f0206c4621985b013606ee37c89c6836306c46fc8ab8836319dc4d488df186205d40c481ed078e1be48fb83a3168e3064bbf8bc3105648ec35481751352511c0ab839d30aa5df42ac8b56835f0f3c1e38c94835b3afc163825c835701d465c41a5874648c20cdc1ed2fe10646b858989086500ee26c86f90e621c4c01d8005274e5f8c2958b8d10164a5a08ac115211d063e37783b12875057684e876b217104ee5548acd05ca29fc563813986e2564a097cd0b0029001e09285ab0df2517400385410253060c0c2802981e207da003c6f90d721c4c003876b27aa4f8409485170a2614fca0696e10df234c429f93d509824f84389812509b21cc447e88d31b8a17341798dcf027210cc01480d9061e0044bfd8c0905b60052094c355024d001e37c80071a625172003c6f90e26238c39888fd0d7213643ec87670e92377409280111b2e145c094812f0276001c74b968f0951001e0039681087104ee5658afb156e0dc4665915d160a15a44b38ad8825f004437c87312c3625749528537068a58cc05080071596332c58241299b2e145c39888fd0df21c4c47187670e921ae46ee812f2c36257429b834501420b3400381288143028411680d2825f365c28b86f90e26238c39888fd17021ae418a84d90fb21d24092812f02fe3a5cb4796b111320ccc254813995f62adc56c8569036104be6cb851706c2144c37c871311c6004439888fd0e920e8c35c82fd1bba373c20c812f15962adc1e2837115425954546889323de5d3c582412f831e0f1c1b88c2e82532a841e28aca824f136419f412589b21594244873109161be492d96730b3a2eac2658042822b0d0c1a38190817b1c144c140a989b6205a046c71b265609048f786a7047a0a14223822f14ee04bca5740858d9a1f82041c083010a0624322408381060216789804f2c4e3c92041c1ed1e8102069e1801480bf38ac08c405b87fa005201cc1c90c89006e17c80158072422400d805b00be27cc075801503ee020cb3f913a80bf00e4844801b2016016c02f914b035a3d547d680ff035e449c4ea9111027604643db87c30b02049a02fc05f0072422400d900b002a05e47d68ee9026e04643de87a701023d54b55913b091e2332040d6e72275017e01c81a52111016e02d91430102017c89d40819f5a00e4844805b2286006c6fb900a80bf00e484480f90036402c28092792261016e01c908902a600545d040399236450c017904303da45242d8914b0f5617b2017cfad020259743db87c30f9a452448d914303da005489d85b108de452cb3f8f550126057c2a285a70a2e021200ac015228600bc48d9088802b44ec017805f1eaa00e400a815500b6017c7aa802f2112076c729405f805e422402f904307e2402c0e78e5280bf017c049802f211206247d68101011a402c04087b712c6)) (q (ReplayFast.packedGroup 6 0x105e38d877688231e446bb85751ab9103e0a5958e87fb4b6c4ae908087e3059c47241178d26045a0a3c6ed0e0a0f241d282ff06e22dac2e497211262572c1c081471052233c107840517a2039c30f877485370ebc13a829a87cb04c4bd1439d83da0f1c20386671055080623b80c10d4609e439782db0d0a529c10087ff0d8e485a1cdc675073622d4bf4439b87521532051c3c701450e261d993ff241d0e0617f83c9074a656c4c6435d8afe4acca6a931086ab1bcc4f6433f920264aa199c2f300290c9e1038976861f0bfc1d28a6285f315ac3758a2c85ef0b8c00a42dda7be4fd4907408d828e52c200dc01b01190b3e00d8a308433006c37141df803624420eac01b11dd06b600d8d8a8323006c4fb418d803621e20a4c01b0ec104e600d8c7a8177006c61640b780362eaa056c01b16ad021e00d8a788107006c46f4071803629da037c01b14e901b600d8a5080d7006c5224053803628ea028c01b147100c600d8030809f006c043404d9e0e02dc7be4043ac1a154c23c801880731a4c2f1402f8ce65652011c0070b59008600385a8803f1d54910401db0c622d200dcd8d005e01c400f802300e200bc00f801d003619d4035806f05f6008400a82e72602255200dc01b00e200bc00f806b00de013a00ec02f0086006e038802f003e006c026808300d6014c028801d00de0bec05d801512860b9c166894f0a623c0c01c80ad1435013e17d801505ce4f544b4402380d601bc17d896d05ce0052010c06b00de0bec4c28014803f007c532804f004228cc37c937713e215a48ea402182ce111200fca69003e0074010802314ba013c0368a332826640c4f8406d83a20ed44b0404f80da01ac0d6892e805f01c401782cf027228440588149009e06420a4c5a3123d013e036806b03ee168c04d8053009e00e480e919f26fa46aa09cc13900da01ac00f801d009a013c0c481f7142205240c681df0323026c52f402f80e20b3c0178053009a02b42988039235100be03882cf23520b7402680530a6200e485c8219032200bc00d88d3121100be02991c3009a020c035806f03aa168c1f6905d01360be4017937b239d0b761f5892e82731c541ef8138859f0f0c3328817170108660279028835b07dc056419180a2440a056c04d009e176a038c0710e7202b43bf4043b206010a09cc31126e502b605687630ed61ccc4e9806d00de0df4332877680e306b43c180ad00d6014400e8023009a01bc038813904321e04660876b03220c9c17d80bb08660b344a18a17129626544bc89ea84331e04bc780ad0ed62e0209cc7811982294c0c8832712c2268c09c8a42835b086405681ad0f01096e45998aa835b1dac0088cc114aa15cc0d689330b42168c51a8a27142a25ac387847d13ea13e4345860b05ba292210cc0ad0ae629943bf8cc10ed6296412d8a37035a24ec2d18a19145211f44b5870f09f208644fc41ad80da01ac026804f031207dc0d6425b80da01ac026804f0b4207dc0d6893a8433182cad38a4c822f58fc4598460815b0b3c056804d009e096c50c82f7123e191410c830f137205c4502856b022d0c3e027804d123e086400f801d06fe05dc4d08a010b0225d217bc25b015a286416789d114020c3cba389b905ee014c027856b0666055cb06887710ea497c92288eb10fe0cfcbad81e9238e16e219fc3c324050c3e2ba82f79bf2281212dc2cf00a6013c12d833f05ee15f418785291bf22882187c57d000a0c3a17bc2cf04b602b419f835506ba026c69889a105ee463451b83a913790d7602991bf009a3dcc02790250a52473409e8501144262c40b3905886ab37e4519433f9982014c19f8925125626846698920867f161448a425b8aee0b3c056835504b647340028053009e0cfc512425b815a0b3c1aa8053009a02b402785330a5228a42b5825a86ab014c027902509f60d5404d8905237d0d561aa856b14c90d56029804d04b50cfe389964c86670facb0042cf8efe02b60ec805300da01ac027806f00e20b3c50e8a11198202b45068a150c220ccc0028529140214d44cd91c48667014c6608a0d00de01c40288658859f014c028806f00e21e0466082cf067e0ccc32c8a54867f33040378071059e014c028865914a50cce167806d00d601bc03880ad1982014c028865923ae186451f83278d0e0b7637b802100de0644baa42cf80da01ac0378071015a15f42bb82dd061e0b3c51389a114690c3e51289a114650b3e30882ce85bb330451189a1145d0b3e029804d238212d47ba41918042008c03883bf12fe064425194f8858f14d46ca401b80d601bc15182e300350af60b89672851f551455a428b88fa1af436485771c2509762bb92f484b70a2c8e842538a2234d211fc2f32eb200520f5cbcb179a07ac5e3423d949e2ff2117c005043f1a7489e913f0b6242020fdc7fb2c8507e633388d1241d07ae2ba9374836319dc24a41758cee631c5e841218d2a4eaa06bc59b0d3e03042fb40c999a23112063c5df0dcd02be34a80d680f301e40538c8102ea0e42053c0a718620ea40578c69018e2ae40f6812102ae05cc64180c9248a23b49d28c7318a616141619419188505ce2c38da68243029c61883a9015e31a40908c831202238492d8e3d188504860f680a718620ea40578c6900f2612c62f85810586496c62140c7814e30c41d480af18d2) (q (ReplayFast.packedGroup 6 0x5c4443080fd2aea39e2001ce770006019470f8de30b8a17042df8e6500c2018c36686d300ba391c1b182310fd21ee441b965d10c2382c73c851b0399018e73b800300ca387c6cd806280c3366c125825904a2391c7418e3506ae0d7c0634003829e043c288976100123994001824504aa395c0c88e7a80071444087976109ba019470f8de3006e01542e185bf00c2107c41b883f0f825974b888e0b0006072c3ca80df1b85018622a8e7b2d4639e2004c0670312019470f8de30b8a170c2e085bf06960d3c73a8e47021608c43f487eb0f7220dc3d8965d2e22107c705800900c2072cb2b8dc28217092429b8e5680cf378c02a85c50b8617042df831b06ee0d3c723811f0f6e1ef43f3883b0462019c20f40659b36019447e966f1cf501966cd81431d06063472b810b107e019473b84ed09d603a45c68e6507ee39d2085c1431d06378c6cd85bf0f821f942e38e0b295614440858e7709da2cb40748e35001e3992085c10b036e55d473c94ab09f6170c2e0806508aa59120a1c4211bc6110c73b8065106a20fc3e085c71082382c0a194aa8b8f0154a8b44439b3617142e084ed09d603a473282590462391c1ab835f0dcd10866f180551b3616fc3f487f10f721f7441b884900ca39dc27684eb01d239940078e35165a3a0c0a194ab073f545c70541438b86170427d851b1cf2116422140658b8616fc20f842108a6123cb328e7a80c72e3402c405d86b201661fc8e7480ab015470f813f1bc5015602a8e7f0286378a02ac0551bf604dc6f1405580ba018c2e285c100aa06240db81c1037e382c73a8dc3012617547238231073e595a02ac05900aa018c2e285c30b82171c6e1806501fa042c7058de3012605043c38e650fd20d3c1188e4680cb019403185c50b861704af6957509f639e422188470fde08c42ed45c780ca018c2e185c101d61734af6957509f639e422188470fde171c2edce470bab0d3c73281411bc5173601280d28b8f17142e08230898b13144e645b98afa11f42678e128b3f1a4c34a8d408b1b5edc6ec456591d223dc61e934e893f4e9c94b92dc821b11dc34a8677109e216445288b9093e4eac086977a89f3182c27c455986de07bc20344478a6a468216bc6a7048247bc1f282d7088e033c038454f879e284a2a6c6912b91152e37783c906e225622a3c3c904ea0e9ca80452f81820b8c34a977b0b0a22cc3fe92bb256251d2294d77b0a3322cc281c72d08fa333226ac77f047d004e0099624897b25e46bb43d98af232da057d77d0ae602bc1ec97df0b3a135464f8acb197211dc2b489c3000e2e6444043d9815e32b425e888125fa4f7c1ec44bd815e004429a85730b6e15a41ecc4bd197102be25e83d919762d6c2b480af195e4f7c43988a525d23282057c5732fbe2b340578ca087b312f41ec88d30f061be40008519000a046ca2e8c2687b30f6446987630ae6140c44d8b510e12046c27e8b53321e29fa281c8d30ec615cc35497df0b3a29fc5a78b530a0615a4442933687b30dc4377875505460b9c1d88b631bb222dc45a88bf102222443fa88310e42086c6c2840b080a1b0c29c853b03da07c40c7832907b2083436a88248a3332e40008c288a2f0b9430686111985130e37585350985144e24882e4815f07b405740a78de61bac5b080a68a0719dc452829d0f7e5e4a26ac78311a512f62478df9097a5df42b9859d09aa2b3c66c8cb10e1214d40548c3309fb07b490694570b7913562ce86f909aa0efc5cf958a89ab1be4260859d09b6234c3b584f31ae6003415a82d505f6058225ec4bd194212f46fc8acd09aa15f425e856f0d0207b4978885289ab37e4c2a8ac3192e16142b7868103da53ac42944bd9bf212f426a9855192d13566fc84bd28e223ac3c7856f30aa270c56144bda8e223ac3c786eb0ade14d425e84c38afa505225ecac10b024c7a254c4bd17962f5438484a917b215fc2618bb7241e233c902934f17a5130e25e8bcb09522f642bf81eb0e6a2f5426d84d517ae1bac48382e509864c4226ac70129f612a60f58df90951132e15a8817254912a65918a9703da12f45e58bd50a6a2f4c17982e70136420474b913283d72f5425e8bcb03d62edc9078b2311ae22942548bd2850f15ac14341eb897a2f2c5e68575099e2f542658bd70dd607ac2b582f90c124b645e7867b253e2f22265c4bd17962f54bc7811b178d1316962942e898723cc9a19433164512f65e98001097a2f5c26185331b2d130e25e8bd709862f645918bd3176e2f544bc8bcf06e21bbc33c87132e960b9435298e30c12086c46b88a52f262f22261cbc917a62f543aa8a5b11ee2294bc38bcf097a62fc5eb44bd97a619d45ea86eb097a2f342b5873d11d22384452920514e22f645e4856b0dd631bc5aa8b270d1912f626c8bd517a61bac25e8bc7286e616c2b98bd917921c149cf88f711ea2294448978731462f3a25ecbd517a61ce4a38856f11d22384262920505ca1c5c5e48a5b17b21a94c99829d0b0a2a5a254c2e70cf25dec5e444a385ce0cca246c3cf07922b32232d11f0b6a4482211d619084511861f7807b2149071645281c483cb079403c444d878e101a13dc6950ba909de33b97e9117a1e3c45a92fd05c61a5c23c8d9f26a2154c99b827704f6135426b98f0887f0f3c3a5443995422adcb218aca88670c2438096991bc9) (ReplayFast.packedGroup 6 0x3be59d8c410e9e0ef461184a311a6311c08b86090c22551461f40ed803216642c58ad681d34b642188689266612c4238956081c7595406940df8dd60be44f4860925b2523206ec5a923cd0206179808081b70f045ae800e81ab492454340d38c0e5c5c30140d1874a0e72063c3a704010266311823c812f0ea4c8d406d87ce0b5a034c1531829019e1e782c080cb192c2aa406380fa068a01fc18b007d0176397898e80b31b5c2864049956e2b2c54689d91609011e36886dd0dca1b5c26c8cbf06c900b626c83d480571b3415640258b062b0200bc5791931003e0078025002e426a012c0552326009480b802b0a02462469d91908057003c01290170056011c7af80dd033e00b477a4047ad1200ac0c49505030900ae0128059202d003e8c8802b004a405c7db805d001e34ec8c4400f805601548c98025202e3edc07f8137008e115c280879b009203e4007918700aa464c01290170a02115c7db80ff026e21a4ab9805f091e18848be919a80933edc012901703a6232a015c05523260124015400f88d2003a024c063231201248c8400f848a003c0a8804e809301548c98025202e1404b73904d00ca071ca82967f1dea11a4238804880cb3edc01290172136062c4654063a322118cb3f405580aa4642030c6b52cb9015602a81832b22054c2378025202e3edc0c48e4880ab018402a84fb004a405c7db96831195018602a84fb1f6e009480b88cb2136009480b81d3032e5b9c8cc405580aa018407c82c880c35b9c01290171f6e01760e9962680b3232c7db4055a33259bc8cb85b1213500b60bc904c802f038c00b8ef4804b009484d8055233216c48cb4025804a464c02a802ba33216bc8cb4025804a04c4ac89190804b052c02a94ab004a04cc0df8fb7005655ac42e80f109d2591c8c8402ba09a04047af80932ad606248cc8ef503ea348442e815f09d20b3c3e996472cf21ecc2989684804b52ac826814b00aa466474380251f6e017409684332d363bd40168f5f034e00acb4284b5035100ae77a8f5f01ba00ac3d887af00b21e8c8ab962129ee22ec14b405d825a15b202cc7bb01fa050408c405580aa46440e1840e80ab426c02c8055232501663d58182801f455c128800f21ad01562da9196809304f428091872336116401a804700aa446c024886110d620d441f8841044617bc2f8861721f601640344049808e466c8c38501027a015488d8459006a017442088670a7a18843c580e30092426a02ec0552236116401a82230bde17c4306860f21f652c402cd63101ba3d7a02ac459006a039412b87950f1652c441b884110c218341114049809214047db805529ee09a41be818904050156299984d17d901262998151309a2fb47db401781be3d7ca7780df1ebe025c073911b2322036c74384a1094e0aec06a400fa2ae092c12c90fb0bc2466a004c5c10b7e116403088a10c4d000e73d8de3001239fc02c8049002e387c0018dad02f2003c70540039bc639ec02480171c3e03e403180031bf603fc02e804700aa17142e180130112022c0698dc280c70624024400980c6370c0048e771b4639ea031c5c30b8a000c6fd8de301fe017402380631b5a022c3c387c52c5239ec0018dfb00ba378c07f80631b5a011c2e185c501161e243d280171c3e0c74b334063801239dc7a38e7a80c3170c2e084590881016627d80091cee000c02c8dfa80bb00dc6f140598a02506c73c400f800637ec02380550b8a041401b85c30026024c6e1808911960624b4d4009801e39fc2df85c300123552007c0090b8616fc20f8e7b08de016470f815301f2013c1228de308ba11540078e831cf21fa410c8b150fba39940308e3480b339ec02480178006005c6fd40499bc6000cb138dfa802f062c0c981971c16370cb738e80801f170422d845d08aa39fc73d8e831cf2054c07c895b162a391c1238e34801320fc3e080031bf6549c6f14003801e391c02c814d000609341248e831cae01b473d4003801239dc02c800304ca012472b8e7b08d203ec00b404980b2000c13280091cee0d2c73a8e7b08d229ac1fd8e1e800717142e0800f1c8e08c43f487dd001239dc02c814d000639fc2df8e35042a012422f8e7b1d0601b41368e5701de0a4c6d640498b8a17040078e4704621fa43ee85bf1c6a085402c834731de1fc443e87ef1bc600dc0048e77029a012402a879701b606b4741862705d25f4472b40099bc6000c73f845b00b20d2c73a800f1c8e01542e285c1001220f441f87ef0f8208c411a824905460ac472b8dc301da03441cf4059801e391c0018e7f0b8a1704732824b04621fa441b805d00b239da02ece65001e391c12585c50b8208c43f487dd1bc6018471a8377000639fc3f8887d00ba2cb474140618b8a16fc190821680b3170c2df8d54801f0d6473a834f1cca0d7c1ab80031cfe0ddc02c88a3001e39dc02e8e8304c211b41fb83f91cae387c0a580f7009d01762e085bf0e3a096422f8628801f000c1a783771bc6399473f85c30b7e116c20f883d107e1f8c3e0800f2caa38d202ccde31cca366c2df87b90fba003c71a81fd06821bf4373805109b2378c73f95491c1652ac04c81868013170c2df841e8007366c0328e1f000613b427580e9171a0164732400380ca387c6f185c50b8216fc73b806700060d3c0048e47021608c43f487b9106e))))) (q (q (q (ReplayFast.packedGroup 6 0xbfcbf88073154e0f0c91882b1057602d40b5802102de1e042ff416f86365d7cb5092a52a8a099458992c92b262c2a0b5c0bd034a2a4c3a88ad105fe0c6c15d80b504ea5d7c0ab838f071622ec40e8811112222bc9078b0b15ee4b24b508d96816b1be418d975f09b6008c0b7816b09ee271c20c96a1254a224c05a8b0a85770c6c05e81a515a20094bf88aa7152601cc1e1923105620c6cbaf878121250ac6398895d02f61be4023802309ee13cc010963707ae5a3c0a9871b09ca0b346df964d04824a5a0b1cb5f07620dc4408889102c6483410d84190d86182445789c4846b0e940ac813a834b00941b880bd24620e8c0d28235017e04ec0ac8b96846b02f4c5f8b5f199225e466b41a5a4620e8c37c802506e202f426d802302ae13dc20c813b16be058c416840b05ce335a0b1cb5f10f64844c5f8cc882770f1c6f040bd86e2069405e8587004a4a7205ed22f004a02f45b591fb0e0a12a4c5f831b158e04ecbdb9598817b00945b580bc804b07b411a8025017b48bc53f4025817a00941e485c90b66058a11ac0bd0e0a00940f68371046a1be491883bd05622b1415d920f241a2b0c299945c8577233c9028a7115950ac605e8371004a08d40f69231077a1be438284db09e614cc90688cf240a296c5604235879256c2116c083095102f60f698bf017900960f6802515260b9c58c40bd95262c2c4f0922f15a100961fd81ed06e21bbc18d80bd0af216cc2e48d290d2608b40a38083004908b66448aca817b1c1420083fb03e207b41b886ef296623d44088891241a2f4429c860904ae02f4964820706525e44197830331ba01d448940bd8e0a0feca5988f511224834299920f11ee4e140f686f9246202f41de8ac714fe2b0ca05921082c70dc438281a502c5051e0a382b126be1e7415d8d68828f051c1168819019608d460286092a8a567c6b64235828e08b40658609103225e43068a4b2a8a35aa116c14706fe359411683712ff2300411a971300e62074448920f1a865f7c6b485c90b66159a11ac3712ff230041e48d692fbe348c6a18d630d2a483c2ee82e72b8e1ac20a3c169172608d45cb895312a2051c30c854a846b0dfc5c89709046a292c54397df16fe0abc5ba42c9813e0052160c46d2dc109561e483cd03d509461288254845b2be41168c6285630ac465d42bb9af212f45cb42b1985232d465c897916a50ab617982d100290a5e17982f6851f360c608806d1aa10a16308854c85034ba4c2088b484c337745ac424d8792093212cc6090c220a3a12ac1690c3209541e7957c84ab29f42a58a7e84a30b9c4bc86192b12045c126c3cf155109260368e22848f19e41d184e2846b08b45c98371074a0f1c0c481ed03362dac2038b2b172e20b444893f9171e08c6015977c845b05a465a83c72e26497441480a31ac5058e983875a8037044458d8163163a029ccae8163163a044458d822d0cea1cf4470920511d222944a68af30d264c44c8c959d161e2a8c1e1801a845b15ac2b78afd15b650dc92d95810ae6055c6d38acc82c700040888b1b00f2551c47488a50f0619d4bf4822c8223058c56d800100f204441238acd03622a8c469816302222a3c17382311a621d1c11a84c115b644d42b489c715f908d611887490e8e0444698800100f2058c56d8247159a06c455187310c6247f490e88a70c6e1d8cb08823501fe36d4b7b975325924aac8f785230f3108c6000807902c62b6c1238acd03622a8c0888a8f07620b9c11891150c62487445383e9013908c6547800100f20ec41238acd05ce058c466823113c22624583424782222a3c000807907620b9c0b18adb077a020c57e8569222e0bcc31891fd243a0f8c453809c82232a3c00080790762058c56d8b1d0f021b84088800e8463425c8fe907882c72a3c9ea87810462364cbc782e700f25c2c698821f03d20ef456681632efa2a8a118c6f92f1e091c03c8a8f05ce4f54b0887810ec61d9c345873130d634c41de8acd04922a8c038823084930f142328b9c80e35e64080823d00e2147cb1994af2e9a0daa123c63105e64f54b0887810ec61d9c3458731243a08d437b8245af3208f607f8db50c6a0a140184235951e01e41798231960e574c0158b0e845b234c551422397aa149c60642198b42059c9f24111877a2b32037c6e506260444037421781d65a2419e421581320052101c69f0719080638d8dd683fb0ea4375872f0c7e4994b2041e58d2a4b320e9c0af0951073639988fc8397055c55b967302b2319a0d6ce01172106a662a8d3d17e65c2465141a78d2e1a545dd41a38c125514bfd419faef65544bc941978ff24e142df827507564844a3493b3053e1aac249989c83271824454842483231c9447b93108317301c2bb8bf2830b197cc40414f997a15dc651414d879e282a0a5c783092100ae388873307d247bc12095452e7a38ec015978b1b6a148a0a1c3712ed6483a070c0e11c99050639b88fc82670de41bd804e825b3ef419190da82335194217406d80da0f948f78281050a0c54536408d8cea11f434a85770d1a5decb9684bb096e16dc2dd825701c21164046410f89b22822085d6bd09161674b9484db0e6a02da011c0232ce50406142822d05960b4a07fc313085101ee03d97db15a103f60f28bbe81f7385c7198d1481e303c469285751a3503c62be85771a89) (ReplayFast.packedGroup 6 0xfec2fc41379bf22dd2092c2ff06e21bbc1d2920d11a2203c195803711b620c491d8ddb1bda101cb2e827f04fa5f4a089d6270a0d039e044811302d25e1c00280e6822702f4044802102122dcc9258175003104262d1803a817b182430c92c902d101761b8808900421bbc18d853501fe017440a88db17a25e9c304861902d24b24b2a978117065f7c597405d8042022429a80ff0a7214ec29983a506e20bfc377832b065202f45e888d711a22164452923b01ce5e4c34a85f90c8618f4320824f05da0e2c02e84b702125a9207fcb852fbe2cc2073cd9716e502f61038609259205a430c81a31661022637780ff0e0a0dc404482ff074a2dac2e483c9070224c4ae586cb040e203441488cf065610145e8810301ce095c304971125921ef42d988090ace0bbc49f8168811303fc38280bd011248bc5a985790df2044c47a8757169d044e448920d0a66517444d408981fe47ec3828021304e12a404481152b31022601080bd01fe609c00b83710dde022432b8c8d0ed9022601080bd01fe609c8fd84a9002e0ec438286092a8a0b9498888f511224834299920f0df202240898ca681130084c1380ff0e0a551417280bd002e4c4447a8891241e483429988f325fa2044010982706e203fc37786f9011232a4089c71b0225022637c873125924b6410383290d920bf4c47810101110466098806d093d0456304860d084903fec5f80fe822704c424f41018e36385207fc371017a0c6c39881470df248bc91080ff0d920bf417f81130dce325426c852119664f6c29a816310e103fe08c85bf244248bc05e831b028e0dc401086ef01fe32545af86cf0c26564c08040ff823216fc91080bd0636051c01086ef024a03fc5b8867d0d9e2e2c0368b3716fa14b4b2140ff824a04642df92310746488405e831b028e0dc4010811513c2032c108867f115e224c07f82750c12204c3fc829f026e0064036819c826f367424c868f0c06595483390cf03ea07cc53d4125817a0c6c0a386f9244204640928ba912f235f2092c5bf06e21c1c30693f92b26017446b8b71099e4e1433e8b8b280610646e74119a4620e8c910922f0df202f418d814706e2008437781691992341408c97f90ad204940cc8d830d9e1c1c6a88131024e34b42998da4824b30442f791ef051e10d46968709058d046605e831b028e045438c871b033203fc6a841158e060dc44578893102a106446d89ff0109044e17f871916be3324ac982e4820312a4172806d196503fe39686ef017f1c2426786de817b0084050c1670f021112044ca99192901ceb8c82e480df6404463402d89e6061c27884dd023100ae37c84d9000a13ca010c02b1b2e00b401080059a6200143a740639a921ae2015c02b00c614d42c0807280d30e94226406380c6020c01581ed06e200b401086ef00d22d4417f83a5078e066c2038b29105e20b441588a5112248ecbd38385170609bc321864907d24caa034c063005600b4010809b017e25e465486f7138d018e01581ed06e200b401086ef00d201bc05f82e70cf2018c023871105c901be5bf823516a1018e0f686ef063602fc173867912f2018c0238ca9105e0b9445286a531c618242fc40698f3a0082031c3b105ce102a024c6a531c500b6015806f005a01242bd802100c61ae40f68371063602840448007022a5ac44ae80693222507c8a98029221a43441de8a8905262d62050c3b104c1022637c802100c61c4c398811302ae00ac037802d009215ec35c82fd09b207b46d589cb16b2273c64f817708fa022405083cb09521aa40578dd50d16323a050c3710dde101c416882b1052204497e87d5031e0ca42ab875d036604dc10584d7002501be03180210d721674037812480c700ac0f683710df2018c26d80a1074a04ec0ab80ac8143158c0418cad0a6a01ce38484fc80c700843ce802b005a07b40108b59195a0ec40a182db1b4212a2024c31b0356051a016c1ed06e202fc11a8b90805700b4010837106361be401582d90c620bcc45380630e2a234c1f497f700e603fc024814512ce36e405040638056008431888a7005a0dc403189891a6209ac050d08d1ab245aa031c02100560bcc16c83710dde1774023806312f208c458140638bba011c1188a8a808f1c1c142402b8042009401086f9005a0dc4377831b0e621c54031977d07d21aa407f8db5008e01cc05e802b014234da05ec6f90e621a1c0a2842b020200c2050c2ed05ce1c541f480ff2efa00ac317822711562a2c8b9915f21a617d429d8539111901ce38a83e901fe5df437c837106361cc40028dc7151a12943cc8b0d2b2601cc58240478e2a0fa407f97f72efa1be43988047000a371c02484a50f3201ce3439754808f011c8854063861a442c031910d0ed601cc023d109008e16d483b40478df2011c27940738ed61c5437c87311b8e01ca031c5b10b5e41dc8849591220d00b601083710636257496d8025005a5df4186822f043e2a8400697051bba2b2a016c02106364b6c012895d2c360dc405e802d0e921a2c523402da5b600943b3876b0df21cc4080806309e6077c11d802c80c7586c39892a5046e028403140bd86364b6c012876b0e621be428f895d2c3658641868073016b132435940738e2a0c6c002851d15422b2cbfc8a8c804b234c1868014804348bc05e831b034a2a4c56880250ea2)) (q (ReplayFast.packedGroup 6 0xb9c3498c2b0762153c04798aa81cf005c3aa87810946003c9e597f70762308a00bc6930b9e039c0718113077a03fc1738679002d044e0ec84a281cf1d5409b81250782044c1d1828325de153c584401781ce005c654857f0071005ec29806d196a005c1728191193504961df8125022630e42928d88824b044c1e483b9198d044e1d182e70d260a3408986eb024a0f3c00d41258d6e1a4c09241378efe128a089c73900020f040b294b50f06128a07fc0ff0e9a09c4137813b026e4bbc0898a9e827703fc13792ef02262c2209bc26f25de0ee41d181131566011447094b51ba248140b889b707b24d3a089c0ff0e9a03fc13883a305ce1a4c1dc8113181e581c14641138d260f3c089812597ba4b3a089c6b70e1652d46e881711b0235842c9876481ff038c138827505ce19e434983bd09524b34459920501ce489c01c8ca9002e009cc2b40e78e161c34172806d1951038e1d183bd02d2153c35f8ac681a701dc05fd38d014502d613a82e72c861a5c123881e81571a44b62825a811f2b1c45a88b325fa48149138ca930a632d464d856911b9018e46984a280bb01b48f795452d3a0cb2023c05d0021010e388943500225f841798d0b045d00de04480211c4e023c1b8803701120c6c010804316b2327c1d880470b465f7cc2984a905e632e413882db0d461cb42bb847d09ea443488c8cc32c32586c3a387492ffe04c4b1980bb03c1011e0448021006e010c64f831b195a483c46b88d1119e4e1497e8845008e37e465c4047a9da4f7c3d08435191e0b94bf986a50e221824303825f1949010e044802106e200dc377831b00862d3c02381690dee018c44d8b512802483c2be82e511ae1a94388829d00962d3204cc25f01a5018e5a785a32fbe614c25482f316a60b8c2bb913708464432023c089006e010c5a7869506e21864bc382af0f6a22dc5a884191122086c2998062808702240108371006e1bbc1d882e70cf225e402382e50132010c6548c9b241e571cbbd40438042022401b837107621bbc1738679008e0b9404c87110d4a0c6cc7180430c5618b405d40998e221a9417397df2df612a41e188968087022401b86ef05ce0dc433c804705ca1a9418d871131c61824010809b0086325c29a80b480871bbc17383710cf2011c17286a507621a54bbd95432b9222dc45a81f10d861c24408889125fa0cac19489bb0436081c10698150a7216d42d9924b194e0d9c021408f8112008410c8089004238440448021006e0dc435786ef011e2d4465684a305ce19e41f680470a25023e0448021063600dc1b886af241e14d4467884527c2051c16e94ed086a023c8ba809b27aa323a047d619001a5c8ca06851723c9017600280e2806f022401080ab0d4a5ffc010808901561cbc01b827506e25fe404785351bf214cc05f805d05e62ff404c8bf717d219e472a86952ef25dea05fc0890e221a9418d96192c364b6c07384c917fa02644bc86b317f257dcc71408f8df20c6c010808906e202ac38886a5017e5864b0d800d01ce1324c0098150ae6023c224940c811f4b6c00698e306a21824afb821b256a1acc46884cd05a2023c53040bf8042022401b83712ff202ac05f82d5056a503cb4582fb2a9a03fc1f6816081ff0224a0782d500425a2c04d86f90e220c6c5fe8df91806105416e940d06a22f8205fc021011200dc1b897f905fe1cbc3778e6d1bf203fc179910905a202fc51e40ff80420c6c01b83ab06e245448ba87490df202acaa282490fae24a48b440e78c9a5cf205ac0e72c32586c96d80b481cf442413591688157039c1b880372ff2022401083ab04ea0bfc18d86ef01fe0b9c33c8979008e040c907814311ae23440f487f924765d441c580ab02ae0602081c6f91a96040c5fd40ff81ce03fc38387091aa503fe0738089004200dc13a872f01fe483c5e88d531a3618243068df90b821a6c6a68d4527d64b6420c80190ad2214207fc6f901ce0dc401b97f9011200841d5827505fe0c6c0c486ef11a2233c91d880f108a0e2c19588af2c4e055c49680f101fe35345fe81038d0e017a07fc53526b2142c6b5843d1a49039e1b880372ff2008404497df30a6168c0718533000a304c5f78c030e0e564c6d28c0b017a2f82071c063252e37c205ed24b25b210c4030c26309e1017e1f586a92efa125c0a497552c6608dc4d384a48097492cbcc80e2806f022401080370e061c1c384804b2e12017c3528ba280bf5ffc5c2404b81fe0fac02585a301362ca45c1805d8df21542025d7e110162cba01bc3a505fe0224010804b006e0174010808901fe0dc4377831b00be2f44bd38609017a595408497811705017e010808901fe0dc437788d711a222944078329040e039a02ec5750afa04da025c3710dde5c240fd89932dae5c14bf8964305be0b843048207027e2074964816912be187c3b481030f3500de1d2837105fe022401081890dde1ce402e920d11ae234446788d92476203c422878f06560ca409280ff0226040c26784d1026e16f401b96270a1500de21b804b006e216442783a505fe062409f81f12e221e6c3db87c1041e08243c2882700be11fc13f838b00c2541c2db84bb0ae218ec24e4125874a1bbc17f837100ba4834468880f0652081c19588d90f1e233c42288d7114a00840c480bd01ce044c08184d12c4e142c02581250b7a) (q (ReplayFast.packedGroup 6 0x1bdcbcc82ff0d0e00743988b930022034c05a8afd180a0fb43548715092e092468b823c809300fc343953f00f100fe34383910a6a00dc00f86f70d0e007401f978f168231b463382e70e2a4b643048049105e235c051821b15620db41f584312496581431240498cf22294bbd8c4a807f00dc00f8687003a1e04900953f074630ec6338715007e1824308804918c900fe00e80371682319c13a803f11220b9c37b868709f64acc6ec86bd116a034c91d8ab103ce2ef4020ce2300bd00fe17387f7116e25dcc758dd8803f007c03a8037003a25fc614401f803a01d465d400980121d54c5f40098eaa654400f857f00f214d4004991d0139002600f80790afe14d4386935f00d2007404a84cf007e002428293db086a21d40208d18812b007463340698d7a1bb40b48c2b079209d43ad9241327d002627d8a99003e4d7c03c870d0afe0074c6d803f001207b4a17971b11ea2ce4615889113924acc08a81ea807f211443288cf1a3200fc9594009899e14d4386857f003a53b42838509086a01043ad8d1911ee23d43c787f911224acc39180090b7901061e48255007e0d744da403f8792044c12a400986ea0dcc22c872b03e219741fc84030eb623d402087c9024600fc083861500122312020d29b008200d414c8944807312ec25b819f2a55007e386857f0e56007418d801f06fe0e9417f83c903ae572cc11875b2dfa229441488f324760e1c8ca8ded02d2175c324809504fa1bd44938973099e134c4a987870f121f445c8815f03da0f8403482ed05d60dbc3ca861b0d59007e2bf801f02520ef4900865b0ce200e426793db10ea37f468c4039877a1d5427d801d00722e441d897f705a2049201cc70d0afe007401c97f705a104a6386857f003a1dbc5a9868519720b9c01c401f89f6007c54c410b8606042a092c01d255a5afc56a410b860263c2071caf3006e2aba050c77b2c2218da04ec01702d101c66138037195d007600e807101410226397869504ea0a02041cd5f006e3182038cdf90039008e15380371a15008662480371a390076010801d30b61a2c04e81bb24021a2c15a82d50df2136cc79843124b6109ca9d968b085a08a40be85e6803b042c04480210d16020c04e8023003a1c9c3c08b4527c20944071401d803a008c2c3942f11e648ec3828089004206540ab8083013a01c4a23813e8227045461540238112020c04e8071169630d44d88c57135a008c63f410b810601c40858cdb176629cc69f8a6f00460042085c08302162de465086bf0021042e00e809d00f200840ca8157010601c4c8488f311f648ec41894b916b60ec470c8010818f3244019c0331a25008600e8071013a020c01084c10f024f848d481ed07de42e4b589901322218e400a91db2a8a03f4455807a80431304041809d003a01c40108011006e31445a28c2f188207b40638bc12efa61541f4815d18ba58dc22340218106027400e810b024a00846128113184504966488ca1022719dc29781d28217027400e810b0cf20b9c06980a305fe20bc03c88a52eee4b34bbd85f9034e5edc627410b82161bdc4c48d31138d042e04e8169022601e459e82af167e1be4085411382d2177401b84950dea2ccc08986092a8a0d4a089cb7902d21774bc988b710f61be426d80050ba5027604e83bf316d02760a2809d12fe0efcb58832502a204a42ad8816813b16741df978f1b76562a00ec0710292020c00e8aad121e242c53e8aa9156e008e13a83a70e5e1a5417392cd0cf222d445f923b0fea61044189447070a5d4423b847b08fe102418383052f8a106a00ec01d00e20efcc67978f0df6130401196372b15008ec5b876b0ef6027426d84ca803b48c41df808300e2007401180ff95822b9c35f8a82804701c40419231077e00741d18583266223cc91d8023151a2b2c55b82ff2b55008e038808324620efc00e8583266223dc452988507464b3453f8a7d05fe008a00ecaed15262b4458c8abd0d2a0074966407182d601c40b1812480e303fc2ce816b022615141df80710222008455b8aa9155e2ab453e8695078a0abc9668b77156622dc12c86870dee388c96091eb156901c607f81130b3a05ac1e18731078e050c05786a902de00dc0088c9102c21c5434586f700e25e6496d823c82df1aa40578731184e01e46178c251672308c29a82af01360b9c0f6871511a61a2c61583fd0e8e09120b5c3bd0227044c054995082c703fc0a2c99d0b59044e4c4814502c60f1c0898037078e020c0088161998a32845ad81930dea084413d4113931203fc0418c2b022630942ce8c2702c230ba0b1c0ff1312020c0a48113155a2acc2ce8aaf156e05861578078829300dc088c111002105160a18083028a0f1455480371599051655180211529050e1e383cb045903fec5b84db078603fc0a183bd00cd050e8f686610abd03febbe83bd01fe0efc089413f986a30bc1738679007104ee0008b58826f5df45e0407b806e0042033c06700f5008e49181570045049607f8113849a2af41e38c3481ff00dc2468b1d079e0f1c66d40e7875248ec9a181e70d7a1d02048c2e72b1219e4349827515ca045c37095032b725c74048861d080a1ea42044017811e1d5400b82a3026d005e04780170eaa1afc07383b50efe003a073ccc72d7e303a047c6930b9e00043aa808f2fee1e04251408f81ce) (ReplayFast.packedGroup 6 0x14003801d0af200840118079074a5c6c547830f166648c437c871b0232009c00840238e6200dc38286f92462040438d83a305fa5c6ca7e8a7d164204640138b44804300149178b5b006e654459c401d800a00745c9803732a22d0200bc2ed0071001e0029951169600dc5d94005800a65440048017000a020c91884d90df2001c01384f2800f01ec63f400580121cc4002800711fa002400280071bba00ac0088037185d001e003879d00e1001e00083bf2a7e0acc65640058012001c00280212f1e25fc016963700dd008600e802f01c602fc1d382750f2601dc17f8c58800b0e9c13a8023004200bc00282e70cf200ec042803f0b7e14a400e809518b100fe62d80371a9d00ee017867900421a5417383a704ea1cbc37c8019098211dc9748089116a22cc1e292172f3616fc72c810305e618c402e402f802200dc62e4023803a5e3c00083bf003213046a285692315001e39888fd005e00dc35c82fd0e2613641d3827506fe1be400e8731004600ec00387d9062a055c0bb80a50716208492e8875105200ac00e873118ce2adc62881ed078e38847068407178231041b686a907d21a2c31a403b804600bc01b803b156e072c0f685fd026d008e0178037003a168cbef82f3004604246338c51178215dc1e283eb224500be35c82fd0e26136400880d3000a04442d180470a565bec0e08042802f1d54ca880170eaa48bc3c0801127aa00dc0778c2f0a8e314200bc017000200bc3aa803f029248bc554403f8d262f740a6401780120004c138693003a005c0178c2905ce00fc23c98ab0ad2071201fd8270eaa4884611402f805e0e9c1e48091011d00be13a8693074e58fc08b87f30c1200ba00bc693076200fc13a963f0792045cb8e87f30c1200bc00b403fb04e00dc3aa86f924621e04657802727aa4f8438d8131024d00be19392c8803f0bcc10a40098012007c01798bf00ca4f7c6fa8873114a00fc0b48d8705ce4b34bf48dd90d22304430495451b0500fe004801f00ca4f7c92f887f10e600bc2b4803f0aea1cb42df8041175e4cdc0868b7c8083007c39693df099e21cc3fc98bf07625c7c03480412fee3072034c3b105ce01a2032c009007e00bc01b92211a2501065d78cd71b0e0bfc40c8275019616fc37a8c1d0c1255146c8870f2f061e7c3fb881d101a4eccb8983f7115d00be004801f007e01940208075006e00442ee84fb0136133c2ba872d013205a45b68b7916b61be44b7847d0d2a0bfc24a8b33013a215c45b84b7005e5e4c21a8e091749027637a84fb2f065c645d24099806e00442ee84fb01360b9c04c8d031a56331437c896f08fa1a5424a82750446076cb8c8d7e813300dc00882e70bba13ec04d87310b7e574c04c868b0142206413a971d13b214a41e1836d17e25b2437c896f013902862df82e70bba3284294827102c22f5204ec715047902666488ce704ea14a203ac03700220c6c1de970b16da027c68184c10762084488a931521a9019601f80370022002400f80410bba133c2ba93df0ad22b74439922903de07b40f888a5006a0444bf48065304e074a032c5dd114a5fa442c856908f21cb41d28075021a1a5401c806480eb34ac0cb8b78808300dc00884fb0dee01d402093df08f215a433b88731bd2213c3fc88a50d2e1a5424d81d308320e943378b78808301d437b8687006e004404d831b27c226240428b6d1922026405a811100822f8a04ccb6d19220bfc06940858862492c07480bd010a0cda01fc03f16c201e201fc03f001214d400f857501324f7c2b48de6805b1be41df897f0306291c16a802c8133026429a8c41077e25fcc67953f2462340467289df1a0e1c441848652813314d400f857509f6046c04f8001188e03bc04d809907861dac89f82f30c6247f41f688a701410266000809f013a2aac0f68099213e22b488f409d80022cec33c885f098230dc61181e51d3209d428c4099878e0f2c61197f7177100febc7803f017a4f843c087110d4a1bdcbcc84fb013100febc78009003e00fc63a80a318e214d438481690d1615d427d873105ce026c04e88b70aba2244a768435020e03f4317871f043647948f091410dd20db43b396110ec60bcc4b7823c820f5fcc16084f0813b05a417385dd2ef6313201fd78f091e002400f803f01461c2429a82a5055e261c467884529da1154206809d0882210c41b94f4813b1bb4ba58b3c807f028cbc78009003e31fcbc78b450cfe13ec2ba84cf0b7e14d4376978f0d161cb4628847d13be31dc01f92a117821c44aa291ef04821f5ca0d9279082612aa01fc5350e12218c46b8b430a09007e00e801f007e5e3c04a8c630146027463340a3af1e01e204ec2af18950256bc7801d028d00fe00f801d007e0c6c0a340698ff222949d986493155017e6bb800118d900fe01f801f003a017c6318b41187601e463382e7054a186446b88a51bb1017e27d8b61077e1e0400e9201000219c46b1805f264a556c2788653250e10646b5836d0b95017e00e8d6319f20efc16a82b5148e0c9420e954d06da081ca0798971ad500fe00e803f0093234c156403f803e0074c678c6d003a35a45cb831b042235dc173801523fa4c54873401f803e00fc024806905fe0c6c37b8687003a02545c98cfb002206c40698c0515fa092402f4095803a35e2034c6f7003a61ac9bb8d790636)))) (q (q (ReplayFast.packedGroup 6 0x3740f680450ad615ec0b44045811a06a406e805f041223cc9a18b91000201145a04209829a2e420f8c8ed11f6490a0d4c08d035203740f0c57b0ad607b40b4c1d9110216ea06fc87711da0a1a046ca8f02d22a040468a8503c22a4c0d480df150507360f885ba82d3023454281e1152606a406e844a811b0234a46868115020784549873309b21bf421881cd0fb21742046ca8d02d2078454981a9120623fc06e856b0e8623a447388e111d623b442c88a51122497c3c78831150611f42bb95b50d2a5dec04685530d761b04bf482ed10b600e20e6c1e1039a2a4a0b4c1e1152606a406e8a830aee15ac23e816914fe0824ada87430d8a238492f85530706140c54642098cea2a320b4c169265252320b4c1e1152606a42b58a830aee07ac44085bb03c22a4c54181a90aee15ac06e95b50d761b240f58713099a26ac53e847d0e86238492f8553265205a4473881111a21b0448181f107f2139c194820f06ce2a3c30f8bd083c32a340f0858315050786349867501ba5aec54741a9806201220a0c3c5293100c605480310277064c015403182e20f7c01840498326012206ec13b004a078410483b501ba00040d440dd807e0784104813b0416050406e41e1841204ec1d983b5074601e45a0856b041a29f42bd81ed042a2d2c0f08b44842b29f410a8b210326519a10ac2a3079664b4655895d07be2222108c56f0199037644a80dc841b04ec105c3a32659082609d83a3010d07ee38084db13ca562c4d9899d0a8507ce23191a8827706cc1da83a9027507ae2b592fd268663ec12e41e7acd604d401f41e38e1e13e20f0c58714ad077e33388f3075a539c9b3924283b709e41e986a10eb1076697e9343050d073e0008aac82db0ebc0f140d987a205647b293ed20ad020e65c82ff18cd009601288d3039e5afa012c19307be5284a4f8beb01060e540bd816d02e20bcc06c819f055a00942b590c1159246ba041c369293d001e0c98006803f064c00f4073933a205c2d6402d991e020c0168c9519221c1437581d900e6322a0eccc9103b62afc64398530032020c375802d192a1c1434986750b2a4b9caf788f7113a07620edc08319221bac0168c950e0a1a4c33a8c870b3657bc0ed8019133a308c1db8b4c83b700b464a808319221c14643985f11ee227437586930cea166caf781d9b11a0b944a08cd080e715e42b58996805b1c546438083005a0064648809b19161ccc03983711c1e308a039c02d0032324429a80830e121bac39188d1268601ca05fc8d3095101ce4e68b4c805b01cc6458083005a2afc2bd81ed0ad62d3434183b510a501ce0168c8f00e65af2016c02d1bf2322a04dc56b099e0974438855d05f253b43d08b26805b020c64886eb191e321c0168e07003100b604186eb2fbe00b42544073890a198405f809b03a601cc64340bf8cc201cc560409b890a02fc04d8c8680e70764039409b8fb602fc0b7856f03b6325c04d91cb0a6a32820edc66103b3064cc0540bf89160a8c06c87db00e603042c2859d1ee501ce3ed8485091601cc0a38019158615bc05781d3018203647b84073890a122423a80bf0952074c2be8c910db601ca05fc7db090a02fc00d812309862afa05fc48b0546036406081931eed010ead3804280bf017c05f831b03af00fc01540bf817e0ecc6bb8b9705ce35e40c9822b094635c414192ef1ba1075601f800e839733e42b5809083532e442b58064833f067c199415588e605540274005800a06a2064c0050191062e002818a829f00140a7414b800a052a0e4c0050b3d071600284d4838300146f941bb800a4da20d9c00516b906c600282c48357001425640fb800a03ea0d3c0050bb1033600280cc834b0014c2c41a3800a60fa0cfc0052785067600293a8833700149a94199800a4eba0cbc005127106560028934832700143c14191800a262a0c7c005180d060e0028c16830300145e24177800a2bd20bac00517fd05be0028ca282d7001468f4163800a2baa0b0c00518a9057e0028aa482bb00145d84149800a2c6a0a3c0051961051600289da828700144eb413f800a2bfa09bc005197904be0028d46825300146b74127800a31f2092c005163d048e0028ace823300145884117800a307a08ac0051a65044e0028b16822300145f94109800a3082083c0051aad040e0028cdc820300146ad40fd800a34e2077c005183503960028d4081c7001468a40db800a366206bc0051769034e0028cd48197001469340bf800a35ea05ec0051ae902d60028d8e814b00141e040a3800a3212050c005157502760028c6a813300145a44095800a33a2048c0051a19023e0028be48113001467e4085800a3112041c005192502060028b6e80f7001459a4075800a2e52038c005171101be0028b7a80d700145484069800a2e9a032c005175901760028d66809700145844047800a303a021c005198d01060729378806301ac18b81d5074212242458319006100fe002877e8077072493740379a5e40ba017c001005500b62b5987b11d2229442c86750aee4a7c92686c5130100ae00280da804707b44f340218dfa012a00ec47701ad0026002877f0101001e179812e800b1cc40048007000a004401b88fd1689001e004802b000d00260048005170a00240028b87006e000459f4007801200140038b87006e654459f4007b2a2) (q (ReplayFast.packedGroup 6 0x36c469819e809b52d4004402982021c3407e859500521a7c3af805101de010402695b680a30a8c3aa800880531d541e48028809b11dc23e809124b602f2020c101086a10f48f780b480771a7c08085950e1a0f3c3af88f71002529c0324037834217948f54035824a03bc06980fd017a030406c4029821a52d4069400d801a00a485283ff22c25c3401483a3030d00a6013800d074605e477d8fbd023a00a40de81b9036e02ec8d88f65203a114c06281f3233d00a61d1800d004e03dc93783d7264a4a1a013c1b31f7a00341d18399004e00a48b083ff063e42940bc800d01ba5bdcb9d809880530e8c006802707320374134822101ce0264447973a804f0b649488a02801b003401b83a307ea429470d91a8801b00540138efb052a00dc1d183f5214a00348d58151031207d401491b1006a06fc0dc901d20ae13fc09e8937263a5d7201acf651b52286c25a84ef2352467c2318a1e8053062477d8035001a46ac0a88015037a071c0e1905700ae3d94437901d143604f416f84ef0082114c50f4027806e0e8c1fa90a5001a46ac0a88029031246bc2d791b10386009a01bc05b22c1009e80e96271f7900360c98027001a11bcaa680f902660132013d591001b009c0069636804f054c00688a700765a3c01b8027030a23f2013c153001a229c0c98015006e1c0418d81f700fa00ec29981e9004e014402a83b90662019c10080c280ab054c45380152d1e5ac4014805507e600540a98e8f23663bec7b282950116038440387a504721eec129901d09663ef2028c3970a1e04d2013c015004e46a41f98054806f2574006c193001a00dc026c289005500de00681f50a7e04ca006c18903260b54aa6846b001a1c04000803702fe04fc19a812d1ae607744f2972f0546014406781cb009900de03e8193031201fc0a982b505aa0adc01b800d03f60754000853303d203ac06e81550202133c05e4037801a07ecbca834f0b4a00da0aac0dd0122036c05e819d0ad2267a075c00d000255342358153056a0b5415b807d2eda36c430080ea827f05fc5074103837612a41e6810281d701fc075410d81b60f3407740eb9afa064c03e82ab0caa169475a84af23920d14075800f01ba040421e80fc81d705fc148407f832600ecc0387152ad6070c006807f0612090a03fc8d305aa003420e817f025901f6086803b1e121244136815501d65a7c0c696a111fa1fb4747818503ea019a01dc03b00fe01f4b0d80bb02b500ee01d815303ee0fac1f383dd007e07540bf802b025b04cc1bc82f108de11ac0ee8162807704fc01d4037863600dc0fd86548077054c0bb81f7007604b44ea837902660f9c15b846f0a624c3c00a80dd0381030e0cf82d1038a15e42b580c282ef07d40ad812c82c700545078a6082b703dc38089d506860d341a496372cd626ac6e0810f0cbe19ac9d8413f83ce5a341f5803e825b586c0a981f7074604b2064c0c9074a00b2092c0d5024904b699681b2821b09b40f3815482171a0c06e829b140e1af40ff87f281ff037400740e7825a003a06ac11f0326067a056c8fd0141024e06e994c80e700f42d6807302ee2bdc39486750e764c045779437003213042b78e9f021a1592039c03d00e6024c056800101421bbc0a440ad81261adc01e86f10de602b40008ab1157a23c455540ad8cea02b49738b01161607ac96c88b5153902b633a88f711e622940f5868d2b4e2be2049c03d015a024c7038b01244e23cc9a1800101aa2ac2049c1990afa1a540cb8195024a04fc913870d099e11f447b88f3098e216425d84b70002024c21d80a1007e3acc46182ff021502b601e8073a86e13042be803f23b100f60b1807315ce02cc56f803d15da02b42d6894d286e15bc569403d8e2a02cc5738193007a0812059cae700e6004c0b180b301ce1674a1b888b15a62a6c2b789e281cf058c0098ae715da2ba4994822515c502ce0098025015b2b9c039816315c215acc3d88e1240a2bb45388ae8807b2ba40b180dd15be004c26d89ab007901ce57380ad02c5004e07f8aed0e66058c06e8ac101662b7c574871500262a6cbbe85a709b601cc01ecaad241e0e244688ae32686506490a8ad280272b7c38481630dd6037448e8919078a05f45568777099a136c0fe8ae10b4e0c14183856b0aea037c01e8e1301ce20c40ad848111a2216c0098fca82fb0f140fc40b3958202cc07f8aed078a2a6c08fc19311a502ce07f8aed15821ccc05981630de60bfc0be811f15c105f60b1859d286e59cc56981570ade504208fc16305fe1bcc2b58a2b150503ce17f837127de101cb2e832a816723f455640ad8de6073a022c0dd03b202ca005c08d03da02340d4804500621cd406e800b015a07542c380f3023e1ddc052411fa8920b0c5b640f3811a06a42c380ad001603740228031079e03cc20381d50e6a52cc1b888f30eee4d0c052921528922cea079c08d03520f3c06e882b10524d0c9028587248502b626d80448017082406e808d008a00c40ea80a5063600fc36b86cd03520f3c39a871b015a05f40bd8f9f05ea429476d84611b8a0d6c5c682a301e6424c4649075023e092c3db87e72b5208cc005951900824942104c6d70d9a01140b8871b015906a60468045006207b406e81a903aa05c40528001175d06a6b3985ad2afe2df41c98b7082d30ee40074045811a) (ReplayFast.packedGroup 6 0x1561bf8051832600ba025c12502921c1402a805900a24b3c1e180573052057c6e88119291201ac05083712b26012a02bc12502921c1402c8051259e0f24091405180aa01440918737015a016c0af812500ae052202dc06100b60282030c0513042048a02dc06b00a2048c6e8811911ee4e1402a814930ba012e994804a80b362140924057a3f601aa02ac0d500e60032028c8f324760144050805380020032028c125232a007a027c6eb0de601e2024c289004a013c02481c4809f00940848049004a0022024d6c7004a037400686750d2600fc2518b2106aa2ca2022c117031e05d408d808e806b19d42bb85fa8063161425d402985460a5a00fc08d00d5007606e8dbc80270374b2040118af64cda006c00d005200440f080128023004400e801f0043168c0d2401f8022007400f828903ad007e00884d9063600fc00e84fb02621bfc20b401d802615141dd800d002615ac00884d90052037c922801d0786011458c83df102e0fa421c401d801a004c05981d116321c4c06f924509b2205c55b80251596590c55081930ee100460088025003900460098545003a03c40088021003e14d4009800d099e1bac2b580dd1c261904154401f8326234c00f402180260034656809b193d007601f80130a8a1044006856b0bd5004e010801d30a6004c0c9984e8027004c018899d006a013c66b800d00920342027c00d29a20f3c0f6858703e220c4203804986e2004201ac00d133a534463f8c2f12020cfc470805900a100c60c9801106fe158c009800d00a6013a009c99d001a2adc06e80311632004c1bf93290ac60044582867b310a5aea009c00d159610fc0ef8583002500c6006899d156e1674bbe8025286e2a84565814115b10076010800d0e3603740188cb9006a00746bb83eb0b46068a01ac021006232e457d83c709b201544798035102e35dca278d24806b00840188cb9001a037463380830de60124470925d00ee2e42018c00d0e3613649948289135600440c98d6318ce52446b58dd10559007600e88e1240a076c601806d1ad6494c69240218042351400680dd003a239c44880350042003406e803102ae0074470925d1a8a00440c9805b19725e7c02b88d31805016e00680dd003a239c44886eb28a6243202bc00d1aee10446d34049835a0032018c021009200c202ac00d0cd22e42024c021009100d602b8c668063003406e8d77007e104400e88e1240a497404b80311971007600693a51c7a358c00e8cf8806352d41564021801a008406e803515e200c492d80190ade52b4475878f1386346a018c157006a2bc40068171195a05cc0188d5c806b059c26d800d24b648fc01f84c128260062010c0211bf200340b399030022029c01a803b241e003463f8c4104e6314201dd69109b61c04ac584f71ae6624a010c03100aa008466b8b19078e003406e80a7175e00ec470925d288e055c2b04021801a1c3421f80211596164455b8941161a029c34c981f1519008600680dd0b324d1c4799343274a0164010925b003a055c6d38cc280b3003406e921500210086006843f191e19a4010405582e21582029c4c500410146620801d18e1013e0b894b5047d00ee006873f12920074a404035801a23449a1803527b2343a01ac8cf240a23449a1800d25ce4f64672402981ba0032010c00b0019007696c924b0862018400e8029004219840744021886236c40104029a496087496c826708621a2431984f109be11cc0299333096203d4150804e803b136437e868924964b64218854904ce11cc2a0804f017212c42f98487090602da006c02902260144069801d017a00d406d800d01de4d6c07e400d87d2003201ac01d017a0144069802902260164b8d4029801a0fac00683e70011003601a800d0312004402880d30076007405e802909f6064c02a98131d1e036ca59813101fa23d447988fb203a080c408923b1062041409588fd0f8a049c3dc86ef01e500d6006805101a600a40c983a500aa049c74788fc801b01440698113078e064c028801d0052003406d87130ee200d2006c01d017a0144069811302b25c6c006905680b30e9c032405580a2034c01483c9078a036cbef80ee80a3009402c812700aa055c028811303da036c01f83cf00ca0ec4007817b290d016602a805102261cdc014870107720c2c02c80db007e0f3c007800d09b23714943405986161c04087802880ab00940264051851200a2020d4b5033d00ee00e80bd0aee03f200ec01d0076044c2c280fc803b00ec08980290082036c07e801d02ae267409383cf289e23cc91d94b900a1007601480fd008200ec08980552afe024406d94b5003a03ba02ac04101b600a401d811301a6267409381ed16d60042028c17101a5010607e80290b3a138402093e30121010601d811303da00a42ce84e1091e130485a82171ee60304077819327b900eec2980298052055c08080fd0082036c2ca803b10da02f201dc03b02e200a2020c025007703f401481570202034c01d8041017a162423e95fb10e221d444888f900a2036c02a812700af483c008405587d6040440b8059029602d2028c70d0d3e0f243af404182ce00a201dc03b01de03f402081010226165c014811f0b5a00fc8e482b92e32114201dc0d3022603f408085970052055c01d80db036a02f40f6926d015206ca014c1930052))) (q (ReplayFast.packedGroup 6 0x40b084751bfe1d540cd8017003a05ba00fc00708ea37fc008847d0042017c0cd801e8043004400384751bfe11f4000809d0c8200943888137092a063c0c996d2803f000400884751bfe02743aa8017026e00760b2804c802f191c32782ff074a0f242338384800f001c00c803f259600ba003c0110032072400380010312042408881810092007c0c883a505fe040c00e817530a6063cc62858f040623dc47988fb10b2229491d8831070a190cbbd8559002d007600f988700f500660c9844f0326001c0108df90022009400188d30222062c0ba8183006e078c30492d9008d001e00380210039001e00e8019002200940018df9004600440008059000e5c2404c402382de051c172814f0e1e13e402181a08033006400ec2a30022002200cc3eb0295004600080190022007400f92cb0022075a00fc0490951007601f80288033000402d801180020094052819301fd000e0098003003a130401185a10022009c02240118006007426080230b42004400c85730cee0f1400f40278006007426080270046168400c8573031202bc01580030cee5e4c30495450b42079403a807112d601a2015c2a30cee22d445992fd109a4aec1098121086a47bc0158107025e2d9c030402ba7be235409440278046168433b816b02de032c9ef887310ee2b7445292452fd200040888161004e19243488ded022a0fec2c64027a59a01ba011c3eb23da5df4405868f004604546fc816f022209e439786770032070405540239016008c0a382e51bf225ac09b402388ee202c33b802302ea041c2e08e048047202c2be8e9f234a008c0c18df912d6063a011c72f08ee19dc13c84b90ca2212c090401f9c0a3a9c744876b1d3d004600881d2803b0084009401988ee11e40654011828a050c09b814f0ad209da001c01d0022038c00680250032025400f85a101120004064802d00460b6404080a5034e09d400185288047004400e80e3001a009400080c90982029404f9114803f004400e80e3001a064c0584019803a004400980e280230064016801102e252d4013801d0056311c3798be716e2008c00f402b803200b40088171004e037400e83b906165f5cc0b889f00962dc46d997cd078609bc19c94ca8023009c00e80fb0021007e015801a8023009c00e801f11d61e3c67f802b0022006a015c027003a006401692cb0389007e013801d01ba36cc3a14019804e007468980190036007c623837101a1007e013801d16e20dfc0138019003606bc00e8d130dd6037413a8e0111c249743c988c119fe055c013801e8033009c00e8d130dd6037401583c5006200640fc8c4716e2015c7004031803a009c675802b0062614c67f4031804e037400e83c51a261bac6d997ca8057009c00e8be7004e007468983e7005600640198cff02ce00ecb488ceb00624aa462384750cda1984684920f097e235a019c027003a344c01580190dd616e4675402b804e007468986eb00da34241f88ceb0e0e33fc145816d16e1009e0068013004a009c08f803c804f37e40138033012623ac3c788e124ba497c473881111d2229442c8189004a00b400086950cea037401589472c860bfc5ef81ab006a11f42bb947b039a00e2019c025005a1bcc000802b9772084419d40278cea0374c1880270d761bcc00095b51875009e04988e9114a19d404f977a803b003401580330036009c00e8041079e009c06e85870ec90106000881a803b007402083cf0035007600e801b008300ac019c03325960bca019c755007e0b2200ec0010056007415e85732b3a23cc9a18041004d007601380332b3a23cc9a1801d0002009caa380cc8083013c0494033831200ac99480ec805700b41e48027005a01040ef802b00321d540298033133a23f401f85ab031204c437f4033804e00b402081df00f200cca5940538eaa00ac00c8041004e00b40ef8053186e032401381df03a248e442a8c3a80a723f401f8eb4808300ac00c802d004e15e42c1858700360104671869913f60fc45b24041805a009c0368ce719c22f6c4ce89a5127a30da015c57f005500ce4798669167500ae013802d03be1c343ad88f30cd22cec3aa84fb004e00b4386875b11e619a447a889100661bac48695f306da0ddc1d1923900c62d92013c75500121d5401f8053004e006c965802a804f1d54006803f00a607b41e7814d11f620c4032802d013e01041ed8027081101960f6875500a602141bf8b6b018d018e0ab803a80ab037405183b101ad00c600c857f0afa33aa009c05300260dfc09d4013803600340128193002605bc46980310951004e0038193004a19d406e801311da20c40f68b25017d00c629786410c76190c17180c128ea200c01840058326009446980010009001e08f80068097021c07d401580560b9c2518025002a0f6c18894b5259605c40bd92db003618c4025940906c60afc2d5883280970d8415f8964807b00b41cd8bda803f136cac596732d22158428a8138803700340258053003e009400d8abd2a8e239c44886f3163a064cbaf97a71626374411f401b8096037433a801b0e0a014c02789af0079007e00f80550096014c554954711d2229433a82e72ef600f2030ca1b31bd00e60f7803880b70dfc0eb40598326018a02bc27501ba0b6c085820700ad015602a800c80af23b441888e124ba0e1420282fd1b91) (q (ReplayFast.packedGroup 2 0x1c00580dd0eaa000401f8004800f0004001801303ae000c012800701ba00fc002800a800f009401f80d700aa001600a800e800700440018005000d000e0018007807e00bc008801c8007001c0008011004a000c6fc801908ea06c423e80e9013a0174ae98074800f001c008801f002e001407240178022) (ReplayFast.packedGroup 1 0x68001000a002c02880030036001c1e78099032605740cf83710dde37444ac861100d100160058051000e1d5401f8009325205a4002400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36740 : (runProg 6 (evenMask 217) (s36740,get4 s36740 0) p36740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h48 h64 h74 h78 h86 h91 h96 h103 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36740 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z7227,(R u1 Z8 1)⟩,⟨(R u65 Z851 65),(R Z4520 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1620 32),Z5286,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2660,(R Z6218 u110 110),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z171 68),Z3759,Z7429,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R Z4909 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),(R Z5415 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),Z6557,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4050 u86 86),(R Z7621 u40 40),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5035,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,(R Z5694 u120 120),Z2198,Z2198⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6872 u40 40),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4234,(R Z7735 u40 40),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1450,(R Z5159 u86 86),Z1450,Z1450⟩,⟨(R u48 Z2408 48),Z5855,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7036 u64 64),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7272 u40 40),(R u65 Z26 65)⟩,⟨(R Z911 u86 86),Z4592,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1737 u42 42),Z5312,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2681,Z6314,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3793,(R Z7457 u110 110),(R u65 Z213 65)⟩,⟨Z1102,(R Z4933 u120 120),Z1102,Z1102⟩,⟨Z1954,(R (R Z5539 u103 103) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2821 53),(R Z6662 u40 40),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z493,Z4088,(R Z7656 u110 110),Z493⟩,⟨Z1302,(R Z5057 u86 86),Z1302,Z1302⟩,⟨Z2230,(R Z5724 u103 103),Z2230,Z2230⟩,⟨(R Z3074 u64 64),(R Z6913 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z717,(R Z4298 u120 120),(R Z7782 u40 40),Z717⟩,⟨Z1499,(R Z5182 u86 86),Z1499,Z1499⟩,⟨Z2443,Z5966,Z2443,Z2443⟩,⟨Z3372,(R (R Z7106 u64 64) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3642,(R Z7337 u40 40),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z961 91),(R Z4678 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1788,(R Z5359 u120 120),Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z6394,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z301,Z3833,(R (R Z7485 u64 64) u110 110),Z301⟩,⟨Z1163,(R Z4968 u103 103),Z1163,Z1163⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5572,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2921 57),(R Z6730 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4122 u86 86),Z7680,(R u4 Z560 4)⟩,⟨(R Z1340 u74 74),(R Z5080 u86 86),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 Z2272 106),(R Z5752 u103 103),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3181 u64 64),(R Z6945 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z737,Z4400,(R Z7821 u40 40),Z737⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5204 u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6042,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,(R (R (R Z7159 u40 40) u74 74) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,Z7402,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z4712 u120 120) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z5389,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z6486,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3873,(R (R Z7553 u40 40) u110 110),(R u4 Z340 4)⟩,⟨(R u32 Z1190 32),(R Z5004 u103 103),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2121 121),(R Z5655 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z6805 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4176 u86 86) u120 120),(R Z7704 u64 64),(R u78 Z626 78)⟩,⟨(R u91 Z1388 91),(R (R Z5127 u86 86) u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2344 u110 110),Z5823,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3242,(R Z7003 u40 40),Z3242,Z3242⟩⟩,⟨⟨Z754,Z4420,Z7846,Z754⟩,⟨Z1593,(R Z5254 u120 120),Z1593,Z1593⟩,⟨Z2602,(R Z6126 u74 74),Z2602,Z2602⟩,⟨Z3493,(R Z7182 u40 40),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,Z7235,(R u1 Z12 1)⟩,⟨Z866,(R Z4532 u103 103),Z866,Z866⟩,⟨(R (R u32 Z1630 32) u64 64),Z5298,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2666,Z6238,Z2666,Z2666⟩⟩,⟨⟨Z175,Z3763,(R Z7433 u64 64),Z175⟩,⟨(R u117 Z1069 117),(R Z4915 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z5523,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2785 117),(R Z6577 u40 40),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z405 1),Z4056,Z7638,(R u1 Z405 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5045,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2213,Z5701,Z2213,Z2213⟩,⟨(R u57 Z3002 57),(R Z6882 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z705,(R Z4243 u124 124),(R Z7753 u64 64),Z705⟩,⟨Z1471,(R Z5163 u86 86),Z1471,Z1471⟩,⟨Z2412,(R Z5860 u124 124),Z2412,Z2412⟩,⟨Z3321,(R Z7051 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R (R Z7282 u40 40) u64 64),(R u65 Z30 65)⟩,⟨(R Z916 u86 86),Z4616,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1744,Z5332,Z1744,Z1744⟩,⟨Z2690,Z6338,Z2690,Z2690⟩⟩,⟨⟨Z225,Z3803,(R Z7467 u64 64),Z225⟩,⟨Z1134,Z4938,Z1134,Z1134⟩,⟨Z1969,Z5553,Z1969,Z1969⟩,⟨(R u117 Z2847 117),(R (R Z6672 u40 40) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4100,(R Z7661 u40 40),(R Z518 u27 27)⟩,⟨Z1310,(R Z5064 u86 86),Z1310,Z1310⟩,⟨Z2237,(R Z5731 u103 103),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6920,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z721,(R Z4304 u124 124),(R (R Z7786 u40 40) u64 64),Z721⟩,⟨(R u32 Z1504 32),(R Z5186 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2450 u112 112),Z5982,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3378,(R (R Z7112 u40 40) u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,(R Z7352 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R Z4684 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1813 u103 103),(R Z5364 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2729 53),Z6422,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z306,Z3840,(R Z7508 u110 110),Z306⟩,⟨Z1169,Z4974,Z1169,Z1169⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z5576,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2928 57),(R (R Z6742 u40 40) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4134 u86 86),(R (R Z7684 u64 64) u110 110),(R u4 Z566 4)⟩,⟨(R u91 Z1372 91),(R Z5086 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2302,Z5795,Z2302,Z2302⟩,⟨Z3199,Z6964,Z3199,Z3199⟩⟩,⟨⟨Z741,Z4404,(R Z7831 u64 64),Z741⟩,⟨(R u32 Z1557 32),(R Z5224 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6077 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,(R (R Z7166 u64 64) u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,Z7408,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z4720 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R Z5394 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),(R Z6509 u40 40),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,(R Z7561 u110 110),(R u68 Z361 68)⟩,⟨Z1198,(R (R Z5009 u103 103) u124 124),Z1198,Z1198⟩,⟨(R u121 Z2128 121),(R Z5661 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,(R Z6828 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z631 78),(R Z4184 u86 86),(R Z7718 u40 40),(R u78 Z631 78)⟩,⟨(R u91 Z1392 91),(R Z5133 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u48 Z2350 48),Z5827,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3246,(R Z7015 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z758,Z4490,(R Z7852 u64 64),Z758⟩,⟨(R u91 Z1597 91),(R Z5259 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2609,(R (R Z6145 u40 40) u74 74),Z2609,Z2609⟩,⟨Z3500,Z7189,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,Z7246,(R u1 Z16 1)⟩,⟨Z882,(R (R Z4540 u103 103) u120 120),Z882,Z882⟩,⟨(R u65 Z1692 65),Z5302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R Z6278 u110 110),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z182 1),Z3778,Z7442,(R u1 Z182 1)⟩,⟨Z1087,(R Z4919 u86 86),Z1087,Z1087⟩,⟨Z1929,(R Z5529 u124 124),Z1929,Z1929⟩,⟨(R u53 Z2807 53),(R Z6630 u40 40),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4060,(R Z7642 u64 64),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5049,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,(R Z5705 u124 124),Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R Z6889 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z709,Z4260,(R (R Z7758 u40 40) u64 64),Z709⟩,⟨Z1475,(R (R Z5168 u86 86) u120 120),Z1475,Z1475⟩,⟨Z2416,(R Z5865 u120 120),Z2416,Z2416⟩,⟨Z3339,(R Z7068 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7292 u64 64),(R u65 Z34 65)⟩,⟨(R Z941 u27 27),(R Z4634 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1755 106),(R Z5337 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6354,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z251,Z3823,(R Z7474 u40 40),Z251⟩,⟨Z1146,Z4944,Z1146,Z1146⟩,⟨(R Z1975 u110 110),Z5557,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6702,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4110 u124 124),(R Z7672 u64 64),(R u91 Z538 91)⟩,⟨Z1315,(R (R Z5069 u86 86) u120 120),Z1315,Z1315⟩,⟨Z2241,(R (R Z5744 u103 103) u124 124),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z725,Z4311,(R Z7795 u64 64),Z725⟩,⟨(R u32 Z1511 32),(R (R Z5190 u86 86) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u48 Z2458 48),Z6002,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3385,(R Z7126 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3677,(R Z7366 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z4692,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1817 u103 103),(R (R Z5369 u103 103) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2736 53),Z6442,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z328,Z3859,Z7519,Z328⟩,⟨Z1178,Z4978,Z1178,Z1178⟩,⟨(R u57 Z2097 57),Z5580,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2933 121),Z6757,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4157 u86 86),Z7692,(R u68 Z589 68)⟩,⟨(R u91 Z1377 91),(R Z5106 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2318,Z5806,Z2318,Z2318⟩,⟨(R Z3208 u110 110),(R Z6976 u40 40),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z745,(R Z4408 u120 120),(R (R Z7837 u40 40) u110 110),Z745⟩,⟨Z1567,Z5230,Z1567,Z1567⟩,⟨Z2576,Z6094,Z2576,Z2576⟩,⟨Z3445,(R Z7170 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R Z7417 u40 40),(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R Z4726 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),(R Z5404 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,Z6526,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3881,Z7567,(R u68 Z371 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5025 u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R Z5676 u120 120),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R u57 Z2951 57),(R Z6838 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4192,(R (R Z7722 u40 40) u64 64),(R u78 Z635 78)⟩,⟨(R u32 Z1407 32),(R Z5137 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2373 u14 14) u42 42),Z5831,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3259,(R (R Z7023 u40 40) u110 110),Z3259,Z3259⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4500 u120 120),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u32 Z1607 32),(R (R Z5265 u103 103) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2623,(R Z6162 u74 74),Z2623,Z2623⟩,⟨Z3506,(R Z7196 u40 40),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7259 u40 40),(R u65 Z22 65)⟩,⟨Z890,(R Z4548 u103 103),Z890,Z890⟩,⟨Z1712,(R (R Z5307 u120 120) u124 124),Z1712,Z1712⟩,⟨Z2677,Z6298,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z206 65),Z3786,Z7451,(R u65 Z206 65)⟩,⟨Z1097,Z4925,Z1097,Z1097⟩,⟨Z1942,(R Z5534 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2817 53),(R Z6653 u40 40),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4077 u103 103),Z7649,(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),(R Z5053 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z5720 u103 103),Z2223,Z2223⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6905,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z713,(R Z4272 u103 103),(R Z7767 u64 64),Z713⟩,⟨Z1495,(R Z5178 u86 86),Z1495,Z1495⟩,⟨Z2420,(R Z5871 u120 120),Z2420,Z2420⟩,⟨Z3353,(R Z7077 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R Z7301 u40 40),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z952 91),Z4646,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1773,Z5354,Z1773,Z1773⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6377 u40 40),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3829,(R (R Z7478 u40 40) u64 64),(R u78 Z269 78)⟩,⟨Z1157,(R Z4949 u124 124),Z1157,Z1157⟩,⟨(R Z2000 u40 40),(R Z5562 u120 120),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2916 57),(R Z6712 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4115,(R Z7676 u40 40),(R u4 Z551 4)⟩,⟨Z1336,(R Z5074 u86 86),Z1336,Z1336⟩,⟨(R u48 Z2259 48),(R (R Z5748 u103 103) u120 120),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3158,Z6937,Z3158,Z3158⟩⟩,⟨⟨Z733,(R Z4380 u103 103),(R Z7816 u64 64),Z733⟩,⟨(R u78 Z1532 78),Z5196,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6022,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3413,(R (R Z7139 u40 40) u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3684,(R Z7385 u40 40),(R u4 Z149 4)⟩,⟨(R u4 Z990 4),Z4704,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5382,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z6469 u40 40),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z333 u103 103),Z3863,(R Z7533 u40 40),(R Z333 u103 103)⟩,⟨Z1182,(R Z4998 u120 120),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5584 u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),(R Z6787 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z615,(R Z4166 u86 86),Z7698,Z615⟩,⟨(R u91 Z1384 91),(R (R Z5111 u86 86) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2332,(R (R Z5811 u120 120) u124 124),Z2332,Z2332⟩,⟨(R Z3233 u64 64),Z6989,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z750,Z4414,(R (R Z7841 u40 40) u64 64),Z750⟩,⟨(R Z1579 u27 27),Z5234,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2598,(R Z6110 u74 74),Z2598,Z2598⟩,⟨Z3465,Z7176,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3745,Z7424,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z4732,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),(R Z5409 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z6541,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3885,Z7595,(R u68 Z378 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5030,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z5683 u120 120),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6854,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4212 u103 103),(R (R Z7729 u64 64) u110 110),(R u78 Z680 78)⟩,⟨(R u91 Z1422 91),(R (R (R Z5145 u86 86) u103 103) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u48 Z2404 48),(R Z5836 u124 124),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7030 u64 64),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4508,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1612 32),Z5279,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2645,Z6178,Z2645,Z2645⟩,⟨Z3531,Z7200,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z7229,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z4522 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1623 32),(R Z5288 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2661,Z6222,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z172 68),Z3760,(R Z7430 u110 110),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),(R (R Z4910 u86 86) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R Z5416 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6561,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4051 u86 86),(R (R Z7622 u40 40) u64 64),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),Z5042,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R Z5695 u124 124),Z2207,Z2207⟩,⟨Z2999,(R (R Z6873 u40 40) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4236,(R Z7737 u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1461,(R Z5160 u86 86),Z1461,Z1461⟩,⟨(R u48 Z2409 48),Z5856,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7037 u74 74),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R (R Z7279 u40 40) u110 110),(R u65 Z27 65)⟩,⟨(R Z913 u86 86),Z4604,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1738 u42 42),Z5328,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2683,Z6322,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z214 65),Z3794,Z7458,(R u65 Z214 65)⟩,⟨Z1129,(R Z4934 u124 124),Z1129,Z1129⟩,⟨Z1957,(R Z5540 u103 103),Z1957,Z1957⟩,⟨(R u53 Z2822 53),(R Z6666 u40 40),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z514 u27 27),Z4090,Z7657,(R Z514 u27 27)⟩,⟨Z1305,(R Z5059 u86 86),Z1305,Z1305⟩,⟨Z2233,(R Z5726 u103 103),Z2233,Z2233⟩,⟨(R Z3075 u64 64),Z6914,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z718,(R Z4300 u120 120),(R (R Z7783 u40 40) u110 110),Z718⟩,⟨Z1500,(R (R Z5183 u86 86) u120 120),Z1500,Z1500⟩,⟨Z2446,Z5970,Z2446,Z2446⟩,⟨Z3373,(R Z7107 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7342 u64 64),Z88⟩,⟨Z966,(R Z4680 u120 120),Z966,Z966⟩,⟨Z1789,(R Z5360 u124 124),Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R Z6400 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z302,Z3835,(R Z7487 u64 64),Z302⟩,⟨Z1165,Z4970,Z1165,Z1165⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5573 u120 120),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2922 57),(R Z6733 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4124 u86 86),(R Z7681 u64 64),(R u4 Z561 4)⟩,⟨(R u91 Z1368 91),(R Z5082 u86 86),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2293 u112 112) u124 124),Z5790,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3182 u64 64),Z6947,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z738,Z4401,(R (R Z7822 u40 40) u64 64),Z738⟩,⟨Z1553,(R Z5205 u124 124),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6061,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R (R Z7160 u40 40) u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3721,Z7404,(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z4714 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z5391,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R Z6492 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R Z7554 u40 40),(R u4 Z345 4)⟩,⟨(R u32 Z1191 32),(R Z5006 u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2123 121),(R Z5658 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z6812 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4178 u86 86) u124 124),(R Z7706 u40 40),(R u78 Z627 78)⟩,⟨(R u91 Z1389 91),(R Z5129 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2345 u110 110),(R Z5824 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3243,Z7006,Z3243,Z3243⟩⟩,⟨⟨Z755,(R Z4470 u103 103),(R Z7847 u64 64),Z755⟩,⟨Z1594,(R Z5255 u124 124),Z1594,Z1594⟩,⟨Z2605,(R Z6129 u74 74),Z2605,Z2605⟩,⟨Z3495,Z7185,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z7237 u64 64),(R u1 Z13 1)⟩,⟨Z869,(R Z4534 u103 103),Z869,Z869⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5299 u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2667,Z6253,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z176 1),Z3764,Z7435,(R u1 Z176 1)⟩,⟨(R Z1070 u86 86),(R Z4916 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1917 117),Z5524,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),(R Z6578 u40 40),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4057,(R Z7639 u110 110),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5046,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2214,(R (R Z5702 u120 120) u124 124),Z2214,Z2214⟩,⟨(R u57 Z3010 57),(R Z6883 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z706,Z4245,(R (R Z7755 u40 40) u110 110),Z706⟩,⟨Z1472,(R Z5164 u86 86),Z1472,Z1472⟩,⟨Z2413,(R Z5861 u124 124),Z2413,Z2413⟩,⟨Z3323,(R Z7053 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z7285,(R u65 Z31 65)⟩,⟨Z917,Z4618,Z917,Z917⟩,⟨(R u106 Z1746 106),Z5334,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2695,Z6342,Z2695,Z2695⟩⟩,⟨⟨Z228,Z3805,(R Z7468 u40 40),Z228⟩,⟨Z1135,Z4940,Z1135,Z1135⟩,⟨(R Z1971 u110 110),Z5554,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2866,(R Z6690 u110 110),Z2866,Z2866⟩⟩,⟨⟨(R Z519 u27 27),Z4104,(R Z7663 u110 110),(R Z519 u27 27)⟩,⟨Z1311,(R Z5065 u86 86),Z1311,Z1311⟩,⟨Z2238,(R (R Z5740 u103 103) u124 124),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6923,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z722,Z4306,(R Z7790 u64 64),Z722⟩,⟨Z1505,(R (R (R Z5187 u86 86) u120 120) u124 124),Z1505,Z1505⟩,⟨(R (R Z2451 u103 103) u112 112),Z5986,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3380,(R Z7115 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3671,(R Z7356 u40 40),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z4686,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1814 u103 103),(R Z5365 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2731 53),(R Z6425 u40 40),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z307,Z3841,Z7510,Z307⟩,⟨Z1174,(R Z4975 u120 120),Z1174,Z1174⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5577 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2929 57),(R Z6745 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4144 u86 86),(R Z7686 u64 64),(R u68 Z577 68)⟩,⟨(R u91 Z1373 91),(R Z5087 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2304,Z5802,Z2304,Z2304⟩,⟨(R Z3205 u110 110),(R Z6965 u40 40),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z742,(R Z4405 u120 120),(R (R Z7833 u40 40) u110 110),Z742⟩,⟨(R u32 Z1561 32),Z5226,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6078 u40 40),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R (R Z7167 u74 74) u110 110),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,Z7409,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z4722 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z5395,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),(R Z6510 u40 40),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3878,(R (R Z7563 u64 64) u110 110),(R u68 Z365 68)⟩,⟨(R u32 Z1200 32),(R Z5010 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2164 106),(R Z5662 u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2947 57),(R Z6833 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4186 u86 86),(R (R Z7719 u40 40) u110 110),(R u78 Z632 78)⟩,⟨(R u91 Z1393 91),(R (R Z5134 u86 86) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u48 Z2351 48),(R Z5828 u120 120),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3247,(R Z7016 u40 40),Z3247,Z3247⟩⟩,⟨⟨(R u48 Z765 48),Z4492,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u91 Z1598 91),(R Z5260 u103 103),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2610,(R (R Z6146 u40 40) u74 74),Z2610,Z2610⟩,⟨Z3501,Z7191,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R Z7247 u64 64),(R u1 Z18 1)⟩,⟨Z885,(R (R Z4542 u103 103) u124 124),Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z5303 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z6286,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z186 1),Z3780,(R Z7443 u64 64),(R u1 Z186 1)⟩,⟨Z1088,(R Z4920 u86 86),Z1088,Z1088⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨(R u53 Z2808 53),(R Z6638 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4067,Z7643,(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5050,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2220,(R Z5706 u124 124),Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R (R Z6900 u64 64) u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z710,Z4266,(R Z7762 u64 64),Z710⟩,⟨Z1476,(R (R Z5169 u86 86) u124 124),Z1476,Z1476⟩,⟨Z2417,(R Z5867 u124 124),Z2417,Z2417⟩,⟨Z3341,(R Z7071 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7295,Z35⟩,⟨(R Z942 u27 27),(R Z4636 u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1761,Z5338,Z1761,Z1761⟩,⟨(R Z2715 u120 120),Z6358,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z254 u14 14),Z3826,(R (R Z7475 u40 40) u110 110),(R Z254 u14 14)⟩,⟨Z1151,Z4946,Z1151,Z1151⟩,⟨(R Z1976 u110 110),Z5558,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6705 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z541,(R Z4112 u124 124),(R Z7673 u40 40),Z541⟩,⟨Z1319,(R (R Z5070 u86 86) u124 124),Z1319,Z1319⟩,⟨Z2242,(R Z5745 u103 103),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6932,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z728,Z4374,(R Z7796 u64 64),Z728⟩,⟨(R u32 Z1513 32),(R (R Z5191 u86 86) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u48 Z2461 48),(R Z6006 u40 40),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3386,(R (R Z7127 u64 64) u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3680,Z7367,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R Z4696 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,(R (R Z5370 u103 103) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2737 117),(R Z6448 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z329 u103 103),Z3860,Z7520,(R Z329 u103 103)⟩,⟨Z1179,(R Z4991 u103 103),Z1179,Z1179⟩,⟨(R u57 Z2099 57),(R (R Z5581 u120 120) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2934 121),(R Z6758 u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4159 u86 86),Z7694,(R u68 Z590 68)⟩,⟨(R u91 Z1378 91),(R Z5107 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2319,(R Z5807 u120 120),Z2319,Z2319⟩,⟨(R Z3209 u110 110),Z6979,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z746,(R Z4410 u124 124),(R (R Z7838 u40 40) u110 110),Z746⟩,⟨Z1568,(R Z5231 u120 120),Z1568,Z1568⟩,⟨Z2581,(R Z6098 u64 64),Z2581,Z2581⟩,⟨Z3446,(R (R Z7171 u64 64) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,Z7421,(R u68 Z164 68)⟩,⟨(R u53 Z1030 53),(R Z4727 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),(R Z5405 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z6528,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3882,Z7576,(R u68 Z372 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5026 u124 124),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),(R Z5677 u124 124),(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u57 Z2953 57),(R Z6842 u40 40),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z641,Z4198,Z7725,Z641⟩,⟨(R u32 Z1412 32),(R (R Z5139 u86 86) u103 103),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2401,(R (R Z5832 u120 120) u124 124),Z2401,Z2401⟩,⟨Z3260,(R Z7024 u40 40),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z785 78),(R Z4502 u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u32 Z1608 32),(R Z5266 u103 103),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2634,(R Z6164 u74 74),Z2634,Z2634⟩,⟨Z3527,Z7197,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7262,(R u65 Z23 65)⟩,⟨Z894,(R Z4550 u103 103),Z894,Z894⟩,⟨Z1718,(R Z5308 u120 120),Z1718,Z1718⟩,⟨Z2678,Z6302,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R Z7452 u64 64),(R u65 Z207 65)⟩,⟨Z1098,(R Z4926 u103 103),Z1098,Z1098⟩,⟨(R Z1945 u40 40),(R Z5536 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2818 53),(R Z6654 u40 40),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4078 u103 103),(R Z7651 u64 64),(R Z464 u42 42)⟩,⟨Z1288,(R Z5054 u124 124),Z1288,Z1288⟩,⟨Z2224,(R (R Z5721 u103 103) u120 120),Z2224,Z2224⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6906,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z714,Z4290,(R Z7768 u64 64),Z714⟩,⟨Z1496,(R (R Z5179 u86 86) u120 120),Z1496,Z1496⟩,⟨Z2421,Z5914,Z2421,Z2421⟩,⟨Z3355,(R Z7079 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,Z7304,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z954 91),Z4648,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1776,Z5355,Z1776,Z1776⟩,⟨(R u53 Z2721 53),(R Z6378 u40 40),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3830,Z7481,(R Z277 u86 86)⟩,⟨Z1158,Z4950,Z1158,Z1158⟩,⟨(R Z2001 u40 40),(R Z5563 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2917 57),Z6716,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4116,(R (R Z7677 u40 40) u64 64),(R u4 Z554 4)⟩,⟨(R Z1337 u74 74),(R Z5076 u86 86),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u48 Z2261 48),(R (R Z5749 u103 103) u120 120),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3175,(R Z6940 u40 40),Z3175,Z3175⟩⟩,⟨⟨Z734,Z4387,(R Z7818 u40 40),Z734⟩,⟨Z1533,(R Z5197 u103 103),Z1533,Z1533⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),(R Z6028 u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3415,(R Z7143 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3686,(R Z7386 u40 40),(R u4 Z150 4)⟩,⟨(R u68 Z999 68),Z4706,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5384,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z6470 u40 40),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3864,(R Z7538 u64 64),Z334⟩,⟨(R u32 Z1184 32),(R Z4999 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5585 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2939 121),(R Z6792 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z619,(R Z4168 u86 86),(R Z7699 u40 40),Z619⟩,⟨(R u91 Z1385 91),(R (R Z5112 u86 86) u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2334,(R Z5812 u120 120),Z2334,Z2334⟩,⟨(R Z3234 u64 64),(R Z6991 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z751,Z4415,(R (R Z7842 u40 40) u64 64),Z751⟩,⟨(R u91 Z1590 91),(R Z5247 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2599,(R Z6114 u74 74),Z2599,Z2599⟩,⟨Z3488,Z7177,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3749,Z7425,(R u68 Z168 68)⟩,⟨(R u53 Z1039 53),(R Z4904 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1883 53),(R (R Z5412 u120 120) u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2758 53),(R Z6545 u40 40),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,(R Z7596 u64 64),(R u68 Z379 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5032 u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2189,(R Z5684 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z6855 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4220,Z7730,(R u78 Z681 78)⟩,⟨(R u91 Z1423 91),(R (R Z5146 u86 86) u103 103),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u48 Z2405 48),Z5837,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7031 u110 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z823 1),Z4510,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1614 32),Z5280,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2646,Z6193,Z2646,Z2646⟩,⟨Z3534,(R Z7201 u64 64),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3543,(R Z7232 u40 40),(R u1 Z10 1)⟩,⟨Z859,(R Z4524 u103 103),Z859,Z859⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5289 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2663,Z6226,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z173 68),Z3761,Z7431,(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R Z4912 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z5417,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6562,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4052 u86 86),(R Z7631 u64 64),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5043 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,Z5697,Z2210,Z2210⟩,⟨(R u57 Z3000 57),Z6876,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4238 u120 120),(R Z7740 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1469,(R (R Z5161 u86 86) u120 120),Z1469,Z1469⟩,⟨(R u48 Z2410 48),(R (R Z5857 u120 120) u124 124),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3317,(R Z7038 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3609,(R Z7280 u40 40),(R u65 Z28 65)⟩,⟨Z914,(R Z4608 u120 120),Z914,Z914⟩,⟨(R u106 Z1740 106),(R Z5329 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2684,(R Z6326 u40 40),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z218 65),Z3800,(R Z7460 u64 64),(R u65 Z218 65)⟩,⟨Z1130,Z4935,Z1130,Z1130⟩,⟨Z1963,(R Z5541 u103 103),Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z6668 u40 40),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,Z4092,Z7658,Z515⟩,⟨Z1308,(R Z5061 u86 86),Z1308,Z1308⟩,⟨Z2235,(R (R Z5728 u103 103) u120 120),Z2235,Z2235⟩,⟨(R Z3077 u64 64),(R Z6916 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z719,(R Z4302 u124 124),(R Z7784 u40 40),Z719⟩,⟨(R u32 Z1501 32),(R (R Z5184 u86 86) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2448 u103 103) u112 112),Z5974,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3375,(R Z7109 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,(R Z7347 u40 40),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R Z4682 u124 124),Z970,Z970⟩,⟨Z1799,Z5361,Z1799,Z1799⟩,⟨(R u53 Z2726 53),Z6402,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z303,Z3837,(R Z7488 u64 64),Z303⟩,⟨Z1166,Z4971,Z1166,Z1166⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5574 u124 124),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2926 57),(R Z6734 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4125 u86 86),(R Z7682 u110 110),(R u4 Z563 4)⟩,⟨(R u91 Z1369 91),(R (R Z5084 u86 86) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2295,(R Z5792 u120 120),Z2295,Z2295⟩,⟨Z3183,(R Z6953 u40 40),Z3183,Z3183⟩⟩,⟨⟨Z739,Z4402,Z7825,Z739⟩,⟨(R u32 Z1555 32),Z5206,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6066,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,(R (R Z7161 u40 40) u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3722,(R Z7405 u40 40),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z4716 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z5392,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z6493,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R Z7555 u40 40),(R u4 Z346 4)⟩,⟨(R u32 Z1196 32),(R Z5007 u103 103),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2125 121),(R (R Z5659 u103 103) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6816,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4179 u86 86) u124 124),Z7710,(R u78 Z628 78)⟩,⟨(R u91 Z1390 91),(R Z5130 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2346 u110 110),(R Z5825 u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3244,(R Z7008 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z756,(R Z4472 u103 103),(R Z7848 u64 64),Z756⟩,⟨Z1595,Z5256,Z1595,Z1595⟩,⟨Z2607,(R Z6130 u74 74),Z2607,Z2607⟩,⟨Z3496,Z7186,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R Z7242 u40 40),(R u1 Z14 1)⟩,⟨Z875,(R Z4536 u103 103),Z875,Z875⟩,⟨(R u1 Z1663 1),(R Z5300 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6266,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z180 1),Z3775,(R Z7438 u40 40),(R u1 Z180 1)⟩,⟨Z1079,(R (R Z4917 u86 86) u120 120),Z1079,Z1079⟩,⟨(R Z1919 u103 103),Z5527,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6586 u110 110),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4058,Z7640,(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5047 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,(R Z5703 u120 120),Z2215,Z2215⟩,⟨(R u57 Z3011 57),(R Z6885 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z707,Z4246,(R Z7756 u40 40),Z707⟩,⟨Z1473,(R Z5166 u86 86),Z1473,Z1473⟩,⟨Z2414,(R (R Z5863 u120 120) u124 124),Z2414,Z2414⟩,⟨Z3331,(R Z7066 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R Z7287 u110 110),(R u65 Z32 65)⟩,⟨(R Z938 u27 27),Z4620,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1749 106),Z5335,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2696,(R Z6348 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R Z249 u14 14),Z3806,Z7469,(R Z249 u14 14)⟩,⟨Z1137,(R Z4941 u103 103),Z1137,Z1137⟩,⟨(R Z1972 u110 110),(R Z5555 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6694 u110 110),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4106 u120 120),(R Z7666 u64 64),(R u91 Z531 91)⟩,⟨Z1313,(R Z5067 u86 86),Z1313,Z1313⟩,⟨Z2239,(R Z5742 u103 103),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6926 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z723,Z4309,(R Z7791 u110 110),Z723⟩,⟨Z1507,(R (R Z5188 u86 86) u120 120),Z1507,Z1507⟩,⟨(R (R Z2452 u103 103) u112 112),Z5989,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3382,(R (R Z7117 u64 64) u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3672,(R Z7361 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z4688,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,(R Z5367 u103 103),Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z6426 u40 40),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z310,Z3854,(R Z7511 u64 64),Z310⟩,⟨Z1176,(R Z4976 u124 124),Z1176,Z1176⟩,⟨Z2083,(R Z5578 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R Z6746 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4146 u86 86) u103 103),(R Z7687 u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1374 91),(R Z5103 u86 86),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2310,(R Z5803 u120 120),Z2310,Z2310⟩,⟨Z3206,(R Z6970 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z743,(R Z4406 u120 120),(R Z7834 u40 40),Z743⟩,⟨(R u32 Z1562 32),Z5227,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6086 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3441,(R (R Z7168 u74 74) u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R Z7410 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z4724 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5396,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6513,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,(R Z7565 u64 64),(R u68 Z366 68)⟩,⟨(R u32 Z1202 32),(R Z5011 u103 103),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2176 106),Z5672,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2948 57),Z6836,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4188 u86 86),(R Z7720 u40 40),(R u78 Z633 78)⟩,⟨Z1394,(R (R Z5135 u86 86) u124 124),Z1394,Z1394⟩,⟨Z2356,(R Z5829 u124 124),Z2356,Z2356⟩,⟨Z3256,Z7019,Z3256,Z3256⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z4494,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1599,(R Z5263 u103 103),Z1599,Z1599⟩,⟨Z2611,(R (R Z6154 u74 74) u110 110),Z2611,Z2611⟩,⟨Z3503,Z7193,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7255,(R u65 Z20 65)⟩,⟨Z887,(R (R Z4544 u103 103) u124 124),Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z5304 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,Z6288,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z192 1),Z3782,Z7444,(R u1 Z192 1)⟩,⟨Z1090,Z4921,Z1090,Z1090⟩,⟨Z1933,Z5531,Z1933,Z1933⟩,⟨(R u53 Z2809 53),Z6642,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z436 u74 74),Z4068,(R Z7646 u40 40),(R Z436 u74 74)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5051 u120 120) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2221,Z5707,Z2221,Z2221⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6901,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z711,Z4268,(R Z7763 u110 110),Z711⟩,⟨Z1479,(R Z5170 u86 86),Z1479,Z1479⟩,⟨Z2418,(R (R Z5869 u120 120) u124 124),Z2418,Z2418⟩,⟨Z3351,(R Z7073 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3632,Z7296,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z943 u27 27),(R Z4640 u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨(R Z2716 u124 124),Z6361,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z256 78),Z3827,(R Z7476 u40 40),(R u78 Z256 78)⟩,⟨Z1153,Z4947,Z1153,Z1153⟩,⟨Z1995,Z5560,Z1995,Z1995⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6708 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z546,Z4113,(R (R Z7674 u40 40) u110 110),Z546⟩,⟨Z1325,(R Z5071 u86 86),Z1325,Z1325⟩,⟨(R u48 Z2248 48),(R Z5746 u103 103),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6934,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z729,Z4376,(R Z7806 u40 40),Z729⟩,⟨(R u32 Z1515 32),(R Z5192 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u48 Z2467 48),(R Z6014 u110 110),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3388,(R (R Z7131 u40 40) u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3682,Z7368,(R u4 Z145 4)⟩,⟨(R u4 Z987 4),(R Z4700 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),(R Z5371 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6449,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z330 u103 103),Z3861,(R Z7525 u40 40),(R Z330 u103 103)⟩,⟨Z1180,Z4993,Z1180,Z1180⟩,⟨(R u57 Z2100 57),(R Z5582 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),Z6762,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4160 u86 86),Z7695,(R u68 Z592 68)⟩,⟨(R u91 Z1379 91),(R Z5109 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2320,(R Z5808 u124 124),Z2320,Z2320⟩,⟨Z3211,(R Z6981 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z747,(R Z4412 u124 124),(R (R (R Z7839 u40 40) u64 64) u110 110),Z747⟩,⟨Z1569,(R Z5232 u124 124),Z1569,Z1569⟩,⟨Z2582,(R Z6100 u64 64),Z2582,Z2582⟩,⟨Z3460,(R (R Z7172 u64 64) u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R Z7422 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R Z4728 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z5407,Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z6533,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,(R Z7577 u64 64),(R u68 Z373 68)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5027,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5678,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2955 57),(R Z6847 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z644,Z4206,(R Z7726 u64 64),Z644⟩,⟨(R u32 Z1413 32),(R (R Z5140 u86 86) u103 103),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u48 Z2402 48),(R Z5833 u120 120),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3261,(R Z7025 u40 40),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z786 78),(R Z4504 u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1609 32),(R Z5267 u103 103),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2635,(R (R Z6168 u64 64) u74 74),Z2635,Z2635⟩,⟨Z3528,(R Z7198 u110 110),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R Z7264 u64 64),(R u65 Z24 65)⟩,⟨Z899,(R Z4552 u103 103),Z899,Z899⟩,⟨(R Z1734 u42 42),(R Z5309 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2679,Z6306,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R Z7455 u40 40),(R u65 Z208 65)⟩,⟨Z1100,Z4928,Z1100,Z1100⟩,⟨(R Z1947 u40 40),(R Z5537 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2819 53),(R (R Z6658 u40 40) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4079 u103 103),(R Z7654 u40 40),(R (R Z465 u14 14) u42 42)⟩,⟨Z1299,(R Z5055 u124 124),Z1299,Z1299⟩,⟨Z2225,(R (R Z5722 u103 103) u124 124),Z2225,Z2225⟩,⟨Z3072,Z6908,Z3072,Z3072⟩⟩,⟨⟨Z715,Z4291,(R Z7770 u40 40),Z715⟩,⟨Z1497,(R (R Z5180 u86 86) u124 124),Z1497,Z1497⟩,⟨Z2439,(R Z5958 u74 74),Z2439,Z2439⟩,⟨Z3357,(R Z7080 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,(R Z7306 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,Z4674,Z956,Z956⟩,⟨Z1782,Z5357,Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R Z6386 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3831,(R Z7482 u64 64),Z281⟩,⟨Z1160,Z4951,Z1160,Z1160⟩,⟨(R Z2002 u40 40),Z5564,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u57 Z2918 57),Z6719,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4118,(R Z7678 u110 110),(R u4 Z555 4)⟩,⟨(R Z1338 u74 74),(R (R Z5077 u86 86) u103 103),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2266 u42 42),(R (R Z5750 u103 103) u124 124),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3179 u64 64),(R Z6942 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z735,Z4392,(R (R Z7819 u40 40) u110 110),Z735⟩,⟨(R u78 Z1536 78),Z5200,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),(R Z6030 u74 74),(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3417,(R (R Z7144 u64 64) u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3688,(R (R Z7387 u40 40) u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R Z4710 u120 120) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),(R Z5386 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R Z6471 u40 40),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R Z7540 u40 40),(R u4 Z335 4)⟩,⟨Z1186,Z5000,Z1186,Z1186⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5586,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),(R Z6800 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4174 u86 86) u120 120),(R Z7701 u110 110),(R Z620 u14 14)⟩,⟨(R u91 Z1386 91),(R Z5113 u86 86),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2336,(R Z5813 u120 120),Z2336,Z2336⟩,⟨(R Z3235 u64 64),(R Z6995 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z752,Z4416,(R Z7843 u110 110),Z752⟩,⟨(R u91 Z1591 91),Z5249,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,(R Z6118 u74 74),Z2600,Z2600⟩,⟨Z3489,Z7179,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,Z7427,(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),(R Z4905 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),(R Z5413 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z6546 u40 40),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,(R Z3903 u86 86),(R Z7604 u64 64),Z387⟩,⟨Z1235,(R Z5033 u124 124),Z1235,Z1235⟩,⟨Z2194,Z5685,Z2194,Z2194⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6867,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4222,(R Z7731 u64 64),(R u78 Z686 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5147 u86 86) u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u48 Z2406 48),(R Z5853 u120 120),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7033 u64 64) u110 110),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4512,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),(R Z5281 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2649,Z6206,Z2649,Z2649⟩,⟨Z3536,(R Z7209 u40 40),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3546,Z7233,(R u1 Z11 1)⟩,⟨Z864,(R Z4530 u103 103),Z864,Z864⟩,⟨(R (R u32 Z1629 32) u64 64),Z5290,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2665,(R Z6232 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z174 68),Z3762,Z7432,(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z4913 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R Z5521 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),(R Z6568 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4054,(R Z7637 u40 40),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),(R Z5044 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,(R Z5698 u120 120),Z2212,Z2212⟩,⟨(R u57 Z3001 57),(R (R Z6880 u64 64) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4242 u124 124),(R Z7747 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1470,(R (R Z5162 u86 86) u124 124),Z1470,Z1470⟩,⟨(R u48 Z2411 48),(R Z5859 u120 120),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3319,(R Z7042 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7281 u40 40),(R u65 Z29 65)⟩,⟨(R Z915 u86 86),(R Z4612 u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z1743 106),Z5331,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2689,(R Z6334 u110 110),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z219 65),Z3801,(R Z7462 u40 40),(R u65 Z219 65)⟩,⟨Z1132,Z4936,Z1132,Z1132⟩,⟨Z1966,Z5551,Z1966,Z1966⟩,⟨(R u117 Z2845 117),(R (R Z6669 u40 40) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4098,(R Z7659 u64 64),(R Z517 u27 27)⟩,⟨Z1309,(R (R Z5062 u86 86) u103 103),Z1309,Z1309⟩,⟨Z2236,(R Z5730 u103 103),Z2236,Z2236⟩,⟨(R Z3078 u64 64),Z6917,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z720,(R Z4303 u124 124),(R Z7785 u40 40),Z720⟩,⟨(R u32 Z1502 32),(R Z5185 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2449 u103 103) u112 112),Z5978,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3376,(R Z7111 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3649,Z7351,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R Z4683 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z5362,Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z6409,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z304,Z3839,(R Z7506 u40 40),Z304⟩,⟨Z1167,Z4973,Z1167,Z1167⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z5575,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2927 57),(R Z6736 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4133 u86 86),(R Z7683 u110 110),(R u4 Z564 4)⟩,⟨(R u91 Z1370 91),(R (R Z5085 u86 86) u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2299,Z5794,Z2299,Z2299⟩,⟨Z3197,(R Z6958 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z740,Z4403,(R Z7827 u110 110),Z740⟩,⟨(R u32 Z1556 32),Z5223,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6074,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,(R (R (R Z7162 u40 40) u64 64) u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R Z7407 u110 110),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z4718 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),(R Z5393 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6494,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3876,(R (R Z7556 u40 40) u64 64),(R u4 Z351 4)⟩,⟨(R u32 Z1197 32),(R (R Z5008 u103 103) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2126 121),(R (R Z5660 u103 103) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),(R Z6823 u40 40),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4182 u86 86),(R Z7711 u64 64),(R u78 Z629 78)⟩,⟨(R u91 Z1391 91),(R Z5132 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2347,Z5826,Z2347,Z2347⟩,⟨Z3245,(R Z7010 u40 40),Z3245,Z3245⟩⟩,⟨⟨Z757,Z4480,(R (R Z7850 u64 64) u110 110),Z757⟩,⟨(R u91 Z1596 91),Z5257,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2608,(R Z6142 u74 74),Z2608,Z2608⟩,⟨Z3498,(R Z7187 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z7245,(R u1 Z15 1)⟩,⟨Z879,(R (R Z4538 u103 103) u120 120),Z879,Z879⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R Z6270 u40 40),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z181 1),Z3776,Z7441,(R u1 Z181 1)⟩,⟨Z1082,(R (R Z4918 u86 86) u124 124),Z1082,Z1082⟩,⟨Z1924,(R Z5528 u120 120),Z1924,Z1924⟩,⟨Z2806,(R Z6600 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z4059,Z7641,(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5048 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z5704 u120 120),Z2216,Z2216⟩,⟨(R u57 Z3013 57),(R Z6886 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z708,Z4250,(R Z7757 u40 40),Z708⟩,⟨Z1474,(R Z5167 u86 86),Z1474,Z1474⟩,⟨Z2415,(R Z5864 u120 120),Z2415,Z2415⟩,⟨Z3337,(R (R Z7067 u64 64) u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3617,(R Z7291 u64 64),(R u65 Z33 65)⟩,⟨Z940,Z4632,Z940,Z940⟩,⟨(R u106 Z1752 106),(R Z5336 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6350,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3808,Z7472,(R Z250 u14 14)⟩,⟨Z1143,Z4943,Z1143,Z1143⟩,⟨(R Z1974 u110 110),(R Z5556 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2881 u64 64),(R (R Z6700 u64 64) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4108 u120 120),(R Z7667 u40 40),(R u91 Z535 91)⟩,⟨Z1314,(R Z5068 u86 86),Z1314,Z1314⟩,⟨Z2240,(R (R Z5743 u103 103) u120 120),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6929,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z724,Z4310,(R (R Z7793 u64 64) u110 110),Z724⟩,⟨Z1509,(R (R Z5189 u86 86) u120 120),Z1509,Z1509⟩,⟨(R u48 Z2455 48),Z5994,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3384,(R (R Z7122 u40 40) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3675,(R Z7364 u40 40),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),Z4690,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1816 u103 103),(R Z5368 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2735 53),(R Z6434 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z321,Z3858,(R Z7518 u110 110),Z321⟩,⟨Z1177,Z4977,Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z5579,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),(R (R Z6747 u64 64) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4148 u86 86) u103 103),(R Z7691 u40 40),(R u68 Z581 68)⟩,⟨(R u91 Z1375 91),(R (R Z5104 u86 86) u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2316,(R Z5804 u124 124),Z2316,Z2316⟩,⟨(R Z3207 u110 110),Z6973,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z744,(R Z4407 u120 120),(R (R Z7836 u40 40) u64 64),Z744⟩,⟨(R u32 Z1563 32),Z5229,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2560,Z6090,Z2560,Z2560⟩,⟨Z3443,(R (R (R Z7169 u64 64) u74 74) u110 110),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,Z7412,(R u68 Z162 68)⟩,⟨Z1023,(R Z4725 u124 124),Z1023,Z1023⟩,⟨(R u68 Z1862 68),Z5403,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R Z6518 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3880,(R Z7566 u64 64),(R u68 Z367 68)⟩,⟨Z1205,Z5021,Z1205,Z1205⟩,⟨(R (R u106 Z2183 106) u110 110),Z5674,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2950 57),Z6837,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4190,(R Z7721 u40 40),(R u78 Z634 78)⟩,⟨(R u32 Z1406 32),(R Z5136 u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 Z2362 48),Z5830,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3258,(R Z7021 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4498 u120 120),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R Z1603 u96 96),(R (R Z5264 u103 103) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,(R Z6158 u74 74),Z2613,Z2613⟩,⟨Z3505,Z7195,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R Z7256 u64 64),(R u65 Z21 65)⟩,⟨Z888,(R Z4546 u103 103),Z888,Z888⟩,⟨Z1706,Z5305,Z1706,Z1706⟩,⟨Z2675,Z6294,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R Z7447 u40 40),(R u65 Z202 65)⟩,⟨Z1093,Z4923,Z1093,Z1093⟩,⟨Z1941,(R Z5533 u103 103),Z1941,Z1941⟩,⟨(R u53 Z2810 53),(R Z6650 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4076,(R Z7648 u110 110),(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5052 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z5717 u103 103),Z2222,Z2222⟩,⟨(R u121 Z3039 121),Z6902,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z712,(R Z4270 u103 103),(R (R Z7765 u64 64) u110 110),Z712⟩,⟨Z1481,(R Z5171 u86 86),Z1481,Z1481⟩,⟨Z2419,(R (R Z5870 u120 120) u124 124),Z2419,Z2419⟩,⟨Z3352,(R (R Z7076 u40 40) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,Z7298,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z948 91),Z4644,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1770,(R Z5352 u103 103),Z1770,Z1770⟩,⟨(R (R Z2717 u120 120) u124 124),Z6362,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3828,(R Z7477 u40 40),(R u78 Z263 78)⟩,⟨Z1155,(R Z4948 u120 120),Z1155,Z1155⟩,⟨(R Z1998 u40 40),Z5561,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2914 57),(R Z6710 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4114,(R Z7675 u40 40),(R u4 Z548 4)⟩,⟨(R Z1335 u74 74),(R Z5072 u86 86),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2250,(R (R (R Z5747 u103 103) u120 120) u124 124),Z2250,Z2250⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6935,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z732,(R Z4378 u103 103),(R (R Z7807 u40 40) u64 64),Z732⟩,⟨Z1518,Z5194,Z1518,Z1518⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6018,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3412,(R (R Z7136 u64 64) u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3683,(R Z7369 u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),Z4702,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z5372 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z6453,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z332 u103 103),Z3862,(R Z7530 u64 64),(R Z332 u103 103)⟩,⟨Z1181,Z4994,Z1181,Z1181⟩,⟨(R u57 Z2102 57),(R Z5583 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),Z6781,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R Z4165 u86 86),(R Z7696 u64 64),Z599⟩,⟨(R u91 Z1381 91),(R Z5110 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2321,Z5809,Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R Z6986 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z749,Z4413,(R Z7840 u40 40),Z749⟩,⟨Z1573,Z5233,Z1573,Z1573⟩,⟨Z2585,(R Z6102 u74 74),Z2585,Z2585⟩,⟨Z3462,Z7173,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,Z7423,(R u68 Z166 68)⟩,⟨(R u53 Z1036 53),Z4730,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),(R Z5408 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),Z6537,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3884,Z7586,(R u68 Z377 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5028,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z5679,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u121 Z2977 121),(R Z6850 u40 40),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z651,(R Z4210 u103 103),(R Z7728 u110 110),Z651⟩,⟨(R Z1418 u27 27),(R (R Z5142 u86 86) u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u48 Z2403 48),(R Z5834 u120 120),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3263,(R (R Z7026 u40 40) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4506,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1611 32),Z5277,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,Z6174,Z2639,Z2639⟩,⟨Z3530,Z7199,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R Z7266 u40 40),(R u65 Z25 65)⟩,⟨Z905,Z4590,Z905,Z905⟩,⟨(R Z1736 u42 42),(R Z5310 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2680,Z6309,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z212 65),Z3791,Z7456,(R u65 Z212 65)⟩,⟨Z1101,Z4931,Z1101,Z1101⟩,⟨(R Z1948 u40 40),(R (R Z5538 u103 103) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2820 53),(R Z6661 u40 40),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4080 u103 103),Z7655,(R (R Z466 u14 14) u42 42)⟩,⟨Z1300,Z5056,Z1300,Z1300⟩,⟨Z2228,(R Z5723 u103 103),Z2228,Z2228⟩,⟨(R Z3073 u64 64),(R Z6911 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z716,Z4296,(R Z7781 u64 64),Z716⟩,⟨Z1498,(R Z5181 u86 86),Z1498,Z1498⟩,⟨Z2440,Z5962,Z2440,Z2440⟩,⟨Z3359,(R (R Z7081 u64 64) u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,Z7330,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z958 91),Z4676,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1787,Z5358,Z1787,Z1787⟩,⟨(R u53 Z2723 53),Z6390,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z290,Z3832,(R Z7483 u110 110),Z290⟩,⟨Z1161,Z4967,Z1161,Z1161⟩,⟨Z2003,Z5565,Z2003,Z2003⟩,⟨(R u57 Z2920 57),(R Z6725 u40 40),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4120,Z7679,(R u4 Z557 4)⟩,⟨(R Z1339 u74 74),(R Z5079 u86 86),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u106 Z2270 106),(R (R Z5751 u103 103) u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3180 u64 64),Z6943,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z736,Z4398,(R Z7820 u40 40),Z736⟩,⟨(R u78 Z1545 78),Z5202,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6034,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,(R (R Z7146 u40 40) u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3716,(R Z7397 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z4711 u120 120) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),(R Z5387 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R Z6478 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3868,(R Z7551 u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1187 32),(R Z5003 u103 103),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5654 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),Z6803,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4175 u86 86) u120 120),Z7703,(R Z621 u14 14)⟩,⟨(R u91 Z1387 91),(R Z5114 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2342 u110 110),(R Z5815 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3237,(R Z7000 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z753,Z4418,(R (R Z7845 u64 64) u110 110),Z753⟩,⟨(R u91 Z1592 91),Z5250,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2601,(R Z6122 u74 74),Z2601,Z2601⟩,⟨Z3491,Z7181,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3758,(R Z7428 u40 40),(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),(R Z4907 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1887 53),(R Z5414 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2760 53),Z6549,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4049 u86 86),(R Z7620 u40 40),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5034,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z5686,Z2196,Z2196⟩,⟨(R u121 Z2981 121),(R Z6868 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4230,(R Z7732 u64 64),(R u78 Z692 78)⟩,⟨Z1447,(R Z5157 u86 86),Z1447,Z1447⟩,⟨(R u48 Z2407 48),(R Z5854 u124 124),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7035 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4518 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1618 32),Z5283,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2659,(R Z6210 u40 40),Z2659,Z2659⟩,⟨Z3538,Z7225,Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36740 ok36740)
