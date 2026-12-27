import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 12080037940) (lf 3288670247) (lf 3288670247)) (node (lf 14966939791) (lf 9371864826031473524794) (lf 14966939791) (lf 14966939791)) (node (lf 7584194637) (lf 2056412) (lf 7584194637) (lf 7584194637))) (node (node (lf 7379454317793767374980) (lf 17046757502) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 131956428636256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151174) (lf 1117012562409111636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056371) (lf 10738270240) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 117656670355510) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115739) (lf 8855446056262632734764) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675210) (lf 1022439170599796748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 13288407110) (lf 3178761) (lf 3178761))) (node (node (lf 14832378005) (lf 1026940570734198874) (lf 14832378005) (lf 14832378005)) (node (lf 15503909063) (lf 7896125296833490157620) (lf 15503909063) (lf 15503909063)) (node (lf 13134568226422340206660) (lf 1022424878693253158) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3309885))) (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 3959775243) (lf 15033172022) (lf 3959775243) (lf 3959775243)) (node (lf 14027432137) (lf 9371954898024021098554) (lf 14027432137) (lf 14027432137)) (node (lf 8523751535) (lf 118756651761676) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 1035922481355735084) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 8264925065921484406828) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 8265123247394833252438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 108862791794726) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1026922978548154426) (lf 1237015) (lf 1237015)) (node (lf 1423171021246464044) (lf 963865983540707374) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123710025195735) (lf 1022413882368851988) (lf 123710025195735) (lf 123710025195735)) (lf 3178773)) (node (node (lf 15100813465) (lf 1117015861816655968) (lf 15100813465) (lf 15100813465)) (node (lf 14027399365) (lf 8855419039062914973748) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 11811971120) (lf 131407143297191) (lf 131407143297191)) (lf 3211601))) (node (node (node (lf 1613957) (lf 1089590) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 13690896460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 8486466156383682871372) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 14765113358) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961448974183116652550) (lf 981880385204600878) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 7527109346167288709164) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 9150593986731289870426) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130777) (lf 12751192124) (lf 16712130777) (lf 16712130777))) (node (node (lf 5972959257) (lf 1144026463994478597) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 963865983540953134) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 1022413882771505178) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244321)) (node (node (lf 55528894308389) (lf 1144040757645852679) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698504331) (lf 1116994970222805046) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642281) (lf 120959030550590) (lf 66528037642281) (lf 66528037642281)) (lf 3359067))) (node (node (node (lf 598057) (lf 14630838362) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 17046683732) (lf 26941189349391) (lf 26941189349391)) (node (lf 1531272257522516036) (lf 8855473095452583051340) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974931) (lf 114359276273686) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 981883683739484212) (lf 14026940559) (lf 14026940559)) (node (lf 65425170161703) (lf 1008900880974118956) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117012018962432152) (lf 9371981942711529554020) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884563509310) (lf 120959030591550) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1270064576834265106) (lf 139646433132551) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 125907840344261) (lf 9371954891426951331886) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714698912) (lf 124805308022816) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522861)) (node (node (lf 8412526040113556504708) (lf 131952938975276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793800333) (lf 1008926169741606966) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 16845946950) (lf 2056429) (lf 2056429)) (lf 3506533)))) (node (node (node (node (lf 548871) (lf 3506547) (lf 548871) (lf 548871)) (node (lf 7046832169) (lf 117659824472116) (lf 7046832169) (lf 7046832169)) (node (lf 999913480043151502) (lf 1116994970223018042) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315693613) (lf 2056296) (lf 7315693613) (lf 7315693613))) (node (node (lf 2885787659) (lf 837764097616855084) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 131956697071716) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 1080987063388209236) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 855774093315112996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 125353251864630) (lf 12013756563) (lf 12013756563)) (node (lf 11584834533905444192282) (lf 9371981911925203976236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956382669815962) (lf 1022405085873045518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 999920078051590232) (lf 3293449) (lf 3293449))) (node (node (lf 990879889287708812) (lf 1080983766262743130) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5436416071) (lf 9371864822732938641460) (lf 5436416071) (lf 5436416071)) (node (lf 1099008066820260036) (lf 1022439172344627238) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195205))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 16643981366) (lf 11611234443) (lf 11611234443)) (node (lf 15101206729) (lf 9372026955618059157562) (lf 15101206729) (lf 15101206729)) (node (lf 8523735087) (lf 82472901722126) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887652990688889487364) (lf 1144008871808172037) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8855234388183685070992) (lf 810742496564248620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798001593970114710) (lf 8412724221582542372950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 14765309990) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 1080966174076698682) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705583) (lf 1116988373153005614) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862871) (lf 124804502716436) (lf 140202833862871) (lf 140202833862871)) (lf 3293461)) (node (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8855446060660679245876) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 124807723647036) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375445))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 125358016593996) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 8412697194487219961932) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 990882087907393556) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731791) (lf 1035923580733145134) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 8855274919476792344620) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297584074776) (lf 9371972930014716657754) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056411) (lf 13959299132) (lf 2056411) (lf 2056411))) (node (node (lf 14563877015) (lf 117656804573268) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 1116988373153251374) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 1022407286104293408) (lf 123710025212121) (lf 123710025212121)) (lf 3359011)) (node (node (lf 88255274414891845003001860) (lf 1144050653720461432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386436) (lf 1026932871938015286) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893027) (lf 1022425980218163268) (lf 893027) (lf 893027)) (lf 3490139))) (node (node (node (lf 1253511) (lf 15301910628) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 126458199326806) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232775721043) (lf 9372026965513663807564) (lf 52232775721043) (lf 52232775721043)) (node (lf 679987) (lf 96767358402586) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 1026919680147488820) (lf 14027071633) (lf 14027071633)) (node (lf 1482921) (lf 1144008871808499756) (lf 1482921) (lf 1482921)) (node (lf 52232909905947) (lf 9372063008604333998182) (lf 52232909905947) (lf 52232909905947)) (node (lf 1148555360443678942) (lf 7674737355146901635140) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12550627467) (lf 1026938371845161046) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878448541828) (lf 9371972905825460846638) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827491) (lf 1022413883442593828) (lf 827491) (lf 827491)) (lf 3375413)) (node (node (lf 30239724216359) (lf 11677384750) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707800064226900869260) (lf 1035951066443415606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056431) (lf 124808529248336) (lf 2056431) (lf 2056431)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 131953475846196) (lf 11879653541) (lf 11879653541)) (node (lf 1071978770662473870) (lf 8855401027962940342330) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177933) (lf 90169349013516) (lf 16175177933) (lf 16175177933))) (node (node (lf 5033385995) (lf 981879282806915077) (lf 5033385995) (lf 5033385995)) (node (lf 11216124826914795094032) (lf 136354877866086) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415303) (lf 1117018059967332436) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 990910676283883556) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 131950321729590) (lf 46732801122323) (lf 46732801122323)) (node (lf 1126004372998078618) (lf 7527082325669036064814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 1022431474152505358) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 14899970142) (lf 3244301) (lf 3244301))) (node (node (lf 120957017686156) (lf 1144034161046044762) (lf 120957017686156) (lf 120957017686156)) (node (lf 5973286981) (lf 1080962874132299828) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 16845684774) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 117660227125306) (lf 12550758539) (lf 12550758539)) (node (lf 16174948497) (lf 1008918473160163404) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 91268994875406) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988683) (lf 810743599364210734) (lf 11610988683) (lf 11610988683)) (node (lf 3959873587) (lf 8855247897879028072492) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 8486529212276024311894) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 7969876242132420296752) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 112159112200268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325167) (lf 9150422825756193669166) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 1022425977131155478) (lf 17114587355) (lf 17114587355)) (lf 3227927)) (node (node (lf 11476967587) (lf 1117018060974129252) (lf 11476967587) (lf 11476967587)) (node (lf 1679563) (lf 9150611980239078457396) (lf 1679563) (lf 1679563)) (node (lf 66527500755045) (lf 15235514428) (lf 66527500755045) (lf 66527500755045)) (lf 3490133))) (node (node (node (lf 1630343) (lf 1089620) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 139651667968076) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 8412724216084984234060) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 107762072190996) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 1116988373152940039) (lf 3288473613) (lf 3288473613)) (node (lf 12148170917) (lf 8043699245025388494892) (lf 12148170917) (lf 12148170917)) (node (lf 123709622509721) (lf 9372026973210245202010) (lf 123709622509721) (lf 123709622509721)) (node (lf 3113020) (lf 14898937916) (lf 3113020) (lf 3113020))) (node (node (lf 1319065) (lf 125353251864660) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 8265123225404600696878) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1022421579755667488) (lf 123710025179297) (lf 123710025179297)) (lf 3227941)) (node (node (lf 125905692565667) (lf 11543167020) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301387) (lf 119852807913526) (lf 121510062301387) (lf 121510062301387)) (node (lf 909387) (lf 15235317828) (lf 909387) (lf 909387)) (lf 3408225))) (node (node (node (lf 1253509) (lf 16107233392) (lf 1253509) (lf 1253509)) (node (lf 105015240155307) (lf 123159932829786) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232775720983) (lf 1026938369496236116) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 91270202834976) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1080962875676033076) (lf 1543675923) (lf 1543675923)) (node (lf 16711590041) (lf 8855401020266358947884) (lf 16711590041) (lf 16711590041)) (node (lf 1558297154224275482) (lf 1022401787203895308) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 9408965512754617893054) (lf 118760409858116) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120409073868939) (lf 1080981567239487574) (lf 120409073868939) (lf 120409073868939)) (node (lf 12027736542807803314182) (lf 981883680853508148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876195) (lf 1022431475628900388) (lf 1876195) (lf 1876195)) (lf 3424567)) (node (node (lf 127005338427555) (lf 117659421818926) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966989003) (lf 1144039658134208566) (lf 14966989003) (lf 14966989003)) (node (lf 1859755) (lf 1022439175700070488) (lf 1859755) (lf 1859755)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 13690830902) (lf 3154485291) (lf 3154485291)) (node (lf 62127843418129) (lf 9150566947541339553850) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906480301) (lf 9395732492) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 1008900883457245228) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 139654620758136) (lf 11879702697) (lf 11879702697)) (node (lf 122609976533143) (lf 1144040757645852756) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 11140562982) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 963872583764852794) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064504365) (lf 8486313017503677579310) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701915) (lf 16845488142) (lf 69825498701915) (lf 69825498701915)) (lf 3211535)) (node (node (lf 158336117121048) (lf 1035951068523839584) (lf 158336117121048) (lf 158336117121048)) (node (lf 7047159881) (lf 8855401024664405458996) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 1022431476434206768) (lf 57731273252903) (lf 57731273252903)) (lf 3342663))) (node (node (node (lf 565253) (lf 11678031918) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 126456320278586) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178579089) (lf 1144026463994544204) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089199) (lf 107761669537806) (lf 2089199) (lf 2089199))) (node (node (lf 13758734477) (lf 918829990421299246) (lf 13758734477) (lf 13758734477)) (node (lf 12148170899) (lf 1008900880973873196) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 9150666042126304673878) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264484952) (lf 118759067680816) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214797335) (lf 1035940073407561804) (lf 2214797335) (lf 2214797335)) (node (lf 1564833) (lf 8265060175009817395246) (lf 1564833) (lf 1564833)) (node (lf 53332690018385) (lf 124809334931478) (lf 53332690018385) (lf 53332690018385)) (lf 3195163)) (node (node (lf 8338730055520019054755) (lf 1080990363466727526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663171) (lf 9372026952319524274228) (lf 1663171) (lf 1663171)) (node (lf 62129454227529) (lf 1859644) (lf 62129454227529) (lf 62129454227529)) (lf 3211609))) (node (node (node (lf 204817) (lf 14362386518) (lf 204817) (lf 204817)) (node (lf 1062946280693907596) (lf 15301640276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369477) (lf 8486529206778466173004) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367919390896) (lf 10066821142) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436219409) (lf 98964972421172) (lf 5436219409) (lf 5436219409)) (node (lf 16443154581) (lf 9150503889449974857772) (lf 16443154581) (lf 16443154581)) (node (lf 136904298930329) (lf 8855473106447699329120) (lf 136904298930329) (lf 136904298930329)) (node (lf 69826975096895) (lf 114361960628286) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 50031738707987) (lf 131950455947348) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926090784102505085681668) (lf 9150566940944269787182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 1022435873407041568) (lf 123709622460577) (lf 123709622460577)) (lf 3227943)) (node (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 1008923970718318646) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 124809335324742) (lf 614443) (lf 614443)) (lf 3375461))) (node (node (node (lf 1646737) (lf 16644104312) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 136354072559706) (lf 131403519221903) (lf 131403519221903)) (node (lf 65427317907527) (lf 1144031961552699476) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023651) (lf 114359947362336) (lf 2023651) (lf 2023651))) (node (node (lf 3422773267) (lf 1144013270459334708) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 8412697176895033917484) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 1022413881831981068) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 114362497499206) (lf 3260675) (lf 3260675))) (node (node (lf 10403094669) (lf 1144031962022789206) (lf 10403094669) (lf 10403094669)) (node (lf 127008023060679) (lf 8264979113515059462196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 124805576458276) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 1035923583082487942) (lf 126455514972206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027382927) (lf 7896125300132025040954) (lf 14027382927) (lf 14027382927)) (node (lf 9224444023323630321834) (lf 124809469722718) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408241))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 102266661453876) (lf 7046766631) (lf 7046766631)) (node (lf 14966907023) (lf 963872580610719802) (lf 14966907023) (lf 14966907023)) (node (lf 7584194605) (lf 124809468772446) (lf 7584194605) (lf 7584194605))) (node (node (lf 1138699) (lf 783720902088310828) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 136354475212896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151126) (lf 1144034160575987796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 747687702123823140) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 119855693643830) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051498) (lf 9371954890327439704108) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224371956933029675162) (lf 124803965845516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 118761215164496) (lf 3211529) (lf 3211529))) (node (node (lf 14832377997) (lf 1026940570868416602) (lf 14832377997) (lf 14832377997)) (node (lf 8486466154191170060422) (lf 8043699249423435006004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134568226422340206628) (lf 1022425978204897318) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3350935))) (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 15301640246) (lf 11745468587) (lf 11745468587)) (node (lf 15101206733) (lf 8486529196882861523002) (lf 15101206733) (lf 15101206733)) (node (lf 7584210991) (lf 14765096972) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 1080958477495304236) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 8486285994806401679404) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 8412697199984778100822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 114360350015526) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832446984211) (lf 1026922978682372154) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564735) (lf 981880382318624814) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 1022431474555158548) (lf 15101321435) (lf 15101321435)) (lf 3195157)) (node (node (lf 1319057) (lf 1144037459580928096) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 9371927873127721943092) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 15235153968) (lf 135805189808295) (lf 135805189808295)) (lf 3244369))) (node (node (node (lf 122887) (lf 1105974) (lf 122887) (lf 122887)) (node (lf 90673421184014633310388236) (lf 117661435084876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839167571) (lf 8855401037858544992332) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 122055320911886) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 783705509597364358) (lf 1008901982968873006) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538661834789) (lf 8043618180232095678508) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769369) (lf 9371954915616207143002) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114393) (lf 120959432949820) (lf 16712114393) (lf 16712114393))) (node (node (lf 10268893333) (lf 1144026464464650316) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 1008901980485746734) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 1022431474957811738) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277089)) (node (node (lf 55528894341157) (lf 1144040758250029158) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 1144016568389681206) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 124807321288766) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391835))) (node (node (node (lf 79791760605869320014184452) (lf 15033475168) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 119861129461846) (lf 34637904994343) (lf 34637904994343)) (node (lf 1531272257522515988) (lf 9150621000632472748108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974899) (lf 990910675344359446) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1008905281503756340) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 1026915279752036396) (lf 65424633159703) (lf 65424633159703)) (node (lf 9150593986187843141784) (lf 9372026978707803340900) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884026638398) (lf 14765506622) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1270064576834265098) (lf 981902375437156438) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 918844288368394372) (lf 8486529190285791756334) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976446263456) (lf 10738229280) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457327)) (node (node (lf 8412526040113757855876) (lf 136350985551916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 130306960629901) (lf 1026940568519524406) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 1022435876628267088) (lf 1941707) (lf 1941707)) (lf 3359079)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 119858847760436) (lf 11342766245) (lf 11342766245)) (node (lf 1071971074081079438) (lf 1144016568389894202) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893005) (lf 78074720927756) (lf 893005) (lf 893005))) (node (node (lf 1812062219) (lf 918828890909671468) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688749) (lf 136354743648356) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881991) (lf 1144037459110920276) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114405) (lf 120957285400612) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 125353386082358) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 9372026947921477763116) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709890977997) (lf 1022408384407977998) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326217) (lf 14765719640) (lf 3326217) (lf 3326217))) (node (node (lf 120957017735316) (lf 1080983766396960858) (lf 120957017735316) (lf 120957017735316)) (node (lf 5973286983) (lf 981883680853753908) (lf 5973286983) (lf 5973286983)) (node (lf 1099008066820260004) (lf 124805710676006) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260741))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 17046683702) (lf 11745452195) (lf 11745452195)) (node (lf 16174948553) (lf 9372062984415078187066) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 84671925010446) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797105876965343236) (lf 1144008872278605868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8486511197877514797142) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 11140923430) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777044238889312262) (lf 1116994971095728186) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 69823216672815) (lf 1144009971319881774) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114603743) (lf 15234924564) (lf 17114603743) (lf 17114603743)) (lf 3326229)) (node (node (lf 2885984291) (lf 1080989263820882020) (lf 2885984291) (lf 2885984291)) (node (lf 6107537483) (lf 9371954894725486215220) (lf 6107537483) (lf 6107537483)) (node (lf 1108012517094375590) (lf 124807857881148) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391829))) (node (node (node (lf 1171591) (lf 13691297868) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 126457528238156) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 8486484170782192386124) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 96766955749396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473615) (lf 1080959577006932014) (lf 3288473615) (lf 3288473615)) (node (lf 1387141674136125476) (lf 9371783753541599313964) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 103972048137830297449857048) (lf 8855473103149164445786) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056379) (lf 14496235580) (lf 2056379) (lf 2056379))) (node (node (lf 10805780629) (lf 119855827861588) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 1144009971320127534) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 1022408385615937568) (lf 123710025212113) (lf 123710025212113)) (lf 3506467)) (node (node (lf 88255274414894044026257412) (lf 1144050653854679160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12249124497688531386380) (lf 1117004865827602486) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893003) (lf 1022431477776384068) (lf 893003) (lf 893003)) (lf 3162463))) (node (node (node (lf 1384583) (lf 15436128358) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 131955757547606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106587159) (lf 9372062994310682837068) (lf 48934106587159) (lf 48934106587159)) (node (lf 1666396739890462770) (lf 10335256602) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027202705) (lf 1035926879268028468) (lf 14027202705) (lf 14027202705)) (node (lf 1482905) (lf 8043744281021662281772) (lf 1482905) (lf 1482905)) (node (lf 52232909840411) (lf 1022395190134030348) (lf 52232909840411) (lf 52232909840411)) (node (lf 1148555360443678910) (lf 891820485338775620) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698111115) (lf 1035945570965700694) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878649892996) (lf 9150620984139798331438) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 843875) (lf 124805576097828) (lf 843875) (lf 843875)) (lf 3424565)) (node (node (lf 56628540203047) (lf 102266258800686) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132620) (lf 1080987063388209206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 15235416144) (lf 1958091) (lf 1958091)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384613) (lf 136351522422836) (lf 1384613) (lf 1384613)) (node (lf 1712209) (lf 9371909862027747311674) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 747674507984289804) (lf 16175177901) (lf 16175177901))) (node (node (lf 9597722763) (lf 981879285692973100) (lf 9597722763) (lf 9597722763)) (node (lf 97318524526761) (lf 139653412798566) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 1144039658134208596) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 14765293604) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801155093) (lf 136348368306230) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998013082) (lf 810743596075876398) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160135155916) (lf 1022435872199081998) (lf 123160135155916) (lf 123160135155916)) (node (lf 3260685) (lf 1802344) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 1026943869269082208) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 1144013269855010868) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 124806381404208) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 106501) (lf 3506559) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 1026932871938080844) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 96766553096206) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758472331) (lf 810743599498428462) (lf 13758472331) (lf 13758472331)) (node (lf 3691405347) (lf 9371756731943835041836) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348809) (lf 8855464093750886432854) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050661371723990) (lf 107763951239216) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 117657945956486) (lf 963882479369502796) (lf 117657945956486) (lf 117657945956486)) (node (lf 140200551866543) (lf 9371783754641110941742) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587351) (lf 1022431474689376278) (lf 17114587351) (lf 17114587351)) (lf 3277079)) (node (node (lf 12013838499) (lf 1144039658604183652) (lf 12013838499) (lf 12013838499)) (node (lf 13758980291) (lf 9371972909123995729972) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642343) (lf 124809468690492) (lf 66528037642343) (lf 66528037642343)) (lf 3359063))) (node (node (node (lf 139271) (lf 688135) (lf 139271) (lf 139271)) (node (lf 792728653582860428) (lf 14362001492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 8486511192379956658252) (lf 14698569923) (lf 14698569923)) (node (lf 132507124990160) (lf 14765162516) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5435957261) (lf 1116988374160179246) (lf 5435957261) (lf 5435957261)) (node (lf 12148170901) (lf 8265060173910305767468) (lf 12148170901) (lf 12148170901)) (node (lf 136903762043081) (lf 8486529217773582450784) (lf 136903762043081) (lf 136903762043081)) (node (lf 25502253116) (lf 852028) (lf 25502253116) (lf 25502253116))) (node (node (lf 14563942553) (lf 125351037140999) (lf 14563942553) (lf 14563942553)) (node (lf 46734412128323) (lf 8412697177994545545262) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961617) (lf 1022424878290599968) (lf 123709890961617) (lf 123709890961617)) (lf 3260709)) (node (node (lf 125906229436579) (lf 102266124582956) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724082829) (lf 123151745450038) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 16845930564) (lf 909355) (lf 909355)) (lf 3440993))) (node (node (node (lf 1384581) (lf 16643981317) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 125358956118106) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 1035945568885194836) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 96767761055776) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1144013269854748677) (lf 1812111379) (lf 1812111379)) (node (lf 2039977) (lf 9150548925446248644652) (lf 2039977) (lf 2039977)) (node (lf 1558297154224209946) (lf 1022405085738827788) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 14765555780) (lf 3162371) (lf 3162371))) (node (node (lf 981886983751221386) (lf 1080981567373705302) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821732469624815622) (lf 1008905279020384308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 1022435873675477028) (lf 1892579) (lf 1892579)) (lf 3473719)) (node (node (lf 783718705347707014) (lf 119858445107246) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027415695) (lf 1117019159478976566) (lf 14027415695) (lf 14027415695)) (node (lf 2056395) (lf 124809066119256) (lf 2056395) (lf 2056395)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 688182) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192721) (lf 8412724206189379584058) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994217999302828) (lf 104463000387596) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10403045515) (lf 1008900883591462956) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 783720896786710572) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068439) (lf 1117024657037197396) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 104464745218086) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925139) (lf 981886982274367546) (lf 12147925139) (lf 12147925139)) (node (lf 4094124085) (lf 8855247898978539700270) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 1022399588717477908) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 158336117121040) (lf 1035951068658057312) (lf 158336117121040) (lf 158336117121040)) (node (lf 13490512069) (lf 9371909858729212428340) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 1022435874480783408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440973))) (node (node (node (lf 1155205) (lf 11678048302) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 131953878499386) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353737) (lf 8043744298613848326220) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718383) (lf 108861181181966) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046280383705464964) (lf 95666437783598) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 1026915279751790636) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 9372026971011221946454) (lf 53332287332377) (lf 53332287332377)) (node (lf 206716307161192) (lf 14765391920) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5972893719) (lf 1035940073541779532) (lf 5972893719) (lf 5972893719)) (node (lf 12819243169) (lf 8855355985369596788782) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 1022439171270885398) (lf 53332690018337) (lf 53332690018337)) (lf 3244315)) (node (node (lf 1351717) (lf 1117019160351539302) (lf 1351717) (lf 1351717)) (node (lf 1794251) (lf 981886979388424246) (lf 1794251) (lf 1794251)) (node (lf 62129454227497) (lf 2056252) (lf 62129454227497) (lf 62129454227497)) (lf 3227993))) (node (node (node (lf 335889) (lf 14362001415) (lf 335889) (lf 335889)) (node (lf 1062944631225090188) (lf 15435874388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369429) (lf 8855464088253328293964) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507124760752) (lf 104463671476246) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 9731956877) (lf 837768495663366196) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 9371864818334892130348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454570696) (lf 9371981940512506298464) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69826438225983) (lf 990910678028714046) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738707979) (lf 136348368306260) (lf 50031738707979) (lf 50031738707979)) (node (lf 97926681079912863791333380) (lf 8412724199592309817390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 120957017284640) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309863)) (node (node (lf 6641602578041397330052) (lf 119858310889516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306960662733) (lf 1035945568885194806) (lf 130306960662733) (lf 130306960662733)) (node (lf 13355938164704931299370) (lf 1022439174492110918) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3391845))) (node (node (node (lf 1384601) (lf 17046683653) (lf 1384601) (lf 1384601)) (node (lf 105015105872015) (lf 139652607492186) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232641372183) (lf 1008926169741606996) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 118757993938976) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 102263507337270) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399027) (lf 8486484153190006341676) (lf 34638710399027) (lf 34638710399027)) (node (lf 122610379350171) (lf 124803965485068) (lf 122610379350171) (lf 122610379350171)) (node (lf 3416479) (lf 972886378143219782) (lf 3416479) (lf 3416479))) (node (node (lf 14832328853) (lf 1144031961552699399) (lf 14832328853) (lf 14832328853)) (node (lf 14430036163) (lf 8412553066105004310580) (lf 14430036163) (lf 14430036163)) (node (lf 59930430971973) (lf 15235055652) (lf 59930430971973) (lf 59930430971973)) (lf 3473723)) (node (node (lf 1035923583015338118) (lf 131953073193006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845521) (lf 8043699252721969889338) (lf 16040845521) (lf 16040845521)) (node (lf 1941613) (lf 15235514472) (lf 1941613) (lf 1941613)) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 112162266251316) (lf 3288670245) (lf 3288670245)) (node (lf 16040845455) (lf 981886979388637242) (lf 16040845455) (lf 16040845455)) (node (lf 893029) (lf 15235530846) (lf 893029) (lf 893029))) (node (node (lf 1006739467) (lf 810742499852582956) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 139653010145376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110882003) (lf 1026943867054456916) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 91270471270436) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 123154228576310) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051482) (lf 8855464070661142249516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224371956933029609626) (lf 15234859020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 14765654096) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 1035947769988956250) (lf 14832279693) (lf 14832279693)) (node (lf 1646665) (lf 8265060178308352278580) (lf 1646665) (lf 1646665)) (node (lf 13134568224772871192612) (lf 1022431475763118118) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3547567))) (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 15435874358) (lf 11611234467) (lf 11611234467)) (node (lf 16174948557) (lf 8855464078357723643962) (lf 16174948557) (lf 16174948557)) (node (lf 8523735143) (lf 9396092940) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 1080958477629521964) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 9150368781461153497132) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 8855419057754612645974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 990910676418101286) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632912558071889926) (lf 1035930177802911802) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638576148527) (lf 1008901980485500974) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862875) (lf 1022435872601735188) (lf 140202833862875) (lf 140202833862875)) (lf 3227925)) (node (node (lf 1843361) (lf 1144037459715145824) (lf 1843361) (lf 1843361)) (node (lf 14564335817) (lf 8412724202890844700724) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720846534) (lf 16845766704) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3260753))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 119860458373196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 9371909871923351961676) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 9530310670) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 1008901983103090734) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 8264979109117012951084) (lf 33538661834773) (lf 33538661834773)) (node (lf 103971162662587912732344344) (lf 8486529214475047567450) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905708437720) (lf 13153894460) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805780631) (lf 1144026463994478599) (lf 10805780631) (lf 10805780631)) (node (lf 5033746499) (lf 1026916379263664174) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 124804905369626) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293473)) (node (node (lf 88253503491431971867082756) (lf 1144046255673950320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 112155823800374) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 12751495230) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440987))) (node (node (node (lf 1106053) (lf 15033491552) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 123159664394326) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531270608053633044) (lf 9371981929517390020684) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811091) (lf 14765178902) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 1008905281637974068) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 1080958476085788716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454455960) (lf 9372063007504822370404) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14093884494345342271550) (lf 122058542137406) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550627475) (lf 981902375571374166) (lf 12550627475) (lf 12550627475)) (node (lf 8412634141899923931268) (lf 8855464071760653877294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 15235022880) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211569)) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 1117012562409111606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 124809335406672) (lf 1941675) (lf 1941675)) (lf 3408231)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 123157382692916) (lf 11879653543) (lf 11879653543)) (node (lf 1071978771065159822) (lf 8043744288718243676218) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 892973) (lf 666609714691473420) (lf 892973) (lf 892973))) (node (node (lf 5033287691) (lf 94566926155820) (lf 5033287691) (lf 5033287691)) (node (lf 62125695688721) (lf 139653278580836) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804653084887) (lf 1035953265466703956) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114357) (lf 11006345252) (lf 16712114357) (lf 16712114357))) (node (node (lf 7748434236364146507923) (lf 126452763508790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 9372062976718496792620) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 1022413881966198798) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 122060286967896) (lf 3178765) (lf 3178765))) (node (node (lf 120957017735308) (lf 1117012563281772634) (lf 120957017735308) (lf 120957017735308)) (node (lf 7047028807) (lf 1008905279020630068) (lf 7047028807) (lf 7047028807)) (node (lf 1062975421309026468) (lf 11140882470) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342661))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 112162668904506) (lf 12550791339) (lf 12550791339)) (node (lf 16175079633) (lf 963882476215369804) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 87970459942926) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797121270128132100) (lf 1144008871808172039) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 8043591158634331406380) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 8855446079352376918102) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 11811651632) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 1144016568860000314) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325103) (lf 8264979110216524578862) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 1022405086409916438) (lf 14967070935) (lf 14967070935)) (lf 3162391)) (node (node (lf 87650737709102135901454371) (lf 1080989263955099748) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6107521091) (lf 8486529193584326639668) (lf 6107521091) (lf 6107521091)) (node (lf 9076870067985174806694) (lf 124808529051708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597))) (node (node (node (lf 1237127) (lf 13691314252) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 131955086458956) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 8855419052257054507084) (lf 14698602707) (lf 14698602707)) (node (lf 13577312604388730732592) (lf 9932603412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957263) (lf 1116988373152940037) (lf 5435957263) (lf 5435957263)) (node (lf 1387141674136125460) (lf 918828887621337132) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 123709622509769) (lf 9371981937213971415130) (lf 123709622509769) (lf 123709622509769)) (node (lf 3113068) (lf 122060555403324) (lf 3113068) (lf 3113068))) (node (node (lf 1253525) (lf 123154228576340) (lf 1253525) (lf 1253525)) (node (lf 14161584323) (lf 8043744282121173909550) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 1022413883174158368) (lf 123710025212065) (lf 123710025212065)) (lf 3178789)) (node (node (lf 88255274414894044227608580) (lf 95669054717996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12249124496039062568972) (lf 1144026463994478646) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 892971) (lf 124809335308356) (lf 892971) (lf 892971)) (lf 3318163))) (node (node (node (lf 1646727) (lf 15436144742) (lf 1646727) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 136353804124246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775721031) (lf 981902372551442516) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 104463939911706) (lf 2023669) (lf 2023669))) (node (node (lf 7674638256168252850316) (lf 1035926879402246196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2039989) (lf 8265105209906579554348) (lf 2039989) (lf 2039989)) (node (lf 50033349713947) (lf 1022398488668962828) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555360443547838) (lf 108864805060676) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14698373275) (lf 1035945568885194759) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 9371981913024715604014) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 1022421580024102948) (lf 811075) (lf 811075)) (lf 3473717)) (node (node (lf 88859811120682653817520134) (lf 112161863598126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854107422429315212) (lf 1144037459110920246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 120960775381080) (lf 1958059) (lf 1958059)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 1450153) (lf 139650057355316) (lf 1450153) (lf 1450153)) (node (lf 53331750395977) (lf 8265123232001670463546) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 96766418878476) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 981879282806915079) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 136355548954736) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415255) (lf 1080990361923141716) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 96768163708966) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 139646903238710) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126002723126591642) (lf 8043591159733843034158) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 124809334865934) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 14899019870) (lf 3326221) (lf 3326221))) (node (node (lf 158331889188880) (lf 1026943867054456839) (lf 158331889188880) (lf 158331889188880)) (node (lf 5973352521) (lf 8043744285419708792884) (lf 5973352521) (lf 5973352521)) (node (lf 65427989127239) (lf 1022424879364341808) (lf 65427989127239) (lf 65427989127239)) (lf 3260743))) (node (node (node (lf 172037) (lf 8926167047) (lf 172037) (lf 172037)) (node (lf 26941055131661) (lf 123157785346106) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 1035940071327039564) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958119) (lf 9529950222) (lf 1958119) (lf 1958119))) (node (node (lf 11611021453) (lf 95666437537838) (lf 11611021453) (lf 11611021453)) (node (lf 12550840499) (lf 837764092583657516) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 9371972927815693402198) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 108863462883376) (lf 2039929) (lf 2039929))) (node (node (lf 117657878806662) (lf 963882479503720524) (lf 117657878806662) (lf 117657878806662)) (node (lf 139650796044462) (lf 918829987132964910) (lf 139650796044462) (lf 139650796044462)) (node (lf 1144037465621479638) (lf 1022435872735952918) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326231)) (node (node (lf 11476983971) (lf 1144039658738401380) (lf 11476983971) (lf 11476983971)) (node (lf 14698520779) (lf 8855473082258443518004) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243881) (lf 15234564156) (lf 62129454243881) (lf 62129454243881)) (lf 3424599))) (node (node (node (lf 204807) (lf 1106004) (lf 204807) (lf 204807)) (node (lf 1062946280693907620) (lf 14630469716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 8855446073854818779212) (lf 14698569875) (lf 14698569875)) (node (lf 132507124990128) (lf 91269531746326) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288604689) (lf 1144009971790233646) (lf 3288604689) (lf 3288604689)) (node (lf 12148056213) (lf 8412634126500250615852) (lf 12148056213) (lf 12148056213)) (node (lf 136903762043033) (lf 8855464099248444571744) (lf 136903762043033) (lf 136903762043033)) (node (lf 25502253116) (lf 107764890763326) (lf 25502253116) (lf 25502253116))) (node (node (lf 1777817) (lf 126452897726548) (lf 1777817) (lf 1777817)) (node (lf 55531042021443) (lf 8486484154289517969454) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 1022425977802244128) (lf 123709890961569) (lf 123709890961569)) (lf 3309861)) (node (node (lf 99517413531813) (lf 112161729380396) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793849485) (lf 136347495596086) (lf 121509793849485) (lf 121509793849485)) (node (lf 811083) (lf 1022431477910601798) (lf 811083) (lf 811083)) (lf 3490145))) (node (node (node (lf 1646725) (lf 16644087928) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 126458467762266) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641470535) (lf 1080981565829988436) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 10737909792) (lf 2007219) (lf 2007219))) (node (node (lf 3422724115) (lf 1144013270325116980) (lf 3422724115) (lf 3422724115)) (node (lf 2039961) (lf 9371909854331165917228) (lf 2039961) (lf 2039961)) (node (lf 1558295504352788506) (lf 1022407284762116108) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 13154189380) (lf 3195139) (lf 3195139))) (node (node (lf 10805797005) (lf 1117010364258517078) (lf 10805797005) (lf 10805797005)) (node (lf 12027736550504451858438) (lf 1144013269854765108) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1859779) (lf 124809335046180) (lf 1859779) (lf 1859779)) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 123156980039726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966988999) (lf 1117024657037197366) (lf 14966988999) (lf 14966988999)) (node (lf 2056363) (lf 14496325720) (lf 2056363) (lf 2056363)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 14362001462) (lf 3959808043) (lf 3959808043)) (node (lf 12396644407632368042000) (lf 8486511182484352008250) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 1026915281966759980) (lf 11476787339) (lf 11476787339)) (node (lf 16174686383) (lf 6862972516317008347180) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 1144046255204073556) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 990899681301659686) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147957909) (lf 1008908580038639674) (lf 12147957909) (lf 12147957909)) (node (lf 4094124077) (lf 9371756733043346669614) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451415) (lf 1022405086275698708) (lf 69825364451415) (lf 69825364451415)) (lf 3260687)) (node (node (lf 1297089471455625232) (lf 1080987064797626464) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399367) (lf 8265123228703135580212) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 124809335144496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 136351925076026) (lf 33538393350157) (lf 33538393350157)) (node (lf 132506252353681) (lf 8265105227498765598796) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958063) (lf 114358739402766) (lf 1958063) (lf 1958063))) (node (node (lf 1171471) (lf 95666572001326) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 1080958476085542956) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 8412724223781565628506) (lf 66526426865737) (lf 66526426865737)) (node (lf 206716307161176) (lf 122057602613296) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214797333) (lf 1080976069681348684) (lf 2214797333) (lf 2214797333)) (node (lf 1450145) (lf 9150503890549486485550) (lf 1450145) (lf 1450145)) (node (lf 53332689952801) (lf 124804636934166) (lf 53332689952801) (lf 53332689952801)) (lf 3178785)) (node (node (lf 24741763391523) (lf 1144040757645852677) (lf 24741763391523) (lf 24741763391523)) (node (lf 1663115) (lf 1008908577555300406) (lf 1663115) (lf 1663115)) (node (lf 66527500738633) (lf 1022431477373730878) (lf 66527500738633) (lf 66527500738633)) (lf 3277145))) (node (node (node (lf 598033) (lf 14362402902) (lf 598033) (lf 598033)) (node (lf 1062946280693858444) (lf 16107044948) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 9150611993433217990732) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506990543024) (lf 990899680227917846) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10805715087) (lf 918833288956182580) (lf 10805715087) (lf 10805715087)) (node (lf 30239992635415) (lf 963864884029325356) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008925627905540248) (lf 9150666047623862812768) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884563640414) (lf 972881980096708670) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1270046982567772170) (lf 136348502523988) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 97926681115941660810297348) (lf 8486511175887282241582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 124809335013408) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375405)) (node (node (lf 8412490009117514285188) (lf 123156845821996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121510062301325) (lf 1080981565829988406) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 124807858159686) (lf 1958125) (lf 1958125)) (lf 3424613))) (node (node (node (lf 1646745) (lf 17046741118) (lf 1646745) (lf 1646745)) (node (lf 7010555477762724118670) (lf 125359358771296) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65427317907479) (lf 1026940568519524436) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023603) (lf 14765260832) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 112159112134710) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399003) (lf 8855419034664868462636) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510733439131) (lf 1022425976460066828) (lf 121510733439131) (lf 121510733439131)) (node (lf 3514795) (lf 118760544075846) (lf 3514795) (lf 3514795))) (node (node (lf 14832328845) (lf 1008926172224684122) (lf 14832328845) (lf 14832328845)) (node (lf 15503777987) (lf 9371783757939645825076) (lf 15503777987) (lf 15503777987)) (node (lf 59930430971941) (lf 16845668388) (lf 59930430971941) (lf 59930430971941)) (lf 3506491)) (node (node (lf 1384489) (lf 136351119769646) (lf 1384489) (lf 1384489)) (node (lf 14966988943) (lf 8265060181606887161914) (lf 14966988943) (lf 14966988943)) (node (lf 7584194661) (lf 1802339) (lf 7584194661) (lf 7584194661)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 12080283700) (lf 7046766629) (lf 7046766629)) (node (lf 1071978771065159878) (lf 1008908577555513402) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315693645) (lf 1859688) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812045835) (lf 94566925910060) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 126459138850916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 1035951066443415636) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 96768029491236) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 123154362794038) (lf 14161207443) (lf 14161207443)) (node (lf 11584825526706189451290) (lf 9371972904725949218860) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224362949183415074970) (lf 1022398488803180558) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 122059750096976) (lf 3260681) (lf 3260681))) (node (node (lf 87971266199692) (lf 1035947770123173978) (lf 87971266199692) (lf 87971266199692)) (node (lf 4899528773) (lf 8855355988668131672116) (lf 4899528773) (lf 4899528773)) (node (lf 130307497435301) (lf 1022435873809694758) (lf 130307497435301) (lf 130307497435301)) (lf 3359043))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 16107044918) (lf 12550774955) (lf 12550774955)) (node (lf 14027432081) (lf 9371972912422530613306) (lf 14027432081) (lf 14027432081)) (node (lf 7449927727) (lf 81373390077966) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217707533) (lf 1116987274514333740) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 9371729710346070769708) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 9371927891819419615318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114800375) (lf 118758396592166) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777027746147745798) (lf 1035930177937129530) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823216705591) (lf 1026916379263418414) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321431) (lf 124809334915092) (lf 15101321431) (lf 15101321431)) (lf 3277077)) (node (node (lf 15100813457) (lf 1035953267547095140) (lf 15100813457) (lf 15100813457)) (node (lf 972891882211819716) (lf 8486511179185817124916) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1108016365720846502) (lf 104460248924220) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342673))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 123158993305676) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 8265123241897275113548) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 7231862348601457147924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973581) (lf 1026916381478387758) (lf 1140973581) (lf 1140973581)) (node (lf 29140480991253) (lf 8412553061706957799468) (lf 29140480991253) (lf 29140480991253)) (node (lf 103972048106303450790821912) (lf 8855464095949909688410) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089211) (lf 13288128572) (lf 2089211) (lf 2089211))) (node (node (lf 1253527) (lf 1144026464598868044) (lf 1253527) (lf 1253527)) (node (lf 97322144410151951708749891) (lf 1080959575597416494) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401054597152) (lf 15234973722) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326241)) (node (node (lf 88255274378863047984037892) (lf 1144046255808168048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 1008918473160097846) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 15235268670) (lf 909421) (lf 909421)) (lf 3473755))) (node (node (node (lf 1187975) (lf 15301640197) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 125358687682646) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 10067181590) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 1026919680013271092) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 1116987273641623596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 9372026979807314968678) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 12751536190) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698111123) (lf 1008923973335646294) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 9150611976940543574062) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859683) (lf 1022408385884373028) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 30239321546787) (lf 98967723868206) (lf 30239321546787) (lf 30239321546787)) (node (lf 8117504253868195217548) (lf 1026943867054456886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 1022439175163199568) (lf 1958115) (lf 1958115)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 1384615) (lf 126455917625396) (lf 1384615) (lf 1384615)) (node (lf 1071978771065127054) (lf 8265105217603160948794) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175177957) (lf 82472767504396) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885902347) (lf 963864887317676076) (lf 2885902347) (lf 2885902347)) (node (lf 11215841098488869093392) (lf 131956831289446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 1080989262411497556) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 104464611000356) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 126452897726518) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 6862999539014284247086) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853197) (lf 1022425976594284558) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 14496366680) (lf 3195149) (lf 3195149))) (node (node (lf 120956615032972) (lf 1117012563415990362) (lf 120956615032972) (lf 120956615032972)) (node (lf 5436416069) (lf 1026919677798547508) (lf 5436416069) (lf 5436416069)) (node (lf 1099004218327990436) (lf 15235072038) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162439))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 12482936890) (lf 12550758563) (lf 12550758563)) (node (lf 15101206673) (lf 981896874993287244) (lf 15101206673) (lf 15101206673)) (node (lf 1974511) (lf 90169483231246) (lf 1974511) (lf 1974511))) (node (node (lf 9887797121270329483268) (lf 1144008872412823596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959857203) (lf 8412526040109193527340) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 9371954913417183887446) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783959) (lf 104465416306736) (lf 17114783959) (lf 17114783959))) (node (node (lf 83573018345606) (lf 1144016568994218042) (lf 83573018345606) (lf 83573018345606)) (node (lf 17114325179) (lf 8412553062806469427246) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612375) (lf 1022413882503069718) (lf 140202699612375) (lf 140202699612375)) (lf 3211543)) (node (node (lf 11208532131) (lf 1117018060839911524) (lf 11208532131) (lf 11208532131)) (node (lf 6107521035) (lf 8855464075059188760628) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243941) (lf 14764761148) (lf 62129454243941) (lf 62129454243941)) (lf 3473749))) (node (node (node (lf 1368199) (lf 688133) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 136353133035596) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 9150566957436944203852) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 104463537258516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 1116988374025961518) (lf 2214731789) (lf 2214731789)) (node (lf 11363464594523139899412) (lf 7896125292435443646508) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136904298930391) (lf 9150666044325327929434) (lf 136904298930391) (lf 136904298930391)) (node (lf 25502253116) (lf 1802300) (lf 25502253116) (lf 25502253116))) (node (node (lf 14563877013) (lf 123154362794068) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 8265105211006091182126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 124805307662368) (lf 123710025179345) (lf 123710025179345)) (lf 3195173)) (node (node (lf 99517413499043) (lf 98967589650476) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724082885) (lf 117653516222518) (lf 114912724082885) (lf 114912724082885)) (node (lf 909411) (lf 124807723941956) (lf 909411) (lf 909411)) (lf 3375457))) (node (node (node (lf 1187973) (lf 16107217008) (lf 1187973) (lf 1187973)) (node (lf 97318524510375) (lf 139652339056726) (lf 97318524510375) (lf 97318524510375)) (node (lf 65427317923927) (lf 1008923970718318676) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056437) (lf 10335617050) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 1080962875541815348) (lf 1204243) (lf 1204243)) (node (lf 16711590057) (lf 8412679162496524402732) (lf 16711590057) (lf 16711590057)) (node (lf 1558297154224275530) (lf 1022399588180606988) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1148555359906676926) (lf 936856481612562500) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 120409073868947) (lf 1035945571099918422) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027664485213765386246) (lf 9372026949020989390894) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 811043) (lf 1022425978070679588) (lf 811043) (lf 811043)) (lf 3408183)) (node (node (lf 88859811120685952419553286) (lf 11677630510) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854109071898083468) (lf 1035953265466703926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 124809335472216) (lf 1859787) (lf 1859787)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 12482723894) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 8412697184591615311930) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 882782497342455820) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 981879285827190828) (lf 11476770955) (lf 11476770955)) (node (lf 132503030849709) (lf 139654083887216) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 1117019159478976596) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 882796790993616934) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981044251920580612) (lf 102263507550266) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 8264952088618760306734) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034775) (lf 15234875406) (lf 53332690034775) (lf 53332690034775)) (lf 3162383)) (node (node (lf 1297089471455625232) (lf 1026943869403299936) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047094345) (lf 8265105214304626065460) (lf 7047094345) (lf 7047094345)) (node (lf 65427989127207) (lf 1022425978875985968) (lf 65427989127207) (lf 65427989127207)) (lf 3293511))) (node (node (node (lf 303109) (lf 11543814188) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 125356808634426) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 1080976068271833164) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911023) (lf 104463134605326) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758505101) (lf 837765197128482862) (lf 13758505101) (lf 13758505101)) (node (lf 12148170915) (lf 918828887084285996) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 8855473100950141190230) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440295513) (lf 114361021104176) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1677910037) (lf 981896877879017548) (lf 1677910037) (lf 1677910037)) (node (lf 1564849) (lf 8043699246124900122670) (lf 1564849) (lf 1564849)) (node (lf 1843297) (lf 120956346195990) (lf 1843297) (lf 1843297)) (lf 3162395)) (node (node (lf 12013854883) (lf 1080990363332509798) (lf 12013854883) (lf 12013854883)) (node (lf 13758980235) (lf 9371981916323250487348) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 811068) (lf 66528037642341) (lf 66528037642341)) (lf 3178841))) (node (node (node (lf 598023) (lf 14362001413) (lf 598023) (lf 598023)) (node (lf 8707655931444491223180) (lf 15033172052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981902380672499858) (lf 9371954907919625748556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367919390896) (lf 96767089967126) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436088337) (lf 1144009971924451374) (lf 5436088337) (lf 5436088337)) (node (lf 16443154597) (lf 8855355984270085161004) (lf 16443154597) (lf 16443154597)) (node (lf 136904298930377) (lf 9371972933313251541088) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 108864402407486) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 131950321729620) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 8855419035764380090414) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 1022431475360464928) (lf 123709890896033) (lf 123709890896033)) (lf 3326245)) (node (node (lf 125905692598437) (lf 11543412780) (lf 125905692598437) (lf 125905692598437)) (node (lf 121510062301381) (lf 139646433132598) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 1022435875957178438) (lf 811051) (lf 811051)) (lf 3514795))) (node (node (node (lf 1253521) (lf 16643981319) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 131956025983066) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641470487) (lf 1117010363385823316) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056439) (lf 104464342564896) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 1144013269854748679) (lf 1812127763) (lf 1812127763)) (node (lf 136351522816152) (lf 8265123224305089069100) (lf 136351522816152) (lf 136351522816152)) (node (lf 122610379350227) (lf 1022408384273760268) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227907) (lf 936857581124190278) (lf 3227907) (lf 3227907))) (node (node (lf 14832378011) (lf 1117010364392734806) (lf 14832378011) (lf 14832378011)) (node (lf 15503794375) (lf 8043618184630142189620) (lf 15503794375) (lf 15503794375)) (node (lf 1859747) (lf 1022439172210409508) (lf 1859747) (lf 1859747)) (lf 3391803)) (node (node (lf 1035920284480454790) (lf 125356003328046) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040730823) (lf 1144046255204073526) (lf 16040730823) (lf 16040730823)) (node (lf 1663147) (lf 15235481688) (lf 1663147) (lf 1663147)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 14630469686) (lf 3154468875) (lf 3154468875)) (node (lf 12396716473473078722576) (lf 8855446063959214129210) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584211047) (lf 114358605185036) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 1035922481221517356) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 8043564137036567134252) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 1144050653250650196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 107763280150566) (lf 8523800631) (lf 8523800631))) (node (node (lf 810731505810817156) (lf 1008908580172857402) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094074925) (lf 837765192095285294) (lf 4094074925) (lf 4094074925)) (node (lf 1576329145255452758) (lf 1022408384810631188) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3326223)) (node (node (lf 1297089471455625232) (lf 1080987064931844192) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270279) (lf 8486484157588052852788) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 124806381764656) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490125))) (node (node (node (lf 1351813) (lf 12080021511) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 139650460008506) (lf 33538124849165) (lf 33538124849165)) (node (lf 8855446076609772716176) (lf 8412679180088710447180) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 118756785979406) (lf 1974385) (lf 1974385))) (node (node (lf 1215980696489771014) (lf 963865986695086126) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 837768498751226002) (lf 1144008871808253996) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426865689) (lf 8855446081551400173658) (lf 66526426865689) (lf 66526426865689)) (node (lf 206716307046488) (lf 11812012080) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5972893717) (lf 1117004866700378188) (lf 5972893717) (lf 5972893717)) (node (lf 12752126112) (lf 9371864819434403758126) (lf 12752126112) (lf 12752126112)) (node (lf 53332287299617) (lf 15234940950) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)) (node (node (lf 55528894275619) (lf 1144040758115811430) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698504387) (lf 1026922976333217846) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738601) (lf 972881979761164350) (lf 66527500738601) (lf 66527500738601)) (lf 3342681))) (node (node (node (lf 335897) (lf 14630821978) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 16643981396) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 9371972922318135263308) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 108861718052886) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 98964972666932) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 981879282807242796) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570648) (lf 9372026976508780085344) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1720444884563640382) (lf 118760007204926) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1270064574753816586) (lf 139646903238740) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 125907840311491) (lf 8855446057362144362542) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764448) (lf 1022439171941974048) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457325)) (node (node (lf 8412526037914533249156) (lf 125355869110316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323533) (lf 1117010363385823286) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941731) (lf 15235334214) (lf 1941731) (lf 1941731)) (lf 3457381))) (node (node (node (lf 1646761) (lf 17046683655) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651750) (lf 126458870415456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426780905495) (lf 1080983764853276756) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056419) (lf 122056528871456) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 8926167094) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487963) (lf 8486511174787770613804) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245066907) (lf 1022431474018287628) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 14765572166) (lf 3383707) (lf 3383707))) (node (node (lf 10805747853) (lf 1008926172358901850) (lf 10805747853) (lf 10805747853)) (node (lf 127008023044291) (lf 918833285667848244) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 1022413883576811558) (lf 57731139018789) (lf 57731139018789)) (lf 3522875)) (node (node (lf 2751782949) (lf 139649654702126) (lf 2751782949) (lf 2751782949)) (node (lf 16040730767) (lf 8412634134196832010298) (lf 16040730767) (lf 16040730767)) (node (lf 925805) (lf 1859804) (lf 925805) (lf 925805)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16223efc7ff0fbd410e28c8fd88e2f010c40b8717017d41063a1819ca07f18942cd470590161c1403147478f4e065c3c18746a06f107c81b80628e9f018c3a781c4a07b1b3c81dc7dd10262082744c147010138263db872d902e1cb26f0c4d90101039e0a880e69007207c401866a8e0f1c1c0314dd3832e23a647487308997132c08b8d918f721c8e40c872295672acc18d8aca89970e442654d7d80c602a4651c6770e052dee3a0819e955f03c4093470f829204ba0b1c1630e1d249e21e80808ee3204c3b848059026201433547bb90161eea491c73d121f205c38b48ed832e1eec474c80b0e8122863f4877a8cef206438740e781ce02022f4c8e9124617a432a86530cee00fc0208e091afa15fc6e9467f863a0c6c442467781d619dc10a903b0d8e19fc2f486cb01023de401080510b4e0bb41518337155e2dec49389c311da243c45081c306360c9c7444b7b9c1236442cc8de091d3248c33f85e90cde40ec47486550ca616242c5821501d601040408021155f085417682a303b523a649185e911d2085432a49238cee17a43378653074a1b12474c9230d9636ec15388e8924740ec2fa85e90d9619646dd88e901ca0964176892319462dea491c31b155d23a617688e91ec6248418d88e691d3248c18d88e8955f23a4473831d010240c455780b504b140ee33b866f02aa1b12651c31f158d260e28c8ca29303260c4c080808e9f1d3c38147078e0e045c3fa8726a06f40dc38250398f7640de40587a28ea3202c3a849b5936626d4040503581c20202819c155010140c615382a5010140be7ef8f22a05b403428385f908aa114c114902b844a00c2814c2bd05760eda813c6c70d5a18cc3755025864e1f52187c30f0dd51ed640987b4a047055410a902181d602023bfc7850efd407e14a8282a03b1dcc3f4c7ff0fd13e761938f9ca0370e042d2482990521dd436f8663060540663e88542a02f3d6440d5015888e145c277501382da3fc2808c16d1ea1403e34d86250db940362f786830a0d402e1dd85f89f6f1f0c7db50098c7a17e2803c425081540161d883e49f7b104c3294f1b8d963c6418a8f1b05760af47de500382ba1cf439bc8170e6d40063a18f8f9f1e018a78cc6cb0bee08bc1188f189fff1844329430f8cfa0c3a7fec6210db93fee31886588fe71fcc2ed4ff98c5a1ba27fbc61307763f4a7ddc6af0dd12076365868705760af47dd85088df71bec40e4ff58c163e9237fc6ff1fe7206c3674ff18d9608b419683129fdf08b42fc4fed8f861f047db4feb884615727f4c6cb045a0ccc31d830f0cfa1bc27d1c6191f453f9e1138fa3817209623e0cfa30f813f9641587c09f6f13cc27885d11f6d3d4e365817107823d4c365823102e20c527f1c62d0ddd3f863178f7e8fab1a7c37047c3905220b437f86fb10361f0c7f046fd8dfa1f527f0c4f31fbf172c3664fdd820604d27edc6210d3e1b72793c60d1e4d120e25684829fb3183426fcfc70db9136e26d807d09bd3f5e30686d2894f182c7e744a1894e19ec2504fd58c521a7c19586de9fa718bc2fc4fd1877a0ee40184fcf8d9a3ea47e6c69b0c4a1b7a2cfc56b0b3d3f2e2b9863507021ac42d64fc987623eb27e3cfa90da53f16105858a9f8715cc2bb81f48fdb1bfc3f685da9f83176c40d882b0fd91f2637e87c89f7f207c3e14fbd87823eee1df8030876f0edc1d980309f7316bc2ce47e78fce20ba7dbc6610db93ed62ba857700613ece411879d8ffe1e727d8c6491f5f207440f87f89f5b18647bf4fab8c421b7a7d4cf9710513e9e36f8fa590523e8e37f8fa190361b323f3c8130fcd1fbe3f785da9f3f02e412d4f9d85620c0a7cdc21d05620c227ccc7c11f2f20ac40d4f958ffe1d8a7c9c1f30c6e07da7c8c0fb023d3e3e3fa87069f1b00fc10581af03bd3e2e09e80f3022a06647c4c72302c7206439f416182c6002c0b04f87819e065207fc10101fe1a227c2c2b5061d123633e8687093d1216242848d0d113e0e01e814d01013e067bf85f90d9205ca7bfc6cb044e17e27bec635076217e27bdc03b04a20f7c05d4f79809e083c0404f77844618647bac3b50bf13dce19b8e729ee315cc36386ad0d113dbe0bf82da9edb0ce419e8eae8e9f20643a74f6984163da2000c00d0002071430481c89ed70ce474d4f69809e06bc0fb4005801e0014000806306de1c043c7c8170f1d3d9e36386a71ec910ce21980809ecb18ec19886ea9ec70bcc17a80809ec33d8436a881b0dfe1dd440083030bae19aa7b0c5c90b9a19ac181880510261de27afc07709b93d7622184ad09013d6e31e84109eb320ac3ba4f5785621a7c1848f350dbd3d5679f85409ea71a1c2844f179e2e14227a8c6cb044e0c4a798c5690c123cc27a7c2b505b53d3625685409e9715c42c44f498e62202c38d4f478d920ed42834f298d923ca27a2c6dd1e8717442774f4187461b1279fcf1f0f9d3cf61af80309e771b24226852d0776140279cc6c9089a14b41dd85089e6f183418f86ce9e6b20b43bbc81f0eed3cce15783029e63070c2c24f2f8d960c3a796c7c10f861bfc37d881b105a3cae36685c70db93ca61dd844d0a113c9e31482190dbe176c41687ef903e1fba792c60b0d9d3c8e22284ee9e430d241cd868b06cd3c7e41588289e3b18343664f1b8a0e1a1c18a4f198a0e3c5e22984550061) (ReplayFast.packedGroup 6 0x10c05f41ed808e07b20e6c037039907be02381ee822f00d408b437180920dc21b9c04906e50dbe024836e86eb01241ba459d8ad616723d5c81f0f551f5e40f87da8e1720ac385434790560d1a384c82b0e111ece41587e28f4b20ac3d940138fea004a3c5c7f50f151d4e3fa87528e271fd4389471d8fea1c723cac7f50f491e4e3fa87948def202c37b475990161d62398c80b0e611c9640587248f0b202c3c947618f0a1d823d8c7d70f611e7e3eb879e8fbb1ffc3f947cd8ffe1ff23e5c81310211dae409876a8f5b204c3d6478d90261f723c1c7830f191efe3c187be8f4f1e0c3d347998f061e623c4c7cd0fd51e063e687808ecf1f343b3475b8f9a1d6a3aac7cd0ea91bd640c86f48f0f20643c4473990321ce2379c8170de51d2e40b87ca8cd720243354749900e19aa385c8010cd5176e3f885da868f1e1c1a341ad8e9606b2384c7490359018e38580628e071c2403147018e06018a37cc70100c5004e37c80128def1bdc00946f58dea004a847c3570c0e0f34052825b037616127dcc61f0ad63ee22c1c5690b0516162b485849d0b15d4742470f809a1c3a83cc6c720f1413e363904ea09715cc8254925884a2492473c61111cd3f9e30c8fe69fc71b1c7f14ff98d8e3fe27ddc6c71f753e4e0278f929f8b15c47e24f91807a3e427eec04d1fb93e163658f849ef703947bd4f658d8e3d920f9c04f03e507d602781f483ef013c0fb41fb809e07ea1c1c05107051bb636386ec8dd71b1c37546ef8d8e1bba374c6c70dd11bc636386f083f3013c0fc41dd807e0772282c6c90a09140e3648502862f1b2c18b45098d921422280c6c90a01141e3648506837315dc0dc434f8aea0d3a2d6c5730b5904c60268130826b013409a4133809a04ca061c04b018502ee01d80ba823f00f408f412f809a04ba2c5c5710b15163e2b8858e8b5715cc2d545a98ae616a22d3c5730b4d16962b985a483b700fc0ed41e3807e078a0efc03f03bd078601f81e086cb01041b2436380820d8a1b4c04106d10d9e020836686d701041b543118d960c42189c6cb06250c5636583148b1b15c42c645918ae21642475c03f11d542363079044a0c3184c830500d8d9240327e1c04f1f853c860208f209c2308f411c8e108de71bcc009409d8186027404f85f8a117018c08a87230e05422675586451d4511462f88231045e1a24227c44f08a200c2843ce751d9214fc76544cb827e00e426550858322062c04a80baa10718942ce507b8ce219e436250778096013c14050738d161b1282ec6090386090280dc6ab0c5e3d062b9901a9deb38dc1328e9a9d3f3a7c77a45898d163d042c44e8f9bc21592742c39f07460d3a6f0c4d71bc1249631783b1081923ae035802103bd239e31784250cb11d7682382ed0eb922861948325122922164438883064a2222434c56b0c4e1a8c8464763913e221c44188890ad6189c35181eb043a22823aec5e910d2010482290870eba41e43b188b111ce236c47a86050eeb08743bd47638bd21d7483c8869210e010482287750c1a1d8c4638921136620a610c877b865242223b1c5e910d2421c3ae877520f2070c3b1877b116e2354193907a8ef71dec41447638bd221a4843875d0eea22d42f4907910521d8c47d4829807e070c7474775808241143ba905d11391dd683c88690076019400c803f00e618143ba81f320de221444188b711aa23241518257064e189410b8828910b21a4841877b864a0cac4964775807600fc847907910d2420c8458763865224523aec869210e019400c8073064622140f9906f0eba22c446d88eb043a0ac43b183028ebb0194039801910d2421c44281f320de0c8c0209045210a1d744638921134e0864799876383d6189c3bd87ff0ec618bc83b826a8ebb21a48438885210a0ab4191875d20e622da3aec869210e221484281c300321834032807303e60c8c10c89251e661dd4415862f0eb924960e1906f007e3a14492508fa0ca220a846c1eb0b39422e01d803f20ca2222843c03b007e419433f88db063e2222442c869110a421c46c50898c5220a2843c3230082411447d8909116a0abc79981c30eea20ac82f5073843641cc1814885807600fc842906511094216191908390d200ec01f9065008241144418889113a3ccc839c6050dfd21a68398868a1031d843c2907f904e3cda83dc03f1d1d21a601f803b20f621044348837063e20f2434c041208a21a4039801900ca00fc01d907b03e641bc41b883d038641fa7f9c6051fe541fe01f883910d607ac741507d8c0a1b3a837c57320dd41ee151822704ad41e6353904e8ebb1d7412090778512195283ac76d0ebf1ffc3af5073807a00fc3468f4ea0e31cdc0ae4f33843a3cca837c6a9209541b60e18e8ca0d718bc21686589f2f18ac32a48298d9e3e5c41450698a3a1b72776c03d0076005c00a8191030e13ec0b946ff8dfe1dd2265c45f0995121e24386889d3f3a7c2cc8eeca0cf08741928302a0cb0a8c12e5063807a00fc7a75061807600fc14b822304ad3a160f58e84a0bf1da4165505d85464172450c59d11420c0a82ec03f0076097282dcf950ef541662938562a0af15fc703505583fe362a651cca300c5414e0318ca3015d41462128652a09f18b4375504d8c5e10b4329504b8c56169a824c6ab099e1b12823c631053a1952822c5710d16)) (q (ReplayFast.packedGroup 6 0xf9a3a3c0d70e8e10728fcc2bb045e0c528fbc3870686045c8ec8358a3eb185c2c551f38f4610728f8c147041e0bda8f7c72d024947b60678033008a03c438351eb8bca17dc1f551e985aa047a8f3c68f0b21103e3cc87348813102420751e58c661bc28f1c53f1e19478603d84e2a3bf03ac21f4f0f80ee138a40fc81f1e1d47761ee843ea3b7143c8854af38bba17ac1f54ae795ce12e425a8adc95cf2b9c2568af2a2cb18648b251d98f061caa8ebc15309c51c5e04587169f6317fc7d851d59d7a14f475b43df8bc617dc12a43d387a60f7c2fc51d3827e03c42398128a3a30ec41f551cf891613728d6c0db235947360848688a37f03c48df51cb8aa613728e4c42309b9471e10581f28017045400580a8a38b1d4438880a8a3870f5c1b151c181e6045a8dfc7f50e5e46f639181168eab002c05547298eaa1ca28dcc0852371463e08a918f024d46e605f91b90e3146ee07b815f024e1cc439d51b98cee02aa8dbc7370e19197e32f8667236b1b7c79a8302a36708440ef4fb19f621b328d8cfd123191f0e28c87c2a35f04e48d080f70e361cc409351ad812602ea8d5c3b10a22439a8d4c7cb0d75469e28e90fc89031a5c25a8517090146962e386dea3470ac47b051a1811602fa758c395071e3ac2723c035007200dc723519f872a37a22e2c7030f1217123f9d0bd0da11f9e34d8fcd0fce1fca40cc39b103146763e5882ea33706a40e25199849a07724c1ccb5130632a2577c6050c1a2bba8cbc69f22ad46562218462a32705140995191822a463e391872e99973d04665518d8c6a17e28c5c76b0599462637e8542a30f081c7c75185865e0c44189867d0bda1baa8c1c60722c146063898726a2ff0eac1e6511b8666446a65cd17f18ea12e465c517f896a12b464d517d820604c27a1c6611e8545ee419882522f31b8c2e386cca2ef12ac36251758d26455a7a0c6350d623d028b9c1c30b0545c61568804a2df15a4402516d86363cca8b5c6290dc545a634a8804a2cf088c12c5165844617e289dc60b22752c16302860d1609458e22284f0a2c30d5c2c2515f83b20b6a8aec2b508a23e128adc6390ddd45667e885f8a2af1b347d486e0a2ab114418a5153888a43f288ec6ed0dde19f488e515188460ec4878c63521e1453e3478f4aa1e71a2c879514d8baa13ba8a5c6a70dd945260498030a22318ec88851478d5216b28a2c32d2261450e1969141852a0cfa7dbc2ad226d3cb67968fb6a27f050c097513d83b2162a89dc60d15ad407680e82e4a2731a7c87051378ad61a8c4025135856a0c423e1c7c30dc144ce1188312a26308b47c2512f81721864111829504b144b62e486cca2571c2c40d5001a0020652894c07f00f61392893c1eb1d35449631c86ea8907110c24151238bee0962890c149026507e610781f8a23f19b433a86eb223b17b4797511b8c7608b418751198b9e1b7288bc077087d44561dd8500a2270514097511186621bc2887c1d90c2e1642886d0991f322042885c3b521cd44260b69104a20f089c7975105876a143c2835103856a1a22880c7cb0d7943fe0ab8ff0a1fb1a4c87250fb8c0a1b3287cc2271f0943de0e78254a1c31114870503f876a40fa87ac4230a161582879c6a91f8943c61c08406a1df1a7425690e30a8543b61a68362a1d71ab431986e8a1d30cb43b350e78c3202e41f550e59e5a13bc2e585d10d9a3ea436e50e1a14a3cb4277882d21c1438e3e887cf0df63c7c7954f459e3e3d12870c5d10db91e961ab844308c21ea43d290d789020db42d24fc58b4a16ac2ee86371f8a435c0f950df89561ae286ec6370b49436e0b68f1aa1b31ec441250d7835e162a86ac44709623d5a869c6330d5a1692868c4d70d89433e41286cca19b3efc27750cb834a158a864c09d0815431e3d9880ca18b06942b250c38c2a0d847a550c18f9219aa7abc3571ead42fe04d80c2a17b1bec40750bb894642e608190b7828e04ba85ac5b10d7542ce1138314a03312b48529018a1630a0c142822b03ed1d9e1168f2e89e742ac27942918e061d9c14850af8b622abe3038aae9eaf3d5c40850ad905a3efc40850ab9f321b52854c5110ac9429e28783e4a14b3efc37d902ea147110c23046f58dea1c6214dc4230762101a14cc29b05320202850c331213f18ec377509d8b02118484dc7b10fc1426630586cca12f1abc7b2509587763e7a849c60b0f82420a848c4b90a81420e2239065875613ba829c36d0b3540fe2858500a05b18e429586e89f3f14342804f9b8d5e14cc40b4f7385420a7c0404f5788c21eb43e24f17820604ba77ec4b90d712abe1ab8580910b12d435c482b8d4e205a204c5eb0811207e75385991df920661a48382902f18e4374481389621ae2408c3ab1e451d8e4428762901700cc82948098d9240b204ec04b0139201e3648f168b1315c42c4430f8d8e0c3a400c5ff1f491ffe1938f568ffb15ac84147f5808a2aba3f9c56b207d1fc6309906481cf085407347eb8c323e7a3f1c3251f351f6e19c8f728b0315a42c04115806a04522cdc56b0b35072e01b81ca838f00dc0e341c9806e07220e2c03703890d6e01c835a86b300e41ac435d80720d72056c033015902a601980a8815700cc05540af806602ba094c0450251049e0228126825701140954125808a049208cc0350231030602180c0817f) (ReplayFast.packedGroup 6 0xd241cd8362a59b0e8c26e52cb81a60f1c05552c9810e02aa95ec13d25794b1e35785330dd94b161c4836e9ba704e46e98126a373031c8dc52c3810a031c05f52c18c1e195295fc7230e7e06520cfc73f033d4af6078929a91030d0c23d836e90fb220443e8080a5770e942ac84e2a573005400e808085af0b5c1688688801719dc00552b7808a400216cc2d103bd0b4e08f82d305b21a2295ac42f1bc14ace31a85a6a563108c26d4099827a470204bc097013217e292cc20b24b14abe3a081948e0f00d438352ad806a04fc1ca8706a5570d0c2cc8370a2fb05248be43ff87e60ffc2fc4787870e0d0c1b783590f0e1e42949c63d25254aa61a6836884f3183c826427384e609e42fc52a788e6049a0f6c75b03d94a96017802b06ce01f408f52a3805e077a950c13901ee374c0924d91822e3644262529f82061c3a7afc0791ebd07260ff81a9039146fe09b91be80071e4c7c7800306dd4a7606a8b7aa537065c7c48116a3870e848e1529988e634f2941cdf30a76380a8d7c09b1f69373e06491ae992f03246884c8d9a3a04fc6ac4c678b663232631c13701e204925d8c5731762325c1ab8c6718c316bc6314bb18b6e16c4630835719292eb65d68bb10b662eba6e5cdcb1b9e0e3c6f45055a50641546bc52978592466a692c141027a349294ac0db2527024c0615291807e00ec12d528f819e4a3604380a8a51715c42bb91b2a513053c272528781b2032c688528585922e3a941c2070406359a6e5c3970726372a3a7c1a90e9d4a0609f8ca2a4ff033c06b8cfe80171c8c005527d87c20da293dc5e70bde101a93cc2d524dd49de6f4853f1be5342e02380431a1535fe6bf8d9f0402362a6bfc209040635fa89ec39f2279132e07984ca992f15c42b98c9b192332442d78c96a4eb049c70484c4a4e7033c04380a924e3058c0cb526f8ae215dc68c526da4da334c2db8cd8a4db16c42d98cd4a4d73d643b44d538afe354a934c139024d31ce2b8857318e616c463852678cf21a0c25283f5094549866f2853f1bdd427630383572139495e6e8845f1bed477628b844709e11e262b8857506cd1c0e3c48702a27b15cc2ba848b07053e466fb8deb0a7e35927bcc3d71e530e841b24e43874203941ec843e9be303948ee4d3b9f1a09fa68cc21303bd30366ed8df108e634ea4a9c16b02ce00c241ac6210d261b7a395c68f2279168e28e8519181d1686606851b1829001e02280071c510de630b8f4a82330524249813080af05242498055873e1382003c5a3009238ec1bc80071c723c844ca868f24ad001e68c8e2706f2012471d85a1092638fc24c8e4308ce011c718845f106a001c02a89530af23e34717857f1c89015629d85391c5a38f40a280e91ef1001e22f8e4308ce0024003805500ae0b0408c87270e561e2c3df8359098a0f0c29b853b1c8238b428981771e5134662d182d91f2126561a4836686f3012471d85a1092638fc24c8e4308ce168c0238e3106f20e741cd8f691c8a38f471c8e2f0a7215fc4a9845f1c4e39047c881810d1e158c4ca49538012015402b84c506ba1e2c3de45a18b4201f409945a19a3238fc72281350b46012471d802d01f60e0c71385a124ae1a3c1b38e3908be254c2bf82d71c5d495e02391f11c6116860248e3b008e38c42d0866d0d1a3c8434592571c7238bc22f857f12a534660248e3b0b4605241cf86c309c1168e0238e31009238ec68c8d1724c20524249839f026200b48fe85a3070549968fe812ea4c3011c71880491c76346468b9261092e127434491fd036e49940fb807b025d499602483811c7506760ce873f24c71c8c08a5261808e38c40248e3b24c2168c92d8d171a32011c718814723e204c415c81070d1149860238e31028e04c4015925f841e07da92ec0fb028604c292dc5a30d893e460a18f90a4b306bc0ed4481888e120292bcf8d0b4d495615d822f1e5d494e30a835f0b21494630c825aa49f05c489952358d4e48d2926c0e901d60cfa925c0e301d60fa278dc16d0a1e3c6a924c0dd217d2076343881ca48f17dc1178231100d49161978fe2a4870cf432d458186ae1602920c2a30ca948fe34f86dea1e30ec421290f0a47b0ed428041e38426078a91dc6b122b948e62d891a8a46f1a7422390e48cbb40c432dc65d0bba196a78cc611086a194a27bc68709ee13fc78c8316a46b0cbc3755053a0a6101a919c697096a48c636690bd0d7148be15686a50e15433e3e485ff219d48b60a38132a4571ecc40d522990461f34323514b865e452a40ec50907822072913c44d093d48961c086b1093d41a634e906896f71c145bd52238c2e0962910c5b70d71487e2db86ba9efb15cc7be47658a4240fa147c0d1051e02a433b8764a43b481c35c521b8dbe174c18152198ed61f2c40282cd08b61af23fdc6bb0f961fea90bc6b10b49485631586529f7718b47dd519da33a1b7a909c52b21d543b687683630692127a908c7df0f8d16062c083c90f3f1e7c3f0520f855a1c2a3e9c7d30a81483610d8302a00b108c802520b83b2185c12a47d78fae1fe28d4d1a9105d48262db8580a40f1f5c407520584ba09640e782290061480e18d86cea4031134882513d8c2e44f28aec6cb22b947268e48362a3ff051c36186c1026247f608381050d1145961d8863d22c947ee1b7871f8f321c7a1f7c3ef0bc6))) (q (q (ReplayFast.packedGroup 6 0x1ae29e3c1bb22c14f16237880486b715fc1ad4189807600f40c453c3872e2dea9e0c2b506294efe1a88f4aa77b2c1c2d78b08a7771aa42d253a386ae4e8a9cfc55d031612ac9cf46b98d4a3d8222cc6b908b248229dcc04f00a216b28d1c69923454ede9d888210da14ec634c93b0a76b182c9d9c3ab07954ec615692188b3b187c2d986950b394ebe20c80cf0c9617441e553778a1a05b49bb53ad9246065a938c087019e49c28c8d19102494eae0798114833b03cc09e819ca75300d401c8464a74f16cc34a86ba8b1b18542c646a18ad61a829d2c3bb0a46141284dd09b0b094e8e232917f021e4e8605281868c830d5c2b483ab0c021f7c3ce87dd155e19041e4539f821e118a861c68f21851e7e3cf917ea73b11843d8866aa7371134344539986be3d2a805c63d20154e5e1ab9208a72b0d44087846490271a5c40946a18d4220120eac51101724a440ea53938ad61a549ac53918c661ab42d3538f8962118a9bec3a306c54a460d0811d26f9075630c85ed15e6494494881d508654e362f185f704b50f9e1f7839b07cd4e2e01f803b04a54e2605b80b30185457e347915e9eeb18447ba51718d3245c29c3d2cf0b194e16358904aa707038c05d538182f2096a9bfc17905aa094a9bec51101720642863c1eb218d4dee1168312a6f3491c40e8314a6ef140c28286870bee0c5279ec68f1e794dd633d8508a6e715ac35181eb0edd3a761ab8e9d26e311141d584f48faf17f42db92090fae1922860c70b0fb13a76908858485bb11142b4835705b939762ee834b8bd60f92171c34b06d10b761d58e5d1d3a13d417182dd21814dbe3118648a6db1aa42d3536b8322038c8424f3d8c2a3d2c79e858a83a7074c018536986960d8a9b3c68b21e6162c2c7839b069218541b153658d2e12c435e47f7829e047a1bfc05106fe00c23d9c7b30fed4d8e31e827ea19317b42f885f72191414e2d99052a6c316cc670535f888a13d29aec48d0e1e12a29adc1db0b15431e34a861f0b66167486386baa6b311144015357a48e207418b4f3d83a63cf2866d069088e1474866882ca6ab0a8c98b5353843a0ac40f5877385ca09ac7ca8772a1ef089487b5351864e286a9a7c5d30dbd4d36349869f17a94d2e3028582a6930efc4a985030a0a11541e08030877f114c1df8500a68f0ed405c861907d910de15a90b2886710dc21953458c26089c12a51a98b6e46a441a53438b6221a29a0c2230c2617e28d5c42323554cfe2db91b09fc3184c1dd8fe08ecb11343b251b38c3249448d9825889e70eac27947fb867e0a243fd8648a40f18242db91b1240e45ca99ec31f04320a2c79b8827a0ba1d863b088269f8f3f1c36f49278876249a80ec6a303d6407499c533ba406405c8b653398b5e21a2906c2af06324832633c5b718cd46c634c86baa2ab15cc8d845f38d964552051c5f301454cae2ff932a898f04fc26342d3829a0b4a001c04900054a6e09e929aa3930e748e451ff8ae647fa228c6cb08a1374e07b8dd289bf1a4c26f45a38272065a2d0c5a30b4147b609c91ec8cbf173c32f50198a2e40627c5c0351f154cb6158932ca47f188491f530f87424c3a99bc0cd23414cd606680bea5570e4c95552a782764a9a94bc1ff252d4cce09c9272a1a31aa486850f58a4643d285ac69521690d1e2b68346835b15bc0d647098ade1c22998c3a309c14aee0a992ba85b3084c16c519b83fe466a904c5fd241147a60a691e8a42b183c90a51998422466289dc5ff22752c162ff8b048ffb1a6c3fe47f5826e1fd2949c0db2525001e0218006932b0e6c4ca532f87461e228f2c6ad23c9443e347910e8bd317842f4532d84360c9c18140a38216028c0b9532b9f4a48fa985c2b9261540a61db902902ca0c526c8c13f1b2140ae05c8571076a20241f685f902ce05ac1af902aa653055c40452538efe209c368411b8d1e07643f592530452089401882b902360b6a993d3270c1a2b82993c5ff19120a8c30588e7186146d62e385cd236940ce10a9032a64b0d9401480baa64708440ed476f90061dbc1725321874a138298fc04502761c128a7c1db229e077298ec68b0b154c6e2f1840ca63318f420553178c26195a98ac0df217d4c4e2f685f708214c462ee85ed04a94c3e02080e507b202040118364a61b1aac25452ef81ca4bba985c2b70061471e0d791c6a61318bc1d886110bf14c1e0b78030a60b182c1d583c8a6071abc82751038d96440a980d0b31efe4bfe0b481651f694bf630883b1124a09ce13980df01394bee25c86bd0cc2118297ccfaf0c954b56363863b0dd219e42fc4f0fa34203dc96a428580f23c3a13ec2850bda09f23f6c56b0c3e1fb21f3c3e707d618544ca52f7889a14bc28052f58bfe480a979c21d0ffd22061c78880a5e30d8c967834b080d4bbe1ec80baa5db0f641b151cda5660e0a085c10b2399021604280c70155092e12585f8a5d70d0c96252e980720e3c7c74717832e1c5c39e5271a4e202aa973c39f01014ade01980d702724ada972c6c10d8603fa971c79900c54b8638880ab25bf0f0c1b14ca3810e034c65192caa5bb0f1c3a3425d8aaa054c272425384a6179412e52db8f1e0dba094c12925b3103c1b952d78e661e4c1b752d59e920492263c4c7237a1ee2969c1f71f261692968c34306dd0de60ed837903bd4afe95f8114a59f) (ReplayFast.packedGroup 6 0x14c47f14b798d6a4fa45bc4e6da8061ffa6e2c44d0a5a489479c4cd9960633642268ad30a5a48f266cd09910363c7c7ac86df0ba6511a1efc6312682088c1ef8aff9ed209fa3bbcb0315fe129c3648b031136226457f8ad30c4a3f34882882d02ae05ac0b387770ffe1f8c7da8217154218c47ba4999a8521a64963897d1332143c66c8c5319564264221912a99b333642ff85b30d9a20846e0c7cb2361369e111920a99b331546568cd5a83a42624ccc6b509b63b6c2588cad195616cc77046698d2626647e78b73063646d2331c6690556198c15882af16e633549f48bed1d820c7455c8cd917d646a441a8be7105e185c3d6939499b30ac476082ff1cda0c7455c944b02ee3b8a66ac2b117b31ad45bcc4db28722f624cccfcf1332182c5e34999920e24147e68831105a1f7c37d9425157202e408d87f117ce06ec2d8934a923b247451a497d8d6a136c2b58dbf096232aa48ecdc516f21a6448e946b133225f42228f6128be0c6c4d18bab12fe2c0a4bec99916f2330c4be8cbf175318849954999923a51ac6e28b790d323354222866b100a1f24410902f0a2a3f8c4cc8ba899ab2de457b93ff182b184c1518be18c5a19525bcc91d177a2f842228907120a3714771946b0a262ae4760831b16e6046c5f390fb104220148b4869317d2409c5f6491d982a0ac41568b79123a1b3440d8f1f19aa519c60f923f1841335660a82b1181e4c0c48f4c0f8d6a136ca1c8c0e982b30545de82af16e6241c48286631dc63b04289831d05fe2ae47368fdf023605dc4078be72896487c5f54c15982a0ac45f04c1b831a055c3ff4ac5a04a4fdc41785cf100925fea2f8805134a208487d909919ae046c62b497d923e1a6460a8cc328d62bdc4be8b9d0636486c6d393b092fb184c151897d0d9a208c40d87df0f3a3c7c36f85d10c522d448978223188e482c8478cbc92fb25f44bf860b0c0a4f8c623491f85620ab461085a116f224747e78f411839247648e891f0c1618143068bfd1836046c5624ba9888a3d8418d8ba90bfe1b34410916928ca2e9a4ccc44528d633542ff86cd104220148b485691b8251942898cd315fe26644cd811a99ab11145808cd5104245a4a328cd899ab26744cf90fb2132335408d8c54a7ff519c34c8c15197e17fca348b9d0636480c6d393fea8d332fc2ff86cd104251a44028443258e328222cc5b708b151a66e094690a2551ae10d831d284a405c181521d8b6e4874904546992fa25fc2b48da7197a0c7408d8af6a8cf0ac460f85ff0d9a20843e59365258e303aa32d1e50c661ab428a90d727c13cd679a8308a44b1ac41c0922528c74a7c25454618ba60c222cec1eb0b39517e4018805105a20848d2545d8f964d92a2dcf3728b31eac40d54578d263ff2a2ac62120d1514e15188e6a7ef1b7441793f710594f3622193cca77f1c2c3d493bea4d70abc10d81c3060e49ac1674ffb853a3fea9e3c607278d514628a86e0a89f20143e284eea89b16dc2b48693106220bc3ef87cb08b220123ebc35705161f5a86acb5b167243545a7544b85460cfaa24c29d04f904ae474812aa88f500c18454459e7605dc79c54438a1e3ceaa20c5ed04b148f6287923ca87f183c7a5543d8d4220baa1dc8210f5a118a8d2d1a50d9950e62588edea86f0d7c1a75435897e1af21e0c16b07821422a19c61304b150c681582a3285f17b47d145a18b4230823bdc31d043618343bd542d8a3a2992a15c2af043a0c1a86bc6970962110c3da90d6a85314c48f254278a1e4d1aa12c31d1fad3cce18d8f32a12732b48498c54a8470abc8959202a8433e648b1541fa6ca4e9c655541d8d422082a0dc18b032202540b948e5960a1b3240ec8e5170a2eac40e94198c165032a0bc16d21655056111900a98a33e341404583987a314462a84b10b053eee2978fbaa8271abc344541195a62c0c305917483a7162c0e9540f8742101aa06c51522ad502e2fb8506a81305b479c5407807e00f416d54058a621bb2a01c1571e71500633e86f0a7ff4ec441053fd8d6217ca9f2d3e510214fee1b583a10ca54fe6523835714f9394e7298f0b08be3bca2cfc1eb0b3d4fde40293f39f7e45329c9c51d21c116862d093f2a4a718a436f521b8ef220bc90d465f9f9a4e4c41645d78bae197a799d2531e653fbe3188feea7eb3b2c762845f1c994fce60a915318414d063189340a7e30e8c27253ef817206329f6c611008200ec9ef53eb82da44d29f4c6af0a5e1bb29f3c531102d4f9628a90eaa43348644104aed89622bb29f1c11b19794746308842523a14f862998a64a7bf10941d883e8a7bb0a5c1118fa2a1cf10941d890e6a6030ad411393010fd6073c81453db87420daa907c6cd21f6182c6284fdf888a3efc37d8fdf09e94646078813723210dfe1bf85a4902b0a243b3c1bb04a50cce19987668f571a6490745838b6e17f435f8815101e1f7c3d5858308c606ec08782daa7b30e8c1b553d7890a136a2c5c041007e16420e9c1d30b154f560c98186a7a71eb43e586bd0cc24efa7abc4451ead4f4622a9104a71f110c9c743eb876a0faa9e7c14d023d45a62b59168a79b12c49dfd3bf08c14e560ec91e7272a457a9e5c7ad0ad22abc1ab88050d6e11829e0c5ef0d111ae615886b888a31aac34682b508a24f029d2c50d27494f2631a85a48d43110c35046b98886)) (q (ReplayFast.packedGroup 6 0x2392187c1570eee0d3428a91e511ca208c410881b0fd21f2c7f2830f088a4d7c2ea9171162e2e9c9a18ba4861f0c3c65f433385ba05e408e819b24aa1ddc1998fe91fe219d415e851502ae05a4770834d933a2394410881b0f963f948b1830fa67e32f216ec19b0eee05b4188867d280905e60cd92550eee49143169303230a409c88d911f0a2a0c3c0ab816d03f617944cc8fdd16b63d2c1a88a7122c61f143d6846109624f8208ec19b27d644d40ab8993087204740bc913b0d9a206c7f28f3482f3066c9f58a70823b04740cd93eb226a055c4c98439056a501c0b28f8504621ddc0bc819b056a1ddc16e8f7111362f9c78e42dd88ae008c79e4179856a501c357886522b904760cd93eb226a055c4c9843902ca4954669817b02f20474097834d0336055c4c982b5228a1f5c2228fdf13ea1f9416e87a50b050b760cd82b5280e3e1411885f10bda451492a87770d5e0dfc881915d03f64aa416e89968faf32fc3eb8b50869b066c92a81571326334c0878f850bee17c42f2877723d60fb41d0835106ce0d3488186af1d493b7610a8f829d4b266447290d908c9334e7a782e903b92f9e410945d17cd2e1665f8b8516a110e60cd82b5280e44d40ab8f850be24fac3bb914524aa1b2c35a92452606409c9eb8fdd03f62d6c21c851313ea4f8453f84b103d63a9221cc5ed0bca239c21290c3054e10e402890c896b7066c3bb92452606266428a90270bda17945ad851327f6334c53884f10f8e1fa453e82dd85ba4d0c6294cd3a1aa2d425adc5ed0bca41424c9c19b1f0a17b48a287770cda1a3c82786f10a2a264c5ad47d78c462bdc65e87d7188d264e4ce8993170b188c57b8cbd051616dc7d84b5b93262d424ceccbf13275084472498385463f9a471c31f1e6e36bca2c443985d60ba481880810872196244cc6b116b51dde3bb8a84903b15a489590fa8f4b42647cc93708eef1ddc3d284e7103a144c5c28ee2903b1e9476e8777130620740cd92550d323fbc7ba8675057a3d441898231172d20763d28edd0eee1a640cd8f75103a3d444718899133a481c4c949838c221ddc9f687a50d32066c92a881d1fde3dd433a82bd06264e6411888650061207692a844509ce438428e8fef055619f415e8f75062617b4118881d0ad215ac4c1837f19a52076a2f88050656208440e4fef86223dd60ab8dc08f4b3b743bb844509ce1a640cd92551fe243a40ab816902ca19d415587a51dc2144c6fe88050f8a3cd69b88a469dc344bc5cb47a5833643a41558edd0eee3cd489787a5033643a43429255045a0a7431890771dc13cd6222920f1046208453e8a470fbe4f2a770c22d0d9618449f690291fdd3b763bb819b056a0c440ab91450d3237067ef89f5105a36fa5ecc2bd02de0c425cbc6150b164d6c9cc806b00612e1619589f496bb08ec71147a5950229f44ee920714191dde3bb8a7103364fac0b6831306223fc42f285ed0bee19d433e86871e96442496785a50556066c7a886990f4a2eac5818cdb1e6e0c7c2b592188f4b1a1c28485151e721e923bbca71033605b479c877696b718ac30785a52096471c9c3497da316208244dc89b1e79207687d8b5a8f4b19d42c582ab03363d4434c87a5103a0cac6df897d172d20765a78b5d088615ac65647a5962e0cac40e477794e2066c9f5816d1ea20c4c1888ff10bda17dc33e86870a12442428a877719ae2eac5818bd9195d1dde34c87a5170a1ddc5ad8b4f15422f662b4844328b52e165ec832b162d1e9634c8b850f4a1dde1958dbf0eee2e5ea08882f063e4ec23d2cb5b169e1e9459c4b85972e2e945c287a589621e926dfc32b24a533660b6940b062532b625893be99570a546d34ca99e964b3c7e24ca1a8061f8a60ec0a50795175e19382b10d26486c2eb93b0981f4b8c9624bfd864e0ac428085070a2a055c79a86e097d7513441a4bd98d6a136c5cb8ba7174a12c42d88edc933311142218ca08eef1ad426d85691b7e12c465443df8b6637020cdc3df1441004e009819a87bf0f7c51a8bd90eee26641588a71150211142ff86cd104244dca328a7e97b30c94158877713323f8c5389027260611145ec8a6497d3208440d88051fca45325ecc51513ea29fc14e913711ce1f148418a4696f3004c6b1819b8e8606660cc8059033526665bc899917b12f9e41087cb283e32b25eccee114ca2bb45408bc78bfe1b325bcca2113320c9c6578327064a2d845768b73a84a4264581912f18ad2bb6a2e882093334fa43bb491d90421fee3e593a68eef28841938a848cc710947ff43df87be303c1ef891d27d230843318c1d1f9a20b437d909928862ff2334c50f21cd198e6e2891c87bf24744cc86630d921ad433484db17b20f7c76f84b1195a2ea465743df87be18ac55c877687bf2f643bb82a30d6a136c6e38edf07be12c45a781f9224e32aa3bbc6b509b651ac5768ede8cd3266433186691b8a1ddc34c87fb1dc6143c5d48a8f094e31523fdccdf19b617fc30f85b3288a1fea483c5ff1f9d1dde34c87770c56241c55cc6132481241ea358cd88eef51ac2268777288a512a334c9990cc624144838bed0d2651ac55c8ec106362dcc3348beb235220d45f3882d02361bec84c8bc68cd326645f6866328d62ae4760831b16e6371c22686c90cd2512c7718be903061ac416b87f09333198c5bc89991dc3) (ReplayFast.packedGroup 6 0x10b432f4c47823a32225d3c22304a92e7e21a8c46972b17dc1404aab8d32175a32fc50d0cbd226628c9064911f2e549c28b9e8ccf0c9c41a90250a322bf2331c62f0cc5197e29185608baf0ac419391b50d9e197c33341e983d21f5c46282b1064e51ac2eb86d70d6a14340d2888f17522e9c62a8c3d0a2a4094417882d0f961bec84c81a5067e4d9455588991701223e0d2850d0d321ad444782eb05d230f428a8eed204a20bc41687cb0df64d9435e90990956159421a8935124d223e2868327111e0cdc771488f8d6a069428682b1064e51ac36b8699067e0bac1748c3d066a14547769025105e20b43e586fb26ca1af484c84ab0aca315c897888f0865315e158832728d6310c5f58b9698ab0a94151850d05ee01c40aa814d0aca10d49b54c3d987a05542af4c53880217e2626c5e30bd61952623c6111ff530f62af93210ac1307619a833e974b4d3c18441e994661f5c158832703d2175ca358aad0ee62f9c5d0489781fa1fda3b9c2a30ee5225631585a88ee7184c83541e9864e1a643eb8be7034a07a460e8c4d0ee62254151938b0cb60bac174936512ca249a44ac2b1064e51ac5d28aea912318ac78c4773901a1dcc78f9451183d07a63eb81e918791dce407880d0df63c7c84c8dbf166d07a63eb8c4d034a0ac4193946b0dae1a6419a82eb05d239dc19f944b188e0a2444b88911126225454f86bd124e18a410e84bd097e3b643b980d703d22dea626c2b1064e51ac318829d05d60ba4823865b0bca184c21d843d20ee224c0404c47864e203c40686fb1e3e42643708515183e291261ec1a505620c9ca35869915fa30f45ab8629043a36fc3ff882d02ae1bec84c8c4d0a224fba61ec2951b4e331c3028fcf1995307e28884350ac1307619382b10d322e946524be7864e2ea25f0c15717092e9e19382b10d32175c5cc8ba58886247a5cec56906ae4e725cbcacf0e5630fa5c2c62925e52dce7a089f896a3149c8a84b4f9e8228e259cd39f031a104c60e4ad38ade0acc385497f844e488a471c16d274923162868f3a8ecf208c7d887df05121d9c9a548c38fca1b7a44cd12f06691f9641682ff8df63f7c17f86d08faf047451041d38c1e1a3c0e94667a36a3f1a32fc81b0ba63d647ce44eb8c6e485a199cfa921f50476199811d065e2a1432f8333023a0cb434c83231eea111448f84eb055642ca275c4451b82438448f84eb13ba199c79389f48cbf1f5c32f811d06660cbc5428333023a0cb4197869906462ea43f247d7823a0ccc196832f0d32197c46187d7023a0ccc1978a848faf0ccc08e832d0fae05b434c83231131230e6238cc311c62d4244cc91f0886230c6df882f105a1dc437d82e5241e42640f58c3d1132314a461cf39169d1f5e0b68699023a0c8c1559417062a1f5c6df882d0df63c7484c8ad28faf23144618b392832491a0bcc01f02f1197e1998a7110c6219478d40138ada15bc0098d5a8b4314c41dd937527cd0d3637f830286671ad419984db0cbe11142d08a35056204741a6869906461f5c8d1881d063629f44bf8513150217fc3668821100a37b42588a6492ff0cdc4bf43339f360cca5afc5ff0d9a269641089999bfa20124bfc0b904a60764506465f869a29c22d0c11d06660c8c3168ab90fad0cce2d082b1069a197c4cc86b509b61a6408e832316be269419989a3195e207425886b919ae0c6c5d5811b12fe144c6f64b5f8562266434c811d0646247a2d0c65f069a16825adc445123f517c2e485cf1f4d197e08e8323069a247c542811d064629c432f8f4114fd2c5e1ab921c95ef055c3f141e583ca0b924cec66d27cd1f9666f8b5f11c631521a6c34d023a0c8c3f2899d066228d41588a810bfe2c5c3958af6962f1a6422c8a7c95ef27d499d8a0c88b317fc366881d104620843ef87cb08b12a86a17902a933b1f941a686c9023a0c8c19a8223225e26745508cdf18ae2dcc41187df272e335c2b8861720152a86540811d06462ea24cecc211752307a09ac1351fba4f42471d0991f5236fa1a6c34d0fca184c151899d17c2047419188e3195e2eac610831b0d71238e4718a34933b3eec3f2811d11360cd24c9c76b0595238e50685d78636175a44dc613208d1f9608e83230faf28d416e89dc8eef1a3c65645838a1e4fba1a6c699023a0c8c51a82b128d627743348a470c160d345328443103a1cac53e434d86460d347e78dc514fd10e63098654869b0d347dd82a30c26308419a8c5716e6088c395882304aa335c3ef93c6869b143c1da93dd25ee0cd2199cc2116060b76158946a823b0474510419b8c76407a08ec77703360474883867d0dda066c3bb811d220e19f4342904f05ba14541558699258e18e44cc8fc914e2424c187cbe9178d05e6034811e823b066c08e8439062617b43bb83110cfa1bc428a82ab061e05e434c913b0d9a0d342228be8823b066c3bb82dd061e144c0bc811d1fd23fc428a815722761b34410881b1fca458c5ce8af711c60c7c33293b0861f04740cd8333061e10e492a8313062208c433a82bd172d10e60ab8179023a1ddc1a684451fbe1f9421c8a810bfe1b34410881b1fca458c9af85150baa47948b8859d174d10e62228b1715423cdca2d881b0baa3f949af434d85ba29c2187c33305ba05e408e819b0eee1a641878313062217b4155867d170a1bc428a844517d2)))) (q (q (q (ReplayFast.packedGroup 6 0x4a566c9c7138a2ee408d8b0a9553111434c82b115522aae3688daf22552aa6158869903d2069429b84451552207418d8aab18be4264410881b0f5a20147f284631ab63e2c9b84aab83d21a6415891ab15560c745834aa985621a640f481a5088a2aa45558ce318be17fc84c83ab1046208440d8be90f3a1eb47f285150b064dc2555c44510392aa625581a50a4e3faa184c3bb089a14b479c83c102ae059c1848fb5042e3e02459c0f1231d1ffe10e83028b07055c59c454598f612d4636436586920d92281c62f08150f2e20b86010c950d9e9d083ca85cf14542a241e985ce32fc193869905620d9c48f81e90a1e140c2e685c70c161ffc566815708863ce456741e986ce07a429b85830a25223e31586568ccf1a6435e43678cce1a641dd83668a070eec28146678cce0b9c65f81e9064e1a64447860b15a232f4566488f98fa455c7e7851b15f63d0457546678d32160c1da8367864e0ac41b3458385ce32fc0f483270d32160c30a888f0d1e199c2e386df105e22cc56f84b927a522ce0f482e7197e32f44eb4667864e2ea463e86cd15fa206c78f8666911f2aac18d8cbf155a32f4554458385ce32fc0f485830c0a2be465e8ae28b071a6419381e9197e0b9c2c18c7d1f4a199e19390251f9a145428d8afb21e22baa2c1ccbf0cce2c147d24503923e11048ab86cd0a2a206c2848f1f1eb230ca1b3c91f08822ff428085cd28190b9e555831b064e1a641588367123e110439582e70c162e9484c8ccb22ad0b9e34c83270a060ac448f83670c2e15c4555831b05ce143c5bf84431702160c58894031709160e36494148a8f438c2a04543901e203437d8f1f23490b9e15883270d32140c48f8be715560c6c0f485370a2644bc05c85430c5208746df8b85106220bc4198f950ee21bf42c18ba117160a8c3f884b908863e8c8e385ed111e4c5c0f5841304da0b9c6e785468b072f9c555831b03d232f45c882a31f4617b4555831b168a2e422a1cb13158a2c52281c36715560c6c19386990562150c3058ba52132247c8ab881b0882145478f8f590dbe174c18481570a061cac505454386ce1cac2c1854315560c6c193869905622dfc48f84431e762e022c1c54306ce2f9c555831b0d321cac1da80b9116608745c28bfd02ae11540c785830296047a459d347008244bc3648617163622cca18454386ce2f9c555831b0a862d343958b82969b185c05c8c7f0d1e07642c587f11316046a2a1c36715560c6c0f483270d321f0c65e81570a861cac5bf45438172063c01e88550236281a1b3c1e9064e1a6415885430c0a31f41b39099094e247c8ab881b0882145428d8f1f1eb21b7c2e9830902ae321453a8f4114c50efe3e58cae86cf1a6419381e90a86181463e8be705620d9c48f90fb22ae3f3c220881b0a2a146c78f8f590dbe174c1848157169a32141df4b4d9b7e143c8978b5514ee43c45a643678a8618145f381e9064e1a641588367077e306c28a86cd123e206c2208f1f1eb2140c619c6df02ae518260dc699064e150c5abc60522ad0efe3028c7d185e247c7e7844318963d0461d43678c0a0c9c5ab910b268e0e841b3940d077d2d5e89783270c0a2d5c7d28dbe96af31f48738b568a870c9c34c82b11b82150c305909922ae247c40d851508823c7c7ac86df0ba60c240ab8c8514e5150e6e08be703d214dc19386990562150c48f8c1b0a2630cc2218c3f1d4a17342e38e6c9d4b3f3c6e28c589837143ca298cc6968b109498b45439b822f9c0f483270d320ac45a284b9123e110c2a18c491e7630fa2a1c2b1064e247c22080b91d4a455c87185430b9a171c0c98c1a9d4b145491e90e7198d37060f48cbd14b1334e31791589997206c28a8f1f1eb21b7c2e98a0b0612055c642c3bb0a1131fe8738ba098fb14648ab4b45968a30cc63e821d076a442c9a38bfd0742114c1b34c478d92402a5f0c13b24e92e36023804505cd2d16619912f168907a61938ba903d1253e36483bb2016141c0b38fb483d30c9c34c82b1188e07a45f0894f12ae25645558cbf19960c6c5728c85186d253e5f081e9188e0c9c34c82b1197e31fc993894f129a2b845558ba5063630c408d8b8c98ff0c9c34c82b115560c6c66589d7054631fa665c60b17492de62b6856f16f1321608d8b9098ff1cac32d843516fd311e1938699056232fc0f48be118fe311c9938ae1190a2e94151856918623e8c9ee8217168618a46df8b85106220bc66587dc98ff0c9c34c82b118fe334c6e08ae5235630da6e0c333034a409428a8c1f1481334e6198c8f15c6321e288843501722bcc9aa4c7f98fe181c5d2d1572132247c274881b1e3e3d645d24c7f991e1dcc5714be183d20c9c34c82b116b507a665f82f903d2321c5f08c4718f6253c4a68ae118620a8c309912f076a143c7d18b430bda4ca45c24be185f207a40d28cd318fe2b9461b912f0b062f845a34c8785f207a465f83270d3237046238c7b15c2184c7fa86c91f9a36fc6438b430ae650526e0c2f903d22974669c2f903d2334a6d3c42d0ac5335e37d909899a7069462a8a54999713b44024cc3834a315265fc31d155532f634c8ac4995f12e435e47578f7e1d5a562c2b10a321114562455b882e15020d0c1a10a1a0eec291862f085a511420380550ab53226270834b8c2210d41d1834b1e31315e85686e498ab) (ReplayFast.packedGroup 6 0x2bd628d8af18d3a3ff2575c5ff1f4a3ff2571c51921c12b7e28c8acf8dc64294416426f8a6a101a0dac6350cda19bc2d38f7d041a06d413781f28e9f07fc3a74acd826604bc35591fc95631b0c244868895473ae4725845f1d651e7e55783570f3d264e79b831f0386264c4104999845a40224b6d34b207643ea1adc39306b523c63648f76914b146491b488f8c1e223a3f9c61127bd1dde304917285b306cc16c474b852a2e9a332c5b10b4a339a2edc13d0e0d17262d88ce28adf44dc2ed4525888a2fa436a85c90b9620143e28f228613069421a82eb191215920f2c4230ac10476a12831d104236dc402401383ca110c2b7830914120794221801306121a6435a86650a4a047426d84b91e163b2c287831d15d6426487d8b968a4b149428681a5187919960f2844508860c24531456f83ca199418d93b68adb1bf42ad452f95d6426225fc5312229123636688210f96199a1a5c37d0b49079634c81e515fa1fcc0f2c699056220740098309097212c43eb834b03ca37f4246860f0c5a195432983370a963f8a246c30914cd079615886990612004c25884b90fae0d2c2e486cd10421eb49d4881b1fca15ac25f84bd034a37f46b185110a1a14bc36688210f961dc4009869905621aec2e0848d0c661ab481385a706460792246c6cd10461f343ce8309188225b4246452f996e310c9f28ca486972074402882121321b4478e86cd063617ec2ff834b0c5a3c6432a82a3159d0d2e659897312e2310c578811b173104d62d985b1175d004e0f48309114a1a641a58afd0d3207a41848013026a0ac440e834b0ade14bc402882121321b3462f8b7f0bf61dda297cc45196a2e6c84c860f0d1e4f4c410434b89621d2a09ac0130c220c240f486990d6a0ac409a874b069614dc26d852f0ade15b42878ded195a1a3c50a456d8ade07a43f985c90baa1b34410881b0f5a3f949e690150ad91fce34c82b110061fca297c6b50612004c09a874b069614dc26d852f03d21a64158881d1992145c5f486cd0b922b8a1a5c3090d6a1f5c2888f0b069605542704135895612e43eb84350a224312009c1e9061204d42218cbb0a42004c08e84b90d6a136c34c852f188a2c5c65a856f17363b2c395831d15e914be2878f0a826b1ad4184801309b604740f48699056204d44028821103a14bc56f4135897237d2009c013061207a409a8adf104222942868699056226623a5c30903d229ba09ac1a50026143429b830903d204d43a588a5888629ba3a5c30903d21a64158881d0a5e20843d688051ab634dc09c8a6f033212c49c781230e7e15bc931401383d20c24290801315be20843e5874b26ca329a3a5c2b10d3207a456f8821100a17543d693a910363f940d2853726be1d2c258938f0ade3e2c6b1474b83d22b7c40d8fe50baa4d7c0ac815b034a0c244bd874a80271a6415881e90612148440e852f10421eb40098ca7199212c430a856f279a15b63478ba280270ac434c81e9103a14bc41088050baa1eb49d4881b1fca1dc428881a50a6e4d7c6d7815b02b20bf4009452f8d9a1b4478e85ff06362b32290c4450886329a246d001253a4eba22cc5111bf90c262b685211f760c221e0cb1121f50c262b68dc516aa047425c856f0a4215b434c82b1061217fc22c86cd10421f2c77e85b30a5e1abc88883c1064a27e21e0c5ff0d9a206c7ac82b128d632845518b190e562d8a184cb55023a14842b6852f0d5e444418483bf864a27ea184c2b128d615b4290852f089a48f425c856f0d5e44441df8b87176a2c6c47888ef15624264582881b175e3d6430b863906110efe158946b0ada1484297844d07821abc36483bf151215c4395868f114a228c344848d06f64c2a1dfc699077e43ea290cb5f16f215b429081a50a1a157c2558b8096f3047425c8b8096bf2d7c0f482b116f2183c3958b8328d60c9482389fe96f32d7c2b681e916f211342908765034a14342b0855f0a0210ec21e84d105d20b8c4da8ef306ae29425c0c1e917012a869c586c90a1e2a825c1c1e913c92e062b78a1496f3047434c8b7921320efe1df882096f307a45bc8a5096ff07a42b78b88962316c45884b5f96aa047425c869916be17fc57d4b79a88615b25afc1e9152d2d56462856c969b1f442a04b45a02e2aaa59cc61f0c8d2c761928b1c962712e441286fd1f7a1502588d0bd1df92c1687d922b2685269605c82528adb3e6c2b6448d8d8e1abc34484a9091a052493247f3901e199a2b7c69906361fcc35e456d934a2c4434c8b050a6e11140f48b130b9217542b6856f0d9a208440d87ad1fca4ea49af815b02b206946b181990e7a21fc3794b138d321114158881d03d220143e28821205e1b4484c8f1d0a2a0c6c0d28c1f1712317c3958ada962307a453d49a583d229ec34c89a5160b047425c8ae315fb172457dc6cd15d744044104ae385621a6425c8ae2959b2b346714ae3a6b22b4e40786bc934b11140f48699056226942888adf1042206c3d688051fca2b4c9d485d526be056c0ac8ae31b6d1d2e29b8b788a3f1d2c28f4ae38ada07a42888adf10421dc429b869905620bf45c686f70e8206640d28d6295570ac48334aa99eb20c1a4d2c9a5088a1a641588aaa934b11140f4869905622aa44d28ade95532aa422281e90d320ac418d831d16be2b3256fc6cd213217fc6344013971a)) (q (ReplayFast.packedGroup 6 0x28a41589339100a2a4435284639e8229b220dc2ff0c0a1a3452f86cd104a1bf440d8fe510421eb422282c10cda1bb4963851514da458c25690191e9a106c23145bb973619b47b2441b88362b522dcd145181108de11b84198d1a297a11bc419046e2e6c17f868f0d1a19b42dc853727ce313c2898357082e3bcc9ed8f048b7308dc5cd868d0cda16e49f38cc08b732e5c5cd4419846e2e6c346866d27ce333a11bc68d152a111417f86050d1a21dc4398a4f06ae1e9487d882310421f7c3ce86410f5a460c557930522fe023c23284610b7616e420c8237250202a23abc8210f5a208c3ce87df088a18141ab864123062abc8bf846508c206ac2dd85b9046e04fc0e2875709912e6e3468a98970b50843664b63a07a2aba57cc5af16712bbe2888ece95ab03cc563c13d257d2aee22293a2918714cc88842ff85fe1a3c3468a8a8f031a7c2eb42ff8d1e29645638b63118618a43c087d709721a4c17f86dd11cb440441742ff8f021f5c461851b05fe1a3c55d478191861a3c3c0881b1e3e23947ea8a2295773d0453348e5958e2d8a3c0c6730a461e04461869305fe1a3c55d88e5182e509457c4abb8f02426434791ab17091e0684c868f0f0208cc55d41d58c3207523c0c68f1186426434982ff11ca3c743c08af891cb4264870851d0d9a3c74472851515de43c456a4ac7a28a2b1a5ccc3231f092e460ab87a49187230c563c68f1735230e5c588c2957729248d589de921710b432d41d583aa4c023c0c6750ce62b1a335c32327d50c861318fb085ff0bfc347866b0f020c8c19086930c521b7c41686fb12163f7c78e8157086e277a485c32105fe18a4349878106461b7c41686fb213219ac3478abb1212242c5e48f1b17c52aee19082ff0c521a4c3c083230dbe20b437d909910621fa4335868f1722167455d8c5b198e26b44d58f1a972326a44d38c591e36331255dc32105fe18a4349878106461b7c41686fb1e3a0c8417f86290d261e0419186df105a1bec84c866b0d1e19d43398abb158f505c8848ad4957731244c18af886430c84461c68f15191e06190868f151a0bfc12f866b24aa07ec3c08ba50d1e288a3c0c68f150d19ae3478b9106420bfc3478781184e19ac3eb84b9165e230c2538fcf0c1a2b1a461c68f118519ae190868f0f02309c3358b9905fe230c3478aba974b0cac8934abb9dc63f3c285860b17fd1e06347878106422e0a3c0c2ff00261a543358b990d1e0ca47e6882f105a1f2c37d9099284a1e043f2ccaf0fad1e060d2890912162aec5c2833f053e4a4421991da8cd71a3c3358ba50fae0c8417f868f0fca309c3c088c386562efa3f2c68f05fe0c844618b8306521f92461c44519c2308c34986290652230c48f4ba586421a3c5d38baf176a2e946704bb58d2a2b8c5c14baf80261a3c5f14ba7984e305c5d2c69315c52e66190868f17062e643eb84b906461a4c2a186bc958f2ffc563945318492e665cc8ba38ce6148a5ccc32306421a3c3c0801317c6004c1918bef17061f9634a8b5b0fca3f323c0cc2714723f3c2ff860b0c1a30945ff8c87158d0c863368321205a1f5a335cbe30026305a190c68f17320c8425c868f146e1a3c336832f1f0a413c87c85ed11ca1bc4412851523110c8634783210cd62e2c2988c168e8b0cbc9f5466b8cda205a190c4b90d1e0c8428a8a87165e28dc9228a88864312e416090a50fa2424406b8445064220843d68463027a19aa190c4450da23c7481787c50f5a118c09e819506421e043a24ba18cea19cc0b683150bee1422593d0bd213119ae222882110361eb47f2846322c63c8c0798115012241c439042ff8d1e2c9c3eb82ff0cd62da45cbc66d205919ae33582ff0d1e2e5c8988b82972f19b4478c63b0dd519ae17f868f228a0cc45c142ff96c60bfc8a283230d1e2e447e6882d146e1beca12801321321a3c5c2912f15750bfe5b18b270fae19ac17f868f226228da17fc68f05fe2e5c41686fb284a426434788f1189244bc57c48f1905a1beca12909900261a3c3388bc9121623c455d4b978d2619cc7e686e1198a145484a42ff8d261a3c5ad8b9700260bfc4168fcd17dd2e5e3478a87146e3f3c87c860d13bd19ae5b1868f0cd62e5a5cdca371733004c51145238a464252335cb270fae2d8c335868f1732148c5394b998d1e2d8c59387d70cd62e643398f9f14e52e661dd8a728cd745143478a370d26438428a84450c4a15ac347866b1046208440d8b990fd245a47f2830126e24d7c1d48b850c7a108c8298a888cd7111436686d10b960bec17e866b0f924d7a5ccc4451042206c8b48fe506024dc45cf8a48964f2c9c5b1c68f13ed2c9e593868f16c645145c14b638d1e451451b81e914452c9e3478b2716c62e5e5f78013228a28e25c8cbef002628e25b2c48f09b52c9e25c8b2f0d1e19b45934b2f8d2a17fc2d99230964f3d945938b650026413c1978b2e971b03740614b8b865e447a0d0c1a118a92e165ff801317912e0e5f88013184d2e066478c9b0b6232525bfcc6719212c1611b83cc8e0718b43538b048b871c0c2e14b79902248448c14b5f8c72101a478c1d511e12d562038b1b873e0e0a40ac5ff0b6e4d2c40a864c96330a8ca194b178522082435d47c18c1619843e0906496233fd48bd86e10f92198444c4b058c1e4b0483985892046194a57ec09b02e5) (ReplayFast.packedGroup 6 0x2f4c28a811d05fe19cc23189ed207e1f5c28d8dc513e1118e2c98be508c5150e2a18f410a45150e19982370a2a19cc2a18765247a290a3b2c543023a1a4c84c881b1e3e1b7c3148bfe8a870ccc5e982370a2a047434982ff0ce612c428d87d7207e2f9487d85431036488478f8a4d0dbe10b4314865b053a27b2291c33317a608dc08e82ff0ce6148c57b85150d2629a42d88fcd106220bc3ef87cb215e204c77e8765148529a628a8a6895ef148c1998bd3046e145408e82ff0ce61f9c57b4a6994d212c428d8bf10fae40fc5254af78d262fd23f3c51503d20cac57b84b10a362fc43eb903f13da4514516452386662f4c11b8515023a1a4c17f86730fce2fd40f4852297eb289487d85b1104620843ef87cb215e3bf45f7ca190ecb40fc3eb45238666139c3b28523023a0bfc87d8ba190421f2c85a47e7866608dc28a811d0fce28940f48ba114711f9e11b8515023a0bfc2d886930ce619b43f34be589622fc2199cbd3046e047417f83330a3214743eb90fb1046208440d87df0f963c7c5f28bd3023a0bfc5fe825f228a2ffc7a08bf503d22fbc51c4bff943a07a457b4bfd97fa3d0450e8fd513e12ff65e9811d05fe2fd47ea89f917df16c45f74bf5823a0bfc5138a25086a42bc50c4333943e0bfc5fa833313e52fd68a28a33023a07a450f4bf186ae426486c90a297df1a4c35d4be58d26487a5f1d39720764262199c3331fa92f5678f8fd497a70bfc5e990fb145e206c8a28f1f13de3f5450d4bd3823a07a450d4ad595aa301a3f3c7e71f9a0db4417849f0f96437a5e5ca550a3a294a5e4c62f080d2f0612280d104812e7e7f28f4496af07a45e74b4789721f5a57dc3370cb508de17f82370666403a11bc2ff046e208487d423785fe0ccc11b476586460cac50b93eb143d08de3b2811d0d2608dc33686dd0c3a18a429190d71e822bde518914513e1148e51c914513f1137e1bd8406846f04743b281e90d26438411b82ff0c0a137c312907d10421f2c9b28a1f143a37145124237823a07a411b87650fae1a4c17f90e1063a2bec17d89d115ee2e8c2918a7695f704743498b5705fd0c26346830895ef5134a2b476585fe047434987650c0a4d448ab4ad583d22f4a3b2ca2f023a1a4c17f90fb10363c7c36e862915ed10663108629168d08de3b28419023a1a4c11b44198832047434987650dba3f542e38ad5145e2bde8a289ee95ab12e457d47d5969e28c2231cb7313e110663b2811d0d2607a411bc6dd0b8e1b3408e88210f961a4c6578a1a823b08dc08e82ff083241f440d8f1f08c62bdc3468a3d226228a419187d488c71a345cf4237846e2bdc17f8463023a106483e881b1eb21a34338866f15aa146453c83bb2682278c9968a2895ab0bfc08e841920fa206c78f8ad4973f2e7c51e4bbf864644d220cc41915ef0bfc302811d0d9a206c78f868d16512b568128ad488332efc57b831d08321a344f1823705fe181436688230f3a1f7c34686710cde184c9ee934104460ea48478a4e977f0bfc302811d0d9a206c78f868d228a2ca25cfc11d08c61a3428a8519174229e2594cb2913f92e6e2569194823b04745cd4b318ce64412231c11d0d1a118c54c45d7863a175a21acb9f086a184434786710cde4c2447382a7219214444ca900488c71a34541846308312c1641190fa8a4719cc338866f0cda184c15182d726221952231c765046e10b432d829d209a179434686730a462c147e68a79152221cc2314b058d1a0c8c7c28b0516533f545144b0596520c9c59845d98bb22c123b2c82d0df643ec17f43098eca0c2208ec11d0d1a267453c4bb582da142208ec68d14be11143468b97046e0bfc3368a83175e2e945278f9b145228f4a298a6d05621a9408e89e2975f43ec41087ad10461e742228357221a4c1429c8460974b0cbc8274b79886a42a2562c425076218bc4928407271226543f945bb8d3e1b922dcc44506ae1192190c3ab088a181c1ab856916f220447ab87c70f8a1f7c3ce87dd0f5a2abc1e683c90c4a1194103839701a604fc2e142378b7208dc346832119362ea45ea45b9846e1a341908bd506560c9c2dc8b48864316ec190868d17ca2b142dd83210d1a333c5d48236958b16ec19082370d1a2f941958327158916ee2dd85150ce648f43468a9505fe18145d286cd10461f7c11b85bb0a360bfc3468a6d149e37145578ba78b5e2a425d2c68d17462a0a2ddc2ff21f608dc2dd862110363c7c36e869f15a92bde3468a3c95ab1a345144ac5983245145ac45bb8d1a2a52190c2370d1a0c842dd8c9b19ba2b8c34f8bf48b7708dc34683210b76146454145bb8b7608dc34682ff21f6206c78f934d1ff916ee11b868d05fe1884852882d0dc60c8c3028fed02ae438434f8675062216ec5e048778d3e2b12439c69d27250c8611b868d0b760c8464d85b917aa2d243abc32b17510c8617f860505821a3411b85bb0a6e21cc5e08bf5228a188459490fb1046206c3f48f1f20d21d5c5ef8bcb16a22fcc2d7869b1f9e0c847dc48738d1a08dc2dd8873065628f48a289fc90e708dc3468ba9152916ee54a8be71451106e31086e2846f0bfc302823717361a34339866d152a0ec42dd89fd205a2a0c366841b103629e47ac94050a620cbc2848a3d15ee28a220dc68d14be11144fe82ff0c0a15a4366882310421fa420d832f147a))) (q (q (ReplayFast.packedGroup 6 0x30c661885b70b5e33a2618c5710ae64d846724c2f8c8a368a612c21103b9308e0e18b0a983f0abc10d81c320ba306e83a82ca983335d42bf8dcc9823040c8d74bf597ea2a0a604c5e50bda1952603ca99152e2ffe2d98a9297fb033c5fcc13d03292fd63eb8c8a97e30e9481a4bef8fae2a0a5eece7d1e1614fc7824bd98bba4c6a4a6c7d712992d7601d803f1d262d7475d4bd5888e469a5e9c60b0b6648a484c49478776251a5dfc639076210425a6ccd716992ed6036806909b92e96317805100960ec48034ba38b5e28e2319c6330d5a4ee25d0c06900da13825ccc62f0bc60fc43294b97873e0e942034b43866214ac84f49c7947650244e34aed809a014425449c7968628ec4e38aed14d6146c5404aed91c628ea4e3c515138e27145764b8b8cfa4d725a1ca3b065e28ec28a86ed077619ec5da4b3581f644fa598c05125cd2c4e34c86a514d92bde514832b13f92bb60b6937894d30ac440249c1865e26f6295915a8e8b189c3a24829863a20a24d2c2150551267619386b892f7030c85f9132928f18e420848c3873a0e0a448c6c927821422442c67b09fe1ba240ac44510091f9e2b486051f8241f23c3c6ff060d1dfe5ea881a8ecf0c9c91f47658bfe1b3a3a7c6070da91d161928aab03d6416c13546bfa41a1dfc83f468fa3f20c4418986750cfa0af42f285ed04623d2c2d2834900611a3615d822f062d19be223851d0d3a43922c9c0950061148e3028fce86671b249cd430981f20ad4a03923a823b28c40098a1c81f30474199852301f10bfe34b86bc81f319bc07c866d06122e9418482ff066603e408e868f0d1a19b48168a1d002618b43eb8b4709b643ec1da8a391ff214548698b13132a1844778835717f10c26199811d0b260c245ee8013182119be7cd80f88b7f28cc0098a1e861303e45cb811d05fe16dc18483328783011c3a7433387820ccc52e43c18b7e0bfc07c811d0cda3fe450d8a5721f60f042998a52878320843e58699069712d435e433386960ccc08e82ff0b6e181407c866d2466230c529434b8b7e295a199c11d0b7e0bfc30285930ad219bc1998c7b180e2d0c10e8623069630c487d83ab1f810d2e31185b721f60d2c7d8882315c20a243ef934b03762692199c2ff023a16dc30286bf21f6208c41087df0fd21f343e59209046e1d143238417166a0ccc61a878707811afe3b282ff0d7e04723b2c2ff023a27bc1a589d68e8b188c4f746bf8b6e186405c90fb10461f7c3e69209269620541a881bb08264e341f4466f933a03e2332d0fb0376208c3ef934a8b7f2e5c07c45bd82da46122c9cb8b01f1150e1fa834e8a171d9c87d448195562f5a21ac5151b4d08de34b888481f308dc07c8a6087831a54313859a81f30bfc87d811d078203e441087cb102608dc5498f41046e29ba1e0c2ff174204721dac69507810c265a386050d9a20843e586be84870ed428583e4836b208484c40f985fe06d408e823704860c2419982c114c216fc2de844521322f9441087ad275203e47a0897a861316fc2d885bd058231944e089bd193203e61ab84450c0a42643d2882310421f7c3ce87ad27964c148bf85b908c203e4069813f2115090e0da82ff0c0a04742d882370486319464c83570612336c36688210f5a1f2c97d430985fe04742d8823704862e8c666424384860c245d181b5066608dc08e82ff1e822f946534309848608dc5d18c828487090c11b8a60848706d4199811d05fe18143eb86cd10421f2c1ab87ad25f506d618482ff023a16c42db82370cda10d40da8a8f19a2337c87d88210f6a18d43328f4106da120465d41b5823a10d418482ff0b6208dc0da8c830a8633320dac2ff023a16c411b866d036a3264645862b0b4a0db42c941b5823a0bfc30285b1046e2d1c22286cd104620843af87ad08c20d442bf86110ce219bc317842526121fcc32b8217014a092414481b504862c222a1c5431e82329a2c9d0fb10421ed42408f4118f110d621a88910b2610d2335c2e903e5164e11b811d05fe16dc64e85431e8232ea21ac2ff023a16c411b85b7086a339a184c11d05fe16c42db82370b26339c335850b061119ae339923d05fe181408e85b1046e164c64c8cdb0d9a209437e88210f961eb45a385b719ce18441da85150a82104c59884fb07ca0d4497d45938cda4f2408e82ff0b6e08dc54b868f132a0eec3088425214d150e08e852385fe2bb487d433394820ccc08e8a2d00262862231c32f204d0d2e2db862305163ec2199c333046e2942199c2ff06960ccc19791e50a2a43ec40d8fe508c6458a199c32f069618cc199811d05fe19b48f2851521f6208486b93eb187614a45a385131db6122c869434b86961d14617434b85fe0cbc8f2851521f6206c7f2834a866708dc17f8323066630e48f290fb10363f9428a93eb185e0d2e1a5846382ae44d21a5c4f1088e4b1c61643338646047417f866d0cd60ccc31991e50a2a43ec410881b21ae3f945df815722c64b1c61d433386462e6489a834b046e250c4a380a102ca0ccc018434b864608bc7c243338c6a19b41a54237846e148c1998bd30a2a047417f867308c607a46e28a1d0a362f945f7446385fe08dc2a1852306662f4c08e86730cda164c2319145142e37143f345938646145419588411086285c7a98f8517b249542f6834b0061118e11b85230666) (ReplayFast.packedGroup 6 0x15fc2cc8a868243024c025803b1f6a1a0c3428121021a03bc0c28b698242016402e800507fa0fe465a8dd9024e0d0c96b4b0781aa035c341868516d2333c6cc804b012600ec7da8b07024236740be818502192c1e025803b01263ed45838d2f0b2635046488cb7198f0264391873f033132de69785930d0a19c433c868307fa2244025803b01263ed4583810f000a0d446118d9d07ba154c2894c919a5e0ff42c986850ce219e434188910a6e3674619c3dd0a251e268c092c883bb0e247c7419f871a3e3a02fc277018500166e8932f000a017c6f982031916361a02fcdd1186615c42ba927d00bd02f62b885771afe466482a405f800a32dc10187891ba230cc64880bd1916361429f805f00b607f42b885771a3e33dc82a926f03ba0b04119819e996f1e24002805f00b607f46e88c33192202f42b8857724ee34a4664926f03ba0b041198cdd1a06067e005819e9773037c5dc4789800a49e466440059bee37446198c91017a064c7c88dd10ae215d46638c331ba2324464a8cb719be02f40a08dd1192201042b885750f120da403683e124fe334438080630cee1e9c20e8dd519fe4b246a180ab010a00146888473182234ca668c035006e00cc6688cec99bf322c6654cdd9ba230cc2b8857524f9336e0798706996f32dc6e84cd78412081493c8d7899a349e467a4c738cf219c463986c518ed26a62b885730b6e16cc4d44c31809a30c265dc395083a40e42624c339ba232ec6194ccf81aa033c67c4ccd828204e469a4c33986602f2665c049008e360a664cc8b20a930ce93081930bce177c2b2907b1506194c6198e06992f035c64b4cc59be64a646ee4cc181ee2f82659cd511a92307c6a580ef1a3a34b416f91ef1a9e1c845d940bd817a35946e8932f1ba2330468b8cb30ae215d42018dff02ee06040c18cc5198f0f0c1b44cc5992a377c6f58df71c0e34146a38d2b009200cc06992c9027e1c443828209067a368a659c1a50bbe179c329907b1c0e32cc6504cc19976374265fc137116520a63048828817b374465d8dd1017a179c2f78cb7081532f62f385ef081532ee1d08788985f381c6178dea996f15c44ca4cb59bf2376423d8d38996737ac70285391bed30366068cb308da11c46984cb39bae11ec69a4593809a040c2c94caf8bde179c2064c4f873e313a656c0cf1ba5329e33c8683194b013402884a4994330cc5414c9b80964522457c72d115d31ee1d284dc98ab0e949444c4b874a138a619c5710ae649b2618c0fb1f6903f602580fc918715cc2ba88c2984f13145a384c88b2715dc2ba803b0b25307e10682751f852ee613b90be96fb03cc5be4bb3859204525d1c4670fe92e0e02382030e01003600680a896fb04f408a4b6d847e466a5b4c0c901aa34320fac5e70bbe07d432a4b0b8b6216bc54a4b079a5e03ec69049c38bce17c4025804f050d24be2b98577041a07da07ec03d0aee15d404d80fd006123e6158821b0699235e48788af8e7a06522e4ce071916179c2f885710bbe15cc49788d7115e19542e48ce717ee0bb40f5926f1ace09545be48af91ae24bc2f886850ae60a2419b8f2f138622bc6738bf718521a8c313832526a522be10a8b0702aa0bdc34285f1066e3cbc14485df0bce15c432982a3054e1d741d29031136a22bc63d88f89387085458381550bce1a142b885df0ae619c417694070b92194c15383a52062270c4da48d7925e2c1c0aa85e70d0a177c3388b69042a2c2c17694070b92194c82382a7074a235c0404b0b8d0a17c419b8f2f042a0a2458381550ae20bdc5b68ce316de30a45dc82950636307c5854b6d8bbe2c1c2f38653208e0a9c3ae83a511ae3d8a5b4c92f0bbe179c2f885710aee19542e48b6f05e60bb45c181df177230a412a831b16fa35aa497c5df1916179c2f885710aee18fc61882f305da077c5d98b6d16d22e0c497827f04aa0c8c62a8c32925f0a544974b6d98620bb45d985770ae20bcc0ef85f10d0a15cc5b683371e5e36e418d8ba3184d2db62f885df04aa30cc5b6831f1b252db61458c3296d315c42b98b6d16de16bc5b44b078cf219c43628b0719352e0e34290e8960f15dc2b885df0bce195415282a303ba1a142f883371e5e19c432986790d8a35ec7038b07189636e411f8d0517062acc175930f1885326e2e48e06991f323c6aa45c9986215c42b98a950b92339a64acc9507320e5c6f14c95a33e37ca648c5710aea3de2647cd4b0b323582643cc871c0d322e2b9857724bd2e0e5c18ce4991337242bf8d6e989715c42b98c4b1925321e6c785991bbd32162bf8d729887381c6e8857f1af530ee61a8d60984730ec6cd4b7d99c6308c5dc4b1d8be21a146214b09963a2df2497cab31b7123e647c8c1f125d2c1e2b8857316122c1a641c5710aee309263fcd4d0472353a559cab318f70c7c18e8b7c98f3179c2ef865898cf33ec6d483c71b592d8e3028b6298bf495c69541f58ae615dc152829d03e931562b88f37063e206c6b58f59038648346134c4f8ae615d42498382961b359c2bf8d8096132c342d88b0893973cdc9018aca9387270c2d889ca989732642d88c9e98874bfc18a4c359aa635225d9c5710ae62eca5dbc5770aea30d25d9cbb30b5e2eda61fc2af06360b2a61dcd2108be365261ccd7b1b4608ec6824c318ae630c261ac953201930ce2b885732779)) (q (ReplayFast.packedGroup 6 0x227a148c9011e82243211ac091106d08461d590cc83db070c4b641c98b66269a0d4c4b505fd06262fd86050bfe162c4d541618c1613ca07ec12d1ece257c0b088f5025a06a40e489b301fa26440f6850d042206940c44211863e055c0b6892d055e086c5548ff283db070c306831f12be01c401e803f00ea1b5441187df1e6245844a1850f1c92117ca2184dd1d2103f60d481c30c1a0c7c01d8041088a1b5441187df0eee45844a187f301fa3d0448a8979055a1a9440e41c9807e0104345858e838f18341d593b5046a1fb20d4c09111550586176812d825a214443a8845002621020a1c6050c1a2272096d145025301cc03882f6824324544af89c9002624b207ec9c50b5e26fa077cb27102503165a38b2e814f0abc305831b0dfe0c12048c2952715023e027804b0bee17ac143405f87360d9202cc645072e0a42029c6070b010046000801100a634b40c18d3880a70044029800102fe3592029c0110002014c0ba817d1ab9014e008800100b200141a886830d0a15c42bb810d0122014c68e8d0901e2032c6a69199125e352461d8d4b1a9e0b2408a87290391014e3418685021a017c00880590ae215dc0a98183011e03340658de50ab20e9426e84671b3a46646938db100a635d2047c1830122345202fc01100be029c07781831a2a1a14008805f014e031407786830bde060c28386710aee15c48cc8f6f019a37946f78577002215c48cc80a524ce230c693800506a215c422f808f1bba36ac6b78c892509023e078808e81df000402c80051ab23474684845f01e2033408b8d570e42499c461872d254e3552062c5770ae2466400283510ce2000434281751ab234746a48d4f05b6117c1648c3b171d029e2bb80110ae246640008059018a1a0c3428091021a05d485f82771965017e3418011014a0004342805f1a9a356468e80cb01b203c46848d5707f202449338d55021a059c047c473011d017e00885ef0d061a140c181750a0e043404880a701de344c239805e81df119c06680cb1b32366c46184731b2d029e053805f0196367202fcd0d1a1e017c94340a78d060044052867906da12946ce80cb1a0e03c468980d9011d024601d85770aea326a047c059000a15c422f91f718e231b430386cd1f664ed2008c00100b200141a885f10bbe3414068808f0122499c46180111b2e35346978d9b08e636740c08d211846096407891f7014e2b72008c091011e499c4618d05018e0004062800506a215c42b98011125e0cf46968d091ab235846a58c8f1aaa0b7c2398d51196209dc61a90bf24f2061a008cd05018e00040088c1f067a3422008c091011e499c461800100b2017402d800501de0cf46ac8d4b191e35541a1847306e604a43cb801103d903be000833d1a5902460488d04811f34140698deb0242341406880c71a1a0fe40778153074a023c07e4121867a03ba07ec6790d060ff425484dc81df341406880c7000234246a683fd07f2000460f8c8f1aaa012c69683a5018a19e434185731abe12a423d896b2065023e6828001011e02442ac85531ab902460698dea811f19e4341808f0a4e128a047cd050002023c04880fd024203bc69685571a7104866ac85571bdd03f600283510bde177c1f685571ac903be29b80d1018e000402c805d000a15c42b980ef1a1235346aa8c1f068611cc6478373188232c43c783570f6e1312077c5571bfd02460478d0501a600042f385ef1aae37942a68406811f14dc68280c701a6017400283510bde177c46183e91a6634446f18de90806379c238808f1a8603f4691845f18e5023e23880050ae203dc5f08a6706ae290a02fd2671185000602e8005019e0324583800124fe33ac60f8d0319ee0fe467e83430b32017c677808f19e203dc0488373081e49a2048c3f919fa11ec1fe8d00811f00141fc8cfd068603f41fe8ced1a0211ec96c87f480bf033c0008b0724fe340c0648ceb183e33dc1fc8cfd0b32023c0258c1100bd023e00285710ae600fc04889a680bf00040678b07019233ac60f8cf724fe340c1fc8cfd0b32012c00286790d0615c42b9808f007a050c92e83fd093e2fc4108805e812315fc67a408f80024f5202fccf50afe2a1a000c0d700022c1c00285770ae246646b8805f0afe37a202fc0d70aee2c1c2b89199000235c464b8c1f1b0a012c01d80931f6a03bc6d6805900be36f4047874d0ea61c9c0488d3318622ecc691409180b20b7c8f7408f8352016c0e4831f038d017e19b8b068003032468b800102fa012c2c9803b01263ed40778b691a71014e16488b280030484025803b01263ed40778b07183e15dc2b8919900a6016402e805b018a001401c86790bce159c1fe83f9192204b46ee8d3d1b1635146bc83431862017c0d48d290de2370c2e486d90db60a4c08a87210e4e1e3c39b86f30ea60dbc048808f000211d428e87dd02c20c043a442939a5215dc2b891991af20b246da412d8aee2c1c2b891990126012c01d8fb502420ff41fc8c910d0a19c433c86831122307c02d80c5000a0d442f385f10ae632d402f86f1062e1724061825f025a2c342bf8c89255635b42cc879714721d6c19381ee825b0fe41fe804b0076024c7da86790d0615c4539851d0a32299c53e849f025a108c5f88293235932d63418685021a061469c4c91960e307c00285710ae636246bb8ddb1c06) (q (ReplayFast.packedGroup 6 0x1a9c03a80170d5a163c00d92c70706062431c84c50a620eec20386cd0826208c41087cd0f96160454a89111356127c8d845818122192c32686230392233a262c017012213144608989131a240c8638984898b160400b86cd1042206c7f284c5152a25c44d5849f2465131641e8017098a3ec40e48b7f122625d44dd82ad0d41131604885d10c46405445f430f8c721bb428a9405258e116441e801710de210442c885f16260ab4223830e88b31a9c37543658d464d4a149c6a7205904a600a809111aa16c49c888c8802f04a441e875d0bba00ec01f87f1002e00541b2831f111248d445540178eba1844020908d007600fc3f88091003201cc0f9906f052622d4443890911fa243410c8627002d0a4e1568073012200640f9906f0eba1774020908d007600fc3f8863f002a116445588830526227491a81eb0ec63a0c2bf8e9688b301cc048801903e61d742ee8041211a0054038806f007600fc03a858d136a1164463923503d624847098e83047613122c6c03f20d9162e7568e15047e3a1a2c0c94d1341131610e87448393072424fc5b70b6226da1cdc03f0082163a148c0f91e9d04b601f80410b1900561488015025a1dec1cd88fa825b00541488091116e11d445a4015852204b40488041002a22ec45b88b511060ac434f832716b6509c4604015852204b400a85ff007e01041cd88fb11fe221c194933b0c3223648f380f9280e0bb448482ab17d6244a1cdc75700290a460488839025a074c182849f007e01041cd858d05210e6e00a812d03a60c1424f8621063e0e6c46c449f802a18840488883110e0e6e195932a852300547eb881b1e3e3f5446c933d1211074e01d803f044e4942096c235025a0cac420412d87360a4424f81d3025a00545e38ba91036241478f841b0a2a4dda148c0150bfe18841088fcf17520a4224fc0150c424cac481439b802a188499588fc846b024441c41d3802a024411a88b9116e426440d8f1f03a508d600a82350eae23ea11ac0150bfe0ca499d823511fa23740f482ed127d08d611a80150c42426440d932b1e3e20d41768912846b00545d488d883a71d9c45a412d802a20040488839002a188429b8fd50bfe00ec01f88fd098a426441187cd0c960a241458253110d019634e8234802b005424f4017863e182c2b481c300ca3cc479b88230ebe005c3ee40658f1a208479b40158736182c09680910082160400a8065211a237c4ad88bb111a0c7c34986291f8e0cac47f4065825a024445d8581025a223400a812d12a204b4032831f11bd019610c8629073604b483e87e710461f7c03283c51e62237a032d07d10363c7c7ea88230ebe0e6c10c860b048a070c46c4017878a091200ac12d0b0200541828091117622344a88829122d00560328017002a006c0e94581807600fc3f8439b825a0e6c24f45678c564eea24fc12d12ad0e6e01d80410fe624c211ac51b0db904b64208091008208d409688cb07362a540f48fd5125220b418286fb11de426479b893d284e228a1f6c03d0076069428681908737024409688cb1faa20b437d909921f60fb21b2c2ed0cfd04b6048812d06ca233c0f488b700e201cc18282f686cb01cc048801903e60104846906f118e2324302875d0bca184430988b911060d5c23a8fcf06ca22dc1918f85116104b67ea882d0df642641cd812d0eba184417688dc825b0e6c7ea882d0df6426401d8041025a1fcc46e412d9e3a04b21cdc07100e60b0417b8fd5105a1bec84c8f370eba1844309888a846b08d41cd849f02510e6e11a869f0122232c4c4839b11dd127e35a823500e6024400c81f320de1d742fd8567088a1b3440d8f1f1faa22c4156849e8acf0244460898506563f3a24fc073012200640f9869f10422fa489b916f0a3a127c22c89751e8226ea24fc9711e8226da22cc041211a41bc4d3439b86560ab45ad430581f2418a11ac2ed025a18341cd80f90d3e024401e803f280e3d3c15588b712360cac5ad412d81f200f401d803f01fa07a47a788890fe224a207ec03b007e2a543f888a6812304b41768235012203f434d869f0d3a0c1424f8901120a2d444864091907a024442f849f10c621442228f3710420c1442082ad08b220122acc2ad22dd13ce30590ab10210c16048885f108203f41828bc710363c7c3b388511096211487f87a4860b21bc428812d008218c4830908d0eba050c27984450ab20c144204559a0c220da182c0fd0d3e17941cd8559055a3cdc410916f226e0c144d34559825a156417688da8ab3451441e44f3a0c20104096908d0286024442880fd00e201bc0398075126e240c449898107360d5c48d8365228a238224fc09101fa14dc27985590a3226242b3849f0a25156627980fd0122214401d80410ab21fcc4c48ae30d3e24422acc4f301fa14dc0488851025a144c2b3887315c644342ac869b127a406c49c456789e602444c49061053a2d74449449f893e04b22acc09110a2258c886893289e703f45e3881b1e3e2bd4048885101fa217c42c8ae31e821a6c43544c5920a105c47e44a986ae0d921f6c9ab127a1a2c1f64091a026024441b884501fa11d4420449f8c221d7223ac69f0bad0fb601f80410c2a16421cdc327063a23e21b2cf3720763cc218bc32d067d0c16096892113560cb414e93bb05060fe432d43018d521b12149c8a320de) (ReplayFast.packedGroup 6 0xc9c4ff48f986520c9451542e58d3e0b9247ac07f00f613722e2c57f07261712477cb77055a2eea476cabf064a2a9a470c329064e2a6a46fc323067d1dde18d8780834f069c0e9843b248510f621e843b03a5189e2d787768b3f189c2cf48dd97ee2f3420b8bec91b701f488b48d98c02105c59c48d5855e45ba467c0f702720bf480181948203141c080811e91972c24193832b161d232610a821304a5231e01980d11f1d230609d838b08e6309a45fc13b0992382403748bb81a64b2245cc31523f21a1415e885e8ba317442e7944e90d705b443548b58ae21a2c34446e38a3222d437086e30f923d0a45bc6172639016610480588507053c966422d845a0cb414148b59066209428c9178916715a416482c521821612458c925252a4742455cbef14ad229e7a492c2812f025c05d41d9886e089c15a915f0c2e07649c040df8762492c06f881908150a2e145936e91470cbc83c48a1806e00e43028584913f383c71084731c3922768598f7f057a1e4a449cb9526311fde07f87f6911b1a2c824488b8d561b120dac7ad0369222607b815c910f4a5c16487530e4e164a00ac01517e1220e00a8b1c90eb00545db468f802a1a3a437c015166121ae00a93568e070054381465d802a19720eac01503a9218e00a894e90bf0054669437f802a0dfa42cc01526f1214600a93fc88a30054228484b802a4daa219c0150865211600a934890830054493483d802a40a208dc015023520e600a930a906f005495a4829802a436a413c0151e35204e00a8952901b00549024809802a45522f9c0150be5113e00a844e8533005414c4807802a4212400c0151ee51f9e00a8e8e8fbb00546f040e7802a039a3cfc01510111e5e00a90308f2700547e843b7802a0eda3bfc0151f691d8e00a8806806300540184081802a02023afce1904763a323aed1b10f5620323adc6c728251a0600a8681057a0aec1138cd28eaf00541d290208e9b1aac55841dd809207722ecc68717150f0601b83c08b9b17342ec46db8fae2b522fac51916210d762fa86da814302841ae47498d9626623a2c6070f3d1ca618c926a8e3b181c74e46ff8a3643ba2c9c1370b251bc61c392d080330e7c00c46ef8a62251a0cdc33103350b6e07c82da8ddb0a8c9a246e98c2a2a8236dc5e521911b6631792fc8d9f03e47b74545968e1512051c5ef014519fe5d880048c9b0d248e446498a3243920cdc2230335175e99a853d2759164e078811483bb035c0ee458d878e04a22c0c77f213113de00a816d09ee4d5a25dd00f10d9126e2ee85e3081510160f4884887db0144026844d26190a6e211829b08124a4c579439b902248445574365978e3ea457a435d802a08bc983434d880a314a187c48f22410c164768c2685730ae45a38a83095a29b215cca5714a612d452f4235828e04bc099849b23f9074e00a8f62839311ec6e941898e3a1e4c05f800f06dd050e1a1838706b904b602484bb095a303a094c0cf259104861c783971dd50466649860904660be44e581c301fb20843b58c3e81232a145108327146901d601b918680e703e415c82da80e3051478b406f8276049a020c22d04fd00fe12982590362077a01ec015206500ee31b936d24b24d9a00dc015009a3a2200cc493023200b41c14017a1564d7a00ac01701f200541559406802b210400d803d002a0484037803b063a006201dc04100de004c446801701f2501c33e803b007e4e2c19b86eb0bba17b412d404180de006c0208605002a02444e488cf12260874192834d063a229c07e938b203a0cdc81389ba803301bc020907d10363d6403888210f9601cc048801903e62aac34c81290d7501c600d8091119e2aac489406f80de43ec020406f807a23ec00d892b012222dc00a892d00e600640f9804110461fa49a1830e808300f40378041002e248401f818880df005c00a809100e201bc01d8019007e01040398075046a04b488789b5271607cc48487f105120c944d593910c460d944d3412d846a005c01f8041025a050c8f3889d063a074c48441438286227400b803f0082062607c858e828704b400b82ed063a08d4048801900e607cc0a187f9031207240e9c6ff15550726484860f1221062600b80f9002a01c4037807300ea18fc311828b0c920e6c4da89af272207220a1c6fb0d9d04b600b803f008217ec8f38142807b0c1400b401b85da005e41e8017002a006c4e2803d125a4bd400a80910036235401e892d107a206c7ac88a122d900f600a8017003627142ff883d012223543118189007a268c09688ab03a6250c84c841725f104b600a85ff012223543118f37267a208c4d987cd0c96105c09689428313005404888d505120a2c9c588aa807b005400d809111aa20f4038806f007601040398075007a250c21183b103a60fa44558615063e086479b8827136900f600d8015007a00ec0d283ed030e257c5c889908037024441c818900360a24145938b106d13162ff849f864a4cea0c4c01710dd006e00b886f107a006c0c482350bfe0c8c99d86a70c720cbc7cd86e927ce23ec48c851512360ab4352844717d21b320c4c5ff003620f40488189093e0cbc45a88b7002622ea24fc5ff06464cec048801900e60cbc0f988fb218e0c3e9c88a3883130c8c04888cf26760cbc495401b8c72006c29586ee803700fc020830f0cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc2f785e716a909de2ee85e504fd09c64f588fb13d1075e0eb88b6836f0144959837d036d028e50a89cf14061dec4f34095814620ac26d83e30aaa02540bd814f09c20e8c87588170cda18e45cb85e31e960ef402a9321077214dc03b915b24ba030c4db827704e10f8e051882b012a053c27083a321d6205c3368639172e178c7a58b5c87ab038485f42719d023afc78a8e671cde3c0406a81c8813b318462e4095812a2cc4288809d012a2cc41f1863f160e028c1ea827101c602e447a82a89663025404e80a321d618fc4158b5a812b2cc45b080a31716028c40b866d1662027458380e321d62e3c04a80bb12ae47d45ae4b8f96c2062a138d09f04e24b52583cb31013a028c875863f160e2bf45adcb5b0772428494a4b0796622d840518b0717174ac42b084da960f028c5988b610c7e2bfc61e8b069347033406c8e3283cb0cbc88e409d9662027457e80a3013a2cc426d81e502a64aec4d184e096d3033c0554b618146428459890eb16c1027631f8b31013a2c1c0518b5b21d642845b08c3c813b028c8758b312142205c33c86390d8e0ee403b809c96c318e495d83b901ba030c01483bd16a92d7e1c688c696bb26dc7894b07874a2c1a5adc3a50aa62c1a59cc3ab002d2cc6051882a965f0e941f74afd8a22136a4d1c3a307dd028e29584db0a56028a373c00516f6268c1c38dd481472cb405145518192033c70540a3924e3d7c47a8531065e1b9c35385510d8e1b0c0514a6795aa0642051c0a302aa21bc2058bb915fa30bc08545518a5615424e2c12116f6299c4e245518aa22cb61d28b1c8aa3136c3538f5f11ea2ed42a8863f1ece2cb494a83b101720aa40aa81d310de0e8c597833f0dce102a597c339030639743754b2d89b63d9c3538f5f11ea1544363863f224a0ec45968c2f0d860ce417687f7030d2cb619d82a90c32061c14183e882c706540b1812896132c2475f4b278c3e188c4fc4b238c320962589ce671cae19147304b099d2a166475a49298c8a3b9a2a8cb09125215442a785490316063457f821515fe038c3ee82ed02f124a649486a7066e4492494c9290c7e3d7c57986a70d8e30bc36182ed0fee062c298851292532c4c19d853112512c4e7af863f15e614c45894b1d82aa1372589c51315fd2c468dc8e22961f038c01e4b0d9c2a38943228e1e961314ac26d4b0791b6138a57fcf051d7619147894af3874a10fa04ec09d0186178c0148b548fa342943e84add87760ec428940bb812a02ea56ac4fb0a252afe1f2818512c50f962ef85ef07c9186e2c7861a821b1a14341810c8ec708943b143838c722e5c1c14a678242299c5bd407b80fe01ea03bc07900ee138203dc07b09c12ad60aa82f6956301fc8f04aaba27a32f2554ca250b5e288a12dc5df0be2096a553c5df0be20962550c5e322452a762ee94408c7716dc2d98c5884a3479431d8afe849709441254a9b8636274a543c13d2001299e1c9838d1dd1272e5fc8f890131272609e8cda936b009c4da41f7841e07da4e2cef7070e3bba1c1c38316bd0ee6204839f077126fe002825319f2364c6cf89151ad126de4db8a8b0b662a1a4ddc3b1081526de2db8ba6936b00ac0b9477f8116235a086c10d0efd26ce06b804502724ba482041b7836e00c21dcc639081a10241dc8382935f035c9e1412181ae065c3a087430e0a077409049a38072035c4d149ab915e49a2095c13902560652491cf8712464b0a1bcc379005e06bc8e649a3871e2dea48bc23913bd19ae8e389a30cd5240e4818916934f17941158223229d26962f386ea93470adc16d408f811e4c624c8c0d71321268695c80ba9333012c06d80809323032471e4985874226124c6c92d0dc9261607289848ebf012c20084030ebd262630d8096922707dc7b482da847708ec4894839907200c40d782da91af235c05f4985a5724bba0cfc049033d2606070893684f709ec8e3497981ca10fa1acc6172089002609e809919b61c9c004878b06b125d63968ba309b925be239896e92e30c9c1948b2292db0e3c651496b8d8e1b2429a49638bbe17bc1f4495fa66e1c7c378495b8df2243c9614957849a4e0a4a9c3d3017525468ec8142929f0524437440f88e64a9c207837484eb09d4106c20d03e5253615e85d8928f286419589ec85cb07ac17248098c6a1b2c79788090cfa4ee24a1c31106261a3c33e85ed277124fe7828e23078e3bca3afc34f1071162e2c58e110ebd24f62e893f69273159c51c4937874210fa1dbc04b235a024c1db834f00611d4e07189a48e27133c82c41cd876e3eb20e5c22300b715c430b85f8802b012c00a400d8b261c9c3898753039a072c02d800c92670e848ef493181ee0e5466088bf968e22fa497c0f124d123b60a984dc84df18f413748e191c223b20fbc1b703ed24b634f869b0d3a2f6a495c32506522f32476c8ed159524a629a89278c72116248cc90512322a12492c05f281e0daa490c42f0852020248dc5e30bba012c0288410923350b45384917a3c63c1a48ac23f122715fc4ef491180f201fc154490d865627ea484c471117d04665c98ae90232302a482c90514f6145c53749058a36146453149038a7a14ec781490194020cac4f348ed953a0cac55a48e191c223b247fc8ff18422fb41928b6091ff23fc596832b177923fe1948327164923f647c8a1691f7) (ReplayFast.packedGroup 6 0xe5420e9039163d2dc626a84d301012d5e16c8314963f0e54264403f8c3200fa234c469278906b63e481ac9633111c28b8be895cf1a4c5754ad98c1e194a4c4c69d13111566352855893131a7c4c449258c52249255bc621124929a664081e917a1299656c81e9156d249634e851d18ad0dde31a837727750b8e171892493131a4c5ef49638f761322499c443284524b65ab8c768f6743649c746478f66191a488c63526d9240e37288fd905e20b49f9881491f33b2c72c84711da118c6318829d258123be3528a68852f18c414b9316918704f42e245eb8bce230c20845e38bc617ac32945039732140a36dc6db1d5d2386519831b1415236e002835112c5235e01a80331c19232e10981da916f2f4c4fe464f8c9e22da0e5c1cb044634ea327c9030c9d22de4818e7a836306c4612486387424da2422c4250c5e4b04794479f87260e1c77d4763853a4c52327ce7f0a7239e208ac13f022915164ab824d004e4c8a2a1c64f0a850dae36483bb0ec62f6a02dcdff06d620a402d85448d7f089c58c461b853a0c5a2a2ca57150a29944398a7089c311b41c584c886d713841b5805b0c36246478482ed15062fd45f7854517aa31ba30dc4e112320dac02d861b1d99138602d84e10a030bb445544e180b6138402d88ab05da016c1b588ab07761404422879f0c361afc9548b9f1d851e7e0e888b68d7f02e4a1392a5032119465b888ee86d714d41b5882900b602445428a8117522882270c0910d7d0dae270882900b602441b586be89c3016c455862f18824d521b5c2ed09c10da61b5836900fe4a8a30dca35063628322a2c545190117ee7858e6508e63bfa2c7c0392001150e32882a317d9141e07b92a68a0b10ac2188f8280b7303c02d8534831311cc0c444ff828204e4731445588422a5a02dc05b17b908ae41c822b08a70c6c51f422b8c060c6c1154421944e0c9c51d424b849623841e9c31d147d092e4708603063a08ae47e8b1e8373105c4a3410182022a5a0b5c8fd11f2180c51f4079972a2a5a02dc05b00f23d1c0c5818d08aa02dc0a6811f05d21084040407980b6308c364807901d6085460783fb08423e0c0c88e4301720f4c2a1822b0ea5059e4ff88f9147d04065f58a9480f3016c213842100f206440b38c3480f3303c02d8c231c8620a436483fb0a860f4c1158c1c80b7308c1dd88db0d92016c0c5818d0a0a141c0808e4312f203941fd83fd07ea19cc33d845500fe169403c81b902d5089606488d68373093c3cf40798a0e1154339818d0316308c364807902d726248f4858e80f3141c22984550d0e141428a818d10521b24058879f049600c42f285fb03720bb40fc90b1064624b45f0405b98460eec46d86c902ce05ac02d8c0f067e13fc1fd89330a86089403c884b122203e48f4822b0c36218a112c33f044a17e41278191023e0bb462945438776211440984ff0a8520e648088cb16e90476529811d14d9016e02d82810322308c0b38079066e0bb48f4858b15ce3c2a140c0e5017501e646d8079023e07c64bc819080b7016c1fe8c0e80b705ac0b38c2307761b2462882950c7a088c2fc82810bf6016c60784ff26fe064441c8c3d12f1016e31e829504460a041dd86c90646236c0b3811f00b6390c4bc839d1eb6145427f834f102607c44968e5314c124b67d2892d0dc131464148334922324448ef405b852a088c129805b18a1308e4148c2298a70ae478545478d2612e42a34c3d87420e741a74c2397ba10945ee8c230776141c22a8c3d0c5e0eec309879e988310ac21881d29847308c5ee4a9b863e2a6a611cc2302ce30f62158431100e30d60a68f8305d2047a618c0b501d9308e36483bb2682305e19a944a85e30bc4501831f13a50bc618d831d139d01e603c807d023e201a177c2f105dd3046339867b0d89171610385c4981f39f4785853b1e212fee1048f8e97e31b247fb477f81921dfa5f6c0e5012d2fae51d81e9144d2f8654c8a3f1456004c5304bdb8c263f4a5e9c9ef13d2004c4f54bbd9942381a139c62f084a09cc473492b967e24ac6004bbb8bce177c329493d8a32111449e4bb99cbe399c2cc8e548f0f183410d87868d7f283451a86bf13b92ede71482651ca92ece31784109763053c9f84ba7874a196a597c3a3165d2e8e0028393070e37725cfd3f914ad21d627d83ec8817143c43a427384e6102a3ffc04b00a21022181c7ff0606086c4e64b9594760ca44fd4b919dca39dc29e8ed8971f3fd480742ef85de02025c5cb9f0f9d2dde5178a07148227bc305933a96e30ac41578b7095872fec5618c1709522dda5b0cdfd10292d7640d8f1f1f9a3d045474b5b86f600c25aac5ff1fd9180e301832b13d5099e77a826304ce38c22ebc08b0bad24be0708af291d323a44974b318a7a065a38fd2c31c6506263fa81890e6502fe38f80be96230f849674755832a1cf439f872d0cee1d540934b079e72144a55dc13901ee26aa555c0f724d11a06342868091f703240cb45d781ae175a301c32511f50a2e301828a936f2aac657492987424bb21d9c3b3286d20f63038aba8d2b1a5491c405981b2016230fc61f17a50dfe358837e902f17dc41e478990c22154436869b21c11b6e4948ed88da750ec369463b87464bc2270ca830db62fd21f1c72d0e7a2fe21dec0d30f110df65888e40813b18ec04e427f8aea)) (q (ReplayFast.packedGroup 6 0x19c434180430cf205f4448809d186602f45dd85710aee466409d40bd808602742f385df017a195409d8969154e03941ee8af304dd02f62f385df0cb200445de8e051bd614f46b24043817a0cf411e8679017a179c19b86eb037204d41fa8ba300860274071818709f614d485c926681c715c42bb9199027607d482a80e31ac906e605e833d017a027411e83371b8e37ac33c85e70dd617242ef8653110615c42bb813b2332320c46d914103722e5209dce07002200141a886850ae215cc62182db05022eb209ac0eb074a00f205ec0bd030202f404e8011000a0d442f885df0aee061412c8135251201fc8a78256826b027405e8185026a31042b89279021a26fc66b83f519be2fac2c78b35027504d62ef85e70cae17c412c857124f226fc2a782390bbe179c32b8f91185e2c02086c5f10bbe095400283510ae230ea05ec0bd013a004409a8969154e02c40be8b65021904d62ef85f104aa0a1c2ef85e70caa04d461783a51be104d60088a950d0a0b6c2b88573151e0a0409a8e0681c730d400280390002400205ec5e70bbe1954137409d847a02742ef904d0aa609ba04ec0bd11b6179c00880050ae2177c2b986531c0e37ac682867f078e027205ec18501c615242aa8537000a0d442b985771b9614440be829f235a497c05e8d0b03e10a7e058810d189e49ea071c1a501c60a7c93c80b2853f179c2ef865304df00141a88c5f1c0e00442b8857316fe102a071c511030a05f413780e30a6e46b42b88577233230d464a8c8b1a16001401c8d6520aa0e9a071c6850ae215dc8cc82db01c602c414f810d00222fb400d43a780022dea137c56311060e9c34285e70bbe19644b482db185e15c4178826f15110e9e00283510be2177c05880b504aa0434109801b074e1264916454f91b6004400283510ae215cc633826f1b6a027604e8c5a881700442b8857317010f96606893484ff09fc6d940119bfe0f9419e801087cb00440c185f10bbe318213fc0050ae2380c68089151aed09be0028d6b0afe36d2008c0111bfd096e2a98b068023004411ed279030a02ce12d828680230bb42ef907b016608540aa800500720d442f7928b047a004492583e510de0e946458cdf1746006c82a827f1ac9004611e80b3109608f4059928b20f608540aa86b504b6038c4378cdf1746153c1d28c8b003641546b2801104de477c31f88c284df14dc62c423d81664a2c10a907b02aa001401c83510bde177c11e924b10de337c5d1857504de0e941ee8c8b0036309482a827f80223144800426fa0f602cc10a8155000a0d442f785df249621bc33c85e70ca60aa47b28337138609fc2058b7104dd15d6059823d251602e412d4287800a15c46dc8e071a0a24546bd423d8bd641ec059821502aa0a1c1d280eb0aa62c744d0823c850f17ac059928b0bbe41ec2f3865319160cdc82a8287184a15d411e8bb5102515d6000907b000a0d446e580390ae615d429b84cf1636337c3738c0f0272448468d42878bce17c48d682870ea517ae059907b0bce2ae42a783a50aa6477a2a7d07b01660a54945825b252a26da140cdb91a560b246bd40b385da02cc937828083e335946078d2a816717c42ef81f101660f7463040b3816607c446d854f017225a22a7c00506a21a1455f82da816707c40028351157e49bc83d8c2f18f207c446d85710a2202cc05b817d0a9e0bcc5b88c1f1359153e5da912102190a062f885df04aa00141a885711b6236746fd8d751832245a11ec513102621d40c341f1a0f6179c2ef81f10caa49e411e8c5d074a25e412b423d83e241ec00280390ae615d429b84cf16362e8c66f8c8b1afe35940008b7b0272497469f41f18bbe41ec2f38c5d074a195411e81f1047a41ec0aa85df18ba17bc2f884cf0a9e062c0c8828104aa17ac1098014847b41ec62e83a50bbe179c32a85f10aa625e46304239847208f467a48138aee15d42898813030d31762ef85f118ba318612c896904ad317683d8c5d05da49ba62ec5df0be209548d689b698b30044002803916f6314609e81391a35230e00280391aea349c4618dfa981f001401c8001027a2dea12bc5f10bbe095c00283510ae2303a60fc00520ae35ea13fd07b099e152413f458f8b1e0012021c043183e332a61dcd49187631fc4ef4c2584b600142b88c24847700142b88cfb1ad608ec6da4c41800235340688cf2987312640994969800a0d442ef85770426453a49ac0050ae224d44a4835712d12fae5f580048277333409d40438092010c6874c359a4a3232612cd491a9e33cc48a8d608277356409d8d2c912718f44494c2380da019c21f4ac189b6016a532cac114ca2b6a607cc431872277a5faced90a7e3b7a1dfca27077e28ea5f9cbf30d321a7c54c4bf394521a4c5154229804e0074012822910bd2fb603e807f05ed2fae1c383911bad1fce2b986c907764632139c7f3076220641394be995622ad24d2c9d313ca27440f489e28eb71abc4d2875a8397072c92c48dd916e2f841958329142d06e604881b911b92f7e349919d0d792f4e101819e973f00d401c8e509733099c7578e9504d238ca5bac5391d7107ee7cb81fa8be71cc403744a3894623fc34385f289231a4c34f849096df1a1c2524b1f806a1c1247fc66d0ce6128a248c69b17e5121e248848691bb24ac47f88dd082e30a41928b6e883b) (ReplayFast.packedGroup 6 0x302c1768bd71696127c5c9446385a6061a0e3c54f038e143452a82930aaa118c205454f838e1d4c2a78571944e2a542b886d994ba004c51d45718a220cbc88e8515149a443452e454f8ea6071c288879f0a9e1b645a185ff0a56158c2b886008db31b6440490a08db317fc295921322b6158c1918571116e1b6499d8a130fef004c500454f838e1d4c909854e8f3f0cbc8c29027223a055c28a854f219e458a3a9c293038d18065168a19140a127c4f64325945e286c5bb832513dd09fe1968ff121d249540b2816916b625320e3c1c70a1a29dc30081c70a1a144413f8a451466426440d8f1f0d131d9c50f427f8c0217fc0e3850d0ea62f1c13f8a790a2a1a4c2b184130d111d4e50f8ba90fee0a7a300c1c70c011c4e15693728c03143453d441990e61e9484c815710363fc478f8bf3083214be5138fd513f510668fc8fab06460c4c1888231057a00c4143837b12990c167a08c64838f14441828419038e29344418a19064e28b20e3c52f088a071c3008101144e108434f82b11ec20c6c30fc2ed1421180609d88730a2a426486588231036104c3ce8f1f260a1d9c1ab8a1d14463d044468a250c3e28a20e3c52f0c1628ec50b8621027621cc5d48515213228c419186032196208c40d914108261e743e689d30c96071c5a7452f943628bc5f38a5c8833144452883050c1628fc5308a2b17c20ac422284190a2a432c20982ed142a127c18d89ff1e4a208c410879d226e4c14549835106ae2a341ac803a883313cc18d82ed14290d9e89d86cc860b14342888713060a10642978a4d06ce180428a90cb17e6104c2ff8689178d180642f8ff102ae2d52297c3670c02289c54a91530a2a1474535852f0b0227ea300c601027614548658bf308264264344c6211046206c3e68f1f0c963eac14488de86cf297452083ab0c4243341b386890a2a14bc42246898276290220cd145111610642228753027643f454a4419a28a4d3420c87530dba20b434486fb178e30da344c4191fea1b721b3cbcb027631d2182c51114a21c4c2888305152e0eac5308601221a145486584130d1242643d286b11046055c251879d166a0d9a297cff121d219f434390ba860b2a641828bf30a5d1d4e28a857121951c4e28882ed0f3e1d4c38988751026222e4a38a4d11072ea450c48758e261fdc42f851d1485217e4a3844510be289c59d8b870d3e0ab4314890290bf251c3108ace8e271c4c42f48638656315a42fc7f710be218c28e8a1d13e229ac1e78ba890c7111409d8a270d3e0ab42e8890d18ad217e4808a11156e28223a9c79f0a1a14445208753102621164f7858114351d4e5208bcb02762972389c7530e25204e35590e90cea1b123cfc51114a21e7c53088098a2a44323fbd0e90f6719d433e86c48f3f432c3a9c2f505e624823a6ca6918091d266568e148dcf28b450c8013149d1b7e57b8b3d16b2315c5a446d994720a0451e468994a22a6430f8a9284530cdc79740418c7a0102000c001045109ce0008272890f0004243436b80020daa2a1c0010a851a160008bf08d0700045ed41cd80020732340c00112a5025e00080968cff000444e467980021fda11ac00104690d36000834c8ce300043a4433380020cca32cc0011599195e000874c8ca7000442f45f9800245922f8c001188d17be00093408bd700047f045e780024c222efc0010db1042e000810a87ff00041ff42d780020b5a169c00105a5172600092e481ff000407f45c580023eb2242c001090916fe0008f7e8b1f00042fc457780021a222bac60d0c162b6a2b9c2e905d621022b8c2e905d624822aac5bf14f1153e52f8a5d0a070a0452d437386860dca213ca9517aa29aa207c5e50bda194a205ca7514ee0a0453c43e5946207a450e43cf865628721d3ca99060b29842588a6e8023184c113801085cb1bb41138b56853f287c19589f2850f287419589f0850324745e3427f94f22b9c53d426f94a22a645378a610f664262077c0ef17fe2a6212bc76707be28e2123c69d126508f6310923f0dbe1a7450e420d947a0c9c51440ef9532294453780ef14c107ee10681fa8477140c2044239908a196a06fc2ad01bd07d6309868083e3154c62a41b987221e7a0dbc3cf10c506c612381b082773fd43e08ffc825b0e24096410d91fe222a071c1410609037e19582e4817b495440440b3806a25b204ec0370b89010e21380de80231b2c45c400b8cfa06da002c38b081d00066ff8001000a0044034806d09ca00046538051009e01342b98df71a7e321c4b78dde800b0004028804d002219e43418511000a2bb45d083e4800b1444008800100a201342b885490a962eec6538005126a33144d4867f13610016653801100a201342b8857312e626b44dc8b0b1989000602180010302001404e80110016315405982150a0902ce008813b1779002e000818501650016000818100160004021809d002202cc62a92790be2177c12c80110ae204344df827f047608e44ef800515061f5c57040b38d0a19c434180430cf200040bd8891013a236c2894005800a4a0c29d8c8480170614000c00b067a0002005c5f10d0a15c42ef800b04b225a44df82db0476220c178400b8306000607180bd000a00e46b28d2b1c0e3414000813d072602cc9458c83058208cc0058b831916363a09dce051aca14ec6fb40e38d0a))) (q (q (ReplayFast.packedGroup 6 0x12c10684ab08c20e3c96e44779c9603c40d28e7301ae3aec29b8da10ade3ae42a48ebd0ae2168c0ce873d1ba60724950929b121e11dc23e8eb5055a0e7c38587a908c226cc0fe8155133214822b8c54f1d7515be0d28e7308263aec29b84ab0ac607342a7c17d1cd1073606b85a30e7a374c4878473039a3ad2290d1a11c65073620181cd1c6506660cc88e91c95137e1fc8e3289b3069473944d18282385406781970e821eec4608eb50e7a243c201871e897f25d439e4463835e3a1a13dc20704063a1c13d8e9487ef035c0648eb707fa38ca1f9c139027a395c1f4cb351c950ece0be8eba812f369407283d9074210e404b860f26490d7e94a83f30bde46b20e6c9a3234106ce0e68fe7044e1fac0d98228839b02e430c843d044e46cc40b81cd08c605a4018835f07d20fdc33983b287ef0d7c30c8f4a87670fdc1d944639fce0cdc7a8443d857a0594859443b8c4616cc323859c884f28a40f589fc88331524106440b899e1aac8248673194a102c21e865a8817106426782150d5641243398ca505ea0834420840a88330cf4485440b867a15921dcc05d032d06be7b481af1f264eea1c1c2fd11110d9e045815c824b03dc16f812486a32a440098a5a86673b24768853d1ce90c9631c85a1110a12fa14ccf9b0a560a6218bcf9b14390a6604a8297841a157a148c20d0ab909063068fd70ec20902143cf41123109be1e18351259e0f241d484111302101a12cc8ab047b18e491a42198b12074a108cf9b0129077e191892683631aac1994101855e0c6c4be92f4807700ec54b409f885a01dc04f905901df13342688796813f10b404f905900ed027e2a9865a80f7178c5cb4077841a154c2a48017013e040403b807b03ca2bf4286821101de06c426f81df04322ea420c894681df1b2c5308a7b152e294413780ef0f4a043c0ab8635030e47e494a8bd90cfe025a10cc29f175106c62138a768203027c106801715fa143408e81b117c2040426f88730aa906c6286854921d602542b8840a813f08342a98549002e027c03b807b04222bf432d82a30362086485f8bd92099086610c8187029e047c15e840f0629086603d91f903e64a549c1802904620c5433e904b163610220d8c2b5036205ec19b83108363055499880f9056a0a44a1f81b10451027e00b820d0a92154c10c823d00ee2f8487583b9018600a404f8382847b42845f042198a1a08342a480170dae086446e8335047a2f2c772423d8dae005c10c88dd041a143457e811d116e155449286e6843308342a983248423451455a403b847a29aa00bc463038e133c28682590bfe025401d84d909ae12ac14382970a22084453d8a5114de29844ff844507561a9431182ed142a0ab45ce8a8d053220044f2831f0432005c2b7815715260cdc34742998d162854156833f06461b04179843b19523f149b3858706f10a5e143825908c6071c267809514550a1e23181c7099e143412c84d909ae14440ef869f178e2ea440d832306563c7c19f8ffd053227cc28e828683bf18842a781de84b3143423181c70a9200ec8a584d909ae133c51382110a22297454b8a6b047a29dc526829713f508f628e8a7684230a6418b41df978a2f441088bce80770a4c286851108c6071c26c84d7099e154c25581df2276096411e8a5113ca29845158a3f14de0c7429082b10d4a1b5435c8b9d1042059c546913705da00ec549423d89be0d9c40d8f1f047a153c1938a3110e628ca2a7ca1f10e6287226fcbcb148204ec52a425988c62a5c2318a27038e154c26b84d90a1a077c51d847513c1077e0ef88011839077e14c822303a630c414c82ed0d821b0c179899904a609642f086170cf2077c4da818688c7083426c84d70aa6197221ac6130b7d08360e3820d085a14ac86543218f26137c01842978d3e18a4431420d841a2984288820d14a20a5c0e3820d086a15cc19044358ee610d221dc9ff26e62a4a21ac9e5142a0c7c216846309e50c8640490ca852f143453d820d852e071c10687730a22071c30d850d0642295452f8bd5085a432c2938bcf1682160461643218a22071c30d86cb0a1a10d4222832106462bdc4a3833f21fa1e94153851502ae158c21d85431dba061a190c4450c3610b486585150a4e43f44c483210c52315c52743218c7e233436f88d1167a174c312832116d648545b344358a1a0a7c288850d102610b4865851522ea29e2106c1c70ee6071c14b850d041a1d3421690cb0a4e297c5ea892d180508360e382970a1a14442aa854f041a111421a90fc8a9f153c2228575085a432c28a852721fa262437384f318ae0c743148aa48aeb111421690cb0a2a43f451e44638a2a432a180c60b0c0a312214bc1c70a1a14443a9830105da118ca258335085a0a5a231c4630a9f0a74485446394f6204c3288a5504f22b0c3cf8971267651ac5564301838e369c0e383010a960c9614e865a86031d4c0e38301087a158a180c50d0a22152c19a85e928960bb4192830120de1aa433982f30cb607cc013802b136a4e0c23143258a2a153c19285150a4e15d44a389ed0c5226344168fbf1e46172c300457585e213ca2a7cab30aea153c22284f312561c4c59f48138c1a182c568479f966e2d4c54f84a916291d4e0e3842d15f61d4a389cbcd18ca1c4c5c44753867e41342f287b3045115be2b5856e8a9f) (ReplayFast.packedGroup 6 0x3c423d89aa8287026470a83f31245026675d854f002b03b472b80f7008a002475c81550132025c1f981471d7e08e400a8b1d08ce049c39980751d0e084c4cc8dcf1c650056756809900123ae411c8ebf002a3aec04b83f3074a0e8c1cf8eb71d663ad40c28e4b08ba050c7199293252a4abc01c80ed1cae011404b83f31b4a1e14392870511024aac5be820704f63af474a82c11d0e10040e5414380123ae41d18eb300720e7c75a83a51d6e03b472b80f7008a025c1f98da101160fa44af9337119e11fc38d8f0f0f0a0acc955876e81db002475c8da50286058a04cc0091d72065459a8e5701ee38541f9814701da01fc1c283a5073e026475b8ebf24d24adc103820308ce3a1c74a81af09b503b60048eb9028e03b458e419582ae4f520b1c0091d7205240a388ab09ca2d941d291d482870524361865881db03dc1f984670132049a04bc0091d72051c6d28096802b002475c81471b4a005404bc0d7019e032475b8e151c660e940308eba802b3aec04b8185012e2cd472b80f707e6385404c816300123ae404b814f028e00549348eb708ce31ea04cc72d08ed005670a8855109e051c52b80151c66001c0048eb9012e053c1f981930826105420b80ed028629745d38080802b025c1f98147002a3adc75d8a57030a38540b184170cb6297200ac0091d72053c0ab8147002a0ff475e8ebb03e223d452b882b1e72298428c8a54812f272c725406187ba0d7c6f840099d76065472583731cd2026400483f71d5a064c0a38da500c22a0c0ce84cb030e0b041648eb31d0e025c1f083691d6e1a2c0e682351cad01861b98195032614fc75b8061012e061a030c3731cd20654725800907ee12ac551806086e70ecc0ca819303220e3c1b98eb6871f00240a3853f2172134472b4373801213ec0ca8e4b0956051c1b990b91cae46fc55183d70a250dce2338fdd1cae0fd42398eb4832b0e3c75d809900120fdc75683f3028e0dcc54181851c2a0bb40ca4373830a0dcc70a8b3505aa395c129858b01ee4a3c4eb8711095a17ca1b9c1851c2a00241fb8ead07e606560ab81950e7e19dc94782330b16232c8fc82f08133026423e8e68813302641b98e4a88fb02647258147168e2cd472b8a5701ee026472583f3096a3aec03781850e5a385423bc73d1f0d02660a38b4700120fdc04c89cb1cd102660a38b472172395c07891bf096a4a6a030c00901321c8448783fd0a4101768fd91a0801300242338ebd08e2395c92e846d1d6a14ec255805d1c2a11f47ee8e6880bb3af429d83f30012119c2368eb500ba065c39f872308e2395c92e8e4b09560ecc734809915462c4475d405d81ae032426f8eb680133af429d83f3028e002475a838b01c6309c06b80cf0f6e3adc70a878f012e1bc475940099d7a14ec0a38ebb07e60ee423b8e57001242e47344009828e0fcc1dc84771cae2cd472584ab01e611f470a800900ba035c6c88eb7012e2a8a004c4ab028e0fcc1dc84771cae2cd423e8e151c9603cc071929b00c22a8c00492ce88fb392c07983f3019e49c494d83c3259e2a8a23bc47d08ed0ee639a872d0f7e1cf41dc8c26898f22bc3fa44778fea392a1f4c3e9073e3ad21f4c08b074a0e8c75b8eb3266e0d0c37a439d9c660fd48d089a31d6d0e3e734837382f63aea1a4c1811d7500261e183dd07c2061475b8eb31546392c06b8eb100110bf60248039070e2dea04bc1471c8618bc04b42399d7e051c1cb8393071a3adc7598eb51c860d2411c4143819e07f44ad412fa37a1e42083c1451e2e041c75b8b351c96050c09f8eb9074a04ba0a1cb351c9639a407981071d6e051475f812f074a050a097ce691d5a3db417e8339020e3adc0748b351c960514026808105d2084c0978e87020a0b241888a0282873ae41cc8e4b07420e747598aa31d6a045c39087270f1e1e2c0a1813308ce131c2d88372820f041c0c987da820f3abc75680711cd205140a38da5025e464c082810706220e3c2bb875b046a12540488b751d790e3e0a2812f00563abc17e8b351c9603e41c78e870592280a1c7c0f90426346434582f686cf125424482d28333032438b41479d7613640a38e690326066472b8f17009a0524106414787e614dc1b392731c2a051c71992930a2214340c28e4b07d202d405880c301e63ab40c981991cae013444d81c70a92154c75b863b01ae3acc0ce819725360e3c16082c90e7a1d1c743878f06a6084c4a787dd1d6a47c45848370828f0fcc29b836724e63854288850d030a392c1f480b51d5a064c0cc8e57009a03240ce82c91d0e051c1098081245a133410643e99c2a275c4ed89d5235a42648868e33104611dc3ce93b486cf066472b83e90a2208cc2a583f30a6e0d9c0ce454b819e032470a91ad1c650d9e0798233032e1cf439b854b1c2a46b47568e3306320d9a2a5c10f02ae064c9d0450783260cfa23bc13d0bad06660d28ebb08ee3adc2a98eb90a963af42388e730a6e066423ec17b030a1d24734447788ee3aec0c28e1508ee069473980d702723aec29b81970e7a1cfc39686770ade4b2c0558eb307864b3c75a85071d7a072423e45079d7605ec2a48e690a0e3ae22b7cebb010e11f60bd8e6888ef069473980d71d7604e429b8da11c9603c423b8e15032e4a6c39e873f121e1cb4391926918c6164c22186a5055a1c2c3d492c31c66)) (q (ReplayFast.packedGroup 6 0x1024438822f0a66025404e8051009a18e40f8885d109a105c77c8e6108e63c0a11cc051009e0134780881f08e62ee2117c52b0ffd023e028804b011d0866034806700d601b443e41ff80a2012c11d41f180a2012c4dd41df809e012ca2441dd80a2013433e8b6e83b7210c034806700d601b4202887c839b0fb427241cb8396257425a894883972d1c2568976833b25cc256895882e33f2c29a416f8d46167a050cf3902e205bc1dd852d0d9218bc307858f0ce20284117837b06420f545d9419b8c2a41120cac18d112e06420bccb450da1058e02580510ffe2efc611414791aa20ba000c6130d9200041b54143844617c2092c6c70662066c1118295069a094412a4107838e1572057cbf51ced029e15581b0813b027451a88ab014e3d9c5428a21015e11d44ee40af9156029c7b3809d012228845428ba911362a02053c0af014e27d4455809d146a21945108501141a131499d8a810c0a1c0c53e40af9156077c053c09d146a27d454283290a023ccc506409d84b22a1404e80a71501027654288ab14ae219404e8663148e02bc792882110363c7c7f88a2113ea1a7c19586290dca145442c8a7112320a1c222845114fe3edc50640af813a22ac43280af13ba1afc8598613016a19f410c82e4815f02bc455409d82da29c40ab8a57013a03b43318a4681db182c59c409d915605b45388a57088a03b4523809d0f8a1404506831f13ba0a8c3098a211f2e3edc53f40ed93062774057c31f05da2832053c6d714422a1434f886517522f1c195881b13ea3c7c8098ffd0a2a09fc48c409d82ae05b49b88a7081330e7c2a491ce80c703ec1b38130801b38d40318e2d001a060c720400d80c638b400681811c81003670580631c5a013c718804d1c5200840358e27026e0264717800d013a076c11980a701a202ba04ece27009a38a416085930e4e013c718813700c638b40288e3b000e3914101838d118e02ba006ce0b001a0b0404e40af867a0022006c04d1c52013c71880991c5e0034475409d9c72013471485930e421e3c0288e3b009e38c49558e44813308fc443400d9c720134714813701e2018c71680511c760084035806d0af2003471781db0132117c7208e3f06b2097204cc951022d018e0278e31009a38a4010806b032604e404e80631c5e076c47582330132382c2a881791c4e064405380af04063912057c0511c7638e41c38233009a38a409c806900da001c40591ed078e117c71e8e3f0aa60d6427240a780a238ec0278e31000e3914101838d10160f0c0534099813a018c717806b0042076c0278e3101720934004820101aa02640268e290272014471d8007006a029c71c83872001029e011806d06c5018e04e804d1c5204e40288e3b009e38c4034806b006e07fc0538e39015e05e4713888700c608cc393898503ba38f2057c04f1c6202740268e291c1608fc4438098814f013c71881ff006e0134714813900a238ec0038387014e382c2a8823f0e02221c33b8e271c824a3c0bd8e2a814f029c713809d02f1029e0278e3103fe00dc0268e290272014471d806900ce01ac036888700c608cc39389a103ba02bc71e409d809e38c40268e2900d2019c035806d013a389c053855101aa264400480ed1c5e221c11980af134103b600e8957015f0f7472040a785820134714809d1c4e164c39380350272014471d804f1c622f4c722409d85820134714813900a238ec0278e31004601b416a8e2f013a029c705823f16da0f043a883870e2238e496f80ae814f0614720409d81aa0024026804f1c6238a419b8e3705be210a04cc1791c4d018e1648592801b08fc164800c802b14dc1a180390092081c03187990f060d6c20b809d258a1ad423384da80133aec0048e73020e395c00a8eb9013211cc75a80ed1d7a05dc0c18e691d5a385404381250e321ce41c180a6824b100c1ce40a780123db473940998132392c0048e73020e029c72b40ed8132392c00a8eb9001239cc0838e5708e2029e3fa872f1d761ce40bb81831cd23ab470a808707063db204cc009069239ca00acebb001239cc0a981071cae051c0bb81831cd23ab470a8087002a4fc42728eb3074a3adc7b692cb236e0e0a00ac0091ce63aec0c18e1502ee39a40438ead020e395c0c08e4b026e054c0d18f6d05e60e0c437873b0e4a1cc49d581250592118c74a400982863adc04c8e15019e005473483f3028e3aec0bd8e4b01da395c00484fb1d7a14f40cb850702da143c39f8323146a291c39180a70b25002675d80ed1cae002475c80151cd205ec725815502863adc04c8e15019e0fcc0a381630a7a065c45584bf174e134c54080951231058e75d80ed1cae002475c80151cd205ec72581550132385406783f3028e3af40ce8163032a02540cb88ab09a612fa0cec0ed1cae0054734817b1c96026470a80cf07e6051c29a8467098d06560768e5700123ae40a18eb70132385406783f302c6105c04a84670ea9058e0a18ebb00123ae475e865b1d7e03b472b80151cd205ec7258ead1b42297453b844522c61f140b18467091632fc75a90d3058a2a3c2ca880482c7050c32d8ebf01da395c02280091d72055404c8e15019e0fcc0a384dd09b623d41d1839f06ee1ad47598a8f013a118c5844143802a39a475d817b1c96026470a80cf07e6050c71983fd07f23af475a80ed1cae) (q (ReplayFast.packedGroup 6 0x1e5420f863f034a041a044cb89058a2c145c9860706ae0eac3ef879d23060f248bf820701a60e5c11f80890b9a47140d5423f97260d5c303879d22fe0eac1e480d30fbe460c29b88f311ee190420f90370f4219dc16887a90f5a3f94410935f0daa08fc94642d1888a0d5c2dc813f08c107165c988110f92209487d41ab835617340e242c597122e4c5d78baa857f111410d82af060e1df43e484f485670ec43384299846205a418942978a320272092c617024908e62a682388487506c085818a817b15b441240b78a2202f412183eb06c202dc01142938a361a74410881b0f6a3c7c7ae900f06da24e2148c531105505ce19189bc8163134c26a8021249a05ca036c4cf045d00a60148025016201b2143d09b08c109fe5308a510e3a2a3213dc2071391099633084ee84c3035c56340ff81fe047a12ec68b0d524344824936721e60bcc967837884b3069c32d8565054e0a940334255834a087a128c42b0045058e0b181b2849b4a744d7864a814303fc9e7400d801a0282000c00d0001041e00681068473003420c422f801a0a42112c00d052d06ce00681b2843f003414c409f801a027a077c00d01dd071e00681c6841b00341064219801a09fa03bc00d00ed005e0068016802300340084135801a04d20ffc00d158107d60068b7083e3003425141eb801a3b720efc00d0a09077600682ee80b7003402d41db801a2c3a0eac00d1241069e00681a683a7003443541cd801a07d20e5c00d09ed06e60068756833b0034413419b801a0c220b9c00d0cb9058e00681d482570034329411b801a1ba2073c00d10b102fe0068850817b0034219408f801a2102046c00d023500f6006803c810b003441b4081801a20a2036c00d101901ae006844e80d300343f34067801a1f72028c00d01cd013e0068796809700347c14031801a00c2011c00d0101008600681d2803b0c5c00e8a2900420a048758a248043007451485ff0d9a20843e586970a560d2c04e401d9ece007200fc531143d00764f485ff0c7248d422c8a1706464cec1768a00801b0074046842d10e2008400e808d0846007c34e800d1ffa20b437d90991099003600680210046147442e402390c2145400e8021011a0144025842d11c60eec48d931310e221247ad87f3107621b41948906803b0274010801f0a36023400e8023082621b480788330dfa3d3442a404d8bfa2be200ec00d0042023420988ab03960074027869d0a36019c4a584470099019e01088ab001a072c00e804f0d3a019c571898e80cf023420980210a36151a027c00d00420234209894912ee259422286930a3201365c58540803b00344558021011a104c00e8515009a25242a38976809b008434e801d0a2a003445581cb011a104c0268c230a8202143e786291e3e1b8419181df11a6151c45e404d801a01a40468c4b0a1e023a00ec8ab0042007c28d801c803f003442e401d801a22ac0e58069011a312c786400d80ce012c046801f001a0694026801d00a212842a984670042013c43088551cfa3aa473280c91b9e04ac21684230f4a0b7c5d48a4c80cf007c026801d011a014425085531e75007e028804d003a1284034806d039a0274028804d003a12842558021011a104c033804f009601b4035801f087e0ec47e584110c3a21b434d8084803f00840358051009a007425084ab011a104c0278fcb174a150479f801e80d71464430401f80420234209900f169a24ea00ec163017e0234033806d003a069421f83c3009605dc0ba837c803b01b42938069033613940b1808d00ce0fec1f880bd017e0074a21801f02e6171436583c3009601ac0ee90e905520cfc186858f0d020f6c1be419b82c6149c01080bf017a0234a21804f1f96055c28a841300a2013435584bb105a20cc7df86fb0dfa066c252844109e22f1c4c5419b8a2a12ac2a08bc7133d058e0468425017902fe293851500421b5c02780bd240205c43c440bd8a2a0084027884d1f962e3c43640859eaa1b72011c63500a2013c8a34021804208641498633011a104c2168b4310da21e4421883b10e217fc21d402184320234010842500a2012c377851301790086028804b0dde3e6c31c80bd0c661b1c0468067003e008c036843f1be2058c1e183d107ae0f6c28a8bb508ae163c05f80211156066c04289b880431b1c00f80210d4e22d434586eb0616164416882be833702fc5da808d00ce01b421f83c300a2013c0cd881f1156021465c40bf976a0234033806d087e0f0c028804f017e267c0ce881f137102fe5da80851336259c05f8996810b2174025800d011a104c028804d113e00cc06380850e2206e44c389550fa23d320dcc051009e013474f8bb9103e08e40dc85b5263d02fe2d78238817b3e6c42e8467176a023e028804d0bf502360ff8871011e0234028804f009620ec19b8892811b023c0f887ff0a2a012c006806900ce0144027806b00da076c05e8ea11d4621f406683891b1a188c191841b106220b47ca87e903d6002413086450c861ff43f78345011a02fc1b841eb86460a2419d826b1ce2087c11240bd8096003413280bc83b7012c027804d176e02f619b8008811f023c0f88218811f023c0258051093607c4033822f06ba210c0278051003e0cac74d81eb10da18d405e85ad03b61aa443c422f811e20ea112c139044907c60ff80510096) (ReplayFast.packedGroup 6 0x3b4423d804501ee049c39980511da600241048b5e8127036c04981590185056e0e3855e82b346b40ac85dd0c2e0ff41718ec502b639d40c18ece82b7056408c800901263dec7468205235a184c1fe8ed107f23b1c0ad809d125e14ec765415b8012035429b82fd027204f472c8b351c9905668d682231b760ffa08cd1ad1b760462089cdbb01ae03540648ec91d5a38d408991ad0233092412783fe8227035c76483dd1d9d04461cb8ed28203035c0648ec907fa38d207ec1811d9d03b60bb8e6a81d70ef48e040ad82aa0774271401b842a0e84075801a8157035c59840a9874a472a044c2ed04b9000e06b800280a703dc4844037806e198c0548089006e06cc0298c288153279450a831f038615e40f18e8c80a702a4044803703662ccc31180b90a16022401b81b30b5e28e402990fb1042285422280ac815328540448053006e02a405540ad9e822f0c2ac8c12815730a4222912f15963cdc0f688210b6e16bc6158a390d5218dc2d28bc30ab20e0460940a980a6111450a803701523cdc41088230fbe02ac3138fb717ed02ae0298f37104211145158a930ab23d0453740a98d9617e44f24089942a02244f282af1325022601b80b9142a2a5c2fe831b0daa44bc410881b13fe1dac7ac942b02ae040461f810f0376061c19e825280a715e40298119006e44bc5a58c0b1726181424f8bd680a72e4c0298ae9063e070c365803701122e4c0298ae903da32745c9805315d216bc2db8c99193e1aa499e8b4b21ba3fc4874816502d2002a044c8e70bce0a2410b824080a706cc01bca61011202a4222835700a606d423084650c0e00dc35b88b301fa1f7c8c182c7103900de0568111015211141ab81b508c200dc7a083a6806f02ac01b80a901121114076937102ae42cc33e867506ae06d48bb846082230224054844506ae02ac01b81b508c212ac67480ed26e2055c3d990b2815b1114054808906ae06d423286070ad202b445980fd0fbe460c163881510421d3a07ec8231e4902b602985af015600dc054844501121a8c0768bf726e2055c0084037815206d40548089088a00dc076937102ae20441ab846508c203f43cd879d0f1a208c056918281fb0d5c30383ab079220f429c81a5184103b61ab87c70f8a1f243ef87ad104a460c23280ad85923c92054c053011202a42bd84450ad22f347d082ad245e02b438540a9806e300422280ab00a602242b480a90f5e1ea43d687df104218142c286d5058603b438540a9888a15a42328605015216143ec878d10421b5445980ed979a48bc056c6a3060a3112054c605088a11940888461044e1b2c4a08945046615a427381bf05920b1c36a8821102a1a4435b8c6b01da0ea41d780a90e1a1a0c0568c690b5e319431a85a5259e3b0c70b85130306005a076c6050daa206c7f28821087a12ac222856926be13bc0ab851508d2311485b81f081530eb41d786f2806f014c04480ed0afa00dc40d9202806f014c076857f011206fc2be8037015608cc7f28a510756044c4b081ab063603f40b09065104605640ad8449015106ae08989610112014c05580ed14a23d642bf81bf0afa00dc15782330ad206ac0e0870b0892112c27483ab055e0c6c07e830710460884054c79d0dee0f241e6871101a602a20e0c96107563f9433080fd09ea208c0ac815b0f3a0f241e6839701a6070494641ab822625840448053015603b452883ab1fca15fc0df857d006e0abc1198569088e1c2c07e847909ea208c1a3815902b61e7437b83c9079a1c44069928c8227022402980ed14a23f942bf82af0ad21114408870b022611bc0d541138112014c0768a51088a15fc08981ab835611820e0c7110f0a1bdc1a3859506e9044e0448053055e03b42be857f14a23f944088569088a1c2c1d586b702260f243ce882301f9044e02983990112044c16881ab8f5a208407e41138a72071207ec31b1e4903b6044831b0c0a03f436a40ab80a602242bc85690356046422280ed128a250456d8c010c12070c157831904360784840905d17820914104823f038202ac0898711059e1ca43ac876d0ed205643ef8f590e16161490683550dee1c24170826303dd08fe10d8319055e070c30487050e2208fc60d824483df165c0f7423f838202aa0f0c44507320e4c14341c18632021c1d782be81db15e40d58119011212a42bc81ab02320d5c30383ab00a6022445488ad156603b20d5c0890af2139c52881c10a2607840e1831f035507865748baf160507064f28089063e02240e18a51034a014c2bc84a90382005c64f85b7013e32720e0c1e31d1506ae74581e123f2055c13f40ed8daa03b441188210fbe1e743d69183079a4c1416881c1010e0e5c0698d7c820f10a4010405394a2041c04483ab14c211143a2839b155e014c84e80d30fb21f8420b83951fca1ec49b885b905a206aa0e2c4c90a3e1eda0d5c3570bfa12a45f18b63251a22cc388846f12c5041e0448107193a29040f68ae903560c6c60586650dd906ae0f68ae90c26181c36a882310361f7c7ac934b03761bb43a58c0b09022d2a083ca5101122abc3c688211e6e2abc3a287d91fca4dc4222839b213a0eac0298539072a034c94687150f4e107a044cb8917260eac22282c50a6e071428a80890e8a2abc84e805301a61f643f084ab072a104c7f287b126e216e416893ab0e4e))))) (q (q (q (ReplayFast.packedGroup 6 0xd4022805100123b4c06c839717f500ae73a80071c9a009476480d7000639640788137163a119c1f18126804b000c72c80071c9a04dc0128e6b1d9e00ac0c9818707ba024c3bf8e3480570e9473a815309ca03a4010402581162cb423380031cb2001c72680f1026e049c396873d1cea04045fe8e1880370f5c06d40198df21cb4037400781fa001a007c3950035001e00780031cb239d400c8ecb000e39ac01285370156374c2398ec704720fd42b240259cea003c28a8019000e39ac76781851c320094765908700063964015847307ea3b1a015c0cf00062aec72c4025810e033c01980031cb203dc7658139008a295c4559271266632b4950819708d612bc012873d16f63b1439b83c506a6057c0ae86f309de086c15881e7037a06b2012cecb00063964233847300c23b1a00cc00f003215247674019829e000c72c8e7502720064767817b030a39ac70c80cf195a065c233873f050602a433b8ec50b1a3b2200ccecf1cea044c0a7800f0006396409c8dbb01323b1c00c84dd0506136c05483851d8a3b2476980150049006673a80031cb205ec735813908ce2aac39781850cee3864043812923760f0c2738512801f39d40018e591da2003c29b853d0a763b247678ecb074a05ec0a784dd1cd6119c55581850e5e386433b81290786096a007ce751da2003c76780031cb204e40bd8e6b030a38640678cad032e072423387431d8e00640a780031cb201146dd80551da601d4012ce8d0b9247a200cc14f1da60e4c1cb8ec50c9a3b22007c225000623e47658e750006396409c83b9155639ac003c17b1d9d000e003802500060064007802b0ac6295a015c00f004a001c08280190006295a007c0190006003c0128e7524ba45f47268cc71cd5006600780251cea001c00c8ed08007003c0128e75000e3b4400180198a7a14ec7648ecf1d9605240544003801e009473a80031d96052400c8f5f11ea13744a783a3074a3b1c7628ec91da6012401c917d0262018c735802b0242066410482031c6a3ab413a8e988033000c765802d00ae003c6dd91ff003100b60128e750156000c7658149001e3b1c02480711d920e2492e813100c6393401681970e8e00d439e874307862dec3c7879526fa107c762834302320dc2038c0031d96154c0018ecb001e49748be80708157035c0648ec88007009400384ab044a009473a81410956003c0038ed10fae22ac92e93f51d9e0184763838b08da13843db87bd0f1e1e541ba836f0682470c0018ec880c32064790925b1221003e0818ec5001e3b240038ed1004a39d40308ecb0a76035c23383910156038a007c0611d96009473a814108ce02ac0038ed10a76040c7628391184e1eec3a0800f1d8e0fe447d8e348207003c7638497093a001c76880251cea0184765853b0156119c6dd813d078604fc76483d907ae06340c8810305a504fe0a080d719761f5c20e413d801e4b3c763400f804a39d40308ecb0282001c768853b0156119c1c58c270f6e1ee43c786770de20dbc7628341001e04f476483a106c639d41e183d916d2386209ec46700c23b2c1c580251cea050405580071da214ec61387b70f1e0dd43de87950007035c001841f023316d47694113819e044c70c40fb8b323a62030c0ab004a39d40038ed101f614f476483a51d9e124c76384671b762cd494f870f1cd600b48e18ed31d8a0e340c3834300c2044c02e8e3481f70274055c0251cea03ec726813d000e04642b184931d8e3b2429b84670712009473a80071da202ac3a3873d07861e3c97592c51d8a0d049be40fb8232001c0128563091212546dd80fb05a50466012800701e604162af842d038d03ce2a98ece80c705240128e751b7604f40318e4c8193035406780c91d5a386471a8423023101c60c5802581fa06940128105000e464c07980711cd503ce7658e4d027e119c76483951da214e461387b90e4619dc07993ab1d9e3644160818327ea2fbc70c86ab01a622ec19e928d0786162c87683690b0e1622082cecf011639ac0128ecb0302060c7268e19222600b48e193f501e604fc19e8ed300120e64068820910a61c1a066c3f91d8d03069fa81b707ae24dc9678bb2804b06946dd81452242444c0828025074a195c2724025800e4484249870f004a3b3c20480dd0181032e0c18e1881831024061863d15ba101a045c1771d9d01e6066815880370ff47644007803605146dd80791d320ce40038ec080f308d4336820f216e30e401592d2800f01e471a81b51cd6022c00d80cb000e09a40df80c10e360c3c59a8ecb1c9a3b4c09f8399163d032e06581ba837f006c10081bb867a3ab20dac071003501e600d9193003601c46dd82350cea123c24c8ecb1d8e0cf419c804900123b041888ecf0302060c72688d7027e0ff49638ec91da6196c02c864504be01e200dc01b245906ae2018e3482c318fc0e3401b82c2006c735810182fa3b3a00dc01b1b7608d40b08b351c9a123c76584991d8e0e2c0248e750282119c08080f31d9e36449fa83e10a4e03e461388ab0f7a1a2c769836900ea3a3200dcdbb046a03e40b08b351c9a123c76584991d8e0e2c0248e750202421c76783dd02fa3b4c73580f30036002410485db216e4fd4016892880373b4c726801b0a8a4fd413d8e8c82c32cd485c818682b30fd476440db812638641fc8ec707fa) (ReplayFast.packedGroup 6 0xb5c03580770a2501560b680aa803f094c4bf8a9d044e2c8c04b82d91e5e0c5402a90b90d66007c02f93d90941007e04b825312fe2a7455082271646232416c8f2f062a02a402a86b30cf619b419c86cb02da10f40b4819101562ad424381cf003d02ae112851280ab0b6487491c7067201542d340a9a6fe053417b40558d6202a40aa80550b5102a6112809900b5025e54e832f012d02660b68512812f50048834093829e0a940dc82a710de08ea045c3511471021e19b8fe280eb0bcc03a4079a62a063203ac2f5011e0962038c20d0ac901be06c80d11c3d019e4f289db0a3a2762024c6a720e500e618d8002803f0d3c0184005800a0ce483c400580de019c3538ff90a2a001450c8a1b09e6007a002c62d00663d9c45190790646019c03786a71ff210e432d82f505da0bcc002808f05620c0c3bc876b00720124166810f006d00e6019865b01ca00e2037c62d114600cc176843905e1019e01988e6800b228c00240499402280c16e89ce800b0014517403380660cdc83c40478092011c75040638c2a02da030c0d5012d015e10581ae80a7072c66c4051888a23f201ac6870ebd00ce15282a7067a01440198067041a01a2019c2a70042014420785e3066e00cc92a8f2f062619d433e868702121b147428169006100ce02882a705ea0bb419b829d05460cf402b805300c202ec8d6818b013a00cc01a80990475018620785e90bcd015e17a82ed0bd2047c2e480350139014e028840f05da17a4151833d0bce00dc0194051854e00e62158020806f299c0c34035815e092c843403385e20ccc04e402d806e2a32015ca17063a2742013c167142e0ca44f4402594020c6c50b401b88a6285200cc60302cd003e5018327142900160038c15000a28c42058a35000e0a8c3098f97147228fca29869b145a2b8c2538a330646511419f4005800e000c0028c15013a069c44d8c16800f0bc4001400585e2305451f9453052642645164003800a000c0898e748007009476580031cb2001c47c84731d8e06ac0128ecb0006396400384731d8e23e403c8004800f001401280031cb2001c7268137237e3b3c9fa8177030639ac70c80d3018e3b2471a83a1003500160128ecb000639640038e4d01e200140078e350032421c7678027095a060c70c88a700dd009e0018e59000e39340788137022e000c72c8045000e393401a8137004a3b2c00c8ec9072a1c9c7c780050066421a00cc00f1c6a009476580031cb2001c7268019004e06247634027801e001429b80251d96000c72c80071c9a0fd476888f90a7639d476780e9018246fa00cc005004a3b2c0038e4d0006396425984b7237d003e00280251d96003c76885391d9200641c580cc803300947658005001e3b4429c8ec901c23b3c29d8e75000623e472c80071c9a04dc01a804500324fd41eb91c3004e4b3c1a086f925b63b1a00cc0251d9600140078ed10a723b24070853b1cea000c47c8e59000e39340788137006a01141fc8ec700561bc47628027003100ae0018e59000e39340788137025d009e1d08052801f0094765800f000a00942018ec707fa3b248438ecf02ee03740128ecb0006396423980071c9a04dc01a80451cd6060c70c802b00fe00b476980c3004e00e437c878f03e603ec1ba402b805600140128ecb000e39340018e5900a603c409b8035008a021c3838051068204b2029c1fd02a2008a028c035263e4b82016c25f000639640038e4d026e00d40228ed300b206ea015c025000639640038e4d026e3b149fa83c701d500160128ecb000639640038e4d01e204dc01a8db7005600b422d80511d8e0e2c00287250e621eec98f811523a61324156875d0f56081c82f4005800e39340018e59026e1d043d18005032e39d2002c0251d960144763838b000e3934015802d1d9e000c72c80f1000a3b242ab88be800b3b3c07680251d9600ac76780031cb200142a68930800b009476580511d8e0e2c00380031cb239340788ed100a6107c00285b31da501460128ecb000e00ac0168ecf27ea4b3c1e183d71d920e5402891f3004a3b2c0018e59000e393401a8033263d01460038025005a4fd47658ecf259e0f5c76483c31cea144409f402d8006396400391bf1c9900ae0128ecb000639640038e4d01e2011447c84731d8e00ac01692ad02b100b601680331ce900e610481ba80670cf400482091da500b601580031cb2001c95e8e4c8057009476580031cb211cc7638467000e4fd4258802b00c22a0a015c0251d96000c72c84731d8e001c9fa8aef259d00960018e59000e393407881371b6e005429b80251cea02ac015929b032e1cf439f872d0e461fd4631859308860ab491787690596081c769402b802a009473a80ab0a6e000c72c80071c9a04dc01a804516f604440798ec8804b069400ac0251d92000c72c80071c9a04dc022802b00fe0e141d1839f1d8a3b1c7698ecf00661fd423384db005a00540bb8e6b03063864059820704063a340d78e98802b009473a8ed31d8e3b1476480031cb2001c7268137006a011401c8e99035e3a341038015138900e601a804504062a1a019ced31d92000c72c80071c9a04dc01a87330e5a1cf4016819f04123ab419e8bf91ce900b606b80d3019639d2015c0251d92000c72c80071c9a03c409b802b11da119c0938733000639640038e4d026e)) (q (ReplayFast.packedGroup 6 0x43a415e925f1f2600bc04d800a808b010c76c8ee71c9e011402c40738db603f4048403582220b6a009c03505da004c19e833900e6020c7cd816b00fd020e0cd913503f2049a03fc33d0cb612ac36d8a95152e18a45ef40738cb63e6c03986db13f501ce07c82710d9644d47c282b5090a121c9249312806b068c01a82f32251004e0d1801302a600d403f82f309c900d60fa8ab48027425c12f8153067a196c19c82ed05d2451400480d301ba008c43783a309d6036c04b8277021604443a582db00e61a1c15b85d9076e00d42c5808300260a3c5864111934e4d8a085c3a3030205fc16a8b2f127e459c2c58a6481b70e8c0fb89131ed21b3c0c082530b1624fc5978a6481a70ba40a9833d067209f40d1886f09d6042c48940cd9daa3b8c76c8183078e386a03ac11300e902c654c80cd14da02c44398a5e819b10b408981a50a4e1582060c31d0f0d02c606680b10182068452a8a6317ca09e453940cd818202c47a081a12132295453a88230fbe09e48578a72818306843318a448163330c53c406b96f20834425403f817200fa02fc06b21f62f1c78e86cd0b8e02c402f829681631b5c8708acf0d361a7c5f98323144a289c511856720de1a2c058925a80d71b5c40d8f1f00d6030428a90e1201e1a7c5f98a252036289a060c81b1fca01ac78f88210f5a208c3ce8445043214bc06080db113202740d2811301a5030631786cb158a177c960406b90363c7c09680db00d6149c060406b8bfe1884222809d052e2b7c0358b851fb60c8c0ab81111449030641087cb034a2d4421180c10922033411740db94321a7c7ea90e101b627b2096c81b1fca20843e587ad10461e7422286d71132443404e8515034a034c060820d17e6033602e84ab0d79017e87d9099178e04b402f80cc825b292413c8a4c81a7182c22280d282532784a358a3a8233133c0d2852902b501e694a807881931bec36840ad81922a52018c32f137a00c2021d22d1cb500c635686a70d5e19ec33e86c7065e04648748f2f24aa0c442f285ed0bee08c40b2803103ca02b40218c52824f0cfc9248b98808705f40bb833f042a2b5413980430551048625a805d197102b61428be91d0a02b208cc32f220d045e02e8a9480bf184429382b300bd04562d788d91f5e4262089c1a5013d04463468313062217b411882bd06fd04365198777143d042e087810b09a60082085c18102fe2ec41f7810b174e2bfc086410b830205fc1f7814b0046084c32d8aff0215043e0d284db021e1b1c35382ed0d860282087c4db0302052c17686c10d8603fc364896b12323c42086c93f1499042e129893f0b162b5a038c1a500e104260f582a3100d04165178a1b140e1ddc5304103857a00c2080c9d11402286c50c84a9144503f6012800f08a60c9c1b28a3081f708242e140d181a2280a07bc6e71481022e0458a2481e7285418f89e481e343ec53940ed93ca076454640eb94f628cc3c08a1e81c73b7c772853b1ced038678f91190e15034650987f7140d033e0678a7b01a2294402e8a6117c217fc36688250dfa02040b6850d01ce02745a385150ab503460ce8be0819f01742ff86cd10363c7c41087cb019e03440708a1b050228946e293650239038602e87cb03d2095c6e2811d26ca28ba068c6891465033e40d8f1f106a0c8ca2b85151042074c14f8a1f26f643a41ef816902ca19f453a86370017002c2d2405d8bfe017454c86cd10363c7c0688a3d019e29e48098b28819f017454c80cf150614645f98aea81a317fc366881b1e3e01740688a9880bb038c23385ff0d9a206c7ac88230fd23e540708a3d212e4b1c4fe8f41164e0c8c10e8a9114521fb4213816f10d21f8c135826d071a0d14146805c81c7038c0678a8314da17fc366881b1fca20840708a3d01d629e422390150baa23bc51440eb82ae1682071c0cf150629b42ff86cd10363d647f280e1147a477453c80e3280a0cc451487e313f9038e53685ff0d9a20840708a3d0d5a2a4451482b10d42297a070c5ff019e2a0c19786cd1036038c7f2867d0d5e0c440708a6c81c70cbc07192c714d9038e40d8fe5065e033c54180e1062228a415586a5280a2c6453c40e182ae05b48ee8a7881b7145410c40d38756160c3d240cf81a6033c50982551532451457b8ba91451034e12a8a990bfe28f4366881b1e3e03463b38a28819f033c12a8a99147a1ddc51440cf84aa2a64001831f13c6058c0d29143149e28a42c089fc819b46ac4f04013952a2b9456480131579032e35485aa80b304dc02c40c98db2289a063c01314b1030e28d8a6c8183133c11240bb863e000a05bc8a110cd02ce05980a90cb502ce05482b5081e08a2055c2eb05d2008a054c43105d20bac128409784120804755406b8d36192202fc5111161016e410882f1e5501563d487ad1e3e2084795402f83e63e4c116401f803e016c02a807700d6089c591897f04a61b0436182d9044e1b2c18a85770216017c2678457005e3462035c05500b60654113825312fe01aa03bc16d01cd016e129897f044e016c035c2d906723cba02dc01f012e25fc12982d900d6089c18a90b9044a043402d406b844e25fc12982d9062a50cc59181c70131017e27e851280ab0bb400f403b938e00ea00fc227164625fc12986cb11920b647978315067202a400f816d02d2064402a8ab5039e) (ReplayFast.packedGroup 6 0x6748098a1913da3f545d4882f015e1dc403780df1495003e00789e7010e28047ea882d0df6026c0d985811409026e78e89ce810f003c4f386290006027436b8839010e238456f8a06810f000c00786d71072028c4f380250b022ea40438a04801f000c36b809d01ae0bc4111912f004a281400785f514162ea404d40d79fe228040ab90130d3e282c14b8f2c81a72874a2a8a1e808f2a4c53786a114c100ce023803280eb01d401940b3816600ca00ac0150065033631f8120819718fc0ad40a9815200ca002c005006503269a280328163305401940af886a00ca000c001006500360068032815b18c401940ab8c7e09ba008c011006502860fd8032813f1afc019409b8d0a00ca04bc1cd0065025644d8032812722540194091911e00ca047c12b0065021e334803281072b14019407f8bde00ca03ec5eb006501ee846803280f31fc4019407391ce00ca038c62d006501be315803280db184c019406b8c1e00ca02cc42d0065015e32a803280a7196c019404f82da00c453d85ff00ae014c027404385e60bd402181d509ae076c57f404f94c2055c3d286cd14a2206c2888fe522c64d7c28a83a90536013c21183e702ea01b202bc16d0c7e00c453d8a6102ae2f1c0298fdf0f4a206c4ff87f914a23f94288816322c6279428a828b009e3d04603405382da00c453d815714c21e9452882b30c2a4514016400b8016441c02b8002801719d433e800b067e000c02982a100af279c18f89cc80a70bcc0238051006608f415490110366014c4ff400b80161b12023c299002a0cfc0d1800b1812008432d8c4d18223cbc61e804680a727cc09d89ec80a301440298057281227ca02bc05f13dd014e01889fe80a300c44ff803100a227fc28e89f080a327cc4f8851b11c60272027c3b108460a6c1f39295081a18d440c8e5c809714644f940478576040a017c40b005d01160588116808701c4020c42f020d00f628c86d10192206c4168fe504ca1b72019c03314b900ee37d912d100500de256919101ea120c56387b501ae1f4a01ac05b01c2201440d912c806700d454b803305f2289c210869f0562247c2218a6b16ba00cc01a8a97144e1ddc50882f908420ac4094909921f629340468a88806700d40198a971476289c34f8ae314ee00dc41686fb213206745264037806a2a5c0198a270d3e2b8c53b8a3b202614ba01ac0330a6e289c01a8a95015a2d1c34c832f223a16f428a8a77214a2b4a01ac6391ece116491a89fb064628ec799861e8067027401989c1152e238c53b8035152a2f5402f8a6a806b00cc4718a77088a270454b82f9034a0bb45138a110d3e0ab401a803b0ba21494028831f0b762784191832b228227ea01ac1a5005d00ce51d80ad05da284418d82af144e00cc53588c5023229dc54b8455088a1a7c7b04033933a1ae40b98a96806300c41979124802b198c01b8033006a22ac0218041066e005401a85130a5a074a00ac33700821b2c0198035002a1b5c151833d007a4fac0b6924f06224e0c33a867d0142061a020c037006600d44558015053a0cdc19e804500822e42022c037006600d445580450a26010a022c037006600d44558015053a0cdc19e8041015e14b426d4037806e10ac02740418dae237201bc135066e0cf401980351156005436b829d054e01f408485130d92014a01ac2a5006a04d401b4035854a0a9c038815510de178c01a8239179100d6151833d109600d4049403d8a2607fa01bc041011d005600a803d006622ac19b930305460cf40228047006e04d479c809915aa008c199403780ae00cc4558045008e0cdc98182a3053a0a94153833d015e193c27d88dd226a493c5f69383009600da02bc03311560114364833726060a7419e80538a86014c01b80e303a62372029c2a503bd011e19b93030546014c0118002808b00cc45582a7067a144c084842b008500d6151833d0069010e19e82a310962f740498035a35a00d201ec015054a0cf40778041011e027c2b24015854e0cf4001862f002a10b40218239045e01ec01e404385460a7419e884b0aca01e4049401580660cf426d804303fe144c45582a3054e0cdc022801503a602ac559404580660cf426d804303fe144c36480450c5e2b645468a51153229bc5f28a60808b0a9419e81df0a8600da021c03311560a9c19e80870a62144c5ee842b02110106151833d029a01aa01ac763031900be267852702b5009e41f831b108d008e1e989e48033006401340158c5e10ac03d864e8027145403b8918801706940a9800b01d20e9401180212251002e00984db002a00bc0058153067a0024009810f06721ad417682f30346008c437838507462e7c02080cb006a011c94a897b00de08ac0218ee70db6393c7b58ed7026e166407d4035a326002432d8b99008a00d4589908905be2cac592836516410106011837703f100be19c89270026025419c902700160cf432d802f006b07e45cc89fa805f475c1d18285012a0cf4087865b24924a544bd818f077e2bf40668a4c8017004c087833d0672002c81388f10cfa1a9c8eb8ab117d20e8c48980348017004c26d82ed002a054c19e8339001609f413b80dd05e6008c02083a302221d2c178400b80261b0400a825f02a60cf4004810f0cb60ce4107800b0346008c43780570746391c03984550089002e10792551fe2))) (q (q (ReplayFast.packedGroup 6 0x28fc00d817880270004530809d281201f40ce8a6f00262f1c52884ad017900860009013003f006c001400b800200340058a9917e6000c079801b0366294484c88210f961f94530400b80020034005801181e6000a005c09d000200340088a3f004217fc5e388230f9a06cc5288417003e0a2419b82950c96188c005401f800229ec04e8bc710461e742ff81b314a2105c9d980a50f9a094c00f897f1f1a05c4546804d15250086000800d002228fc00a8053013e03940118021074201ea011c001003300b453d4011800200e450a400f9e3a43ec076400d8002003c0068011016628fa008c2f9001e003400a80010006008c03690f700520254001802300da005400489ff066a02841338b8d067d003e006800f002a43ac86983f500a5003e7cd800d000a005404e8073001e29b4527801114f2145c8868a5e80230034002800f15221684298832502f6428433584270572136c753400f801a0014018808b001a005400780710062027400885b100ae01ac0638a36802300540398005006203dc34c80150012182c84c92311046208441284c1096a130c3f487cb0dfa215c42d886913e22c5c85080d501b20b9a007c00d00e2001400a809d144a28a40078f9b143a08dc40780730df6426450c400f8b62015c0358a22801b00341768031178e003c04e811d00ba20843e580cd05fd003e006803105da01745e388210f963d049d3808a801b0bb402e8001178e20843e5800d274e2a4a006c2ed1e82017404e8bc710421f2c00081a914dd000604e86d7000203e4007800d05f200443108bc706ca208c40d87e91e3e1d9c0258a1d055619f46e28f390a5a28940ab803d0d36241c060836d003227442cd8cab15510046006800f00020b0404e801100aa00cc17c8a1b143a00ac4e8869d0a3612b437f84430c1a1b4c01b803480670274000800f001a004402a806d0e56286c50e8a230d3a146c22186050066455c17d803480ab0be436480f90dae286c02a8a2300b60eec6e2807f144a0064291405b93a2371479c8a2502ae0ed406080a71451015639589d10ef602b44f44033944618143ba814313d10046008800d05620c9c17c80010dae0bb4a35872b134900460088001001e00340f4832705f20bb454585231b8a022a008c00d013a07a417c800105820bb452f811d01860042006c033142e003c00080f9013a0ad48a28a1b00960bb45148b47001a45144f482ed14521b5c5f98629143a2394032404b89ce1b5c067836503622872019c0010066451402589ef1faa20b437d90fb14b2076478e89d680970004176804b013a003c000869f05820ae403b851500b600443e586bd14d9012e0078001228a0ad427380f90dae06c4067800d9e723cec296800d01060262019c69f000228bc01988210f96000417687e5147900ce87d8f1d146e1cac4e940118d3e016c3da805521c6120c37f8f4d1736048c130400f8006000404e800f05f20c74008803305da1552019c2f9013a1b5c14b910d214a21dc50c882d005644bc00c86e28023286c52a89d7064e17d43718a41105a023437d90fb14b1003e00082ed00021b5c0078a33143e033c53c9145015200544f98fd5105a1bec0088a75012203c2008d14513e63f5441686fb0d2a29cc0ec8f1d13b5003e000809d0dae2fcc0078011086e43e40ab83230f8500468a286d717e62b8c50d89ef13ae0cac3068c7c801f1b5c5f98ae3145d000636b80110066000447080ea8003027400780110002012c368881b00de285c156869f1b8a28c428d80e1088628ba037c00f055e02743bb80110002012c368881b0dae371450e869d0a360384221810480970004008800f013a2a6c18d804b145a01bc1b29443146101be05c9427002a01e408d8f8d132a024a025c6c92132206c78f83bb1b8a28c457a806500fe18a44f5400180220004003403d889a518c913400180660044007810d007a1a6c008800f0002403c575882d002a1bec84c86d121f60c6c51b811b1459000601e869b0ad60044007809d0a2a146c1dd804b00023ce428485ff14621104a11404b801e00e404e83bb0a361b2401e80110dae28c479d944302fa28b484c84a710461e743e6804b0c1628bc04e85150c4a031420b83cb022a01741448a3706b22a74055404b80fe006201ec011001e28e43bb8a24806702740078011052e000c01986cd10363c7c80788a506361f52019c5c70b96182c2ff803d002a0c6c0398a2c80230044037800f0096287c007806f0022012c04e86d7052e021c1968ff102ae3cb45aa803317e5021e4528a1d00be27bc31489d1063e3f6434d80819e822892025c09d0d3e012c14b88a51e5a055c7f88087010227c2043c69f1e5a192427682ad127a18a401e831f13ad02064e68b73063e1894821404b8176276a008c04b00de287c14b81b300221f0450c404b8d3e012c008c22700de1b2c0d9843d15d6005403680c90022025c0478157220e074479683230602455a025c06f013a1b5c28a8297120a08640258fd5105a1bec84c81b3148901be007901302da0674073851500de020450c894713aa18348cb40818c16426440d8f1f201e02047ea919713de27344fc83230952250c4fb4081a01e27a40808a2522d60c8c4a1406f82da039c28a9011064601bc30584a722ae465c512869d1b8a2872037d011064602040b680e709f2) (ReplayFast.packedGroup 4 0x285400d8a3f0eca0abc4108005008d002e00088c5034a01d400580110eca206c78f801d000201d40d28af10a2a197c06582f30109004600088c5034a0bc4004831b03ae28bc17a8a17000a018c1568a3919aa28b2005c00100ea281c5018a09140200143b382b1287a283a001c00311c60002001c00105da01d400181a5087a005c17a811f00860642001c00b001a000c079831f0025002e000888d000f002c003800100220bb400c800d034a005c001831f05e60bd4009843d023e064405a810700d1004e4e8806713ae44e44ed401185da002c003800100ea17fc00680190026004400eca310eee2872009ca73146629545318569048d0046310869d10e6111c8348a2f028e2962006ca15140e28244398a0a801700040d2802e800f00040d280410cbd001687a80888003003400080050062001a004ca3106362822002c00d000a0004018809d01a2002c2ff805d00121d9441087cb00222d1c333801c802317fc0188a1b145e4cfc24f8a59024a27ba004c31b001212e4517400b81620002004c48d0049001600080050422002c0068001006200140018027124e0cdc19c82f305ea01245e388230fbe02dc7cd8133007e00242898f131e1639f40308209073213fc800400b852200060068001002200040068a2b001600844ff80010026)) (q (ReplayFast.packedGroup 3 0x4d7a005c08101a500160008003008a001400380cf178e19bc410881b1e3e1fec34980071f560c8c7fe8009228a01447ea83cf03362892004c3e51e82022a003c001002a0164029400594c20004001804517c20ad400788210f964d9453780f9000202cc02787fb017e2a4a001c2ed000e00040028003111a0032001c00b000a000c003868b0002004418d88e1145e21cc0d28009002e380435582f501fe090a008c00b000a000c00080750eca2084009801700221a7c3c082ad020a2d845194013834a0002008c00b000a001c000888d000201d43b2881b1e3e034a005c003003d00160018007000201d40d288c50016) (q (ReplayFast.packedGroup 2 0x2443f887b14c228545158bf3019e0ab42228bc7007620843fc880f100a199ca1a86bb0b9e12ac25e85c1034a09340b08d5a8013000c0678001000601140048503001219bc7a08a528013139c0008003008a1a4c0028873088a43845e3882110363f9478f82810012002c7ea805100be00348b885d521fe) (ReplayFast.packedGroup 0 0x1034a001c001821f0001000e00380050002000c02285370bfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30245 : (runProg 6 (evenMask 217) (s30245,get4 s30245 0) p30245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h58 h62 h64 h78 h79 h91 h92 h94 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s30245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2018 103),Z5531,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2756 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4120 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1178,(R (R Z5038 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2210,(R Z5765 u106 106),Z2210,Z2210⟩,⟨(R u121 Z2941 121),(R (R (R Z7488 u64 64) u116 116) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4334 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1459,Z5174,Z1459,Z1459⟩,⟨Z2342,Z6018,Z2342,Z2342⟩,⟨Z3351,(R (R (R Z7832 u64 64) u116 116) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z691 78),Z4626,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z1808 103),Z5354,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2581 u58 58),Z6418,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2057 103),Z5571,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2808 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4172,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),Z5066,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,Z5789,Z2237,Z2237⟩,⟨(R u57 Z3013 57),(R (R Z7617 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,Z4398,Z493,Z493⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5213 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2428,Z6122,Z2428,Z2428⟩,Z3412⟩,⟨⟨(R u78 Z797 78),Z4662,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1857 68),Z5393,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,(R (R Z6489 u64 64) u128 128),Z2658,Z2658⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1098,Z1098⟩,⟨Z2083,Z5675,Z2083,Z2083⟩,⟨Z2865,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R Z304 u39 39),Z4222,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1288,Z5103,Z1288,Z1288⟩,⟨Z2259,Z5820,Z2259,Z2259⟩,⟨(R u92 Z3088 92),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R u4 Z564 4),Z4509,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,(R Z5268 u106 106),Z1659,Z1659⟩,⟨(R (R Z2475 u46 46) u64 64),Z6246,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3471⟩,⟨⟨Z879,Z4707,Z879,Z879⟩,⟨(R u117 Z1917 117),(R Z5428 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2684,(R Z6585 u46 46),Z2684,Z2684⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4092 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1132,Z1132⟩,⟨(R (R Z2157 u46 46) u58 58),Z5698,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2921 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4282,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1359,(R Z5150 u106 106),Z1359,Z1359⟩,⟨(R Z2292 u106 106),Z5856,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7792 u46 46) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4587 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1750,Z5297,Z1750,Z1750⟩,⟨(R Z2504 u128 128),(R Z6342 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3534⟩,⟨⟨Z915,(R (R Z4917 u15 15) u79 79),Z915,Z915⟩,⟨Z1968,(R Z5481 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2739 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R (R Z4943 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2025 103),(R Z5548 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2760 53),(R (R (R Z6712 u64 64) u116 116) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4134,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1182,(R (R Z5043 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2219,(R Z5770 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R Z7522 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4346 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1473 u61 61),Z5186,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2347,Z6042,Z2347,Z2347⟩,⟨Z3357,(R Z7843 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z700 78),Z4634,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1825 4),Z5362,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2607 u116 116),Z6438,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2061 103),Z5583,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2821 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4185,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1231,(R Z5078 u106 106),Z1231,Z1231⟩,⟨Z2241,Z5796,Z2241,Z2241⟩,⟨(R u121 Z3027 121),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z517,Z4406,Z517,Z517⟩,⟨Z1568,(R Z5219 u91 91),Z1568,Z1568⟩,⟨Z2433,(R Z6162 u116 116),Z2433,Z2433⟩,Z3418⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5399,Z1871,Z1871⟩,⟨(R Z2662 u116 116),(R Z6538 u94 94),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4068 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R (R Z4996 u15 15) u79 79),Z1105,Z1105⟩,⟨(R u57 Z2100 57),Z5681,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),(R Z7091 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4234,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,Z5111,Z1305,Z1305⟩,⟨Z2267,Z5827,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4556 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R Z5274 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,Z6294,Z2481,Z2481⟩,Z3477⟩,⟨⟨Z888,Z4726,Z888,Z888⟩,⟨(R Z1945 u46 46),(R Z5448 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2722 53),Z6602,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4098 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R (R Z5024 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2190,Z5704,Z2190,Z2190⟩,⟨(R u57 Z2928 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4292,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z5156 u106 106),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2308,Z5867,Z2308,Z2308⟩,⟨(R Z3258 u128 128),Z7797,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4600,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1763 u106 106),Z5302,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6354,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3563⟩,⟨⟨Z922,(R (R (R Z4922 u15 15) u79 79) u91 91),Z922,Z922⟩,⟨Z1973,(R Z5489 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2743 117),(R Z6666 u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R Z4948 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2029 103),Z5555,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2782 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z193 1),Z4157,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1207 u32 32),(R (R Z5048 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2223,(R Z5776 u106 106),Z2223,Z2223⟩,⟨Z2999,(R Z7557 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z450,(R Z4354 u91 91),Z450,Z450⟩,⟨(R Z1496 u94 94),Z5196,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2389 78),Z6078,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3375,(R (R (R Z7850 u46 46) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4646,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1833 4),(R Z5378 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,(R (R Z6448 u64 64) u128 128),Z2611,Z2611⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2066 103),(R Z5665 u106 106),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2836 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4190,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1248 57),Z5084,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z5802,Z2245,Z2245⟩,⟨(R u121 Z3039 121),Z7662,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4474 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1588 96),Z5232,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 Z2441 103),Z6206,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3425⟩,⟨⟨(R u65 Z843 65),Z4684,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5405,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2668,(R (R Z6554 u46 46) u94 94),Z2668,Z2668⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,(R (R Z5001 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z5687,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,(R (R Z7151 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z346 4),Z4243,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u92 Z1316 92),Z5130,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2275,Z5834,Z2275,Z2275⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z7767 u64 64) u94 94) u128 128),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R Z4566 u106 106),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨Z1712,Z5285,Z1712,Z1712⟩,⟨Z2487,Z6314,Z2487,Z2487⟩,Z3491⟩,⟨⟨Z897,(R (R (R Z4906 u15 15) u79 79) u91 91),Z897,Z897⟩,⟨Z1952,(R (R Z5465 u91 91) u106 106),Z1952,Z1952⟩,⟨(R u53 Z2728 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4108 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1157,(R (R Z5029 u15 15) u79 79),Z1157,Z1157⟩,⟨Z2196,(R Z5755 u106 106),Z2196,Z2196⟩,⟨(R u121 Z2932 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4300,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1436 92),Z5161,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5966,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3263,(R (R Z7811 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z645,Z4606,Z645,Z645⟩,⟨(R Z1788 u39 39),(R Z5319 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6378,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3575⟩,⟨⟨Z956,(R (R Z4928 u15 15) u79 79),Z956,Z956⟩,⟨(R u103 Z2005 103),(R Z5498 u91 91),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2748 117),Z6678,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2046,Z5563,Z2046,Z2046⟩,⟨(R u117 Z2789 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4162,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2233,(R Z5782 u106 106),Z2233,Z2233⟩,⟨(R u57 Z3003 57),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z464,Z4386,Z464,Z464⟩,⟨Z1505,Z5203,Z1505,Z1505⟩,⟨Z2404,(R (R Z6100 u64 64) u128 128),Z2404,Z2404⟩,Z3384⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4654,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1838 4),Z5386,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z6470,Z2623,Z2623⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4054 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R Z4974 u15 15) u79 79),Z1087,Z1087⟩,⟨Z2072,(R Z5671 u106 106),Z2072,Z2072⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7015 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4206,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1271 121),(R Z5095 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,Z5811,Z2254,Z2254⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4494,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5251,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2459,(R Z6218 u46 46),Z2459,Z2459⟩,Z3443⟩,⟨⟨Z859,Z4696,Z859,Z859⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5414,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2678,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2678,Z2678⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4086 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1126 u94 94),(R (R (R Z5015 u15 15) u79 79) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2138,Z5693,Z2138,Z2138⟩,⟨(R Z2909 u128 128),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4254 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u92 Z1330 92),Z5135,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2287,Z5843,Z2287,Z2287⟩,⟨Z3230,(R (R Z7786 u64 64) u128 128),Z3230,Z3230⟩⟩,⟨⟨Z618,(R Z4576 u106 106),Z618,Z618⟩,⟨Z1734,Z5289,Z1734,Z1734⟩,⟨Z2498,Z6330,Z2498,Z2498⟩,Z3501⟩,⟨⟨Z908,(R (R Z4912 u15 15) u79 79),Z908,Z908⟩,⟨Z1963,(R Z5474 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2735 53),(R Z6638 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4112 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,(R (R Z5033 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2206,(R Z5760 u106 106),Z2206,Z2206⟩,⟨(R u121 Z2936 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4312,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,Z5166,Z1447,Z1447⟩,⟨Z2323,Z5982,Z2323,Z2323⟩,⟨Z3323,(R (R Z7822 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z683 78),Z4618,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1799,Z5333,Z1799,Z1799⟩,⟨Z2560,(R Z6394 u116 116),Z2560,Z2560⟩,Z3593⟩,⟨⟨(R Z968 u91 91),(R (R Z4932 u15 15) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2010 103),Z5523,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2752 117),(R Z6690 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),(R (R Z4938 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2021 103),(R Z5542 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2757 53),(R Z6702 u116 116),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z175,Z4122,Z175,Z175⟩,⟨Z1179,(R (R Z5039 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2212,(R Z5767 u106 106),Z2212,Z2212⟩,⟨(R u121 Z2942 121),(R Z7491 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4338 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u61 61),Z5177,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2344,(R Z6022 u116 116),Z2344,Z2344⟩,⟨Z3352,(R (R Z7836 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z693 78),Z4628,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1815,Z5355,Z1815,Z1815⟩,⟨(R Z2582 u58 58),Z6422,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2058 103),Z5572,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2810 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4174,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1223 96),Z5068,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2238,Z5790,Z2238,Z2238⟩,⟨(R u57 Z3014 57),(R (R Z7622 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z509,Z4400,Z509,Z509⟩,⟨Z1553,(R Z5214 u91 91),Z1553,Z1553⟩,⟨(R u103 Z2429 103),Z6146,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3413⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4670,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1859 68),Z5396,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2659,(R (R Z6490 u64 64) u128 128),Z2659,Z2659⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1099,(R (R Z4993 u15 15) u79 79),Z1099,Z1099⟩,⟨(R u57 Z2086 57),Z5676,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2875,(R (R Z7035 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R Z328 u79 79),Z4226,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1293,Z5107,Z1293,Z1293⟩,⟨Z2261,Z5822,Z2261,Z2261⟩,⟨(R u92 Z3094 92),(R (R Z7744 u46 46) u94 94),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u68 Z574 68),Z4510,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),(R Z5270 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6270,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3472⟩,⟨⟨Z882,Z4708,Z882,Z882⟩,⟨Z1924,(R Z5430 u91 91),Z1924,Z1924⟩,⟨Z2691,(R Z6594 u116 116),Z2691,Z2691⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4094 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R (R Z5021 u15 15) u79 79),Z1134,Z1134⟩,⟨(R (R Z2159 u46 46) u58 58),Z5699,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2922 57),(R Z7283 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4286,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1361,(R Z5151 u106 106),Z1361,Z1361⟩,⟨Z2293,Z5859,Z2293,Z2293⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4590,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1760 u106 106),Z5298,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2505 u128 128),(R (R Z6345 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3540⟩,⟨⟨Z916,(R (R Z4918 u15 15) u79 79),Z916,Z916⟩,⟨Z1970,(R Z5482 u91 91),Z1970,Z1970⟩,⟨(R u117 Z2740 117),Z6654,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z4944 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2026 103),(R Z5550 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6730 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u1 Z186 1),Z4142,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1186,(R (R Z5044 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2220,(R Z5773 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2974 121),(R (R Z7527 u46 46) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4348 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z5189,Z1484,Z1484⟩,⟨Z2376,Z6050,Z2376,Z2376⟩,⟨Z3359,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4636,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u4 Z1827 4),(R Z5374 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2608 u116 116),(R Z6442 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2062 103),Z5585,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2833 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4186,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1235,Z5079,Z1235,Z1235⟩,⟨Z2242,Z5797,Z2242,Z2242⟩,⟨(R u121 Z3028 121),(R (R (R Z7632 u64 64) u116 116) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4410,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1571,(R Z5221 u91 91),Z1571,Z1571⟩,⟨(R u103 Z2435 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3420⟩,⟨⟨(R u1 Z817 1),Z4678,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1879 53),Z5402,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2663 u116 116),(R Z6542 u94 94),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4074 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,(R (R Z4997 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z5682,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),(R (R Z7117 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4238,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1310 u28 28) u58 58),Z5114,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z2268,Z5828,Z2268,Z2268⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4560 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),(R Z5276 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6298,Z2482,Z2482⟩,Z3485⟩,⟨⟨Z889,Z4728,Z889,Z889⟩,⟨(R Z1948 u46 46),(R Z5451 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2724 53),Z6606,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4102 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R (R Z5025 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2193,Z5706,Z2193,Z2193⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R Z7361 u64 64) u94 94) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z379 68),Z4294,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z5157,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2310,Z5954,Z2310,Z2310⟩,⟨(R Z3259 u128 128),(R Z7801 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u78 Z634 78),Z4602,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1764 u106 106),Z5304,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6362 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3566⟩,⟨⟨Z935,(R (R Z4923 u15 15) u79 79),Z935,Z935⟩,⟨Z1974,(R Z5490 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2744 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R (R Z4949 u15 15) u79 79),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z2030,Z5558,Z2030,Z2030⟩,⟨(R u117 Z2783 117),(R Z6808 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4158,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1209,(R (R Z5050 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2224,(R Z5778 u106 106),Z2224,Z2224⟩,⟨(R u57 Z3000 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z456,(R Z4358 u91 91),Z456,Z456⟩,⟨(R Z1497 u94 94),(R Z5198 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6082,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3376,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z758,Z4650,Z758,Z758⟩,⟨(R u4 Z1834 4),(R Z5381 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,(R Z6454 u94 94),Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3885,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z4971 u15 15) u79 79),Z1076,Z1076⟩,⟨Z2067,(R Z5666 u106 106),Z2067,Z2067⟩,⟨(R u117 Z2843 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4192,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1250 57),Z5087,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2247,Z5803,Z2247,Z2247⟩,⟨(R Z3050 u91 91),(R (R Z7666 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4478,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1594,Z5234,Z1594,Z1594⟩,⟨(R u103 Z2444 103),Z6210,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3427⟩,⟨⟨(R u65 Z845 65),Z4690,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1903 117),Z5407,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2671,(R Z6558 u94 94),Z2671,Z2671⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1123 u94 94),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z5688,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4244,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u92 Z1317 92),Z5131,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2276,Z5838,Z2276,Z2276⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R (R (R Z7768 u64 64) u94 94) u116 116) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4567 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1717,Z5286,Z1717,Z1717⟩,⟨Z2491,Z6318,Z2491,Z2491⟩,Z3493⟩,⟨⟨Z899,(R (R Z4907 u15 15) u79 79),Z899,Z899⟩,⟨Z1954,(R (R Z5466 u91 91) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2729 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4109 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R (R Z5030 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2198,(R Z5756 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2933 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4309,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5162,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5970,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z651 u79 79),Z4608,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1789,(R Z5320 u91 91),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6382,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3577⟩,⟨⟨(R Z964 u91 91),(R (R Z4929 u15 15) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2007 103),(R Z5500 u91 91),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2749 117),(R Z6682 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2050,Z5566,Z2050,Z2050⟩,⟨(R Z2805 u126 126),(R (R Z6855 u64 64) u128 128),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u65 Z212 65),Z4164,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R Z5058 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2234,(R Z5783 u106 106),Z2234,Z2234⟩,⟨(R u57 Z3010 57),(R (R Z7604 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4390,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u62 Z1507 62),Z5204,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2407,Z6102,Z2407,Z2407⟩,Z3385⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4656,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1848 68),Z5389,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z6474,Z2634,Z2634⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4056 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R Z4975 u15 15) u79 79),Z1088,Z1088⟩,⟨Z2073,Z5672,Z2073,Z2073⟩,⟨(R u117 Z2847 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z277,(R Z4214 u106 106),Z277,Z277⟩,⟨(R u121 Z1279 121),(R Z5096 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,Z5813,Z2255,Z2255⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4496,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1640 96),Z5254,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,Z6222,Z2461,Z2461⟩,Z3445⟩,⟨⟨Z864,Z4698,Z864,Z864⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5423 u91 91),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2679,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2679,Z2679⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4087 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1127 u94 94),(R (R (R Z5016 u15 15) u79 79) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2140,Z5694,Z2140,Z2140⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z7264 u64 64) u128 128),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4258,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1339 u94 94),Z5137,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2289 u106 106),Z5846,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3231,(R Z7787 u46 46),Z3231,Z3231⟩⟩,⟨⟨Z619,(R Z4578 u106 106),Z619,Z619⟩,⟨Z1735,Z5292,Z1735,Z1735⟩,⟨(R Z2501 u128 128),(R Z6333 u46 46),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3505⟩,⟨⟨Z911,(R (R Z4913 u15 15) u79 79),Z911,Z911⟩,⟨Z1964,(R Z5476 u91 91),Z1964,Z1964⟩,⟨(R (R u53 Z2736 53) u61 61),Z6642,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4117 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1172,(R (R Z5035 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2207,(R Z5761 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2937 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4314 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1448,Z5167,Z1448,Z1448⟩,⟨Z2325,(R Z5990 u94 94),Z2325,Z2325⟩,⟨Z3331,(R Z7825 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z685 78),Z4619,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u103 Z1802 103),Z5334,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2572,(R (R Z6398 u64 64) u128 128),Z2572,Z2572⟩,Z3594⟩,⟨⟨(R Z969 u91 91),(R (R Z4933 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2011 103),Z5524,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2753,(R (R Z6694 u46 46) u116 116),Z2753,Z2753⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R (R Z4940 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2023 103),(R Z5543 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z6706 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u1 Z176 1),Z4126,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1180,(R (R Z5041 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2216,(R Z5768 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4342 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u61 61),Z5179,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2345,(R (R Z6026 u64 64) u128 128),Z2345,Z2345⟩,⟨Z3353,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),Z4630,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1818,Z5356,Z1818,Z1818⟩,⟨(R Z2585 u58 58),Z6426,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2059 103),Z5573,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2817 53),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,Z4176,Z228,Z228⟩,⟨(R u96 Z1226 96),Z5070,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2239,Z5792,Z2239,Z2239⟩,⟨(R u57 Z3015 57),(R Z7623 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4402,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1564,(R Z5215 u91 91),Z1564,Z1564⟩,⟨Z2430,Z6150,Z2430,Z2430⟩,Z3415⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4672,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1862 68),Z5397,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2660 u116 116),(R (R Z6492 u64 64) u128 128),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4066 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R Z4994 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u57 Z2089 57),Z5679,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,(R (R (R Z7036 u64 64) u116 116) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z334,Z4228,Z334,Z334⟩,⟨Z1294,Z5108,Z1294,Z1294⟩,⟨Z2264,Z5823,Z2264,Z2264⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4511,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1672 1),(R Z5271 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6286 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3473⟩,⟨⟨Z885,Z4718,Z885,Z885⟩,⟨Z1931,(R (R Z5444 u91 91) u106 106),Z1931,Z1931⟩,⟨Z2692,(R (R Z6597 u64 64) u128 128),Z2692,Z2692⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4096 u15 15) u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,(R (R Z5022 u15 15) u79 79),Z1135,Z1135⟩,⟨(R (R Z2161 u46 46) u58 58),Z5701,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2926 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4288,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1363 u28 28),(R Z5153 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u106 106),Z5861,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3237 u61 61),(R (R Z7795 u64 64) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u78 Z631 78),Z4592,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1761,Z5299,Z1761,Z1761⟩,⟨(R Z2506 u128 128),(R (R Z6346 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3546⟩,⟨⟨Z917,(R (R Z4920 u15 15) u79 79),Z917,Z917⟩,⟨Z1971,(R Z5485 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2741 117),(R Z6658 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R (R Z4945 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2027 103),Z5551,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6738 u94 94),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4150 u106 106),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1192,(R (R Z5046 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2221,(R Z5774 u106 106),Z2221,Z2221⟩,⟨(R u121 Z2976 121),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z436,(R Z4350 u91 91),Z436,Z436⟩,⟨Z1487,Z5191,Z1487,Z1487⟩,⟨(R u78 Z2378 78),Z6054,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3372,(R (R Z7847 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4638,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1828 4),(R Z5375 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2609 u116 116),(R (R Z6445 u64 64) u128 128),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R Z4967 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2064 103),(R Z5663 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2834 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4187,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1239 57),Z5080,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z5798,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z523,Z4418,Z523,Z523⟩,⟨(R u96 Z1581 96),Z5228,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u103 Z2438 103),Z6174,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3422⟩,⟨⟨Z833,Z4680,Z833,Z833⟩,⟨(R u53 Z1888 53),Z5403,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2665,(R Z6546 u94 94),Z2665,Z2665⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4076 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R (R Z4998 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z5683,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2885 u64 64),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4241,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z5128 u106 106),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z2273,Z5831,Z2273,Z2273⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7763 u46 46) u94 94),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4562 u106 106),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u65 Z1694 65),Z5277,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,Z6302,Z2484,Z2484⟩,Z3488⟩,⟨⟨Z890,(R (R Z4904 u15 15) u79 79),Z890,Z890⟩,⟨(R Z1949 u46 46),(R Z5453 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2725 53),(R Z6614 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4104 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1155,(R (R Z5026 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2194,(R Z5753 u106 106),Z2194,Z2194⟩,⟨(R u121 Z2930 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z384,Z4296,Z384,Z384⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5158,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2313,Z5958,Z2313,Z2313⟩,⟨(R Z3260 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4603,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6366,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3568⟩,⟨⟨Z941,(R (R Z4925 u15 15) u79 79),Z941,Z941⟩,⟨Z1975,(R Z5493 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2745 117),(R Z6673 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R (R Z4951 u15 15) u79 79),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z2041,Z5559,Z2041,Z2041⟩,⟨(R u117 Z2785 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4159,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1210 96),(R (R Z5051 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2225,(R Z5779 u106 106),Z2225,Z2225⟩,⟨(R u57 Z3001 57),(R (R Z7577 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4366 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1498 u94 94),Z5200,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2401,(R Z6086 u46 46),Z2401,Z2401⟩,⟨Z3380,(R (R (R Z7852 u64 64) u116 116) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4651,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1836 4),Z5382,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2621,Z6462,Z2621,Z2621⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3935 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,(R (R Z4972 u15 15) u79 79),Z1079,Z1079⟩,⟨Z2070,(R Z5667 u106 106),Z2070,Z2070⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4194 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1268 121),(R Z5088 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,Z5806,Z2248,Z2248⟩,⟨Z3052,(R (R Z7672 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4480,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5248 u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2450 u79 79),Z6214,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3430⟩,⟨⟨(R u65 Z849 65),Z4692,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1905 117),Z5408,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2673,(R (R Z6562 u94 94) u116 116),Z2673,Z2673⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1124 u94 94),(R (R (R Z5013 u15 15) u79 79) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z5689,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4250,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u92 Z1328 92),Z5132,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2278,Z5839,Z2278,Z2278⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7775 u64 64) u128 128),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R Z4572 u106 106),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨Z1720,Z5287,Z1720,Z1720⟩,⟨Z2493,Z6322,Z2493,Z2493⟩,Z3495⟩,⟨⟨Z901,(R (R Z4909 u15 15) u79 79),Z901,Z901⟩,⟨Z1959,(R (R Z5470 u91 91) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2731 53),Z6630,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4110 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,(R (R Z5031 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2200,(R Z5757 u106 106),Z2200,Z2200⟩,⟨(R u121 Z2934 121),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4310,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z5164,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5974,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,(R (R (R Z7817 u64 64) u116 116) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z680 78),Z4610,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1790 u39 39),(R Z5326 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6386 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3589⟩,⟨⟨Z966,(R (R Z4930 u15 15) u79 79),Z966,Z966⟩,⟨(R u103 Z2008 103),(R Z5503 u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2750 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2052 u39 39),Z5567,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2806,(R (R Z6868 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),Z4166,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1217 96),Z5059,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2235,(R Z5785 u106 106),Z2235,Z2235⟩,⟨(R u57 Z3011 57),(R Z7608 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4394,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u62 Z1509 62),Z5207,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2413,Z6110,Z2413,Z2413⟩,Z3386⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4658,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1851 68),Z5390,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,(R Z6478 u46 46),Z2635,Z2635⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4058 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R (R Z4976 u15 15) u79 79),Z1090,Z1090⟩,⟨Z2076,Z5673,Z2076,Z2076⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7026 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z281,(R Z4216 u106 106),Z281,Z281⟩,⟨(R u121 Z1280 121),(R Z5098 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z5817,Z2256,Z2256⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R Z7686 u64 64) u128 128),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4498,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5255,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2463,(R Z6226 u116 116),Z2463,Z2463⟩,Z3469⟩,⟨⟨Z865,Z4705,Z865,Z865⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5424 u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2680,Z6578,Z2680,Z2680⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4088 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1128 u94 94),(R (R (R Z5017 u15 15) u79 79) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2145,Z5695,Z2145,Z2145⟩,⟨(R (R Z2911 u116 116) u128 128),(R Z7268 u46 46),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4266,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1355,(R Z5148 u106 106),Z1355,Z1355⟩,⟨(R Z2290 u106 106),Z5847,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7789 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4580 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1736,Z5293,Z1736,Z1736⟩,⟨Z2502,(R Z6334 u46 46),Z2502,Z2502⟩,Z3527⟩,⟨⟨Z913,(R (R Z4914 u15 15) u79 79),Z913,Z913⟩,⟨Z1965,(R Z5477 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2737 117),(R Z6646 u116 116),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4118 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1176,(R (R Z5036 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2208,(R Z5762 u106 106),Z2208,Z2208⟩,⟨(R u121 Z2938 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4322 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1450,Z5168,Z1450,Z1450⟩,⟨Z2328,Z6002,Z2328,Z2328⟩,⟨Z3337,(R (R Z7826 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z687 78),Z4622,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u103 Z1803 103),Z5339,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2573,(R (R Z6400 u64 64) u128 128),Z2573,Z2573⟩,Z3595⟩,⟨⟨Z970,(R (R Z4934 u15 15) u79 79),Z970,Z970⟩,⟨(R u103 Z2012 103),Z5525,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2754 53),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2024 103),(R Z5544 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2759 53),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4130 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1181,(R (R Z5042 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2217,(R Z5769 u106 106),Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4344 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u61 61),Z5182,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2346,Z6030,Z2346,Z2346⟩,⟨Z3355,(R (R Z7841 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4632,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1822 4),Z5359,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2605,Z6430,Z2605,Z2605⟩,Z3621⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2060 103),Z5576,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2819 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z244,Z4178,Z244,Z244⟩,⟨(R u96 Z1228 96),Z5072,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2240,Z5795,Z2240,Z2240⟩,⟨(R u121 Z3026 121),(R (R Z7626 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4404,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1566,(R Z5216 u91 91),Z1566,Z1566⟩,⟨(R u103 Z2432 103),(R Z6154 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3417⟩,⟨⟨(R u96 Z804 96),Z4674,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1865 u116 116),Z5398,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2661 u116 116),(R Z6533 u94 94),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4067 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R (R Z4995 u15 15) u79 79),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z5680,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2880 u64 64),Z7087,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4230,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1296,Z5109,Z1296,Z1296⟩,⟨Z2266,Z5824,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4512,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨Z1680,(R Z5273 u106 106),Z1680,Z1680⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6290 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3475⟩,⟨⟨Z887,Z4720,Z887,Z887⟩,⟨Z1937,(R Z5447 u91 91),Z1937,Z1937⟩,⟨(R u53 Z2721 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4097 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R (R Z5023 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨(R u57 Z2927 57),(R (R (R Z7292 u64 64) u116 116) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4290,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1367,(R Z5154 u106 106),Z1367,Z1367⟩,⟨Z2295,Z5865,Z2295,Z2295⟩,⟨Z3257,(R (R (R Z7796 u64 64) u116 116) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z632 78),Z4596,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1762 u106 106),Z5300,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2507,Z6350,Z2507,Z2507⟩,Z3550⟩,⟨⟨Z919,(R (R Z4921 u15 15) u79 79),Z919,Z919⟩,⟨Z1972,(R Z5488 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2742 117),Z6662,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R (R Z4947 u15 15) u79 79),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨(R u103 Z2028 103),Z5552,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2780 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4156,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1203 u32 32),(R (R Z5047 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,(R Z5775 u106 106),Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R (R Z7538 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z440,(R Z4352 u91 91),Z440,Z440⟩,⟨(R Z1495 u94 94),Z5194,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2383 78),Z6074,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3373,(R (R (R Z7848 u64 64) u116 116) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4640,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1831 4),(R Z5376 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2610 u116 116),(R (R Z6446 u64 64) u128 128),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2065 103),(R Z5664 u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6958 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4188,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1242 57),Z5082,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z5801,Z2244,Z2244⟩,⟨(R u121 Z3037 121),(R (R Z7659 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4420,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1583 96),Z5229,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2439,Z6186,Z2439,Z2439⟩,Z3424⟩,⟨⟨(R u65 Z840 65),Z4682,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1891 53),Z5404,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2667,(R (R Z6553 u46 46) u94 94),Z2667,Z2667⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R (R Z4999 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z5684,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2895,(R (R Z7144 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z345 4),Z4242,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1313 u58 58),Z5129,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2274,Z5832,Z2274,Z2274⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4564 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,Z5278,Z1706,Z1706⟩,⟨Z2485,(R Z6310 u94 94),Z2485,Z2485⟩,Z3489⟩,⟨⟨Z895,(R (R Z4905 u15 15) u79 79),Z895,Z895⟩,⟨Z1951,(R (R Z5464 u91 91) u106 106),Z1951,Z1951⟩,⟨(R u53 Z2726 53),(R Z6622 u116 116),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4106 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1156,(R (R Z5028 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2195,(R Z5754 u106 106),Z2195,Z2195⟩,⟨(R u121 Z2931 121),(R (R (R Z7397 u64 64) u116 116) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z387,Z4298,Z387,Z387⟩,⟨(R u92 Z1435 92),Z5159,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5962,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3261 u128 128),(R Z7806 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z644,Z4604,Z644,Z644⟩,⟨(R Z1787 u39 39),Z5309,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6374,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3574⟩,⟨⟨Z942,(R (R (R Z4927 u15 15) u79 79) u106 106),Z942,Z942⟩,⟨Z1976,(R Z5494 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2747 117),(R Z6674 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1023,Z1023⟩,⟨Z2044,Z5560,Z2044,Z2044⟩,⟨(R u117 Z2786 117),(R Z6840 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4160,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1212,(R (R Z5053 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2230,(R Z5780 u106 106),Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R Z7589 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4382 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1499,Z5201,Z1499,Z1499⟩,⟨Z2402,(R (R Z6098 u64 64) u128 128),Z2402,Z2402⟩,Z3382⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4652,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1837 4),Z5383,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2622,Z6466,Z2622,Z2622⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4050 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,(R (R Z4973 u15 15) u79 79),Z1082,Z1082⟩,⟨Z2071,(R Z5668 u106 106),Z2071,Z2071⟩,⟨(R u117 Z2845 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4198,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1270 121),(R Z5090 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,Z5807,Z2253,Z2253⟩,⟨Z3060,(R (R Z7677 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u4 Z548 4),Z4482,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5250,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2454,(R Z6217 u46 46),Z2454,Z2454⟩,Z3441⟩,⟨⟨(R u65 Z851 65),Z4694,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1907 117),Z5411,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2677,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2677,Z2677⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4085 u15 15) u79 79),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1125,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1125,Z1125⟩,⟨(R Z2131 u106 106),Z5692,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2908 u116 116),(R (R Z7237 u64 64) u128 128),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z352 4),Z4252,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u92 Z1329 92),Z5134,(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2285,Z5842,Z2285,Z2285⟩,⟨Z3211,(R (R Z7781 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z599,(R Z4574 u106 106),Z599,Z599⟩,⟨Z1729,Z5288,Z1729,Z1729⟩,⟨Z2495,Z6326,Z2495,Z2495⟩,Z3496⟩,⟨⟨Z903,(R (R (R Z4911 u15 15) u79 79) u106 106),Z903,Z903⟩,⟨Z1961,(R (R Z5472 u91 91) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2732 53),Z6634,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4111 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,(R (R Z5032 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2202,(R Z5758 u106 106),Z2202,Z2202⟩,⟨(R u121 Z2935 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4311,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 (R Z1444 u91 91) 92),Z5165,(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩,⟨Z2322,Z5978,Z2322,Z2322⟩,⟨Z3321,(R Z7821 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z682 78),Z4612,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u103 Z1797 103),Z5332,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6390,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3591⟩,⟨⟨(R Z967 u91 91),(R (R Z4931 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2009 103),(R Z5505 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2751 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2055 u39 39),Z5568,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2807 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4170,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1219 96),Z5065,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2236,(R Z5787 u106 106),Z2236,Z2236⟩,⟨(R u57 Z3012 57),(R (R Z7611 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4396,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u62 Z1518 62),(R Z5208 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6118,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3390⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4660,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1853 68),Z5392,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,(R Z6486 u116 116),Z2639,Z2639⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4059 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R Z4978 u15 15) u79 79),Z1093,Z1093⟩,⟨Z2082,Z5674,Z2082,Z2082⟩,⟨Z2859,(R (R Z7030 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4218,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R Z1282 u91 91),(R Z5101 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2258,Z5819,Z2258,Z2258⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z7687 u64 64) u116 116) u128 128),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4502,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5257,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2472,(R (R Z6230 u64 64) u128 128),Z2472,Z2472⟩,Z3470⟩,⟨⟨Z873,Z4706,Z873,Z873⟩,⟨(R u117 Z1914 117),(R Z5425 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2681,Z6581,Z2681,Z2681⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4090 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1129,Z1129⟩,⟨Z2151,Z5697,Z2151,Z2151⟩,⟨(R u57 Z2920 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4274 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,(R Z5149 u106 106),Z1358,Z1358⟩,⟨(R Z2291 u106 106),Z5849,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7790 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4586 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1744,Z5294,Z1744,Z1744⟩,⟨(R Z2503 u128 128),Z6338,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3531⟩,⟨⟨Z914,(R (R Z4915 u15 15) u79 79),Z914,Z914⟩,⟨Z1966,(R Z5478 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2738 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4119 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1177,(R (R Z5037 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2209,(R Z5764 u106 106),Z2209,Z2209⟩,⟨(R u121 Z2939 121),(R (R Z7487 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4330 u91 91) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1453,Z5173,Z1453,Z1453⟩,⟨Z2334,Z6006,Z2334,Z2334⟩,⟨Z3341,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z689 78),Z4624,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1805,(R Z5353 u106 106),Z1805,Z1805⟩,⟨Z2576,Z6402,Z2576,Z2576⟩,Z3596⟩,⟨⟨(R u4 Z973 4),(R (R Z4936 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2013 103),Z5526,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30245 ok30245)
