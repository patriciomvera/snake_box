import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s34907 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 990888685379911706) (lf 90117)) (node (lf 125906229469349) (lf 125353251864630) (lf 125906229469349) (lf 125906229469349)) (node (lf 139650795946142) (lf 9372080991117006307372) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076773038304280612) (lf 1130507970141470742) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646737) (lf 3178821) (lf 8560226095687728234544) (lf 1646737)) (node (lf 33538393350181) (lf 126452897726554) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 1144016568389681206) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 1044959919931719728) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (node (lf 11879686313) (lf 1135006070465789980) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 9372081008709192351820) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056437) (lf 140754334449752) (lf 2056437) (lf 2056437))) (node (node (lf 1946378253) (lf 94566925910060) (lf 1946378253) (lf 1946378253)) (node (lf 103916399648923) (lf 8412526032412612132894) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108004270019068102) (lf 9372081021903331885156) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153056760108089528) (lf 1153022669206519822) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1138823) (lf 3326241) (lf 7010510435711887654948) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 1035930177937129530) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161584323) (lf 954858784957300782) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1022425977399590938) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624270987) (lf 3244369) (lf 140752253812792) (lf 13624270987)) (node (lf 103915728511141) (lf 1035953267681312868) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107537483) (lf 138546787336246) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 1130507972691607612) (lf 15906480301) (lf 15906480301))) (node (node (lf 83417800140907063963435012) (lf 3539327) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 102260621656092) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 1135020364117311566) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566549) (lf 6936669403027247153164) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228112407) (lf 95666437537838) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860085) (lf 963857187716382750) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368537) (lf 1022425976460066828) (lf 14564368537) (lf 14564368537)) (node (lf 1711436585663037500) (lf 855768595756695572) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1351813) (lf 3522861) (lf 8560081975002093977638) (lf 1351813)) (node (lf 3825606697) (lf 113258758094926) (lf 3825606697) (lf 3825606697)) (node (lf 117111747322053) (lf 9371981913024715604014) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908965) (lf 1022425978070679588) (lf 1908965) (lf 1908965))) (node (node (lf 1171471) (lf 3490139) (lf 1153040264614051902) (lf 1171471)) (node (lf 34637904994343) (lf 918821190502694940) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082885) (lf 954865381624414266) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040714415) (lf 124809335259198) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 9060433948) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 1135020364117164060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 963886882651390098) (lf 9372081013107238862932) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800679) (lf 1153024868095590412) (lf 8523800679) (lf 8523800679))) (node (node (lf 104464276177038) (lf 1144009971924451374) (lf 104464276177038) (lf 104464276177038)) (node (lf 139100906021037) (lf 783720899605282860) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510272543) (lf 1130507969604599822) (lf 6510272543) (lf 6510272543)) (node (lf 2105599) (lf 846777889042399252) (lf 2105599) (lf 2105599)))) (node (node (node (lf 598033) (lf 3473719) (lf 7969822198936891752496) (lf 598033)) (node (lf 3020251171) (lf 1144030862041055239) (lf 3020251171) (lf 3020251171)) (node (lf 118211393151171) (lf 963869282746941492) (lf 118211393151171) (lf 118211393151171)) (node (lf 109412288176133264657432618) (lf 1130517866820010022) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 3178857) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 1026915279751708700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 9372080998813587701818) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153052362330144976) (lf 124809335324742) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 32437673631771) (lf 810734803405406238) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 139646433181724) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269653364932) (lf 126450683084890) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577798329) (lf 5682272792713718054926) (lf 16577798329) (lf 16577798329))) (node (node (lf 12013854883) (lf 1035926879268028468) (lf 12013854883) (lf 12013854883)) (node (lf 4228243487) (lf 954857685445673004) (lf 4228243487) (lf 4228243487)) (node (lf 794713) (lf 124807320944660) (lf 794713) (lf 794713)) (node (lf 3326217) (lf 140751984590868) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3293463) (lf 7674692296060883664922) (lf 155655)) (node (lf 8412526037914533249156) (lf 138547525812278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516153) (lf 95663551856686) (lf 516153) (lf 516153)) (node (lf 9003074085041039229124) (lf 1130517865746268182) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793767374980) (lf 3342661) (lf 1044956071641022512) (lf 7379454317793767374980)) (node (lf 59926403915789) (lf 125353251864672) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399367) (lf 113256140750902) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 140754334122032) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 113254932594716) (lf 3691421747) (lf 3691421747)) (node (lf 8781587041621250719886) (lf 963883575995449422) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056439) (lf 17181925596) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025421) (lf 927836090164428844) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029098) (lf 1144001175226859550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108004270018969750) (lf 124803965157388) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1040507) (lf 990896381156114446) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3260709) (lf 1153018272636338212) (lf 1335435)) (node (lf 8486285992611741450374) (lf 954875280114745420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8338874188302428700867) (lf 963865984212058158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 124809334964250) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 3424597) (lf 1153029269363392572) (lf 1155085)) (node (lf 130304007577741) (lf 1144039658134208519) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 138546787385398) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 1022431477239513148) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 94566925828124) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 1135009369000722460) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 9372081009808703979598) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 6936714439023520940044) (lf 7852433461) (lf 7852433461))) (node (node (lf 516127) (lf 954858787440328750) (lf 516127) (lf 516127)) (node (lf 4094074925) (lf 86867861782558) (lf 4094074925) (lf 4094074925)) (node (lf 138553297895628) (lf 138003474382860) (lf 138553297895628) (lf 138553297895628)) (node (lf 9445872513900345131196) (lf 828752495148040212) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 188423) (lf 3522863) (lf 8560118003799113007142) (lf 188423)) (node (lf 11342766245) (lf 1135020364721520718) (lf 11342766245) (lf 11342766245)) (node (lf 8412670170696942895236) (lf 837768493180338228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 1044959919126413348) (lf 15638241449) (lf 15638241449))) (node (node (lf 81605370651179753903570950) (lf 3342687) (lf 7969930296323065118788) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 86867861291036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 9371900854828492554298) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936145) (lf 140754334236734) (lf 17248936145) (lf 17248936145))) (node (node (lf 5972893719) (lf 125353251864604) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930775) (lf 116554675683356) (lf 34638441930775) (lf 34638441930775)) (node (lf 64327135043605) (lf 1135024762163773526) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 7969876222341210996748) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509813789) (lf 837768495797583924) (lf 6509813789) (lf 6509813789)) (node (lf 138551150198964) (lf 963864884029079596) (lf 138551150198964) (lf 138551150198964)) (node (lf 6107619407) (lf 1022435872199081998) (lf 6107619407) (lf 6107619407)) (node (lf 3260675) (lf 855787287454646292) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605869320014184452) (lf 3359035) (lf 7674692308155511570480) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 117656804655190) (lf 3959775243) (lf 3959775243)) (node (lf 8486430125394151096454) (lf 1135006070466101300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 140752723427366) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 3359083) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 837765192095219740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 954875277229064268) (lf 1695823) (lf 1695823)) (node (lf 1153052362061512880) (lf 1022435876628267088) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 50031738707979) (lf 86870479028254) (lf 50031738707979) (lf 50031738707979)) (node (lf 101716906541208) (lf 139646433230876) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973401671) (lf 1135032458745249882) (lf 5973401671) (lf 5973401671)) (node (lf 17248985273) (lf 1153003977508569102) (lf 17248985273) (lf 17248985273))) (node (node (lf 55528894308389) (lf 1144013270325116980) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576148511) (lf 963864884700430380) (lf 34638576148511) (lf 34638576148511)) (node (lf 843875) (lf 138002668584980) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 990876590483390486) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548875) (lf 3244315) (lf 990896381961420826) (lf 548875)) (node (lf 30239724216359) (lf 927843786745823290) (lf 30239724216359) (lf 30239724216359)) (node (lf 499761) (lf 837765194645454894) (lf 499761) (lf 499761)) (node (lf 1892455) (lf 140754333909014) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3293511) (lf 8560136028093227171896) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 126452897726560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 1135023662652096566) (lf 14564270277) (lf 14564270277)) (node (lf 2072813) (lf 1022424879901212728) (lf 2072813) (lf 2072813))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 6442893340) (lf 3959840803) (lf 3959840803)) (node (lf 1712209) (lf 9371909873022863589454) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 990869992742436876) (lf 2056419) (lf 2056419))) (node (node (lf 33537050976269) (lf 94566926254124) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 9371864810638310735902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287332377) (lf 1022408384273760268) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089211) (lf 990906276760911886) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597603) (lf 3260711) (lf 990895283120865316) (lf 1597603)) (node (lf 1384489) (lf 1035940073407561804) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 1135002771931217966) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498665) (lf 140754333941786) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81000834017453136398098436) (lf 3211609) (lf 1153035866433257532) (lf 81000834017453136398098436)) (node (lf 130304812884109) (lf 1144040758115811430) (lf 130304812884109) (lf 130304812884109)) (node (lf 927853687049044106) (lf 1144039658134208566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2089199) (lf 138003474776124) (lf 2089199) (lf 2089199))) (node (node (lf 84023517546408279848181766) (lf 98959536390151) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447603) (lf 112156226453532) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107603027) (lf 1144030862041104468) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 990883186882166796) (lf 2007221) (lf 2007221))) (node (node (lf 87421577519247) (lf 95666572050478) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107757) (lf 1144001175227154462) (lf 8389107757) (lf 8389107757)) (node (lf 138553297895628) (lf 124804099375118) (lf 138553297895628) (lf 138553297895628)) (node (lf 14093884496544902529086) (lf 792724797103849492) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1237127) (lf 3375413) (lf 7231979452087373643814) (lf 1237127)) (node (lf 11879653541) (lf 116557158760532) (lf 11879653541) (lf 11879653541)) (node (lf 47834058006599) (lf 9371864822732938641460) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 1022418281623388198) (lf 893027) (lf 893027))) (node (node (lf 96217938911371) (lf 3457381) (lf 990906280519008326) (lf 96217938911371)) (node (lf 97318524510351) (lf 94561624227868) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 102261024571450) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906709681) (lf 1022435875822960708) (lf 15906709681) (lf 15906709681))) (node (node (lf 466969) (lf 139646432673797) (lf 466969) (lf 466969)) (node (lf 93696104730989123407855654) (lf 1026938369496236060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237843) (lf 1135024762163822678) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023639) (lf 990906276626694156) (lf 2023639) (lf 2023639))) (node (node (lf 794653) (lf 954862085975212084) (lf 794653) (lf 794653)) (node (lf 1564735) (lf 837764095133827116) (lf 1564735) (lf 1564735)) (node (lf 6107553823) (lf 140752723230734) (lf 6107553823) (lf 6107553823)) (node (lf 3514795) (lf 140750105313300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 3506491) (lf 7969849220534656024624) (lf 1384583)) (node (lf 11611234443) (lf 1135024762902249558) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 1144013269855109172) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 1022421580829409328) (lf 1958091) (lf 1958091))) (node (node (lf 401425) (lf 3539307) (lf 401425) (lf 401425)) (node (lf 3288703017) (lf 837768490630152220) (lf 3288703017) (lf 3288703017)) (node (lf 5436465167) (lf 112156629221452) (lf 5436465167) (lf 5436465167)) (node (lf 958515) (lf 1044959922079203408) (lf 958515) (lf 958515))) (node (node (lf 102815008776331) (lf 1026907585519583262) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665770) (lf 1135033558256893980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5839052823) (lf 1144052852273938522) (lf 5839052823) (lf 5839052823)) (node (lf 17248887001) (lf 1153011674090078222) (lf 17248887001) (lf 17248887001))) (node (node (lf 88255274414891845003001860) (lf 113258623778870) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911243935) (lf 1135001672419590188) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 127558583386132) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 1153024868766679062) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 990910675612794906) (lf 1138821)) (node (lf 56628540203047) (lf 102263641866298) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 927837186790375470) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1022418280818081818) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3457357) (lf 990896383974686776) (lf 11476770955)) (node (lf 97318390292621) (lf 139646903238752) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143177) (lf 1135024762163740726) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 1044959920468590648) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 139646432886812) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 1135020364117262414) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 855760899175251980) (lf 1859763) (lf 1859763))) (node (node (lf 2080595983) (lf 1135001673158066220) (lf 2080595983) (lf 2080595983)) (node (lf 4094124061) (lf 9371873817837565493278) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 1022418279878557708) (lf 14564384981) (lf 14564384981)) (node (lf 14020088513050675347516) (lf 1153049057485979662) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 172037) (lf 3375405) (lf 1044956070835716132) (lf 172037)) (node (lf 7046766631) (lf 954876379626373198) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 1135002771931267118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257893) (lf 1022420480512458788) (lf 15638257893) (lf 15638257893))) (node (node (lf 918813498284261508) (lf 3359067) (lf 140752253845564) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 774706000279355420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 8412634134196832010298) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 140754334220348) (lf 16040911055) (lf 16040911055))) (node (node (lf 7895918115861830975622) (lf 102263641554972) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025317) (lf 954876376337989660) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916739) (lf 1144030862041153620) (lf 14295916739) (lf 14295916739)) (node (lf 16443547861) (lf 990893082486964236) (lf 16443547861) (lf 16443547861))) (node (node (lf 855771350710796430) (lf 1035923580733145134) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570810909) (lf 1144001175227203614) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523620443) (lf 1022408384407977998) (lf 8523620443) (lf 8523620443)) (node (lf 1153061709118554302) (lf 828759092217905172) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 204807) (lf 3506485) (lf 7674728331454972461094) (lf 204807)) (node (lf 15637815465) (lf 1026937272199315540) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821732469624815622) (lf 9371873829932193398836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 1130507971215212582) (lf 909387) (lf 909387))) (node (node (lf 7600770206283894702214) (lf 3408231) (lf 1153040265822011472) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 954857684640038940) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 1135009369001033786) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248886993) (lf 140754334285892) (lf 17248886993) (lf 17248886993))) (node (node (lf 14563877015) (lf 774706006252159006) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 6443188252) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 9371972927815693402198) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001705) (lf 1044956069225103372) (lf 17249001705) (lf 17249001705))) (node (node (lf 2617548835) (lf 98964972765236) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 927836087278747692) (lf 8523341883) (lf 8523341883)) (node (lf 8523472927) (lf 124805710135316) (lf 8523472927) (lf 8523472927)) (node (lf 3211529) (lf 972891874627551252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3408193) (lf 990899681972748336) (lf 1384581)) (node (lf 12550758563) (lf 9060483162) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 9372080995515052818484) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 1130517867491098672) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 3391859) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 98962086723612) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858300559) (lf 1135019264605683788) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 120960775381080) (lf 811059) (lf 811059))) (node (node (lf 102265185853578) (lf 1144001175697211422) (lf 102265185853578) (lf 102265185853578)) (node (lf 105016045559987) (lf 9371720695450234617886) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441649815) (lf 1135033558256894048) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153056760913527000) (lf 1153012773601722382) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 99517413499043) (lf 8926216246) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015844126878) (lf 1135001672419639340) (lf 105015844126878) (lf 105015844126878)) (node (lf 64328477483045) (lf 1022407285433204758) (lf 64328477483045) (lf 64328477483045)) (node (lf 3195157) (lf 6789149501329412243482) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 1153018271965249562) (lf 155653)) (node (lf 125906229502117) (lf 126452763508790) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228358201) (lf 810743596881182766) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076771388835266596) (lf 1022424877619511318) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1384601) (lf 3195205) (lf 1153035865627951152) (lf 1384601)) (node (lf 26941055082509) (lf 138547525812314) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 112156629106742) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 140749300326448) (lf 8389501029) (lf 8389501029))) (node (node (lf 936845489248256140) (lf 3449251) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879686289) (lf 1144013269854748700) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 954876376740692046) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007267) (lf 127558584336488) (lf 2007267) (lf 2007267))) (node (node (lf 4093878299) (lf 837764097616855084) (lf 4093878299) (lf 4093878299)) (node (lf 103916399583387) (lf 9371756724247253647390) (lf 103916399583387) (lf 103916399583387)) (node (lf 972895731106496662) (lf 9372081023002843512934) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153055660596461752) (lf 990895281644470286) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1204359) (lf 3178789) (lf 8560036937906308562980) (lf 1204359)) (node (lf 127005338443943) (lf 1135009369605242938) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624729795) (lf 9298113871936450363438) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1022431474957811738) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476885643) (lf 3260753) (lf 990896384243122236) (lf 11476885643)) (node (lf 97318390243469) (lf 1135032459349426276) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996939) (lf 139646433181750) (lf 5167996939) (lf 5167996939)) (node (lf 8523735143) (lf 1022424880169648188) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980732527781374738436) (lf 95666437472263) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286629) (lf 102261024309276) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448521) (lf 1144027563506270286) (lf 14027448521) (lf 14027448521)) (node (lf 8389566517) (lf 7010456379322219577356) (lf 8389566517) (lf 8389566517))) (node (node (lf 253975) (lf 837765197128482862) (lf 253975) (lf 253975)) (node (lf 33539064438813) (lf 963857188119035934) (lf 33539064438813) (lf 33539064438813)) (node (lf 977398781112287384) (lf 1022431474018287628) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304224522429) (lf 936833390257324052) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1613957) (lf 3359023) (lf 1153018272770555942) (lf 1613957)) (node (lf 7046832169) (lf 113258623926350) (lf 7046832169) (lf 7046832169)) (node (lf 125908377247941) (lf 9372080992216517935150) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241481) (lf 1022431475628900388) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603766799) (lf 3539291) (lf 1153049060707205182) (lf 25840603766799)) (node (lf 26941189316623) (lf 927828389891653660) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301387) (lf 954865382027067450) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248936169) (lf 138003474792510) (lf 17248936169) (lf 17248936169))) (node (node (lf 1677910037) (lf 8926265372) (lf 1677910037) (lf 1677910037)) (node (lf 1098981675319574692) (lf 1144027563506122780) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 117654187360342) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 990896381021896716) (lf 8523800663) (lf 8523800663))) (node (node (lf 855771350710796430) (lf 98964972421172) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971885) (lf 6862999537914772619308) (lf 139100905971885) (lf 139100905971885)) (node (lf 8523620431) (lf 1022424877082640398) (lf 8523620431) (lf 8523620431)) (node (lf 2105597) (lf 972878680487821332) (lf 2105597) (lf 2105597)))) (node (node (node (lf 335897) (lf 3522871) (lf 990893084902883376) (lf 335897)) (node (lf 3959791659) (lf 1144030862645379156) (lf 3959791659) (lf 3959791659)) (node (lf 127007486173379) (lf 9298122882434240004148) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958125) (lf 1022435873809694758) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 3211625) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 1135001672419213340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 927853679464792140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153052362330144944) (lf 1044959921408114758) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 50029859676187) (lf 86870344515614) (lf 50029859676187) (lf 50029859676187)) (node (lf 11511025036863824265240) (lf 125351037239324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1098999269854716100) (lf 138546787385434) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16577667257) (lf 6936651389728249266190) (lf 16577667257) (lf 16577667257))) (node (node (lf 8338730055520019054755) (lf 1035926879402246196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341871) (lf 9298113870836938735660) (lf 8523341871) (lf 8523341871)) (node (lf 794705) (lf 124807723646996) (lf 794705) (lf 794705)) (node (lf 3178765) (lf 127558113624084) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3326231) (lf 7969840201240773361690) (lf 548871)) (node (lf 8412526040113556504708) (lf 139646903238710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516145) (lf 95663954509870) (lf 516145) (lf 516145)) (node (lf 9003074085041039229092) (lf 1022435872735952918) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1138699) (lf 3162439) (lf 140752253747248) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 125351037239303) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270279) (lf 1144027563506122806) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 1022420481854636088) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 116553870131228) (lf 3959857203) (lf 3959857203)) (node (lf 1071971074416656526) (lf 963883576398102606) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023651) (lf 140753059471464) (lf 2023651) (lf 2023651))) (node (node (lf 1946329101) (lf 954857687928700972) (lf 1946329101) (lf 1946329101)) (node (lf 9224227824150620029082) (lf 837756398552432670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108003719927611542) (lf 1022399588180606988) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007707) (lf 1153029266276384782) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597579) (lf 3162407) (lf 7231952429390097743908) (lf 1597579)) (node (lf 1035920284480454790) (lf 112159112298572) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1613893) (lf 9371909855430677545006) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 138003474497562) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 42334217805837) (lf 3473749) (lf 1153030368875036732) (lf 42334217805837)) (node (lf 103915460010125) (lf 1144039658738401380) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 139646433230902) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 1130517868296405052) (lf 8523735087) (lf 8523735087))) (node (node (lf 84022336846697872777953286) (lf 95666437472284) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337380) (lf 1144016568389681180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 963886874932985940) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2072821) (lf 1153011673955860492) (lf 2072821) (lf 2072821))) (node (node (lf 17044242358287) (lf 963865986695086126) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094074909) (lf 1026907583170691102) (lf 4094074909) (lf 4094074909)) (node (lf 14832795852) (lf 1044959917515800588) (lf 14832795852) (lf 14832795852)) (node (lf 9445872513900345000124) (lf 846766893925957652) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 319495) (lf 3178801) (lf 1153022670817132582) (lf 319495)) (node (lf 11879653543) (lf 1144027563976278094) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172895966150788) (lf 8412553066105004310580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908937) (lf 140752723410980) (lf 1908937) (lf 1908937))) (node (node (lf 81605370723245044590043142) (lf 3514795) (lf 8560226106682844512324) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169870) (lf 1134993975837704220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793849485) (lf 963872580879171642) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248936113) (lf 1022425980218163268) (lf 17248936113) (lf 17248936113))) (node (node (lf 204821) (lf 126452763508764) (lf 204821) (lf 204821)) (node (lf 31339772698647) (lf 1144030862041055260) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308436063486623812) (lf 1144031961552732246) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986667575) (lf 990899679556829196) (lf 7986667575) (lf 7986667575))) (node (node (lf 794655) (lf 918833288956182580) (lf 794655) (lf 794655)) (node (lf 138551150198956) (lf 94564040228908) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523571287) (lf 124809334865934) (lf 8523571287) (lf 8523571287)) (node (lf 3326211) (lf 936852081955274772) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1106053) (lf 3391803) (lf 990895283926171696) (lf 1106053)) (node (lf 11745468587) (lf 1026938371710943318) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 1144013269855060020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 140754334040102) (lf 1941675) (lf 1941675))) (node (node (lf 139277) (lf 3391851) (lf 139277) (lf 139277)) (node (lf 8781505959233624260750) (lf 95663551791132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465223) (lf 954875277631717452) (lf 5436465223) (lf 5436465223)) (node (lf 1153051262549885104) (lf 1130522267685158992) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 85231410240267290920763402) (lf 86870344859678) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1035953265466703900) (lf 1531963) (lf 1531963)) (node (lf 7986683991) (lf 1144039658134208602) (lf 7986683991) (lf 7986683991)) (node (lf 16443580633) (lf 7010456380421731205134) (lf 16443580633) (lf 16443580633))) (node (node (lf 55528894341157) (lf 1144013270459334708) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 9298122878036193493036) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 124809065988116) (lf 811075) (lf 811075)) (node (lf 3162383) (lf 1153006177068728342) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 990900780007997466) (lf 286739)) (node (lf 56628003282983) (lf 954865384510095418) (lf 56628003282983) (lf 56628003282983)) (node (lf 466993) (lf 9297996778346138517550) (lf 466993) (lf 466993)) (node (lf 65428391796839) (lf 1022407285701640218) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1812062219) (lf 3342663) (lf 1153024871048380472) (lf 1812062219)) (node (lf 90673421238059478307602444) (lf 138547391594592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012101) (lf 1144030862041055286) (lf 15638012101) (lf 15638012101)) (node (lf 1941709) (lf 1022431476971077688) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 125351036895260) (lf 3959840787) (lf 3959840787)) (node (lf 53331750412365) (lf 113256140849230) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056403) (lf 693631310173995020) (lf 2056403) (lf 2056403))) (node (node (lf 10478020865789331144716) (lf 1026915281966759980) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 7896134291938117009438) (lf 1548349) (lf 1548349)) (node (lf 103971162662587912732344344) (lf 792710506875322380) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056379) (lf 990910674807488526) (lf 2056379) (lf 2056379)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 1153024869706203172) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1135019265209892940) (lf 2751782949) (lf 2751782949)) (node (lf 55530505183301) (lf 1144009971320176686) (lf 55530505183301) (lf 55530505183301)) (node (lf 1621353597059530792) (lf 1022408385884373028) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 112711552835723) (lf 3227993) (lf 990910677894496316) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 1144040758250029158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 1144040757645852726) (lf 1679437) (lf 1679437)) (node (lf 1958095) (lf 1044959920737026108) (lf 1958095) (lf 1958095))) (node (node (lf 118208171548823) (lf 98965106622492) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740197) (lf 112156629106716) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 1026937269984690260) (lf 5704933395) (lf 5704933395)) (node (lf 16980549861) (lf 1153012773467504652) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014032031895) (lf 95666437881902) (lf 105014032031895) (lf 105014032031895)) (node (lf 8389107741) (lf 1026907583170740254) (lf 8389107741) (lf 8389107741)) (node (lf 138553297895628) (lf 1022399588314824718) (lf 138553297895628) (lf 138553297895628)) (node (lf 1153061709118619886) (lf 828753594659684372) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1368199) (lf 3391797) (lf 7674701309857208188966) (lf 1368199)) (node (lf 12416524453) (lf 116557292978260) (lf 12416524453) (lf 12416524453)) (node (lf 56630687948871) (lf 927840485325258804) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 1022420480646676518) (lf 893003) (lf 893003))) (node (node (lf 113810124955787) (lf 3506533) (lf 140752253927494) (lf 113810124955787)) (node (lf 105015240155303) (lf 837764092583575580) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960662733) (lf 1144016568389943354) (lf 130306960662733) (lf 130306960662733)) (node (lf 17248919761) (lf 124809335308356) (lf 17248919761) (lf 17248919761))) (node (node (lf 729113) (lf 139646903238684) (lf 729113) (lf 729113)) (node (lf 93696104730989123407855638) (lf 1035945568885194780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530437) (lf 1144031961552781398) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783975) (lf 1153035863212032012) (lf 17114783975) (lf 17114783975))) (node (node (lf 794641) (lf 954862082686615559) (lf 794641) (lf 794641)) (node (lf 4228341815) (lf 8412553061706957799468) (lf 4228341815) (lf 4228341815)) (node (lf 8523571231) (lf 140754333843470) (lf 8523571231) (lf 8523571231)) (node (lf 3547567) (lf 120959030247444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3522875) (lf 990896383437815856) (lf 1646727)) (node (lf 11745452195) (lf 1144031962022789206) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 9298185932829023305780) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 1130507971886301232) (lf 1958059) (lf 1958059))) (node (node (lf 663569) (lf 3285391) (lf 663569) (lf 663569)) (node (lf 3288702993) (lf 918833285130780700) (lf 3288702993) (lf 3288702993)) (node (lf 5302181903) (lf 1035940071327088716) (lf 5302181903) (lf 5302181903)) (node (lf 974947) (lf 1130531063778312272) (lf 974947) (lf 974947))) (node (node (lf 837756402512576650) (lf 1035914784640122910) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665754) (lf 1144040757645852700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 1035953265466703968) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248886969) (lf 6789149494732342476814) (lf 17248886969) (lf 17248886969))) (node (node (lf 88255274414894044227608580) (lf 113258757996598) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551866543) (lf 1144008871808548908) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 17181728788) (lf 1859747) (lf 1859747)) (node (lf 3293455) (lf 990896381692985366) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1044956070164627482) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1026922978548154426) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97322144410151951708749891) (lf 927837187193028654) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563297027211302) (lf 1022420479841370138) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624254603) (lf 3490125) (lf 1153025970560024632) (lf 13624254603)) (node (lf 103915460059301) (lf 139646433230855) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 1144031961552699446) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 140752723574840) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 927843783054671900) (lf 12550824099) (lf 12550824099)) (node (lf 12396644407632502259728) (lf 1144027563506221134) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 120955674460172) (lf 1728691) (lf 1728691))) (node (node (lf 4228112411) (lf 1144008872278605868) (lf 4228112411) (lf 4228112411)) (node (lf 8389107771) (lf 954849988461625374) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1022420478901846028) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756220) (lf 972859988789870612) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 303109) (lf 3391789) (lf 6789194543922755797030) (lf 303109)) (node (lf 3288670245) (lf 963883578881130574) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 1144009971320225838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908967) (lf 1130506871569350692) (lf 1908967) (lf 1908967))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 1153049060572987452) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 783713199668314140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386436) (lf 927843783860142138) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 1022424880303865918) (lf 16040911023) (lf 16040911023))) (node (node (lf 963853893275631750) (lf 113258757996572) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846777897163571364) (lf 963883575726948380) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14295916691) (lf 8486529211176512684116) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 1153022669072302092) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421510402190) (lf 1135002772535476270) (lf 87421510402190) (lf 87421510402190)) (node (lf 68723570745373) (lf 9371972897029367824414) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510305311) (lf 1022413881966198798) (lf 6510305311) (lf 6510305311)) (node (lf 1148555360443678910) (lf 846773490995822612) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 598023) (lf 3522869) (lf 1153029267886997542) (lf 598023)) (node (lf 15637881001) (lf 1026937269984591879) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821735768226848774) (lf 954862083492184116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 1022424878693253158) (lf 909355) (lf 909355))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 140752254009424) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 963864884028997660) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886822541) (lf 1144016568389992506) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248886961) (lf 1022431477910601798) (lf 17248886961) (lf 17248886961))) (node (node (lf 14564139161) (lf 774706006386376734) (lf 14564139161) (lf 14564139161)) (node (lf 3825655861) (lf 125351037190172) (lf 3825655861) (lf 3825655861)) (node (lf 990910679573217476) (lf 9371981935014948159574) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17249001689) (lf 140752253452300) (lf 17249001689) (lf 17249001689))) (node (node (lf 11208532131) (lf 1026919680013271092) (lf 11208532131) (lf 11208532131)) (node (lf 4228309039) (lf 927836087681400876) (lf 4228309039) (lf 4228309039)) (node (lf 12913153246644708950046) (lf 124806381305876) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3227913) (lf 120960238354452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646725) (lf 3522881) (lf 1153029268558086192) (lf 1646725)) (node (lf 12550758539) (lf 125353251864666) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 102260621656118) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 1022435874480783408) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 3424627) (lf 14026940559) (lf 14026940559)) (node (lf 11879702701) (lf 98962489376796) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967751) (lf 1144026463994642508) (lf 131405666967751) (lf 131405666967751)) (node (lf 679987) (lf 124809335472216) (lf 679987) (lf 679987))) (node (node (lf 102264984453258) (lf 1144001175831429150) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559979) (lf 783713203023888414) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804250415255) (lf 1144040757645852768) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153056760913526968) (lf 7674638246268285353998) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 125906229436579) (lf 9060433974) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 1144008871808598060) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 1022408384944848918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 7674593216869081333786) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 990893083426488346) (lf 548869)) (node (lf 6641602578041397330052) (lf 126452897726518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516157) (lf 9371756733043346669614) (lf 516157) (lf 516157)) (node (lf 130307766132901) (lf 1022425977131155478) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646745) (lf 3260741) (lf 990910677089189936) (lf 1646745)) (node (lf 33538393350157) (lf 139646903238746) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 1144026463994478646) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 140752723509296) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 102258474139676) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074416656582) (lf 954876377143345230) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007251) (lf 138004280344680) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 837764097751072812) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 86867458834462) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108004270019068054) (lf 124809066274904) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056315) (lf 1153024868229808142) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335431) (lf 3195173) (lf 1153012775078117412) (lf 1335431)) (node (lf 127005338427555) (lf 1135009369739460666) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 9371900848231422787630) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1130517866014703642) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624369291) (lf 3342673) (lf 1153025970828460092) (lf 13624369291)) (node (lf 103915728511117) (lf 1135032459483644004) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107553867) (lf 125351037239350) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 1022425979681292348) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 98964972404743) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 1026922976333217820) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448465) (lf 9371972923417646891086) (lf 14027448465) (lf 14027448465)) (node (lf 7852564565) (lf 990876589812301836) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228112399) (lf 918829990421299246) (lf 4228112399) (lf 4228112399)) (node (lf 68723570860077) (lf 8412679154799943008286) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696388194831515674) (lf 1022435872064864268) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104127525053) (lf 120956614033428) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1105927) (lf 3408175) (lf 7010591501604692099110) (lf 1105927)) (node (lf 7046897705) (lf 113258758144078) (lf 7046897705) (lf 7046897705)) (node (lf 7822338331541218279556) (lf 98962489393204) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241449) (lf 1022435873675477028) (lf 15638241449) (lf 15638241449))) (node (node (lf 43433863667727) (lf 3162463) (lf 990900782826569796) (lf 43433863667727)) (node (lf 34637904994319) (lf 954849988058529820) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 8412670162993851039802) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927441) (lf 1044959920871243838) (lf 16040927441) (lf 16040927441))) (node (node (lf 204823) (lf 6442680327) (lf 204823) (lf 204823)) (node (lf 1098981675520925860) (lf 963886874261880860) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 46734814781461) (lf 1026938369496268886) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 1153025967607234572) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080612369) (lf 98965106638900) (lf 2080612369) (lf 2080612369)) (node (lf 103916332548268) (lf 9371756731943835041836) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510207007) (lf 1022425976594284558) (lf 6510207007) (lf 6510207007)) (node (lf 3162371) (lf 120958627545108) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598041) (lf 3178809) (lf 8560118009296671146032) (lf 598041)) (node (lf 3959808043) (lf 117656670388310) (lf 3959808043) (lf 3959808043)) (node (lf 127008023109831) (lf 9371909858729212428340) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 124809335062566) (lf 1941731) (lf 1941731))) (node (node (lf 139279) (lf 3228009) (lf 139279) (lf 139279)) (node (lf 8781442908838841073806) (lf 1144008871808172060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 927853679867445324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469257216176) (lf 140752723689542) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 50031738724379) (lf 837756401035460638) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622761) (lf 126450683084828) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 139646433230938) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 7010438366023221690382) (lf 17248985321) (lf 17248985321))) (node (node (lf 1351717) (lf 1135006071070359604) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 9371900847131911159852) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 124807857881108) (lf 6510288977) (lf 6510288977)) (node (lf 3195149) (lf 17181671444) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 990895282449776666) (lf 155659)) (node (lf 8412526040113757855876) (lf 139647037456438) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4094107697) (lf 1035923578652377134) (lf 4094107697) (lf 4094107697)) (node (lf 8707908163813707907236) (lf 124809334931478) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1006739467) (lf 3211591) (lf 1153049059767681072) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 125353386082400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 116554273030198) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 1022421581366280248) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 117653515976732) (lf 3959873587) (lf 3959873587)) (node (lf 1071971074416623758) (lf 8412679181188222074958) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023635) (lf 140754334580840) (lf 2023635) (lf 2023635))) (node (node (lf 4093878293) (lf 963864887183458348) (lf 4093878293) (lf 4093878293)) (node (lf 9224227824150619963546) (lf 9371783745845017919518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 1022401787203895308) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 990900779202691086) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335443) (lf 3211559) (lf 7305739405685070168100) (lf 1335443)) (node (lf 1035923583082487942) (lf 112159246516300) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55530505150531) (lf 95663954804782) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 1044959918455324698) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 7969930291925018607676) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 1135033558861054054) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198019) (lf 1035953265466703926) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 1022435875286089788) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517438318590189256710) (lf 95666571690012) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 954875276826345500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 116554675732564) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 6494001588452941152268) (lf 2007269) (lf 2007269))) (node (node (lf 2080563215) (lf 963865986829303854) (lf 2080563215) (lf 2080563215)) (node (lf 8389107765) (lf 1035914782559649822) (lf 8389107765) (lf 8389107765)) (node (lf 16913244372) (lf 140752723214348) (lf 16913244372) (lf 16913244372)) (node (lf 9335178535360133824700) (lf 882795691481792532) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 581639) (lf 3244337) (lf 990895283255083046) (lf 581639)) (node (lf 12416524455) (lf 1144027564110495822) (lf 12416524455) (lf 12416524455)) (node (lf 8412670172896167501956) (lf 9297996781644673400884) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908905) (lf 140754334023716) (lf 1908905) (lf 1908905))) (node (node (lf 96217938927759) (lf 3375461) (lf 8560262135479863541828) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 1144001175226662940) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301381) (lf 963872581281824826) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040730801) (lf 1022431477776384068) (lf 16040730801) (lf 16040730801))) (node (node (lf 3825410069) (lf 126452897726492) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 117653784674332) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486623764) (lf 1026938369496318038) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089207) (lf 1153029266142167052) (lf 2089207) (lf 2089207))) (node (node (lf 237593) (lf 927840488210939956) (lf 237593) (lf 237593)) (node (lf 1135011022429913260) (lf 94564442882092) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6107619359) (lf 138003474399246) (lf 6107619359) (lf 6107619359)) (node (lf 3416479) (lf 972880879511109652) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 3440955) (lf 1153024870511509552) (lf 1187975)) (node (lf 11611234467) (lf 1035945570965700694) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 1035926877187604532) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 1022418282294476848) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 3457387) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 95663954444316) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 9371900864724097204300) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 124809335406672) (lf 974965) (lf 974965))) (node (node (lf 85232590831888008332066826) (lf 86870479077406) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638710399003) (lf 1135032458745249820) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973401623) (lf 1135033558256894042) (lf 5973401623) (lf 5973401623)) (node (lf 16443580601) (lf 990876589946519566) (lf 16443580601) (lf 16443580601))) (node (node (lf 88253503491431971867082756) (lf 102263507337270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 9371909854331165917228) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 15235514388) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 1153018271696814102) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3490077) (lf 990906277566218266) (lf 548899)) (node (lf 56628540153895) (lf 102263507599418) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441185969646010416) (lf 9371783754641110941742) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731273252903) (lf 1022408385213284378) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3375437) (lf 7674701319752812838968) (lf 9597722763)) (node (lf 97318390292645) (lf 138547525812320) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 117654187327542) (lf 14564335817) (lf 14564335817)) (node (lf 1941677) (lf 1130517868027969592) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 126450682740764) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412361) (lf 1026933971449757774) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056371) (lf 738667307118788620) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 1035922481221517356) (lf 1302559) (lf 1302559)) (node (lf 4094124085) (lf 927828390697353246) (lf 4094124085) (lf 4094124085)) (node (lf 12691792317210438467608) (lf 1022413881831981068) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 1153040261392826382) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3326247) (lf 1153025969217847332) (lf 1089541)) (node (lf 3288670247) (lf 1144026464464650316) (lf 3288670247) (lf 3288670247)) (node (lf 55531042054213) (lf 1026916379263762478) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621353596925313064) (lf 1022413883442593828) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 112711552868493) (lf 3277145) (lf 1153040264479834172) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 1144052852743716988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 1144052852273938486) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958063) (lf 1130531062436134972) (lf 1958063) (lf 1958063))) (node (node (lf 118208171532435) (lf 8925921308) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995749) (lf 1026932871938015260) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107619411) (lf 1035944469373648980) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 990888684440387596) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014032031887) (lf 95666572099630) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661785629) (lf 1035914782559698974) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510305367) (lf 1022401787338113038) (lf 6510305367) (lf 6510305367)) (node (lf 9445881521099734106302) (lf 120957419438100) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1630343) (lf 3424565) (lf 990896382766727206) (lf 1630343)) (node (lf 15637749925) (lf 116557158809684) (lf 15637749925) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 927840485727911988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 1130506871703568422) (lf 892971) (lf 892971))) (node (node (lf 113811198828687) (lf 3539301) (lf 990910679236673616) (lf 113811198828687)) (node (lf 97318524477583) (lf 918828887084204060) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 1026922976333529146) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248919729) (lf 1044959921273897028) (lf 17248919729) (lf 17248919729))) (node (node (lf 5973155865) (lf 139646432673799) (lf 5973155865) (lf 5973155865)) (node (lf 93696104703966975552176150) (lf 1135024762163740700) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510599237829) (lf 8486529212276024311894) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783959) (lf 990910674673270796) (lf 17114783959) (lf 17114783959))) (node (node (lf 10625756948515482959888) (lf 963869285229969460) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 4228341807) (lf 9297996777246626889772) (lf 4228341807) (lf 4228341807)) (node (lf 8523538511) (lf 124804904730644) (lf 8523538511) (lf 8523538511)) (node (lf 3383707) (lf 140750642249748) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3350935) (lf 1153025970023153712) (lf 1187973)) (node (lf 12550791339) (lf 1144031962157006934) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 9371972909123995729972) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 1022424879364341808) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 3482023) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 954862082686615580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364581849158054887438) (lf 1135019264605634636) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974931) (lf 140752723771472) (lf 974931) (lf 974931))) (node (node (lf 86871821664394) (lf 1035914784774340638) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124558541550600218) (lf 1144052852273938460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 1135032458745249888) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248755897) (lf 7674593210272011567118) (lf 17248755897) (lf 17248755897))) (node (node (lf 95119098552483) (lf 116557158711350) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551866527) (lf 1026915279752134700) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 17181925396) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 990910675344359446) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 140752253567002) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1026922978682372154) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 9371873826633658515502) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 1022421579353014298) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403045515) (lf 3457359) (lf 990899682509619256) (lf 10403045515)) (node (lf 95119232770189) (lf 139647037456480) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 6443188278) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 140754334187576) (lf 16980484301) (lf 16980484301))) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 954865381221548060) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632368042000) (lf 1026933971449806926) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224480056518695862450) (lf 140746883760140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253979) (lf 1144008872412823596) (lf 253979) (lf 253979)) (node (lf 33539064504365) (lf 954849988864278558) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384921) (lf 1022421578413490188) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065690684) (lf 120956345565204) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 565253) (lf 3440941) (lf 7674638259462424887334) (lf 565253)) (node (lf 3825541157) (lf 963883579015348302) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 9371972905825460846638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257865) (lf 1022421580024102948) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 3440987) (lf 1153029269497610302) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 810734797835190300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531386380) (lf 927843784262795322) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718415) (lf 1022431477373730878) (lf 17114718415) (lf 17114718415))) (node (node (lf 963857191877664902) (lf 116553869918215) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424759972) (lf 113255738097692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 9371972926716181774420) (lf 14430134467) (lf 14430134467)) (node (lf 16443416757) (lf 7010609501709550452748) (lf 16443416757) (lf 16443416757))) (node (node (lf 104464276209814) (lf 1135002772669693998) (lf 104464276209814) (lf 104464276209814)) (node (lf 103916399665325) (lf 9371981904228622581790) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510272591) (lf 1022418280012775438) (lf 6510272591) (lf 6510272591)) (node (lf 17249067261) (lf 120958090608660) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 204817) (lf 3408183) (lf 7674737338654227218470) (lf 204817)) (node (lf 1400875) (lf 1035944471454072916) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 9371900851529957670964) (lf 118211393167559) (lf 118211393167559)) (node (lf 811051) (lf 1022425978204897318) (lf 811051) (lf 811051))) (node (node (lf 7600842271574581174406) (lf 3457383) (lf 140752254074968) (lf 7600842271574581174406)) (node (lf 105015105872015) (lf 94564040146972) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 9298185936127558189114) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638077617) (lf 1130517868967493702) (lf 15638077617) (lf 15638077617))) (node (node (lf 118759605084310) (lf 783713205506916382) (lf 118759605084310) (lf 118759605084310)) (node (lf 31339772813353) (lf 126450683035676) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269854716114) (lf 9372081014206750490710) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17249001657) (lf 120955808677902) (lf 17249001657) (lf 17249001657))) (node (node (lf 11476967587) (lf 1026919677798285319) (lf 11476967587) (lf 11476967587)) (node (lf 4228309023) (lf 9371873825534146887724) (lf 4228309023) (lf 4228309023)) (node (lf 12913288357932064948254) (lf 124806918242324) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3260681) (lf 140751447654420) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253521) (lf 3547567) (lf 1153030368069730352) (lf 1253521)) (node (lf 1417261) (lf 125353386082394) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 102261024309302) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 124809335144496) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 1026919677798285340) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 8486529206778466173004) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 1044959922616074328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 837756402512576650) (lf 783720902088310828) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559963) (lf 9371729702649489375262) (lf 105016045559963) (lf 105016045559963)) (node (lf 118211661586583) (lf 1144052852273938528) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913395896) (lf 990888684574605326) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 99517413531813) (lf 8926265398) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044446) (lf 9298185928430976794668) (lf 139650796044446) (lf 139650796044446)) (node (lf 64328208785445) (lf 1022418280549646358) (lf 64328208785445) (lf 64328208785445)) (node (lf 3277077) (lf 990883187821690906) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 7010609509406131847194) (lf 90119)) (node (lf 8412490009117514285188) (lf 138547391594550) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228325425) (lf 837765192095285294) (lf 4228325425) (lf 4228325425)) (node (lf 128108474179749) (lf 1022431474689376278) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646761) (lf 3293509) (lf 1153040263674527792) (lf 1646761)) (node (lf 33538124849165) (lf 139647037456474) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 113255738097718) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 140749300523056) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 112155286749212) (lf 1466419) (lf 1466419)) (node (lf 936862535504150670) (lf 9371900865823608832078) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007219) (lf 17181728988) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025429) (lf 918828890909671468) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911211163) (lf 86867861487646) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 1022395190134030348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 7674701296663068655630) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204363) (lf 3227941) (lf 7674638258362913259556) (lf 1204363)) (node (lf 783718705347707014) (lf 1144016568860000314) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14161633475) (lf 963865983809404974) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1022435873004388378) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 990899682778054716) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 1144039658604183652) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893214411) (lf 126450683084854) (lf 13893214411) (lf 13893214411)) (node (lf 7449927727) (lf 1130512370738184252) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371656237060) (lf 86870344319004) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 1035930175722176540) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 9371981930616901648462) (lf 14027432137) (lf 14027432137)) (node (lf 7852564533) (lf 1153006176397639692) (lf 7852564533) (lf 7852564533))) (node (node (lf 253967) (lf 927837189676056622) (lf 253967) (lf 253967)) (node (lf 68723570860061) (lf 9371909846634584522782) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717709) (lf 124809334849548) (lf 139103053717709) (lf 139103053717709)) (node (lf 9445872513900345131228) (lf 140747823333396) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 122887) (lf 3457327) (lf 7231952430489609371686) (lf 122887)) (node (lf 89464347826477860678582308) (lf 1026933973664432206) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8412634141899923931268) (lf 1144013269854765108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 124809335046180) (lf 15638241481) (lf 15638241481))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 8560181070686570725444) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 86867458637852) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849541) (lf 9298113878533520130106) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040927409) (lf 140752723623998) (lf 16040927409) (lf 16040927409))) (node (node (lf 3825410071) (lf 9060483100) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796967) (lf 116554273030172) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 1035945568885227606) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 7305793435686459179020) (lf 7986798679) (lf 7986798679))) (node (node (lf 253981) (lf 837768495663366196) (lf 253981) (lf 253981)) (node (lf 1135011022429913260) (lf 927836086473244716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523620383) (lf 1022431474152505358) (lf 8523620383) (lf 8523620383)) (node (lf 3195139) (lf 140749836845076) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598057) (lf 3277113) (lf 1153022671488221232) (lf 598057)) (node (lf 3959775267) (lf 117656670437462) (lf 3959775267) (lf 3959775267)) (node (lf 7896134315035445444742) (lf 98962489688116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056429) (lf 1044959919260631078) (lf 2056429) (lf 2056429))) (node (node (lf 3288473615) (lf 3309929) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 95661135872028) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 9371873843126332932172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153052362329948336) (lf 140754334302278) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 50031738740763) (lf 927828393717252126) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 138546787385372) (lf 12416622745) (lf 12416622745)) (node (lf 5973401683) (lf 1035953265466703962) (lf 5973401683) (lf 5973401683)) (node (lf 17248985305) (lf 990874390923231246) (lf 17248985305) (lf 17248985305))) (node (node (lf 29140078370853) (lf 1135006071204577332) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148527) (lf 963864884297777196) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 124808529051668) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 7010456384819777716246) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286731) (lf 3195163) (lf 1153024869035114522) (lf 286731)) (node (lf 1368103) (lf 918836587491065914) (lf 1368103) (lf 1368103)) (node (lf 499769) (lf 1144009971319881774) (lf 499769) (lf 499769)) (node (lf 9003074083391570215076) (lf 1044959918186889238) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812045835) (lf 3260743) (lf 990895284463042616) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 126452763508832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 116554675683382) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 1130507972423172152) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 6040240156) (lf 3691405347) (lf 3691405347)) (node (lf 1071970524325265550) (lf 9298122896727891165262) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023603) (lf 7674485122781442850828) (lf 2023603) (lf 2023603))) (node (node (lf 4093878285) (lf 94566926204972) (lf 4093878285) (lf 4093878285)) (node (lf 9224218816401005428890) (lf 918821191845249054) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287348821) (lf 1022407284762116108) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 1153030365788028942) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3227943) (lf 990893084097576996) (lf 1597587)) (node (lf 1035923583015338118) (lf 1026932874152804428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042021443) (lf 1035923578652672046) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 140752723329050) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 3178841) (lf 990906279847919676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1135033558995271782) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 1135032458745249846) (lf 13893197963) (lf 13893197963)) (node (lf 1958119) (lf 124809335242812) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546404981246148614) (lf 98964972404764) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 963882476215304220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1135023662652145748) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 6789149493632830849036) (lf 2007253) (lf 2007253))) (node (node (lf 4228112399) (lf 95666437832750) (lf 4228112399) (lf 4228112399)) (node (lf 4094009373) (lf 1134993975838195742) (lf 4094009373) (lf 4094009373)) (node (lf 16913244364) (lf 140754333827084) (lf 16913244364) (lf 16913244364)) (node (lf 2089087) (lf 140748494503956) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3309873) (lf 1153024869840420902) (lf 1171591)) (node (lf 15637749927) (lf 963886877550231636) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 9371783757939645825076) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1022413883576811558) (lf 909421) (lf 909421))) (node (node (lf 113810124972175) (lf 3424613) (lf 140752253911108) (lf 113810124972175)) (node (lf 97318524510375) (lf 810742494416699420) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 9298122885732774887482) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248919785) (lf 1130517868833275972) (lf 17248919785) (lf 17248919785))) (node (node (lf 5972893717) (lf 138547391594524) (lf 5972893717) (lf 5972893717)) (node (lf 65424633159703) (lf 117654187327516) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308434414017740820) (lf 1035945568885276758) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023655) (lf 990900779068473356) (lf 2023655) (lf 2023655))) (node (node (lf 237585) (lf 927840488345157684) (lf 237585) (lf 237585)) (node (lf 138551150149804) (lf 1144008871808253996) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523571279) (lf 1044959917650018318) (lf 8523571279) (lf 8523571279)) (node (lf 3449251) (lf 120958896013332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253511) (lf 3473723) (lf 7674701315354766327856) (lf 1253511)) (node (lf 12550774955) (lf 1135024762768031830) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 1135006070466150452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056431) (lf 1022420481317765168) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 3506539) (lf 5435957261) (lf 5435957261)) (node (lf 3288719405) (lf 1144009971319816220) (lf 3288719405) (lf 3288719405)) (node (lf 7449747535) (lf 963882476886474828) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 138003474939984) (lf 958547) (lf 958547))) (node (node (lf 102815008776339) (lf 1026907585385365534) (lf 102815008776339) (lf 102815008776339)) (node (lf 32439015923739) (lf 1144039658134208540) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106488855) (lf 1144040757645852762) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443449529) (lf 1153006176531857422) (lf 16443449529) (lf 16443449529))) (node (node (lf 88255274378863047984037892) (lf 112159112134710) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 94564443177004) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 16846127124) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 990895282181341206) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 1153035864151556122) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 102263507648570) (lf 30239724199971) (lf 30239724199971)) (node (lf 1597507) (lf 9371864819434403758126) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1022413882771505178) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3440973) (lf 7969849224932702535736) (lf 10403029131)) (node (lf 103915728511147) (lf 139646433230853) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638077641) (lf 1035945568885194806) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 124809335210040) (lf 16980484325) (lf 16980484325))) (node (node (lf 945853788618670227) (lf 3359103) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12148170915) (lf 138546787041308) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 1035941170838716494) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 846753699786293260) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 1135001673023848492) (lf 2080595991) (lf 2080595991)) (node (lf 4094124077) (lf 927828391100006430) (lf 4094124077) (lf 4094124077)) (node (lf 12691792317210304249880) (lf 792710508485935116) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711436586065756268) (lf 140752253468686) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 106501) (lf 3506473) (lf 990899681167441956) (lf 106501)) (node (lf 3825541159) (lf 1144026464598868044) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 1035923578652721198) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257893) (lf 1022418281489170468) (lf 15638257893) (lf 15638257893))) (node (node (lf 774698310208405636) (lf 3342681) (lf 1044956072446328892) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 1144052852877934716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 918836585008037946) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 140752723607612) (lf 17114718439) (lf 17114718439))) (node (node (lf 711652314142883974) (lf 102263507337244) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916265447589) (lf 1144026463994478620) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 1135023662652194900) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 1153018271025725452) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014031999119) (lf 1026916381478387758) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570810925) (lf 1134993975838244894) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510305359) (lf 1022407284896333838) (lf 6510305359) (lf 6510305359)) (node (lf 1153061709118619838) (lf 140748628738068) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 139271) (lf 3473717) (lf 1153025969352065062) (lf 139271)) (node (lf 12416589993) (lf 116557293027412) (lf 12416589993) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 8486430114392524308532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 1022421580158320678) (lf 909411) (lf 909411))) (node (node (lf 6420178585566483398790) (lf 3359079) (lf 8560262142076933308496) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 927836086473162780) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 1035930175722487866) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906513073) (lf 140752723673156) (lf 15906513073) (lf 15906513073))) (node (node (lf 12416393367) (lf 139647037456412) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407757334) (lf 1144031961552699420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007239381) (lf 9298185951520720978006) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577781975) (lf 1153040261258608652) (lf 16577781975) (lf 16577781975))) (node (node (lf 1335331) (lf 98964972716084) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 918828888426643500) (lf 4228341791) (lf 4228341791)) (node (lf 8523538463) (lf 124805575901204) (lf 8523538463) (lf 8523538463)) (node (lf 3178761) (lf 120959567183892) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3375425) (lf 7674728336952530599984) (lf 1253509)) (node (lf 11745452171) (lf 8926265434) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 9371981916323250487348) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 1022431476434206768) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 3359091) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526761) (lf 963869282075574300) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858300615) (lf 1035940071327137868) (lf 114912858300615) (lf 114912858300615)) (node (lf 974899) (lf 140754334384208) (lf 974899) (lf 974899))) (node (node (lf 102265185853586) (lf 1134993976442454046) (lf 102265185853586) (lf 102265185853586)) (node (lf 94905178115550791936065562) (lf 774706003769131038) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415303) (lf 1144039658134208608) (lf 135804250415303) (lf 135804250415303)) (node (lf 15638143161) (lf 990883187016384526) (lf 15638143161) (lf 15638143161))) (node (node (lf 99517145063587) (lf 117656670355510) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200551768223) (lf 1035922479141093420) (lf 140200551768223) (lf 140200551768223)) (node (lf 59930430971941) (lf 1022401787874983958) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178773) (lf 140752253534230) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 6789149506826970382372) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1035930177802911802) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713411) (lf 954858784554647598) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 1022424877887946778) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476787339) (lf 3178833) (lf 1044956072177893432) (lf 11476787339)) (node (lf 103915460059277) (lf 1035953267547095140) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996995) (lf 126450683035702) (lf 5167996995) (lf 5167996995)) (node (lf 16980484269) (lf 1022421581634715708) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 837768498751226002) (lf 963872580610506780) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14027448525) (lf 1035941170838765646) (lf 14027448525) (lf 14027448525)) (node (lf 8389566565) (lf 990874390789013516) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080563215) (lf 810743599364210734) (lf 2080563215) (lf 2080563215)) (node (lf 33539064504349) (lf 9371900839435329765406) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564368585) (lf 1022424876948422668) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347516) (lf 846761396367736852) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1155205) (lf 3457325) (lf 990888686185218086) (lf 1155205)) (node (lf 7046766629) (lf 113258623877198) (lf 7046766629) (lf 7046766629)) (node (lf 117111747289283) (lf 9298194936729743179822) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257833) (lf 1022424878559035428) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891648401540) (lf 3473755) (lf 7969930293024530235454) (lf 918828891648401540)) (node (lf 1433647) (lf 837756396002066460) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 9371873833230728282170) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718383) (lf 1022435875420307518) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 8926216220) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1098981675520925874) (lf 113256140750876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430134419) (lf 9371981933915436531796) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 990895281510252556) (lf 2023543) (lf 2023543))) (node (node (lf 104464276209806) (lf 1144009971790233646) (lf 104464276209806) (lf 104464276209806)) (node (lf 139100906021045) (lf 9372080983420424912926) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523620439) (lf 1022420479036063758) (lf 8523620439) (lf 8523620439)) (node (lf 17249067261) (lf 140749299908628) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 335889) (lf 3424567) (lf 7674674293757002055728) (lf 335889)) (node (lf 3154485291) (lf 1144030862511161428) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 963869282344288308) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 1022431475763118118) (lf 614443) (lf 614443))) (node (node (lf 7600842271574514024582) (lf 3539303) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 94564442800156) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 9298194943326812946490) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248690353) (lf 1022435875957178438) (lf 17248690353) (lf 17248690353))) (node (node (lf 1269787) (lf 810734803271188510) (lf 1269787) (lf 1269787)) (node (lf 3825655849) (lf 138546787336220) (lf 3825655849) (lf 3825655849)) (node (lf 1098997070630109380) (lf 125351037239386) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577798361) (lf 140747017977870) (lf 16577798361) (lf 16577798361))) (node (node (lf 12013838499) (lf 1026919680147488820) (lf 12013838499) (lf 12013838499)) (node (lf 8523341879) (lf 954857685043019820) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 124807186710548) (lf 6510288977) (lf 6510288977)) (node (lf 3293449) (lf 120960775290900) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384593) (lf 3490115) (lf 990906279042613296) (lf 1384593)) (node (lf 24741897609229) (lf 126452763508826) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028805) (lf 1135009369000722486) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 138003474677808) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (node (lf 11879702673) (lf 1035926877187244060) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967695) (lf 9371972922318135263308) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 140752723837016) (lf 2023669) (lf 2023669))) (node (node (lf 1946378261) (lf 810742499852582956) (lf 1946378261) (lf 1946378261)) (node (lf 103916399648939) (lf 810734800788160542) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804116066455) (lf 9371981942711529554020) (lf 135804116066455) (lf 135804116066455)) (node (lf 1108019664322756792) (lf 1153018271159943182) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 125905692598437) (lf 9060483126) (lf 125905692598437) (lf 125905692598437)) (node (lf 1144019321196232862) (lf 9371981911925203976236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076773038304280644) (lf 1022420479572934678) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 7674638252865355120666) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p34907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178c77b4caf8c9619347848caf0b5a16642df8d458b723512657ccaf151934ee380870903e634ec3be51f38a3e47b62d48f08998b1c2438081f30efa331469dc5a11a1b16b47844cc58e021c240f9877b23b61e443c98e9d0c9619348f1841308123a2476482ff07f529f653e8a7b011132e62e585cf1a192a365448a8d0111209610c87910f260fec412486ba2561f62412c22d1cb107ce0f9863b0c96476c3c9886b19723a2436e8825198a0f1c17d82a11c9a08cc8928e6a998b0d9c19b8e4d046639ac89e82ff224932e611a823b1cd6393419b8344995f1e442928d1d1aee173c6af486b83e61ddc31d864b23b632bc65c866f0dce3c044358f090a8637d42a38ed900861334226486b9d1219bc37383930f221e143c98f0923da331469e8d3b081621ac8c351ed8e261c042af84cd0b5d457e2cb8cfd80d2457c45a4cb98f2647748ed81f30dba20943bb8f011dee1204176863b0c960d641c98daf006e03bc65c8cfd096647b42a18449083a3b9c02691f182a617948f7c0690a3a479e8f387daa3db12cc8f5c48102a617942cb851d23d322cc8f3c901114133fe181808899fb03bc01b8481089a111c2a1841d1dce01346fa814f00d21f7447988b50bca165a65ccdaf1dee1e4433c879309c63b6425c8cfd197233fc1ec90e1230d209677b8679008600fc2718ed91b5e12e451741f38e1219bc38086e30dc21de412b8101092a056c78691e704fa0a941508daf1c9a00dc11f91e90c6a238c483882503e60c841b451e988f211fc7738ed900aa010c04451e78f260f2a8f2c04f05d5209e4808826a3c72a9c5558088a3b71c4433787930e0219048ed86e30c160a841e351e181f60222870d0e10829355e0ad8088995f35a43c98cdd16da05947188f091ad21e4c3c88d810e261c240bb8caf0366172c6ab858502f316642d6417782f2009c0bb4caf9d921e4c66e87911b020fac65751df8b9e343a8eec2a50795476e38887090e6219043bd83370c15476617d91d78d6a0b9a2b1c23b03d9156e2ad87050ac5475634583b10f39474e18e831b2301460e3c886bf23054746439887d1185473e24a91cd82b6095c8e5c101011144863c681652241472643e8872a38f21848e2c8f511b945a6330916910dd459e3c683eb22cd470e17782caa383119431351bf922e21a48dec7890f621bdc1b851bba21a242288fc78d07a6459a872c78d07ae059c87283730cbe447a872c3d721c946e607c80d8a36f114c30b51b5815610dc25f51b3831a3f4a8d8c51f0a1146be25384dea35b124c044480d920a20328d5d15f00d146a634986e0a34f1ad437351a591da19828d1c6b10f65468635a82e2a33f1d543d947cd8f9a242a8cec71f2245466e13a867ea333246445c51979216243443c413f821a04fa8cac5390a7600ca8c9c79307ea1eea8c8c25906091626344918a8b071624386858287df1aac3c4874507de1ec28c7c6b30cfd463625784ad0065462e3c48797231321248c3c7890e821a8c3d851858bde1ae423287570c5945de25391768f431a2439087a0a3070fcc3da48e98bde17cc11447d58faa23a433048eb8cc20b24475890d108923063308909123223a23e8c7d1118122ee48688baa30312ac2548032a2ff00bc0ba517d814a109c08a803291b7236c48e517b8be217cc019489991ea22628bcc16f02e200ca8bbc6a1228545d63c487b0a2e717b439986970c1545c606a827507e20b9a8b7c5ed0d36450a424d163122d186e279861a8fa71f4c424516d881a0d4246dc90311b545ae13282c8a2d323d44765167861a0dc28b2c8b922c72464484516191ea211a8afc8f30fb9457620e8468868b010412481db04110cee19d87070689456e029824b05a6089a05bc03f054a02da8acc7f922af241c40d5155862a0e228a9c6b5017e02dc349809b04ee19fa8a8c70f0e3616028a7c621091a44ea8a6c5ef0c4619fa8a5c1db040d4526398833ea28f17b42f88446a28b092c12482b4a2871e4c137867ea2831ae489fc4a70cfd44ee029913aa27b014c1268088a27708ac018846aa27301542468088a26f0aac896513586d244ce3988342a26344b405c86a1056944be1be8172a25b00fc05b512b920e2092893c053224d44a6124805303b608aa893c22b003a0222892c053049608b2000c011000e000403484550fae222e482888aa2471f54484879ea2430ddc88fc6fb0b49447607e80b88f9f07ac1da87cea2371e3c34b87330f51446624b8088a22b44543cf8909222f1f5443488f706e2197437e51158ca2195437e8371112f23ec481886c8f9f10dc39280ab0bce180c46787cf107a225c879d0f30cbe12fa889c07d0b45444644d86610fa223ba887c6c10a1d443648c8868a217144c24e84bca2131184019486b922e246c3ea87cd121221ac3cd86f121f543ce34690f2a1df179c393868721dd441e18a8342a20b22e429884370faa229c2a55103837a0b5c0dd51018bda182287fc80512021fba43dc7d310f543f62488778a1f71e7432a8370a1f31c8c34583b70f3143b61b986f121d943de48d90f5921a21aa879c0ab052143c61858370a1df07ac30150ed86ea19543cc50eb8fd6241444f50e98f121aac12f87b10cc2246c48688eaa1cf1074243872d0e5e1122872c78b02ce0dd2871c2ef0d560f8c20a87b121c321dc86fc919122d) (ReplayFast.packedGroup 6 0x22cc3bb8df51d3a19bc37389c905f6343a435c06910d607b26fac71f0d06179c1a0833f03ca0e4c30087991a23233c481890e93931e4c1e389c89a1f3a743c8879307f6102476448b39dee03cc780848102a6179428d88a1120222cc2cb85950aca343c235841d1db2151c6fa4d0f8ad23b9a4fdc7010e122f4c4cc864d0cde1f7437387f90c7613a477b80f31a221df478081530bca343c77b8f01090213a438987090aca165445989011142147470889fb0b0e03e4718c15701113846259846922ba00ac76c84b9223a36ba688cef71a22167404480f909e2374a688cef709d2343e23684eb1dcd33fe1698228955f15e40e049f3955e16524d6c8af1003241440047f98cde19e402780550a121fe43bb89ad13f627ca47cc90d11f21bf24fdcef71dce13b46e949f38e26014402a87090b0e28f4780856f1dcd26b60288e108ff319e4027866f00aa142402887910ff238444d6834b1d3926b60298e6a8ff327ec4f985cf14191f760f98825133218bc5e98cff1a1e1f74380871f0d06179c3c287130abe10ac2ff88cf1206243c3cb47dd8e121c0467f877d0dba18ec32685f51d123c044d6808902820d9c0ab8df51c2200e408380f100923954718822b068a00c4726844904763b6423e854700d21f643ee890711e61fe445a812303a23442718c0491d1203c43c8867b0cde1e4c17282e307fa06540da8e3102fe15b42f08cdf1443075451088049cab1e443c983fb08163b224d6cf011d121c4c384867b0cde0144027805300aa38446e98e6b05ca3b9c2c382c30ade26b271dcd11024622c469dc9070ff1343e2948d0e9a2311f42cb4d0f8b5e3c22686c069015a342653887d88fe7213c46387f299ff1ddc36e8e9d08263a2266fc107025928763c88a1d199f333c2da85b70b723442667cccf1a4617246a94ccf8b96173c6854a1d8f2228746b28c7f9a2617546a14a1d8f2226144decd4b0b7a346a4c2c5bf0b863422412c9990c7619345e987910cde2094373898518fe1c24380877d143a1e443c98ccf011203ec4de83fa999f167466749bd8e121c043be867b0cf219bc1728cdf137a167404485290b3247b266fc5250a1e02242ce913a999f16846674cdd82b204da667d1f3137933166be8a25944a358a3f2d1570fc932be235850e98ff2a0c55b85b91529287650e8ec8930b261450ec7910f26282467083d31969279e481885e930b26643bb866f104a1b9c31d864d03e62f4c657898500de055c4f38a1d045600c463f85f50e261c0428f84470abe47b263fc9e7143a3b2416e8c7e995f19bc41286e70a4a03ec03689990eee18ec3268bd318ff1c4c384867b0cde279c172822b006211a42c089bc930b1e4433d866f011244f40278ab705ca2612631c72711f7240c47d86fc90a724344294c4b8b2e304e3f78c01920222ca5f5c8190fd724143f54aaf91662886480881c943b1e4438987090cf619bc3c982e505c60ff406a8585137b1e444de8d711a5217246ae49bd937a477c6a449e78f221e4c5104825933218ec32681f317a61e4438487930e021b7450e877d1802209403e836702ae28244f382fb14430fec76449e78f2628242fa8305041a279a504c3d907be31fa4f3cec905ae1c4c38486790cde161428589bd0f260f1c6678c6317d60e5462549bd8b7e175469048258c9a18ec38487010efa300436e87130cf219bc41282ff011244e4028858714412096326863b0e121c043be8c010f2644944c289bd19be304c63f83e3104926f63c8879307f6279a4c2c7910f260fec55789bd14120f8c4c24c73a38a21ba600cc010f221e4c6708c4307aa360c55b8825196930063c88ab70f2633842fa82ff05f602246008367072e0f1c1068c79189707ac71d4a1d93321b743268791143a35f43c88d710cf219bc2db85b51a523574282850b0b3a03e489c4a71920e1f92510ca210b96173c5388d0f01122ff607c850a94432a0c6a480890baa03e42858d18943b266436e864d17a619e43378a1d1ac62a0c2e185bf1a323524285859d01f2022250ec9990dba19345e986790cde2874510859d144b172c6a84a21952a022407c85cf0a16348250ec9990dba47d24f3c3d91d9127262078eb8933307cc5e987110e1219bc38086e30dc21dec6578257020227244f38089227a01543148999155d27264e489e78082010c7868e4d0bf63b624e4c1010e021c243bd825705da32bc044913d0cde1c44384862900aa1c7c34187010ef60d643c887850f2626645108ab307360f6420a91970f3126667868e6b0c2a3b9a4c2c2191cb107ce5e987110e1219bc38081f31896287432086e30dc218243bd860b04ae04040218089227a26643c98eb907620eb41cd8985040627224ccc66f0e221c2431480550f262abc5128bfd072e0e544cc820313cd2ff675a8e550c2a3a9a50ecbd30cde31cc50e82570c9a1b8a5e9c7090cde1c0432586e1154b12543bc4a1d83e6287475c84111d11287662581f30f262a9475c83b107362f4c50e8a1b19fd2a9662581f30f2633745518aa501120c0c5fe83971d7131ce0f98c731d71312e0f98793195e3ae46258c73881e3a72625c64106ce312c66e839518e5312e1b38641075a0e6c6254caf8e121c043bc815b0ef507ce380870903e61dec3be91db198a34ec65791f51a1a1c24380877d0b32357c2e58d4ca3eb)) (q (ReplayFast.packedGroup 6 0x9d418a8391003600640ba8275062a0e440af8a0b0e3e1a0c020873106821e1c03b807500d6007c03c807b150a1e7c488890911ea246446e88b91ff217bc8938ab105d61d2406a8a4b08d2392c2f78ab10d4a010c76b87170bce3a9c2fd8777236e16045394ff98cfe1c7424d852d0b493eae4a983f1038e25e27b9c74d23053cb61f29044907f23d441f4c7387be47b24afc94b00ee0c8403c83690f0a0eb477b83cf12bd0b4e35a863b0c520b4c8e3495f808240cc7e883272125257631d899492971e1402188b303e6257c4a5895c9333279c487495d8e1617bc4ae8e4d18e6455c763495d8e16468c1fd494b92be1c2c2f78785008622cc0f9894b13323cb472683f51ee62572797c03f00820e4c1d8904b1e5d3dce2f789991e5a0fd4035807911d217bc7fc8e69043225ca797c2bb12fd252e4af85ef0f0a010c45981f312961c2c3818077064201e41b4877b0c5e17bc02188b31e5e46243858077064201e41b48043116617bc8238e4d07ea0eb47d5837d00d623a400c807500d6035c03b832100f20da47b94fab8082377c71c83271d15257e3c28043116607cc7d5895f20a21ebc035801d00f2455c11383fb1f66415c89189b7134626e4341871f07364112891d1230736287c10c89eca2471aac3c390210e8a08643d88a9f122e1a0c8ce505192be010c459806b003a01e41138fb313332664799c3df07c626824ccc06b00f200741138999136e26e44cf86830e3e412c1c9904493331e1c020899913c2280c398831520961d141a08393077a0d64871899493331aac3a09187123e23d446e899920960e4c799499993b6270c10c8998a09701047dbc731220d3cce8c3891f11ea23743a086ab007e408410c8fb71e6626640c58948a043280438f91f892bf257c0358079003a089c7d98043116647dc6394fb18e964452639c06b00f2007411380410086282c4df8aa715620fec51383db0bce1a9c3a4821920a240841cd82650bf6447c639861892bf01ac03c801d044e3ecc796874d1c9a0fd44ae806b07ea1ac403c801d044e3ecc02188b300ea01047fc895f0e620c541a18393077a0c14371862f12e63ec47e3c949038e25ba7d8c71f0d06179c3c386a70e92086430c912311ad257e1fa895f038e24ba796c06b00f200741138075007e010450589bf13d22ac4398831504320d0c1de83051336254c1778f2d03163ec27d5c785008622cc035801d00f2089c7d98fab129701dc190807906d201ac03c801d044e1c8c1d6894b136e26844dc86831e770f7c822494b875a1c8c01f83e323f20d6c7e38f3b2096062c4a551f99402280c3419044a08f01dc190807906d201ac00e8227141626fc5538daf95620f6c184835b0bce1a9c3a482191b5e0d4431788630c3221f446f4fab80d601e400e82271f6601dc190836903e6411c8fb8a0b07f626fc55883db1f5547de3a691a2929708644a551f384ca447a3cdc7870f3543c613290f0a08f01ac03c801d044e3ecc03b832106d2010c4598075003600640f98f2f060a411c3a686b11c9a1b8c1fa862f01ae05d47b99189936e2684468897ca08f46245534f2f80d601e400e822700ea00fc00c804104de0aec797874d1c9a0fd41be80d71ee6257649581c712b93dce7fc8f7312e7252c0e389729ff324d40e389629ee70d6c10c91f31ff2411c7b94f2f80d601e400e8227141626fc4a98ab106b608647974fb38c761d3c6874f2f807e3ecc0c58f2ea3e73fe40bf8fb2a3db1a2c82251e7852e19fa8efd1c723b7083c17682c8a38f18ec8dfc6af0dc5462603a8079060a01044df899b05de07ac81451638f32430e8b191bea17b430c2fd90bc913b23d444e515787c60f644d15125803600640be4f2182fe062c790511da24621a282dc91510f61052823c199124d41163c391890f3138ee2a38e3aa04b15cc38e48d183d62342467c1eb119d23b66f0818b1b3912d634287270bce1e34132830b06e221a4437891911ea233447685ff0cc212dc25a8da29f5708641ad90449e1b471c77348d18d0e179c39383a906120d6c300832b11a223d442b4f09879e0e22780c263072e447a77bc03f00820bec13582b6919f1c9c2f3868705de097c1d48601051a233c481883c92ef0bbc4bb4ee786120d6c1a84ed98ce61b9a549c1d115253b268b0886e912f225c37e48439232210a75ac1eb1c713a9e76b85fb1e153a761198e669a1334240344e6b85a20b5c1c84e5580d234240584e4d8d621ed2708c03f00821b8c33982b69beb010408f83cf1f5536be0208043203e41242fd90469a1f1abc3144877a21a21da4ccc5e70082010c81286190bf6416a4bbc25f059122ce2f688b28f0b1e1454948b38e5a190430448259526072c4bb478583a2253a0f9c67b13321e14020803f03e622cc01f80430cf2138c4128a3283e71e1401f8043133218ec0f986790d061c7c68784e3007e010c3c88daf104a28d26d7c03f00861e4c4128a31141e0f648c54d0f8f0a00fc02089990cf622ce36e82b711652f4e4c485cf131d22ce36e88b293f716642c048b38f2222cc4cd898f0b722642459c03f008222ca4e4c8f511a122ce7448e4d050636ba412cef71db212e46d746178d46185a3edc9010fb601a2410c8a503aa21d441047f98a361f768f380688f0b27ec3808bd313321f740f988250ff218ec31787850e2a) (ReplayFast.packedGroup 6 0x241c40747c5920a1f1243fc905118920ae482882a8dfb23fc37e483791fa1bf23f0c8f70df9198647886608fbf23bc330441b90fe106a123c837048d01a63f080688fb31f7c03447d78fb201a23e5c7d700d1005e3e580168f931f2400b47c78f8e005a8c4c4370d0a1c9425f80a90576079430143718f1a0dc21b9c78d06e50dde3c683768f2f1e1c3cb479d8f0e1e722d2c78b0b4918062f386008c07179c30147cf8d1a1f3a7fcc0551ff1211e34a884699bb014466e42d38f220b4a8c1c04f2371343e2f78d0e92bb147c4ae49178d26245a0f9c78f03e545c613591d8a2c71e448d1515d8f22467a05bc0fd016d455602a915ca29f1b048b8413f80a204fa8a5c79322a9451e124914aa24f093c8a75125812e44da113c053044d08a602982288457014c115422f80a608ba235c05508d511be02a846e88d30154234446780aa119a236c05508d91ede3c887b68f6b1e443da47b98f221ee23d9c7910f651eee3c887ba845b014c11642078082081a1c8c79307211eae3c787aa817b00fc05e40b9807e02e20f1c5f303c510a62f8842881b7013c06d40df809e037a316c5ef0c5904e602881388277014409d413d80a204f206ec04f01b9035e02780d681b3013c06c40bb807e02ea05fc03f017d04de02881368c1717b4305462b8bde18aa314c5ef0c51189e2f78626840b0104102420d80820832104c0410411082e020820a888f010c223444580861112225c043089511260218448889b010c22643898f260e221c5c79307150e363c9838c871f1e4c1c750f98f0e43e2306c5ed0c19183e2f6860e8f5b1e3c3d647a98f1e1ea23d3c78f0f4d3ece0278fb29e5f1e1c797402580820092459c68f11653bde34a8ef691d3014c47450e78086451a142c04321cd0a0614282811e55448e341871f23151f163e28016a23b035c04f90fd814219fa85ec46b0be2109438e50478e3a045c82350578cee09ec13c871d20a314f429f8032a08f19dc8234e3b829e00f471d50478cea029c8bd502da126104c836501f86b623440f5902d0c2a407a81ac6a30c313ece07d84f91f65408613580fb01fe0b9489482b69ff3108c2344fc78e061c2c3bc4fb3814203627d5c04f00a60b927a2c5ed0c161dec129895e9e871cb432087789e771a1c0f5828c9e5f1e2c3c48d709e4b1d4435985ef0c764702726ce4d00aa160a46ec5f30cee082415b48478606242a30dc7450d560f8c2f482191dce218447a884711ba186c16646098e5a43f4304478392e61e0a784d00303023cda753c7510e5e16643be4c3f8d561a8c61f4caf805612bc6574e4d8ea2160c2c2842508d12b2e29b855e92e7170c2dc8d188f0734842e78d628f031e0437f878292df3d0c0c58fd292cb05fc0c58f2492c705640ab877c92bf1de43bd815b06d1257635984a70a150096038802504112566010802302e9252e4a581c703962d9a4a5cbb703a22b2a48bc6b30a3e1b9a485c6b30a4a1b9a45cc6b30c96148c37048698bd21a9c3a4886890e709943d8c3ed0f6121a610c86188f631aac3cfc78722c51e6638f86830f0b1e1c3cc44f58bde3eca169c74d1c990b3e4a58ef70d6a1e143c38043116607cc27a88b90f3e0b4c50d899304c60f64500874522ce21cc43e8921230e1ec454f86a90bde18ec3a78629238e291c3708627059e13dc8a642d38f0a1e7c4a58ef709ea010c45986830e3e0b4c434889d87be0f644f6486991721e1c341871f0f32242448c88690082010c8229035113a18ec85e42d39dee22e43c3879912122464434804311660f44822889d0bde1d3c169489d917240844ca8f01143d1e7e3c2894b1dee13d402188b300ee01d403c807b03e61e7c3a68e4d07ee22744b781cb151922764a587851dee13d40f9879f0e9a39341fb83d111721e1c341871f113a1e64484891910d2242c48b8f010396259248bc98312b20c341b981611251242e0e5896291730ec41cd8982913b1e144a58ef709ea07cc3cf874d1c9a0fdc4b59125079629dc01f8a171286059c7908f9e90bf21b4481885f06a51e7e3c380431166289c553899b14160e6c341871f223a3c0227ac95f12963bdc35a87850f0e010c459804103e609d47978f7309ea1e7c398831506820d6444e839102be2574341871f1216245c3cc83df0e1a1c2c3a88763121219fc4fb855f1232126c4fa88b913f214bc2d2495d8f0e00fc0208a0113260f7c81a8f45050610548cb91d4922f3bdc35a87870d061c7c3cc8909123222e448583df122e0f944b1491784ea0e440af878700ee01d403c807b13f2173c7fc89f10bde035489382ea92171e1c38f86830f32242c4868879007e010402190351e8a411420a90bd0506257244ec041062a1cc41a08359008622cc1e883f11f8e1e1c341871f0f324114485890d10f2105417691c712e51e7e0f987851296257c7b984f504ea3cbc02188b313b61a0c38f879f0e9e278479d89c28f3f1e140f9894b12be3dcc27a82751e5e1e1c02188b313b61c7c34187991212246448b8ef70f3e3c2403b80790e0e270c1b483df0ef6461c31d89e08f3f0f448c389e10bde0b4a27ac2751e5e1ad43c38043116601dc03a804100f201ec4f48aa70e620c541a086830e3e3eac753870b0e9e1d443b0867f224e2ac453986e109360bac28880c109f2292c3cf86a508a6244444e84f49d4f))) (q (q (ReplayFast.packedGroup 6 0x202a283c5070a19213e3ec884f05e932061f183d507b63202997c497092a021c04283690e621de2996c12b0026086a995c6a124f11ffe44487fea653043466e532788f21f6a992c6690cfa0ad2991c4c509ae19fa990c23d007601240a391aaa63f053c083856f025d15662a985590e394c6e0a18107035a048c98d80c8a63b044c04b838102f54c6e3fd87eea633181c224531782261c7298ac10702454c4e3fd884ca623077c104530f8492089a986c121001a02b2985c57902754c26396860aa60f1d7c38e53058aca168a981c09701714c0620e8e6b0c72112297fc08d019202bc97eca710fd94bee09092b102594be603e852aa5ef042c0b6812d100a204297ac09501ee03628ded0df221a46f237cc78d0de6231c437891f23791bce37986f925e745d4978d0f706e1442682892cb0b0204d488452ef84a20822976c253040d4bae184835b06554ba60cf814525ae042c3f78805025946b602191aca5cf12042f280f30ff14b961fd80d507f94b8e47291bb1e0142b62f190ac8e7b1cf48ca855ea5c316fc2e58d5ea5bf193c8ba52dd912e23c296dc30d19494b66085812aa5af024c0644fad807200f401d8faca5ab1aac132879ea5a7120477852d19dbe398c30a8efca59f1f644628634a59b14d42978d30a0ff42142f2907e90eb21d440552cba0a21612910c72324414b2608b80329cd7121c73552c783b207b2962c2a3040d35661ca83a907562b4a6a2cd591a8a3532961c2d701f20c12960c043007e138a95fc3bb257b1a2c3ce52bb84de0e3295cc707071d4ade424879ca56b21243cd52b382424ac669d8802a55f03dc05f52ad90aa0cb2955c72906b60c24954c11f06594a9e11f91aaa54b0eec8fcc72123f149de3429276a5471fa43fe52a186160e541b9529f884a150294ec4a1097d4a6e08f854ea5331cac3bc5297a0ae0e2294ac69f07821ea2949c72b0f514a46344879ca51f043409c528d86b60c241a9528b8d3e1ea2944c73d0e394a1e35c875708ca189a942c1eb0e4e1802941c3a111e14a06390879aa4ff1cdc3d4527d8c5e180293dc26b05710b9e13582e6a4f309ac33f5277886e180a93ac203068549ce18a9057229549c61c0871ca4df463433f526d8fa61982935d057071d48ae25386b9245549a634c92678e764402932c0950065485e3919216a4c71a2c1dd828ca4c30c541c7525f8406182a92ec2190591496e46d8868a4b317a43a488faa4af09ec1c652558772494e391879a818b031435682caa4a31f84484524f8fb61fba926c30d06e5492e0ac813ca493216c37e5247849a08b2922c081088d490e1778414a4830ecc3ce523f862a0cfa91ec37d02ed0ab6156867ea477080c34d860ea473194c3cb523786160dda91ac26f07111f7618a871c8a331f7428c523392361f343cb52318d061c7c3cb40df813e037a917c26f229548b604c912ca457119428247538842111235bc7530d6e1eca914c15f0721489e34583b10f094896014831ea44721243c25221823e0ee42a78785115a244a90fc41d08cd48763c291bb06e5486e21b92198a9612ec44c88aaa42f0ee43c252158e42467a909c439111201a2908c6970e661e9a323c48b091a1de2304c6470c11483e13a82eaa3ef1a5c8fb520d813a035a905c72b222a12643be5209821a481e0ab8136a40b095c1b452038fb220cc10d520185ce0ba4139822aa3ff09d41c451fd813a037a876c68521d947ee8b28784a3f31a2c3c251f78e6644028f6c09d230547ae04e80d8a3b31d343d951d58b1a1e028e0c6bf0f7146e62ff91b78a96469645688d2a34716ac3d3519f8d121e5a8cec6990e72110c8805153a3760dd2898c69d0f5144be35e915ca2431a742d387a6a23b169c22451158e561dea87dc8a9117943c6341918aa1db10dc2ff50e38e9a40d635e87b2a04303e406e45078ce2141a735c41d08d5395601b8e549beb0c846fa4cff8f0e445266fc78721f532be027911c92330be481048dd8bda2372486c021195d241e2509120920b00fc8a94903807e44c2480c78721d923fe3c490e28c1317b430448fd81e647aa47bc5e9206923d63c98e6a91e7063479048f18f1a43c2477c04919bd185e2f4861691cf014c67f45638076158a472c78723a9235e0ab83689197025c89743758f1a0dd22ffc5e70bfd048601c812083df00ec0f741f1807607c20f6c03b03d910ee01e843a887300f421c443d807a10f2056c037015902be01b80ae816300dc058412f809204ba096c049025904c6024813082570124095412580720492063c047018d032602380c88197011c065421d8096087210fc04b043d086e025821a824f00e4093422180960882091c0390245115e026845688b3013422c4455809a115222dc04d08b518662f486189077243441d47e192321f82464c91911ad1f2647987c8910b23cc442483191e620c2414c8f310511fa647987e88fe323cc3f848a391e6228a447c8f3111d21f648088e4905f24044174805920220123fdc9010ff5218e43e886290b721f442d484190fa210240bc87d102d106e465841a915b232c456489b9196226a40ac8cb1029231e47a91a490ab240c42a48a9920622a243ac8751191222643a8888916f21d445b48a590ea2292449c8751125231646388e6909f231c4274833918e20ca3e3c9070f8d220e4838882901f) (ReplayFast.packedGroup 6 0x24bc4998088925b24ac4968088a7833bfc2f28ef4a77f13349dec48f088d4eee180825b0dc53dc6381869f1ef112d67b887c309694ede6d3818b1bd93e661ec8f98a6a738dc2fd8e909f173a5c2098e7c896b3e2c25a9352a76b086472b535387b23b1a905c2fb056d191e07f852a896b0f0c385866d0cea44ec25a80872416235c9a98647154a141451553ab8c961b82552c70b0e06125c55246478e161c0c32353538e161c5c2cd8584a61720ac3e552c18baa2e5a92fc5d91a1544ee385866d0cea1c5c028804f00aa162c2878a69121b175452244b58f5e0f041fe83c30bda17cc25a890d224f094c104490d921a12d4381869f0f4e1ebc1e083c30cda19dc15b86e70e1619b438184d501fe14ac05c86e325ca3e0404b8963037524361e0890c98ff052c11c9338951f1c9c2fd832a94571ebc6678c7e921b1ebc8e744b587a23e2c381869f0f4e1ebc1e083c307261c2c33a86770bda17bc2f991150c5e449c104890d007e2a3c54489d91dee0adc35189b30dba12d49608a2aa24f1c2c92f91149f171c0c34f87a70f5e0f041e1870b142e28647c58b8b224e44ec88a920b121a497e12c91d59d36104c742490d8e061c2c3be866d0bde473c46e86e709aa03fc295808901721674069890ca39f0bec1fd513b9432285c385866d0e0644ec3bc86e1239e1b8a89dc70b0e2e1ddc12d88d70b0a274c668512787823b1c7ccc3df18f93e5617d86e29f17071c5914f7187821c2c3368f711f16336a7c7c16319a13dc6385866d1ee23e2c5b44f719ee205947c787bd1ac93e3e6b2870b0cda1eca7b8c70b0cda3dc47c5c7bd0f653e0612d83689ee31c0c34f8f711ef31f0c3d34f718f460f0c6388f712542102c74282a51b5a062c6f94f7198e237cc43887d110de22642f68d770e2e1c0c0c5811f1a7244846b28cfb0d0a128425f85a5085614d42af85991aa53d7e0e38bb89ba705949504ccb8f7e458a4eec73b24bd274e2e585b91999189666585bf19a1016602480591ed1016e67e859280b3374c6e8804d00963e3c7bc805b0c42189402c87790ef615e49a9476d8d36440202dc04b1ef201347c78dd31ba2016c115802d03c201642be913b027501663978058887b0564985405b809a3e3c043808300b63e542bc846b005e04ea02dc04b1ef2093412791d480b34ed40268f8f00b20a147c540599ebe01347c789dd0af23e542b293b500963de42a3805913a6178421e85f5068a3dc42fd83271f321db47c040598a8e002c004805900b60c8439b81250ffa221421c84b30b663e5a52dc41d089110f6005805900b6164c21e8885116927769da804b1ef201347c791271f3227747ca93ab010a021c09d802d14b608aa9d5c9dd1f2a01347c7804b1ef2449c7cc93ab276e04ea9d5d3b5009a3e3c017802d08d6296e7af804d1f1e012c7bc86230dfe1cc4142872d27563e2c7b885470bf6296a4eec04d1f1e012c7bc91271f324ed439882850ede1cb47af8f8b1f020d147b883270bf627729dac04b1ef201347c78dd31ba24ed40ac8579091604ec017934f0c4a11aa9dac04b1ef201347c78dd31ba24eec2be93b50c4a4d3c94f871c8afb15f42bf871ca777012c7bc93bb009a3e3c0f093b104554eee125824d1efe104c7c053b9903634ec09053b580963de402693b51f1d44ee042808322754ed689393b5276f055c3c053b58276449c01687812767093411553b18c4218943bc53af83b60812890c73522414eb607e912ca75708241a282550c514ea618d827907114e9e307825522014e9635082baa74703f408084e295d71d743b4871c8daf1b5c366867e95772aec5778aeb15d92aee3588abb0e9a464a9d0c43726dd4e0627a91c7273a092c9c0539f8e564a529cec6af0c761b829cdc68f1e8b1cb43208f44a4fb079493e53998bde1d5c94453918abe13642ae4abba7222aea9cbc691272b0efc93f52898a6e4a229c9c3f505a71f0416946eb83d64dca374c6eb0cc61ba29c8c1cb15d94e3e35e9192a71b055c09e538b8f9a1e129c4c097071945062f79140a70f47244909174a70b0944182538386320d0a9c0c10106094dfe8ba865b06e14df608a8540a6f712ec28886e0a6f318dc35786e0a6ef1ac48ae53758faa20e29b9d2eb061249229b8c9c9117d4dbe2ff84bb26db226c469536b892611329b3d36715d94da631c877ea6cf2bac57787c115d62bbc3a69162a6cb0d642c6877c90ef21dc20a536384c60dc29b0c44311654d7e1ef8ae695d716e4575535d8e1e0cf29add0df22e94d66386877ea6af1c8c1d08784a60f0e6c3ce525f8d36497a939c79324e51dae66e8111821e04443b59306a6ab0b1c10d535382ae1dbc3b1935182764d3e088810f0e394d3604a80f7225a02e497a80d72697129c360932aa69309cc11286bb05c54d1e2a39345820e0492273c6630ce2138a270c4e70cd2138226ec4dd099619fa410c0f31042145a9a1c31b04f20e3a3ffc4730832048c3ff8438a683185410e533f81e6207445081d50a2e065427492f4800f03ac01b814b024e1ff43f491ab000e02ba41ac615043a116c4498834a67b2004415812b0436065415f80d6a67718742818468a67303ac01b8049020e1f5c69d9334a66f00b4014817a8163062c05853358316048a999c10902fe048a998c73b0c1d44fe24686210d2644fc234450d9126)) (q (ReplayFast.packedGroup 6 0xc12165c64f0caa0f640b2837510de45842e785d31a0a2e744ae89170182035417682cb184153e6a798745191d53de1868c8ea9eb47441bb54f38c9e19549794d5784ae355aa78c251040953be2bd813aa9db23e442e8350a94f1114a538448a9d703fc05f53d1872a4f42a74c1b123d5539e2b484eb08a9499e1029267040d50b611c85fb03b207ba87ec0f901b650b487e54e58d661b94a71c6690a15538634a86e4a9bf03f4a58520d81f24832875c0e3011a13c42f1944f21d6145aa6ec0ff09aa4c0aa6dc1991e25536633186730569535e07d80daa233096488c40a3814a028c33f54d5899a1554a3954d3814a12c2a68c61d09f611a2a47c0ff291d533e18b8032a99b0404295530f83b64c3aa65c0fb0a55532635984a7298f1a4c33f53d1861643849e8832ca98b1a2425084baa9871f048b147dd8f261f723dac6bf07ee1ed2a60c693094e257416880f9195d52fe24e84baa4a3485c1849250a97b1c14386877ca97717c42f787170e161604a5cc48908d151f607287ef07c6032a174d449021651f2170c2e90ce60b82a57d4af09bd52de8bd8285083a1c7418d8032a96b24444e48602a96717c42f68448a963025c89640a7816609c405354af8d4244b427054ad8d5e1b92a0bc107282d4c560a19314a9571a3c3055317822a4c5aa54c08d01c602baa53c6990c15529614e867ea94700540f754a1883250baa4fd3230171527601e847b23554ba604980e5028a065c97492f70b6e28823f2c7e5015d526e2458088a933024ca25548d830200dc0a2948ca92f122427e8466a92b46ac45a8594a9271d3c3135491896616aaa47c4d10171523607985e30092068ca45d1ab103e07529fec0ff27f952263b3875b269d521e0bf819703a952162a19304a9074c9c3f792d6857b133422242b3856619ac15e5481811a062c0308a711a7602bc21893348e7b009c011801b005a1cf2a3fc50d08b151f687f812a8c43188411553b9a7720752a3dc18528dd51e62498448a8ef1234235476d840a1db4104547589b202e2a39c41d090e1112a38c4d10a5551be04780aea85f11d422a4a21828a065c510812ca82f050ca179416a8db023407180c8a8d71904a34c68f0dc5519e2458466a8cb043409d5463812a03dc05c4979a5ea0fc49f147b992f625e404446bd8d7a1ee2a30c09712054c9e0269326a8bf006c011808886730064010808886670ce4199871ca8bb11d42758516a61b29c4986545b8ea21d3c2355213809a1064909545986660822a2bc1a327994cce0a59332a8ab04540bd54538132026c33f54518c0e111aa27c4f1034e032298cc4932631513616380c6a75f09249d7544b89da0322a24c1ab25ad504601c941096db2c9457e83a116d9115e20c861508ad511e0da920c95cf1a54573528f82b24a3aa22c0f72259510e27c84ff0cfd43861ca83d511e114063a283df06b643848ba42d98a02140c33f42d185a20b6433f54418ade04b2a1fc0ff098a026c05d429382120c9c090428b85161954149543d810201fc2248031041150ee01d8149009212149535439828a042c0cb8a21025550de01580daa22702048895435846607640f8543384b6094c30554318a6e1664397855ea85f4ac40914005911e46ac0028454a85b027c16880daa2b307548ac8122a233040488c542b85aa08a401480da9e27024c06348f391e63c4c0c18f16a853508c2048e9ea84f0ad415d80fd017150962fd8d32816303ac0585423881e10147465421813a45eaa00ce270bca388a71bd4011c6e3a2c1948ddca83f03946e344b58d3e1c0c25a941d8f861ea262bc61518ad506e192814d024150660a19417820e04aa9fdc5fb1c714fde9fb8ed508f63bc274ed3fb1d3a3922a0ac329258d504e0a9814b1bd550468d587fd0245503e07b940d812a035aa05c041007e0aeaa04c40f1d65501e0759405811e02b2a01d4031d1610447365403881e104c73752ef8bda17cc977511da23a111aa00d4011bbe0c8c6eb5401864a0c9c71c53ff9d52179475653fd89aa02e29fdc23f047238ca9fcc03d007638fa9fbc48308fe3b32435c1d910d54fd630a8ea4a7e74fcc0c681831ba94fce6ef817f1c354fc625c8e54a7df03ac0798da2a7db1f6c3eb87e7261b34ec98653eb807200f46f153e1a7c2366c0c58ddea7c306349f053e9804201b405c53e79de2179477e53e5808e36e29f1c09501b54f860c78d889c9f393c74082351ccd393e12182391c9d4f7e2f185e11dd14f766f585e51bcd4f6e403812ca7b305fc70f53d782fe042471d53d5825a26b42c953d3830203ac0478197015a1f963f281d4a24f17b42f99126a7a3443442853cf9c32384c1938dd4a79b051409653cb809a012470253c98e161c5c2c253c7819e142a9e2ceed0bca3bea9e1c3770cbe16928dcc5ed0be6095410450e78d0a10dc8dc4f719dae151c77f4ae786061b9a3d9c5ed0be2112489090e6896b3dc43d184b507820f0c34f87b2918b17b42f8855508911f6646287d88f6707443d949338586213a3d9c9330c5e4f0c17d93c50e1619b49e38ae707a61eca9e3c3d50e1619b43d9cec70f660fea9e2c5ef15d22bc45938b051e1b1d241ed886904323c329e1c5ed0be61934104864b0cda1c5c33b85f10e061b9c15b84d5088e47543bb855f0b5524ce385866d0e061dec9dd895e925f) (q (ReplayFast.packedGroup 6 0x46ec913558b8d5a231a67fc74b19fd56261ad832cab0f0594aa8558580a6015431655838cfa0ada418c21b1062201aac0c08704514c2e078884e86af1024839430f86a60d5c187804b26160872abfc0c92afb2fac0ea47e5811e03ac0c087e4aaf71a64880557982120482959d2b302554ee6084814b2771227e2ee887f113d555e2f4955684ef09dc1398032a34b469430155778f1a0c34780874b112d0dd61ea826506e955d634385feaae70f4c9265571a6da4a72ab7c0ab1e7d20de2a588ad106d55b68e88374aad74664a995569917643d4ab3c5a50cbe0dd2ab2c09702f5558e0b29532a787466488693c2aac34c5c0bd555f907e0a3aa7ad4f52a6521de1cb8877073955760bf9004aab705945d85559830a153aaabc74711f549b618b926caaab124422255538fb64cfaaa8c531094a1692936c26d24d9553e334867d05755536020803f0565552e43c8414aa8f4cc4aa3860aaa930e641cb8ae2aa8700acaa1554789261112aa2c4a709c9550e017817ca4eb1cec93a55418cd21b92a9fc7571a1d54f642c8815032554ee055868d051d54e607e80baaa6f3f3c0c58f3eaa6b095c182441f883e12c27b1c1a3034e3d8a917c26f062a0ef41c744db877a48ba264c4c909b619fa9b8c725086e4dc4a99c5312a5d54c63a88584a313272444c9188aa5f12842d2552da8a602e2a95d2eb1631509ea13809705754dc69b886028b63150c2d8552981fa02faa93c6630ce2137aa92c49108915476a8e83af07562f12a91c74f0c5154860fd8032a2ff00ac8bf551f883e1112a7bc3f129ed547658183a915c9546e03488a50a2d54667de817f2001545e07f94b0a0c310248305515814a025c2725513a62e05d2830c40b20c1544629885a485cf0ae4a3182e6aa1f014402781c0884f109c2a05151a2a233742c5550d89c213940219180aa171e2c29888f8a74f183c9d38204a10b42147de854720f1542617d914eaa0f1a4c35984a712ba14149c38a5b09c5541613a83f10721540e253869312ba4e1c27249078942198446391c9117e241aa80c097017953fe34a86e6a9fb0994186821910c30d44164916110c1476e35786e523b6343a9aec6ff26b90fa664983e9173d53e60ab8138a9ef09d48a5521d819e141a32dc74521be44348ba865b223d1bde3cc8909221a437c38f8683243a0dd437b865b22e953be341871f0c0149b60fc81e2818b129493680c4a9cf1a5413782b4a9a33ca49a14f3b87520bbc12f8f3aa99f0e6c13287992376447aa61c39b0f0a242488683d90e8a447c32d9222a9331ad413582fb0d2a0b8c1a282b48597242432d82caa3bf477c27a548784d61a5433f4f29805200b40ba43b581560ed47945389817a02649c4536390822452911d22322e94a0e9ab91bb25050e76185839d26c52ff61cc8bfca4d71e4c93552978f264a5aa3ec1a528f952060a59480a2b3052c8ac521388e6484a002c04d0009001e0c58006906b11e441a52e782a64b9a82bc79320ad42f602a90bca52b1d1494a42e983560ba2974c10b25d128860858a2093a70514a43462593a6189299cc14526711bce32b86f291bb199446e527f861a49faa2cc47729cd0a4e0a68292a89f03a4a4c544b81d2512aa20c0e9289d115e23f8456a8570524a205415846650529e9c14527a550a607c942aa7771a549dd534786b250a299ac14b26694bfe07192fea68305249a3530184724d022f5c4932601106e2f5841aa8a30564a775445891a5342053c4ab014d25e607b8978a80f094ca2c53e389265142310c24f0c414b1e11992c6a74b0604a03533b891a4cea962c251258923de3a088f691df050c47746178e82185a473c24b11cd2ba655d8ae8a70f0254a224059808e016252dc48714b54de607b93e2918b1244462523b8e7648ea90fc487243d07ce33381f2a2ab121c8aa51478082451a94ac3eb270e459a93fc26307d60dc293dc319299d33ae17d927a8d03472448a879a86ef1d34a6142cba21a0dc2101cb490406330c93f82cb29ee34e45a492950406330c3408c5b061633ac32a83772392245469b9255169149fe0b28d2c99d753dc69c87bf0406330c3408c5b06160b2c5a492950ca61954696816506ee21c43e885a50a6a4ddc6954681a9ee34e4165868119d634dc3df916f878649fa675c2cb0d0634cc4eec64113b9080e16594f71a721ac413793791a6e1a0c3448d3319d645bca7c94fd077a080c91d84c9274953f69bc94f71a7234dc3418d330d021d343e08f44a9f31a0c3968d32a52b0e641d983ab198634dc62d87370f7e4a52a7bcb49059653dc1cc83b329fe330aa7bd4fd198653dc1ec94f8a9fb0b2ca7e8ceb0d1253fe9088d36a9fb0b2c137879326f234dc3418d330bda532468294fb8b9e34b29bcc2cb24231f0c9cf42cb97c21a2c69b87c305952ff61ec8165270e0dd2165cbe10d0e34cc3458d370d1a33ac90882cb099a22ca165cbe10d0e34cc34082cb1a721ac430dc6410dc10b2e3408be10d1a33ac3438d330d1634dc399921126f234d45a48d2d22360e4c2f6878f0596330c5fe8d050c36308435a82750cfe131c45953798c6e4de426691008c370bbc3458d370d0e34cc88d83bf18b6186c6474bfd97c21a3467586871a661a2c69b911b072634b45a482cb198617b43c786810d66245c28f84a729921b8413a864517fa) (ReplayFast.packedGroup 6 0x1cb4b48427f84fe12fab48c6b10e9a18223ecc7d90c655a3e3de912ead1b1414b45c48b08d547363a8877e8c131a3c320946b1e86182437091cd0ef55a2619b8780a50b1d343de90349ef318bc9424cd78e561a447bc4b27964e335ab43c3090e5223e2b42c4950a0d5a0e3e6879cad0314dc2cc8584964f0744593567f8e9a1eea435c23310d54cb6402882f265959f604680c6acf70a94a6f413d827a04dc3a8934eacf31cac3d356778922010c02780f91aad59d68438fbf0a8e41eab39c4a10d1a02ac25e847b2539426e205909aac3743b421b957090b3586c42c567187562dd2b37d5a718f159b61d592a8acd7129c28f84deacd30c543c9827529ee0e3c0518174accf1b2ca2956398d26541438c91d32bb546a628f86b3235142267ac95292111587e35a826b05f6587a684cd092749589e35a826b05f658e415c561fac3e0b928ddc107282145ce8dd8f00918f12844634629a2e64ebc314560b8602589aaedc7932bb55706390960aab470ebcad1559588fe5652aa4c39b2a9156f634795c0a4ef1c9493b47558eaa1edaa03c6932b7949e63c79278a1db1c9487652858d0e4a120efc1df280d49463919250a96f0154a5b56658d261b8ab12c30d2c4a47cab31c4950a55551e28f85048d2f1a5caa35661886e52fa31bc6370c19443e06a910ea223127488854bf8a2652fa97dc10725f50dc61328370acbf160c24495d2acbb0e641cd8b74acb70bec17245db8bb6515ab2cc9e70de51e5e6888796acaf0beca7056438732590ab2ac399072a2c02b29c41d088d594617d86e49f2b1a5435a8f94ac9f1ad437155c18d5e5702937c6b324dd4f560a493d4ac9b0fec0df5539a55e54e4257850a85cf09ac173564b885615828b7c69f22dd59063609640ac9312143ed564784d61ad417d82e2ac8b1ad4172564382ca4932b20c0d505c958fe0b2952eabdf0c341f595eeac7b09ac172563b8cd219c43715639a8c60b9231ec7570d7618a2315c6af0c55117e31e87570d5e117c31348378bce10dc41b552184de0c1239dc68f0e765482960d4f32445195e29886569ae7129c9604cf79ae610dc67b563782ca2ea2b1ac11f073e0cb2b19c6b32b9958c63c9838f0e32532296fc6950dc5195e96f86510cae4d6c3cb562f8ce20b92b16c461085126d610c89b4ac57014402781b8a55b4ab4487562984c64a52b13c25329b24eeab12c21910da279c1a856238a6214bc6a1561d823e1f84b0e562180fe03360669200ac3f518c15b561d90a20cb296fc78711f223ec48d890f25bd586e456854cac33028c0bd55078a3e541a960c6b30a3e4b0452d84dea5e70fb4355826525e5585e356849d0fa9562e252958aac2b1e143299510ac270c2c37e56118d2a0ada96fd2df0f2d4dfe86f910d26fd583e34a82b88f630e94131868b0f6158362e58ba2a47322ec3e692392a21454e8a9879aac170e9c3cd468187421a02b04c09702f950a612594289ebf3d7c5b455f7abee2c8cb03c39b16cd21d6a7595290dcd176e43a85daac0b1d5438e5603966610dc5b14f579eaa1e8c7ab56018d52575a84bd061212d57fe92c886caa43551ca904335866a1c7292ec25f05de49727e6c17f1f9957f60208342a4871a2ca615197a32e490aafdd10d073957e62d990b8abeb0f7c1f18c0a95bf0f8cad24313abea0c4a475c5e90d4e0864475431397f20ecc56f431186260c443e2882303d9468e2eb8d428e6f1cdc8d1444da6d6113424786e0abef0ecc1cc8cd8ab8f571c63783ab16cd57d61d883af16cd57ce13794c8abe31acc28f86e48dfb1e2437e55efa9e6530aaf6c0d512b956963559174a583147cad29544a4bf497c2eb92c0a4bf497c5d1535ba6b62422af5c3b30f3557a61d488fe8de721b437946fd8cba1bf447d91c90de724749bf465d8cba1bcaaf3c3af11fd57961f18c10abc7577caf185d90ba6344aaf1cd650ba2348a478c1c1037a027406d46818d0223c2af0c1a71f094ad635583e307664ad48ba55df977257765d485cf172d576e35a919aabb342d485485471fa1575e34583b12445521e35a9486abab12342c155d38b0a160c29e8468a1434284209908aaba30f5461d55cf84960c12ae6d4c1122d09de2c285830e261c5c29f853d00aa09daae5c30b188957267f2818b1eb5571e1d983ad15f557167c281ad1fe15676ace8390ab870e0c33f55038a3e540aae0c6370dc9464e3aa91929f6314bc7d8427784ee19faaa2c6930a3e5512921c3b1248556fe6418437194956f628f84a709c556ee36f84e2ab7310dc66a55b782ce54ca959c10702864acaadac0a32ac156ce1f991fea4f31a7c25a9278ab6312442265111a22252faad7c7550d7d551e02180410c1d5486a9095468d7f1afc1fb87baa77305fc9dc555f8d16489c177825f2abe2442ad6c85b1229490e1ed9242ab571ad420055a98e261c5ca6455a7875a0ecc58155a5a70e1422ad1c25f05de54eaad0d4530179556648491992a6614c448788a912222264aac929ca7db03bc9f64fb187361e1c1e9830d1f6133fe186872119fd567e2429494ab3b09bc1e7559b82ca169267fc52f19fd56660b3816116c1565e2b588fa871b0e441c68315079d418e1ab9062ab2b17ec21d53598e0a4d62ac9c4830fb5564613a83f10719563e18a9504859b012c02382ccab1b1c1c387877ea377))))) (q (q (q (ReplayFast.packedGroup 6 0x399c77e8ed50e2e1c0c6f8855f0a8e34f45318a5f17ca305c0f58c2518ba0d9c04482ff0f2d5c9e3e987c31e155c965068ab304322702b91c70b0e06257a9fad3f51ca55c866c183b316e55c7e75987a31e055a762a38df0ad333c2c76b85fb1c954ed60b7817122f54db61d989569dff3ab475185471bbd39ee39296989bb7376c73d4c859cb612e46c84c179a7e086464947d38ee617bc2f9825b045618bc33686770bda19943e98c1715322a746bb8cab190a3bfcb6b8367237231c44688bfb096a0bec15a82b705ca518c1e4891712f13bfe33686770cca0bfc17280fb0dcd3216325866d0fa619dc2f785f304b608ac17182eb01f2305c65585ed1aee2a7454c862f0112591c1b38bfb11a231c260bc7730eee178477f47d38fa617bc2f9825b0456305c6424b7d981e0f745be4c17a6da305a8bcc6770e3217cc2f889bf181e27041e98c1522f20e423e9cc170ee617bc2f9825b045618bc1e883fb0fa64db63bb87170e06157c3b985ed0eee4f0424b87170be21c0c2238ebf899a15723e9c6650bde35ec61d8cab2e3e1a9c4348219272a237c6be8b690fa60ecc4bb8e5318570ef45fd4c17ae42305c4e08c25187626fc3b9877726da4ed46154c17982e1dcc3bb85ef0be6096c115862f07f63afc734821915662ac469f936d1ab64ed62c78efea6db1dcc3bb866527824f240ab86dd2dae242ca5d4ebf8bda19942f78d7b1aee34e4b8f88690e4a4e5446c8d7d16d21f34341969c982f17bc2f9825b0456305c642cd7b187632ac1ed93b4982f3afc1b387730eee096c31785ed0cca305c9e084970dba5c8c6588a0d1416324c044890b0a52322c9b68c84ae470f6c7634c179d7e0d9c3b98777184a4f044e089bf0bda30f43b9825b0c5e199488c84970112242c2948c1d26da305a75fc5f10bda51e43b987770bde17cc12d822b0c5e1c2c381836912c65c7c9e48e692e423afc7b88c24ae431ddc3b985f10bda51e47b88c929d7f17bc10c8d3f1ab60f6c2c78ebeae3f31c46bd8c3b1e1a32aab8ecb6f169610dc59b571b831606046ea57198bda17ccb7647978cda19943728e810bda17cc03f80ff040e1e5ab8bc7cd0f315c5653880b0ae27020429380b8a21719b433286e50ee61b9a683d10b1a0d5c466cd8ea309723aa2b4cc6832d313dc67b88df29c3336ac70793d31c59385e70b84131c315c3e0cf8db4ae175c2c2078e990db63a6ab86c07900ea0c12b85ceb30db63adab84c42b0abd378671e8e8d064e3782b83cdbd081e36fab82c70b0e061dfc36c877cad4b5a946bd41fd808219dc33282b903fa03fc044570389a2111ab80c5ef0be215e423556ff9c6617ec72d56fd8bda0ecc5b7505ba0b61e629b1d22726c63ceab7dcbbf16ea07246be47979c920a0c6d545ff8f2e17fab7ccdab270e0b92b7bc30b0fc1376e6ed85471ce95bd67258e85050636b2b55c5ef0be25aaab79c49129655bc62da8d6aaddf17b42f982a12ddb094410356eb9c8e17ec7694d099b3e387c075814b1a115ba627480dca8430434a104e719d1a104c73856e7864a0c9c81856e583960744566564f85fe593ab71c66b0ce61b8a939c7312bfa49ca8f0c49523c120ee41d8844adc343742f290da9f5f047c0f58faeab3b56741c554e38cc6538ab6fc03f00823ebc0c58f2a94f701044c78a7b14a2275c0f5811f0f863ebab6ec3b7077624bab6dc5ad21714ab69568784adb316643bc56d78c96193404451b18d66015402784a723615b5648d87cd246124e650c81d11271524e31d9492ada7122c21e8579005e119a8e1c25f23855b463a283df1dcd5b3e1d8868b07c64adcad256cd80a201542c555eb87be461a8a8c70f22a156b639192a92b5a57aaabfc18b011a55fab65c0b9017e1a54a29549b8822102c852516d80aa526a8b5d16d22d520de3928836ad93429c7e78547216553b6184872906b653b2764c6a71d915b1e1d282632d8b0fb4b36c6ab0f3d58763c585310e52587295cc7292cd93cf634f83c104de4ae43d648f783163cf246dd18711b623dab61c48908d55b0629787430df958963a49624895f12bc069850ea46f0e7c0b292369183179c34188c10f315afe484879cad7b1c84af55215a42a344493b54c38e3e530a978c3d90f3f1e7cb5e86f125e15af68ba86ed0f3d5aee342871f0f093b261f391f304323b2416456b984aa081ab5bc31b04f20e42b5ad453016d23ae12f82ef11d55ace394811f065d5ac63449216a4eb0ef418a9274ad5f025c01946ef8df61bd4377839b25830f64165d4f325820b2c3c2565dacba2cac1d98ce0ad5b1cc402083408a4314849e349bd999e26f285fc5e3217d551e2539546ad571234234536d8d0a4db48764ceb8d2a33aab54c2992759533637094cd0dc55a9e83d85fb20515a960e88b72ab9f03e416a95cead47171468d560187be5802b50c0ab1eb5598625593ac970b0f7c5c2536da6da598213fc65f04fd43ee21b8683253a55643c28189032254cc87d969aad3f48c448788a9122222642988437298a177c2a5569d87661e12b4dc531086e153aab8c69529b21b9a8b3c4372ae249da44bc789061a225c8b346f787b21bdab4cd0ed1a221e12b4bc58f210d5a563a295eea32f465c91355c188f61fe2861c6ab04ca0fb41d390c32b815a4e34995da909345d4424928086eb2b7c87b8374ad23) (ReplayFast.packedGroup 6 0x38540bf8dd88f6717bc2f982bf045e001c3d98e511cae0df42078e528f670afc2f7972504322ac49da8bbd038e2dca2cbcb2704323052126c51723d2165a0a0c085010e0da2003c00702821f4c3858703049a001c0a087c30f65093624882158f861de20e9c4e922a9001e3e9866d0cca001c0e987750dc1074e2f685f10282001c2488447042a010c3e9866d0cca14a46ab87750dc5001e68387d303a63a740a085ed0bde17c4126848722aa296c22384e90a8612cc28f886b14ea2aa426c88fd1c86397c6d18de7009603ac0c58153000e2dbc0f58e5495531c5c381855c94eb17b42f88447096639147318ee90076012c07994130a3121ae435848509063ba2435d2d31df9093612684418bde5a92126c1411a0e1f4c38b870325a20934220886b0a922386247855d296521ae23b804d1a0e1f4c0e98e9d028217b42f8886b089612cc0a985e501e62a5c8f7486b88ee0134435444188ee013468387d303a63a740a085910a9211042d4886b8a86054c2f280f30b2e2a5c67e44418fa605042c88d070a9221ac22085ac90d717b42f894b3088e17f62a184b311f916462f685f1277d152677886151cbd093668387d303a63a740a085ed0be23b8c72e8e41090a012c01d824d2966112c24784b31db63b8426c8da101de47c2126c54302821c5c2f685f10e06093422384b31d7e23f476d424d828211042d78ee0842b050468387d30e161c5c2f685ef0be201cc028805515662a7422381fd0eea161c8d88a750b7a29320fec2151e15074e38587190e0605040fe84910e2217bcb7982530b3242f40e985f30bda081c25a9127066e341c3e98f0b1d6e39a477286152e4107f62fe81d384a61dd42f985ed040e12d4893833703ca05042158d070fa619b433285ef06ce074c1268ab71b0632d46be81fd091e121c37292d105f6310c10c85df1cbd0936341871f296a48c20e9c5f30bda094c10384b5224e0cdc0a08d070fa617bc5558d7f1b0207f4b7e848727ea3aca0a0c24d02820cdc893414190d61dd443585ed11c232c42f78d7f1552341c3e98e9d27f209341c981410e2e1c0c2af8d3d1aee309465981d31b0a37ac2a485451df61e8c6c092810c6a243c471925922560c2460b41d38b22074a659cc251bc63b440a781d383a64b3a612c47f090a3b4260bcc25182e50d473185471bb1309671f94351cb5238643585ef0282341cb7f8e49184a2f9430a84790e161c5c38187750abe34fc6428d7b1da2163c3e18d5b11c2161c19088d691c317bc6c1871f1966341cb7f87d31d3a0d6469f87750c66321447088e31c7e20ac89581d9043a465c9634e4986ca050468396ff184a2f9430a85ef0fa6199433682570dc6392469f8cb3049a0e4c1ac8c770f860c246c195ad16e539263e986650cda095c37187170e061dd42af4d078bde17cc9d94c2590d61f0c38b870310d61dd42af81410bde17c4b7585b3184a122428f8468984b1f4c612824d07260d6433686750cee1c6433286e509c60bb4152967b079654d4a82839112960f4482d4c258cda19d4332852927461b925f2cecb0bf63902435c24d0fa6199433686e32dde1b8408082570e164cbc2f68fc702b65a648f1424d8fa61c2c381824d0ef21f0c12681410e2e1c642f687030abe21ac1a18be51dfe30946428e3f1bc60ca4b374c858bf6305a612cd81075a31d260bce450a8e375a5f2c5ed1a8234f462e83ad27f63a8a435c717049a1c0c2af87c302821f4c33a85ed0cca17bc2f99129224e094c190820717ca1b7c96282fb27ee138c4358d3f192630946768219190a397a435c6750cca138c4358eff182e39246f184371a0e0ecc6804e499dfe09f49f581911a0e396c7688ecd009608e40a793ec9a0f1c5c381855f0bda5c7260bcd9f1b4a151c6c44be5849a1f0c2f985ed04a6081c435912706ce010438b87030abe1f4c33686770e32199437282b9015203fc5f28eff26da5974044838f012e5c4a5f2ca631a7202242938d4114c633b434192310112244429188991a0d21ae38b87030abe17b46c08d3d2dfa3bfa2fec7d31f8d09363e9866d0cca1dd412684950dc109360ad81410fa619b433285ef0be617c438187750dc21b8c3d48257020208aca2f8339059e00cc8b68ab3042b39a430a8ee482831f4c78587750fa63b5401e87170e3217b42f785f30e063bf423e821504565c9c0a08e6700e601ec0428369049a0cdc6f8855f1c92053c2a38d3d1926305c69c8d410bfa30940e58b9f10d62f948b98cc926174ed4a82486b866e3924190804b04fa0bec43580f11d0109363e98efd1daa3accb94972a842b1f4c1268e6704ae3a041298e491daa3bf433686770bde0854b948df10a8e2f9460b82832df230923cbc7a3079d08563e98efd1daa1c5c381855f0fa637c413e87d3049a399c02582571d0208c423e803d0bde053c2a38c17261505063e98ed51dfa11f401e85ef0be608ac733804b2e4e1e5c13e97292cb65cb41c9814106d20c8419b8df11c92053c2a3886b14be03840444141809611f401e87d306b217b42f7814102ae37c470785471a7a34fc6498d41182e08541a6930b20b55cb63e98eb32e5737c40c685471695596e33686770bde013cb2d972483fb199433b940b0cda022418194e103fa0ad2b94c7170e06157a9b6d36d156d1e5e3e985f30bda081c72485ef0456)) (q (ReplayFast.packedGroup 6 0x3b4c2d881228c6738fc11980f904ae0c1496182bf1d76301c16983df000d06460278257002a29c42f685f30082449c10392c5066e0c8413e8d9f1d46064498694050286387ca108e0281873b342f685f301ea03a40778e751b86367c60292c5182e3a8c71f827d2829005668388030072396c0258c4f1c06050c4328cb50fae00540798ecc802b005472d8c4f1c06050c43280390096200c65a87d7020e18cc15f80e11006223424a8489092e3b447658ed5285615bc30a81950186116cb748dc2802b396c6278e030286219401c804b100632d43eb80f31d9a200c6278cb51c06396c416888d0c66125424484971da23b2c76a856f2602185400a84588c67396c6278e030286219401c804b100632d43eb81070e161c6438885ef0e0618cc76893c9217a3b2c98f8ce1285518ce72d8c4f1c06050c43280390096200c65a87d711c61c2c38c87110bde1c0c3bb8ed519fa159485e8ecb0c2a18ca67ec107028623bc0978ce1869a3aec65880f11ce932d670185ef0be211c46598ab10eee3b5423c8ecb08d211ac27e85651b8606b44774ab188e21c2c38c87110bde1c0c768847727922ac2659cecd09024fdc3bb8ed0989f3b5c72d8c4f1cea08d402580390ee63b54623814b01e21f5a627ced71cb6012c01c8773189e3b543ba82391da2053c3eb80f30dbe3b32432c23910ca3b52658c19f1b8603e416b9447032e387a63bc04b04721f5a432c7731dad11066f184411cb61c642f7870306b2219419f82191c7e0d041938afe980f012c71f93f903b2480a432c359067e21941a58e031bc638fc0ec8703029a4fac11b804b0e16301c76b8c4f0f9620ac10e86db1daa18547658c7709161dfa63bc5ef0be211acb8085651da21784a4a4c4f988e1b6c76a4c4788e2309423c8c3dae023b2a19fc7190e065bbc19f92ee90cb378c0a682371c7e0764193821b105621941b14c0781e2301c73a4c17812a4eb2603c40f01ca03ac7518dc31b3e301604a80b69713449c6f1832103162df60a5812095df5bbcb8c8ea304fa063c0564ab1a17a3b2a506c2370696086a3e9c4131ce9100e1ef89a087c30f7c60343dd81ca03c46dd4389a8464d1c74540d1832e06646d9400787c2034400383dd2dca2ee2003c0d107c20e243e98403000e0f4c6278ce1075a0d6c1e48e8a8713283406883d122f21f4c20186770e320e241a38ef7079d28361f083db01a11f4e1f080d107b61f4c06883d122f22df23e9c0d107a219b433b85ef0fa644a417182fb2e311f4e00387190e060d021f0c403196a28341f08c0f000e0bec5e7971907621f4c2f68cb1000e1c64381833d15611f4eb8c87190e061f4a201ca0d000e100c36d8e9b08120342201caef01a2001c74c84032e3e3c2a577c0070e161c0c31787c30ef5283600380d1141a10247364a0d881603421f0ca0b141a03441e886770e3232041f08391276a2e22068c0d1195603440e88b1895633ad462347d386820f3a220c5ef0be6092c115434795de014c3e940d1868e03442208ab1000e1c642f785f305fa08ac6028c3d06b627ac60b4c3d868e1104558800719663a32602c0070e325ab453a87d38cda19dc1f891e515dd110622080d12dde1f4c1a380070e3217b4381834105da0e4c1e382fb187a310c602835b20b5305e63b8a7515df1c6498540d181a22bbc60b8cb387e229d6b728f5e81a311043e98aef14ea1c640038c7701a20f2263bd6ad13d1034600387190e0603441a04c17800e39c2068c6770cda3eac38b87190bde17cc2f8912905ca0b8c1fe80d1036e06d49644a7586421f4c2208aef196631dc2f68a7516de071c5dd4a7586421f4c2208aef182e32cc63b830907261c9c1ad96fb2dca1a0c53a8b689967305c0af83210fa6110433b871907220f2263bc3f10791305e1908aef0fa6110433686770bde305c89482e3000e0f241be8e16982f0c843e98441000e37849e78bc586fa0f225ded5992ab62b325c1c7230f092bbe1a38ab195de074461d4a7582fe4ab23e9c7c30fa612d4003870b0e3217b42f987030ef65ae41a047d388821f4c0038e9b000e29d2554c1b7022d29d63d18e968fa71f4c3e18ec68fa70d1c53a835b0fa529d622084b5078917e62f785f30b2f093c11544418e0619941a385971d3e50740038e8b0bf20d6c00384410fa730141f88b83038e2c0a2fcc7d30bf237fc00385ed0bde17cc1fe8195036606dc70d94032e0e024c47380e51ca6031c3f78827088231d463c8c4f25de1c7c71c9173258d17e63e980071d1619dc38c85ed0cca17bc2f987030696394c1159129049e451419e8e391d662f1463a8c79189e17e48b947d3800e0d6c74545978b2e1f4a1d0c3a107720e7c67043a196ea0e8459547d38fa612d4a8e47d3ab4e59c463c47b39bf6383c30a8e048b2f001c220c7190e060cfa1a3c5ef0be60afc117844107f6395c10c8597068e3a7c1cd83971b0612d45ff43478bde17cc15f822f08820fec72b8219000e3a341ad8c770b2e09942f68d7f068e1c64381839306e221bc41f87b31b0612d45ff82ef0d0e0a340f283408f6717bc2f982bf045e11041fd8e570bda08646bf94cf0b2d11063d9821908811ece2f785f3057e08bc0038e5106b61c6433b87b3071e0e4c2f687d316e62dbc58186a7077a0efc5728b7512ee5c5c42247d38f660afc2f785f3045e) (q (ReplayFast.packedGroup 6 0x17b400987170e06157452d8ee11df615a47014cfd833233f2701c01312664f146e1886b28262df42598d831dda17b438b87030aba296c7708e030b2a3bea701c8af18021fac99f8dbb1b9537fe2f685ef16a637fc5a84d8380261c5c381855d296602042f68a5b1b8624cc7818d831bc738a40bf8dec9b071f4ca5893cb1b06378a6ffc6312929378e9e28efb282621ac6f68039031a3abc1558e47047e52526f0c4810a2e47a42c94dc39df617b42f880130926111c25994790a8624cc47e8eec9b770664a274d9f81e203ac6ca4d85809a012c72e4d8397123b826adc1992afa536a69fc0f3283d34262f785f30fae3a741c488e7280533f6276882099c300e401d8dd6996b0f645934cb389fa4552658cd570ef5313e1f58006988f050c97d4c3d89d2170caf14a2b89d2170c5154c258e161c0c3bf4c17828646ea5c4cefb0ade38325bec7170bda17c4381844b088e12442ae4aef8d061c7c8224985818219b433a85ef0a164552499c5ed0be2123cb8149319dc215c470648e9930a28aa2ffc71f0d0617fa471c8e30ad215b470248e39dbe15c470548678bda17c404b84d9248a51d23e9c051021a213a319c7a30b5917e627884f31db5158e97e80ac8883122cb804363825a082e40588b70b2907b624085948323013c9324137856e0f3a097c4d50b6503d626a94ea8027004c6f140c38bde17c4b61401594e25012009c0151d221f4c061801301ea062c6cf40f58186004c9ec818d2cf63a8a061c0151d22090411e8e75067e38fa009c1911d9a0054748814d0026380c083812f1b3e04dc09087fd01ea20a40614137802a3a442f685f306420c9c1928e3f1d460aac105412f8026380c08381911d9a0054748814d0cda199407780f502420c841938e3f067e46e437240f5820e012476680151d22053401c85ef0be21fdc3fe8801235611c49fb84751d9611ac2b2812f069617e472d401383223b3400a8e91029a00e4028863301ea219c3fe80f3026e370c02387d72256158c71f83270526048470f8105002607b44278d9f050639d42208362909f17cc2f8803f2d5d158e0c88ecd01e600e431980151d22053409b8dc3008e1f5c53880f50ffa014433685ed0cca17cc2f88041067e158c1908121020a003408480331c3e025c6cf80ad04fa5ae43724563802a0cfc73a80471d22053401c85ed0be60d141058e5b04fa24ca09bc1911d9a03cc07a87fd0c66014400a8e91029a00e42f685f3026e39d44278e3f0082508470f810902420c8419283452372082c7518e5b1daa09f41558c771b3e29c42b1484f81ea1ff409b8e7503223b34079863300a20054748814d00720c9c14981211c3e002400994210fae00fc8958d9f050607b209bc051002a3a440a6833f1c7e0c9c14981211c3e041409b942081eb06447668829109e030e07a80e9018639d46e18e5b10cb092c16a88e8909f00e40c88ecd0c660054748814d2356012c72d80151d2217b442783451c7e0c9c498484f8e3217bc3819129068118ce238848108ea30f47684563811e03b40564191802a3a4420988e2802b0054538819110ca39d457780f116fa052c427912b1a76102c2088ebb1d460df431994b1224a09f425a8e3f07920c842b18013024118ce42788651cea1044751840b1d760df40788aef0296005469d8a710cee19946cf8633015a4c34006832117120adc1e24c078d0a4dba5bec0ff01f6367c6e18633011a02b2577c84f0322062c6cf94dd1da504de03b81b1026d2ac616b9446955312d42d9486590ca0642427ce1f109e367c0c8801514e24e9431988e39cea219636f8ed6909f387c08488650322005469d93d90296048419091271c7e238c427823b047e39d436e8ed491c706442f785f108e2018447187771daa311c23c8e03196a3b2c40384690fe213a427e94491b85238e07f803f1da2309455884771daa055c765825b227121960258864909f064470f8109002a34ec9ec814b02420c844278e7504ae1b7436f972290cb341c72d484f8072052c07887db103a387c9ec819d03aa17844324191802a44ac01c87170e3217cc2f88d071cb6012c06181911cea08d40a5840b1d76213c15f82c31b86013c4718aef007e03dc04a80331552035a577c8e31a0e396c0c88e75046a012c65980391b3e18cc68448e3832239d46838e5b0072012c00a912b018608d40a58ecd08163aec42782c31b860afc0da91fd09d24b9c432ced10eea3b5a427ccb30fb61fbc33a8665109e104413e86331dae3a8c6cf93871b86536c70f950106fa137c3d183ca8c6717b42f9827d05064bb471f41918322370c3198d9f011a00548958d071cb6030c0258cb31d9a29c401c814b15de062c71f94a904661f6c40e87ef11c606944328eba91c7032428981d490cb065465881991c06482470f46338322370c12b80152256341c72d80c3009632cc01c85ed0be64b1407e8e3f046618cc152967b060a387c15f8093029606643ed87ef018d18ce2f985ed258a38fc12b8d071cb600548958d3b0e321c0c75183430652505413e93ad012e387c08481870242050c46b8e028b6304245be4191802a44ac6838e5b018634ec02781911c7e052c2d8803f012a45ec0828c051d460ca40c681208b63341c72d80152256030c0c88cb3029634ec53886750cca367c271818b0c6609f425a80ad001a) (ReplayFast.packedGroup 6 0x4c4998063000a23145be84b301a2379c6ea82331b6206640e987f50fd6229440c81d500ca145c4c284ed1bc9074e0cc80130bde36ec96b81d31bc908ce2f985ed258a004c00280d11bae24cc6f383432cf6338403188c516fa12cc24880430e2e1c64027809510ca59dc8bd8dd91bba045c025823302a25c046f284752aa503461a1967b01fa004c4998063000a5bcc2a18491008619b433a87170e320344027809522f6041408b91592e02065428280d881a30d0cb3d80fd0be617b496280131266018c00296f30a86124402183891aae034428e85ff1bee17cc2f692c50026001407e80430922355c1a1967b279e24cc71187190e060d0433686750bde0564b8080890a1209641258e151c4238b42768c568bff04240cc91588a3b052c00980052de6150c2488dbd1b6a371c6db8db3047a5c046e2804d08ea2e22068c013000a5bcc2a1812901a10e260a58013000a5bcc2a1805100aa14741c480d1820e4564068970e8713004c00288c516fa12cc7028db31bee11d467e434381fa17cc2f692c5002624cc03180050922010c05883892cee0d0c6ab451d8026147400243438cea19b402a850900a601140288d3f0296004c00287030e320d0c46285ef1dc217fc7218ea91b8e381c194819f25f6278c22989ce8bff004c00296f30a86231423a8e471c1a39941198c1687130e242c8c5e30b21164e23a91aa8b23004c00289330a3b2314776444b88f246aa1c4c01312660e24079851c8713004c00296f30a8602c4031814b0be617b49628e37024e34ec3fd89330bde0e24473851d089618bcb85451d9d26103c754444b8896004c0028ce1118a2df4259848318ee342499f93e48897502474c40b1802600144628dec80c7004c00288c5276e018cb3d8ded00260014462818d1d5d018e0098005118a378a002c01311c216442f685f1000a124c22384d9223a18bc0318deb1b4a062c9ef8b630bfe2d9a031c01311c2164400284930bda17c422384d928f212cc2a1806311fa368c0c58de680c7001431780630bfe004c47085910bda4f7c5b14063802623842c885ed0be20014249911d27be2d9a002cc25000a018c77e82391a0e398a031c005184a112c00280b10472309400988e10b22147472f85e500c514766838c2480c71474031805f046217b42f98dd91c9e364474e8dfb0316449c103832104fa4c349e9881b1c2a07540cf81a11b72152472b451d80c6017c11885ed0be6341c6ec8d911d3a449c103832104fa393c0c5930d103607546838e9d2dde394c2028e57032a08c433b87190bde17cc47388d724123a7419b838f1c2a0fe40cc82d71b7102c6002806300be08c4612801311c2164443586770bda19942f993e71be202c4893820706420cdc13e8eb3031a14746d582b9261a206c45881d5032a10147628593271a15942ca45939c1e38640cf8dcf0a9303e4558451d984a0014225c0b10bda17cc96281399a0e393a058cd071d39001600281391dbe30941268dff002623842c88ee901e63bf443585ed0be2504c6f58039264e1f5c40e87e7114234ec28e8543089612cc26c85171b4a13a4058451d800a37aca098c250272093400988e10b223ba4079886b1712389c28e88671b491476002801311c2164443594131bd63ba40798c250272093401c87d71a763bf476f9327103a37fc0c59339266a07547058105032a481a09ccdff002623842c880051dd203cc43585ed0bde17c48aa848709d2111c25984d9282637ac28b8da50b26062c45089450fb500166ff800480b71f5c5388e16800b309400988e10b2221ac6e185ed0be20014259844b0a3a016c12681530a86164c8af405b91c2004c2c8886b184a370c2f885ed000a12cc22585430a3a15242238085010209340a9886728c602e4013808b0f2e00e45c487db00b638846da87ef0aca15bca258df7032a04e23cbc1531bca37546d88c4b1b7515261268153002616447018de70072016a28ec0130b2234fca3193ee800b004c47085910a922384009859110d630946e18005049a054c3cb8dbf0b2601a445285910a3a379a6dfc0130b2213646f38de509da518c6d8479791c2004c2c8886b184a370c00284e9049a054c2f685f100721f5c03487db14e234ec452881d01621e5c26c844b0a86457a3cbc0130b2214746d140b191c2004c3858703031602c40ea80af295209f40ca808b001a4cd4090854306420ea4a5980810ef203643cb8dbe800b09340a980130b22010c2f685f1000a150ca59844b00e613649f785930fae01a453888a50a2e3b6c6d18e171bce388c0c580af295200046e3856f2842381a70bc18128dd164e01c80371b1109366838d84800b054c0098591000a164c1268e03802616442b48eda971305fc5c44593802616442a4c0e11a7e4fbc04a9474800b054c2c988af1116001407980f11a7e3b6c73b845b10ca1522002c593116a37840028eda9b87004c47085910bda17bc2f89155090e39ac52d84e9088e15942a184b309b237fc9f78dc29bff2384009859127bd370e0a985931bc222dc6d18de7006e062c4a2806897130424a0848e18e2e1c0c00988e1002619945c4867509ca2df25c4c01312662e246c1c0f31dd92e266e18f031b0617b400987170e06157452d94131266370c43593c50e163bec6f68ee1007201347018e290fa6161c5c48dfe9c07)))) (q (q (ReplayFast.packedGroup 6 0x22ca416ca510b722952414c829147616fc52148298b86175453347978f2e29dc2e18a3e90471c9487347f593d227642dc89d68f8f1f0cb3c47978b72173c521473393d216fc4ec46bf886e43ba34bc7330d2d0bae029804f0cfa19c417546238c46174c2ec8a408c47259c2e789688bff106403492131126150c98284548b2317eca5195948a3b121cb2944e581b600ac014809f01424534ac0846888b305bc18e9504871313f41c480db0c4612ac04f867e871303ec24484fd286e11a21b6c2d505b250a431190fc846703a4a4e41f18f1e1e4c1e4406180c207be5958b23032316e459040b1853248b2030c0610e5e2c72030c73115e2150c39583c916520eb43e096da80bf1a149d0405d800a10ac7b84057807e17cc2f88190802f001421585fb2dfe4d4c1a58df88027017407580171b1601849f780e51b0e004c4328d910dba36ac0b48da10c2a00140b48da1083236240d1857128fe23ba00bc0eb00ba004c9f786dd1b5603946c388651b2205a46d0861500ae013ca10801680af00142f685ef00822a7c2fd8d8e802f03ac02e8d8d002603946c388651b224fbc36e8dab02d2368430a80e1000a1c2c33686770e3217b42f7805f2dde363c2fd801709ca36741c88b270f76313c656401780ba03ac00980e51b0e21946c88d8f03b200149f786dd1b563624084817f02d2368430a841900ae018401e8027011602c46ce819b002e1f24449881308ae11642e4816c8163001436e8dab1b1e17ec6c487190bda1c0c0db92071b320d040ce83271701017e6c68d8902fe21946c886dd1b5619dc38c87031b360e3c02f8027016236740db9207067e0cf471b819d157902c62f7836d03362c9c55f861501a60f746d0405f90ca364436e8dab009e17bc2728d9d06da066c49b8b27157e45ec30a81350186368202ec01301e603840588d3f180a02544328ea91cbe01740f7805f09ca101475e41ef8be617b49628e431bce505413e94de80bf02c469f804f007e02548bd87170e32045a02ec0f3016200142f980130bda4b1472181ef0bf63bc469f88651cbe0764027803f012a45ec0828c0500ba017c070870b0cee1c6441188290ffa07c4703933d04660d2c75e8e9305ae1dcca2380db206a0e3c97241f187123aa20f7c0f30be6004c2f692c50162390c69f88651cbe0764027803f012a45ec0828c051d5201740f88ebd03de208c41487fd0466381c1c4c7d327e6379c19481208467017402f80e1069a4cf20f7c1d900be07bc13e93ac83e3004c0588d3f009e00fc04a917b01c21c5c38c82d709ca511c08b406380ba018403140b18026039405886df1ba102c6058816989fa0f72058c01302d2537402787d3007e02548bd81050dba07c470681a3016107c638587170fa6162c009809510ca03848c180db0d7e001c0f88e651e0618547704221800a10ac5f286152dfd07c62f980130bda4b14002842b03e25bac78141f18bda17bc6aa85cb1acd05a6027803f012a45ec00988650dba17cc2f692c500ae038438587190bde08cc110918301b60afc16b88f507120f740b481f10d7e38cc7208e3d000e185465a4169820a00142f78df71bf237ec70287b303b210649808b2702d220b21eec5ef0be252e20f8c005071217ec04a80e10442036c0099183009e00fc8bd88650e1617b42f781350d7e030c00383dd03e2376428e8de483e302548c1870b01c2036c35f8007000a17ec0ca804f007e45ec08288650bda17bc0f88329180a394c752851d997218546b343dd816e4fca0f8c05d00be17b409087f70ffa2034414943503e238540078cb902d90e2600986dd0711088600986dd04420e2636f8f0a844317cc00985ed258a025411984e909fa03841c4819d04410e2643280050e1619b433b87190bde38547098df71c42115c0ec84e50c2a22443dd83911c3a2c9c419800707da4c02110c5f3002617b49628095046613a427e87190e16219402f80e1000a10ac33686770bde0f7427287bb07220e2400380d7057e1474b7f85fb17ca115c71e861511222c9c41983eb044114762f68bab0b722eca272c1b705ae035a1eed3fd1c190e2606a801309d213f438c870b0cda19dc3dd8391000e0e2436f8ee48713013c01f809522f6041400988650be617b4962805707121b7c7344389800a10642f7861508ae2c9c44681691c7a0fb41f58c0c82d3001401e85ed0bde07642fd87c702d2359a119c013012a013c01f917b0be617b4962810527fa08ca031c06302590d0e20c84548467004c432805d00be03847238e651c5207640cb80b101b60afc16b8ec1069a0346418812a816304a402e8061000a13a427e89311dc204b420c8063900e223c22a401381e203cc1ee8d9f1cee02549fe8e7c800b018c0098005118a3e2c3ba8f0680cb1dc48ea406380ca004c00288c516fa12ccb7985430162369c07580631dc208cc0688e2880c7004c00288c500ca369c3328b7d0cea139403184b3092217bc8aa8cb32e0213a46e58e0d035a4bfa119c013000a23140328da701d619945be867509ca1b7478180b1029600e403184b308f208cc6e594a90fce29c49938c77048a39946838e968467004c00288c50cca2df433a806509ca1b747818da701625bcc2a18043009e2194a108e6518fe38320e9c0eb01a34ccc9518e1680cb16440098933000a23146c183432cf6) (ReplayFast.packedGroup 6 0x1bf413f80410086176c9988829134a28bc4c383e30e3e1a0c1878393077a4b54507430fa0960c3c1cd8a0e9053010402185db26621e5401f889110525534aa795bb059d20a61c983bd10521954327868314364a545004829807e010ca03827f105221ac132889c912300fc021940717a51fd6132966c8dfb151437e87f514861cc4345827f00822244883831507265ab41ac8897134a28bc17783e320b5225e13f803f0086501c44b889d934e173c4d74897808650c43ce890921be0fbc62589f6912300fc0218891141e501c41448918d160e94131886bad8a21aa3cfc3ed0f3d21ae13f803f008626948ab94070f3e1aa44d34831936e268c4d0871f248520b61d2879e905328442e78a148feb1cc4514853314b21c7c13f89a907620bbc1f187b120b6284c1ac83152d591bf62a2827f0dfa26a44e886ab076e0bbc28089f48dfb1ebc3fa8a4304fe1c8c1db86fd136e489c0f5890f10aa4bac4d046fd8e46290c37e9363145d1bf601f8043280e50c4414468793a2290c4ed465d84fe00fc02195a522ea26943549407134d15162a2872104fe26841f18079003a089c02188b309ea28048788a028c6f010402186368bb71a4c34a89868a8b15142ed460f808622cc27a8a9e8bb7176c4eb83ad06b60c24ad6893e8bb70f7c3a2872104fe01dc03a807900f6195c184899f256a24ba2a2c7450e4209fc2a285db13464ad449b45db87be1cc403c827f003a089c3a287210082441c1c9879b1212437c56f918709ea26e22a2c7210e6515062bc85a284ff3bdc13f430f8082553419d82ed06b2416a13fc6870a8a20b413f87250e420c3c44888c5182d0c3e2a2830f11fa21ac398882d0a8601dc03d96290d521a8c60b8c7f148e2a7c3e1863b0e9e3c942d18778861f0e4c1cb904b112109fe343854511fa0c3c18a889d04fe0ebc1cb893684ff1a1c18783070a8a0c5413f8697105a23f42ed85410e8a58a48ba8a1b1236179ca858a148bb70c1c2a2831504fe20b447e86a90d46176cb60860f13ee27c47928a028bb70c542ed8a1e8c1f23f43a283070a8a0c5413f882d0dfa14c42ed88fd0d4629fa2edc70f0e621f0c348863b1262445213fc27f105a23f45038a2314120e5cb1496c10d521a8c5378a491e4a2ab2187c8fd0d0e09fc2a287312bfa15043a28393105a0c3c4a78697118a252449b85e704c6225c298893e861f1a1c13f830f152514ce02080430d32183a187c8fd105a1514b5683590e6257f41c985410a661a5c462883114360c3c507453387be1d14131865d2c523c0418681c7112e1aa443696c10a6614c44f3835303a2176a418c8fd07be262432e88309313074450b483191fa1d14416803f0086098cb1488970d5214c4a038a3e8a8323f44fc85b913f90c3e01f8043086e02ac5588f4c84ff09fc1d8868b0a8a1cc4416854311fa006c00f89f90e8a0f7c8b995d7208a28543548a7f0f260c5451f85ef0e9e1c74792854084ff20c41d8868b11fa172c2e7827f140229ac52383df208a3c9454f427fa44e24244888899061e20b447e85cf13e2172c4fb85e70d161e2401f8043280e3c944f78a03086e485425086a304fe1f52187c82d11fa172c2989227122a21ec4849199121e279c45483b10d16151419082bf006a1d141ef92230cae16e42e990450cb20c1c2d296ad06b2105417982f12772153c2a6843502a60c3c02494948d0f151441688fd13020f7c34389970e421ccc4c1904b07262eac57786b5131e26542e785cb29262624232898c926b1a0c39084372ab11cce3a2839b2bdd1a1e2a288c5130626044c7830d105a1a5c4c9872511fa0f7c3a285310dfa0e644944545905a23f43c48a7d0bce1c942a28ef712fe26043a283df0612263c298950b29da246c10791871819151653e868707521ccc0f5882d0e4a179c03b807906d2151449a473383d609f441680411f5e1f0c6fa4545905a23f43c4804100861d141ad93731f52151481546878d0e279439587c304fa29f42fa882d0a8623f403b8075007e010c03c807b06d2270c1ef873313c2461c48f89c9125e275431790ed1396501c53d89d90b6e27324eac82d0a8601dc03d877b0f021d442d147338e9e18ec4af468794fa1a1c416872511fa1ebc1d889c30e8a0f7c9118aef0d5227844e6863b250e1ccc4ea4a7d808629f445989da94fb2eac62b88fd00ee01d403c807b18fe29f42dc8a8898ff1a5c60b4c57808622cc62b8a0098ef43e468890ee98c71a348da4c57876223f41ef868b21f21c8c487904513ce2a7cb688c4f841e13d260bc04311662a8a5d5c04311662eaa53bc049182d29963a7863b0ef120b647e8a651059299e3e185ae94cb29dc021943114ce29942dc88fc94ef23f42df85cb14ed312e2e589f8981b13d44ca4c058d1e18325f2c3b912512eae77b8992970314045034b7d8e8a225a558c7a31e9529560f58f2a9487010402187390d1e183a4b5c5e718c524ce3449682924f24cc4b5893303a2249a51dc71b0ac1273e1cd965492871bfc38685609267072c0e3894291fb24cc47e49858e423ec2499c933130a07440e3896a926724cc4c2c3f705a524ce4a181cb124d24c619887a891fb2a640e8895291cf10dc7a648e1a80e292a462c3bf2095229678b81811f3d22860a88fc29123286c34b8a2290d7280434b8a0690cf0ef482548318086)) (q (ReplayFast.packedGroup 6 0xc4600d801f13d209fc4cf82290082010c317831113b61f0416786952e1a25fc17796a6862301040218c04803f08a400d827f008622cc00f8ab513762a8c3e08727059e1a544cb8f3b03d60ea441e885525d6281a00fc043003600fc00f837714be0c4451a940714962a642db8a848623006c03c807700ea01ec02188b323c61c8c54c969f1509007e02194310e5e22cc00d827f00ee01d400e801f00f201ec113836909ea11ac18883b5141636bc8f143b580f208a43e0874d059e257c34a862f00f209fc00e8227008622cc1da88cf0c1e3c3450043b580f209fc00e822713023c34606431180f209fc00e822709ea010c4598229003601044df89b7134226e43e0901f059e1a544be430fa0da3cdc1439028859b0f4cb1242918f4e1a7c1e2428984ca3b22114c3770f86006c1148a5f150a2a6402194310b6a29ca114c01b150a006c01f8043045228d4470801b0b6e2a62114c53100362a6434b8aa70e4a1a1421b84a1045218bc87385df26dd08a600d8a9909421a5c553872b0b6a29cc3a885b7149610dc34285310e4a1de42c6854b11561a44359889926f5084e3c58906824f27cc0ea403586164bca00dc01b052208a41f1821304be1aac177830f15be247c8b082c906220b348e1827d04fe5c3401f80350082010c17987c3072640a47df907b1e6e3a0c47f823d0512038c046814d031643a425b80af0fce1fec41387db024e10d4a1a4311841e13d45568219140d0c3e00d8745140e1d043a2821304fa09fc34887c32702280a114c21305220bbc1f186ab003608a43a0830f0d221a5c13e827f2e1a01043e19381205207ac54f430f955a305c27a8f3b041e20e4421897684530a4410983a904fa09fcb86801b11fe2b7c48f883f1e76305c34b87c304522522109c21300360bcc4cb954d0d2a0bb4167940b0db61b7c187826f14450c3e17982910d56006c13f801d008201e41f6830f13ca0cec1138a0706b213d43a294fd15590c3e148826507da1aac00d830b072a4384979886f0e7e1d048b091db15590bce348872b2839084e14886ab00360e4c10989970d2a0bcc1329295140d0bce14883930d56006c01f8041144609bc43382b713ca0bb45c0422988265b7c1938fbe84270c3c1e082f30d221e3c1c9829100f61f1c3e183b504262c9c4e382290c5e3c344f6422985221f0c34886ab1c220bb428089ec842701ec3c78691061e1f1c3e183b505e61a5c1c9803f0082010c24d82b72dc618bc10994070f2d084e14883ed0d5609948de88cd003a01e413f82290086100c10987430e82183c5188a6d21da50c452e421385220fb435582650df246f446680352b4a4bcc48f86f1061647144e5892513b62784251849f0c021864109831089370a4413283ed00f61e3c34887c70f860ed425a869707261aac01f8043052e1e5c35994070cfe100c24d86f88807007403c827f04520a44201830b25e61d0430786851461100e4e5868513b50ed6357863b238e13d4a49939d052e453427b84c329990c3e49481d113210bce1c982910d560f0c1df898304ca4a544c042f18f8645ba148c27f00ee01d403c807b125a07444d9406b87da1fd200dc0431166006c2ed830f04fe01ac4cf897d136e07ac13f897d133e1e5401f804112560f3c1da406b8bb6006c035899312fe2f943cc890921be0fbc4c0406b80361514035868721f2242486f83ef140101ae03b807500f201ecb6e825f0d560c3c3c4807700ea01e403d8799118224444e4806b015612dc877892e80d71e6448490df07de244441f830f04be1a2414881eb1385006e2ed830f096609fc00c82f1003620c44be401b8bb60c3c259801905e21a24355801b1326286c12f83a50f3d006e2ed830f0966006417886890e3e006c4c1839b10e5006e38f87b100360eec49b401b8e3e1ec43cc890921be0fbc4f6401980d6006c00c801f14861cea178c3152d5a0d643988041220e0e4c187854504fe00d432e892312fa26a44db892b0c6e100c3cc8911113202ac38f86892bae416c0e886590d520bcc17881cd097a570425f465d862a5ab41ac87310082441c1c9830f0cba264c4a488ff01561bb4aaf465d87c61aac18a96ad06b21cc4020910707261e4c18786890a8a1c7c577905b24460bbc3a1898b132a4e644c645db8082176c398865d077a441a32ec5db008648ec34a830f0d12151413f865d0dfa268c50d86ab07c61c7c911874513d91bf6021923b061e1a2413f91570fea26dca6189a08cbb1cc43ca804100860e4cafe833b0e360b3c3ba855f0736284a2edc30f0d1215142ed865d0dfa21a41cd92d490d31a544348393281609bc1d689c690d3151437e865d0d56176c187868924461d0c3a289f7008650c44fa46fd8e3e1c8c343465d84fe26bc2dc89b28c6f09fc0218743286226aa2edc27f1e650c3e2a2827f0dfa0c3c2ed8637134a272c4c383e31452290c517868304fe2694355803f00824a0c507826f056e0eb4176850113dd18de01f8043280e18dc1f1827f113918de2ed827f0082010c32e868310d626a452c860d0c6e18bc52e9187123e471443489f490d700fc021940700ee01d403c807b1486291c2e18a8c8cbb00fc02194070cba27342e789d68cbb1c8c43592330cb921ae01f8043280e1d0c3a0886b286228e42e78a5090d7007c03d846714da20a63579492861f) (q (ReplayFast.packedGroup 6 0xe6c186865b8cb653cc508c909260d283e1d8826325e1282e12a825b068128262df85b91a91281e2df85cb1ac5280e1ec917521ee4a82500c3370409124e24989fd884211224fdc08f031205aa4fcc10728350d8ea29949e829305241b149f7871e4d0c38c831d136506ae08581ab02d927d62f6872d0e39034620492b8818f1a6c984400f8072052c07887ca801b08d499687ef018e003400780d093e7038cabe88c4867b094419e49f18e9e18e44f7c72d0ef527b624484fd299527a6395863b238e4e74ac291150ef212540ad80788df71bec1b949d78e9e18ec8e389d712bd27961e091a9122e096418280f912b921ce17985ac8a9b229c4288729023e21cc9b2854c93c355b4aa8482782ca209a4edc525278d276687f946c93af09641258d0e8c3f187c8944509894e4e8c07c8e6b0a112756346883f113202ac87948c78f16231a4e8c25306d127361cd83d922ea246c87a87cd0f361bc466f49cb807600f43938602938f0efc17940e98e464baa001c00d000603a492780c8803300648f0434780320d1a4e1c019276926fe00c96d6937700648b649b980325a424dbc0192c7126ce00c926e84ef006413b49af803249ea4d6c0191aad26ae00c94b69353006488c49a7803244224d2c01924d5268e00c92ca9343006494b499f803241424cdc01920ad237600c88dc932f00648234995803245f24c9c01923a5264600c918c931f00648c0498d803246524c5c01922f5262600c913c930f006489c4033803200ca044c0190111260e3c98176930344a4172497f8d1e081a4becf41050640ca4bbc6b12b55258e38b964b0009254e3c89604929f006438a831d063609bc9374949803212548e5493f8e4a43ea49bc7252d3d164e02685928087120402146098c124c3a1b6c86506d9164611f859092633214002492f862a49ca496c71b22a124ae34a961e92531a54b134233808e08ca493c683298524963d78c3c8a43129c29049238e4a5a6a483c6852c3523fe342916690e71ca443948fd8e4248e2470c68526e104860a181208f6304243d8465d81f619721a1c473068516c60bf85b0807f122c01f48cf81ca536a465c53d2c592316071967c91831cc491f47dd8e621f7219ec731067903163c580c4913b1e1c92846578e42195a44bc6931ae5224635994c090e70c2cb1a48718e524aa2340c7230d010d5e20983568cb70f7c32d486b807a484a41ac239106921a61e9964290cf51042f18beb0d2d04860838120907b0a8ca6f459381e6164a376c4b90c1d06b60d68143020e15c437693da8087177c02148318812424a37cc3b30df1209e1d39152904b1d0c9604623809e015428386228eaf1d5cac2455d8a6e16642ae46238c462a7454385b714991fd68d489170a3e1a4c25386b30be217bc002947708561424a0393a3281a1fc617d93868f8f00648d4891704b2147c35984a712ba1414ae680f922721c0c38b870b0b3a258c2c2460980321ad4894874f0c763e549d791470e6218223d8c18728350d0639883408f4f05fc149463f812603940ce87f71a761fac406881b25ae05b42db869681b318fc8df409f9f66037406c852b013e1ad4a63479f89d230f4af185b717611e5e2b88a2080b700dc02d473b832e04b237ec0e51ab51be61d683b1159d1bb63f8888f0192004422a46c188f600f407981510fad1a5e0d381d48d0f523c9fe855a8cbb13f406c4659821a06cc46546538a6e1d444fd462d81aa1b041f8920e88cb0064360875708ca18b488784af044a463482881350b1518de3ae8769262d1576397855c8c1f03ac70b460188f6120c86342c5858a0b0c82a45db9efa3ddc1608f888b4b1d4439796d88a8b006438a91d3233514ce7e8818b1e8113de015802f02f512de209909a89471a8413880b3056d127e5dc8b8707d62e2a24dc1b3241110d601d92a688071cc49c143b590e247243e889150b4a194c3ce427f85660ae40ee82088453466488690e480f700640448d5704b21dea03cc0190202446465840778d1e19049844075ac864744a974043829e15b40d68595135a23ba020c01900a238c201fc579087a00bc235401f830a0a4a00ec3492831006e39091fb2a2100661bb801f003600fc259801d00322a9a01fc01b003e1cc403b807500f201ec51a853323c6007600e803f0036289c13f89bf299e282a01fc01d0f0e007c398801b04fe01dc03a803f0082010c03c807b220e0e4c1de8229137e266c345825f150a0ed451a853323c6179c38f87851222562c47043b5803e1cc40209107003608a44a9801d077a266c13f89bf07260c46ad1883f12224a42167c9110f3908a69c98926803b007c3988229003609fc01f8041156a26ec1888a33076a007488383bd132e253c346825f05de02acad18d931b2e20e4b0b8a49059e1d349c742cf8452209200ec22914460ed401f8041003a0e4c1cb82b3132d007616782291446281c03c827f003a089c4dd828909ea2ab2167c22904fe26ec00d8ab505de0b3c4cb43b5876a08a400d8ab5059f1a5416743b584fe5c32188c22900362ad434982cf84521f04167401f862208a400f89e50f0e09fc4cf801b13d2010c45987c10c76276c16789e10e3e1a4c34a86d10d4e272c4bf825f05de0ec4aaf88c1096e41ea188c229003e0c4413f899f003627a43e082cf0d2a5c344bf82ef2119) (ReplayFast.packedGroup 6 0x3696a9b818f031a3c6a6d1d01b02fe3f8a6cfc7912b693676245846c855b0a6c1564d99812e51526cbc413081642526cac18b1e21364ea3281c09aff179c2f48d7e855f0abca524d918cd2560a214c033131a10a26c7c15928c905360a694109713052c5c44d558eda4c446aa4463846208b42314d8b807200ec01b8f14850f00141598d951cde3a041438e349a9702742854cb19962352a4b1c70312c528ee3838a3a9b0f069c7b04d838a0e12b4235460181e6075440e881f0fb6164c3004cfd81e233f26b9cfb9081e3eea6adc10922b1355e1bc871c9aab17cc38e4d4ba05e08fc84f4cb1847a091481c424b80a6092c04448a182a62282556c04f15591bb68018f370dda41ea0cdc19b196206940d08f609a930d34a0b4d3f8e620d943bf4d1181d603cc0728f0e83ef07dc1a04d0fa0be10248374d09809e03dc0444cfd81ca03cc7bd4ce184a2095c1a04ccf85da10448164cb980aa121c0444a6d80a632e2141c28314d9158e2b1946c884b487c23384250ac132e64d7803303b644ca53ec14502a63e6a225c04d0895221616e930e8fff06cc09f46c19a761b0234dc6932cd5188634d872d2201018e3c8878f14fa052c2f085e3199e3bac2d685af0a8615542598ecf00c638940bf810926661ffc3fb8edd100210e45f28e090af22d342dc8b56887316fc2da8b6080c7178c66785e11dd61e3c2d685551d9e16bc33c866709c612cc2a18a7d23ea1e4c0bb8097032a05ec0168105021a38243ba8e951972018c0c68eab016e32d2031c049029600e43ff9315282e3b743fe8063069646ac730847f0c423bca005c14b26662e243fe800b110a10e253ec5e31bd129ee53e8a7a94ef012401c8a770f96150c40085a30aca23ba66fc8ef25624c52667c5e31ddd32e612287711de5281630a834b140932d633786670ee21b92659c5bb2d451836332867509c5144e07787cb0fb61fac3f3946d0a2602ba231c4630c1a090c11a90488c1b118c81d823920c9118e11b824504824102201c15913750c8e122959280c7038405c834b0692039407980f109aa018c829906f1f0e0b5616a822f8496089a031c0e1017213541a580e501e603c411780631ef6456c7ba422f9cf2456c7304063809e038405c84cb09b2135489686a1069603cc0788013269a06540da806320ee3ffc81e82dd045e4de4987822722821ae4813824f053e1414306908120d2118c2fd8183064600cc2018afc80c70a648ad82d11ff641649bc810b09d20b6482e85710832018a496d257006523ce18e892c914b22940c788f2959f35645788397159d229679088a499633f9c0cf8f6a8337066c0cc81971ec90036161800c995b06040bf8f1c835b13cc0d64c85838e2e5a55ecc8516fe074455e4c858396071c57d4c7f88ea13ac0d64b259efe13b483e497d83c6267a187c7bd26ed0a06187828112f92afe2dc8b4c83df0c5455f8b290f861c3c8b1831503dd2afe18a8abf16452ba621f8032957f0c5463a8b0506ee2cac55f891b0f9a23949188ad313ba2c9255fc7452b4a171c57485bf157e31fc58f43f9857e0fe263fd5af03222caa63ac31518ea2c141e883df05a62caa63ac3d105a60f4c1ec8b1898bf1ca494d49b98f8226e24f4c74f13d1162639185888a8b1c642a2482d84c620b219ac73106691aee35d927893fb1a2cb634559a4b60fba00cc04f0031077e24887630ede077c38e855913f9315e14e8c4b83ba081261ec245007205349934c17852e0a9c16c4c0d81fe123ca384c058966074a286c56f28b21434a2b46078c0e077c38e853709252fd616a90fc97cf0434a7c4be5820e515a412c30b072a1c8c4124bd38e962c625d8cfa103163c8a5d5cfd302fe40420f0c1e104550f9e1f38b18974f178c80b4ba1977a2e325c9c7af156a2a265448bee97032d3c2e58b5895c330a42e58c2c956b2ad42dc85bf17cd2ad65f985b517d92ac6a5e855e95470c2c5514aad81f202220b0c161159258dc5c5416182c23e3c591416182c2059c5ac4a6f8b8229bc5dc8d530b9a359242fc30d0e8a217c9264aa7a30e34d2551c30918f91536185853102ca4f0c2a64a9f82ae04f254cc725220a54ca549d3170e3a48940bd47ab8f562a3689885aa9513172c5f44a858cd2198c02780550a1d29fea18851d0ca529f653e85b90b7e317a53ecc670b96318253dcc7118d616d46324a738e4a1ca463a4a6f94de468c5d44a6f8ba6583250fc5cb0b9e2cea47bc8f7031a287a143c28714db17ec5174a6b8ea25a02109c3a30425297e64483eb1a45170652f85c70b8216ec6a54a5f94be2ec42da8ba694bf16fc2dc8ba094b31d4452c4a5d8bc6178486c4a59abaa1de2528ca512ba2336a528d5e507da0fac605463986b244521a8c74506a118a63a786390c51292e92f85c70b8616fc5c948e9999e23a2524c5552b610c7e0178031063d291e49285b90b8e2e52521c33928be05ea4dec0870106168a474c8e9137a3592109c2630d1a084a51fc5fb08fe4b3a16dc2db1f6619fa3fac3ab0a011f1e3e387f52c6523de47b8fc894730c5c1034a3587e60b4a519c53129d928c63909614945f2fd40e88ae094534d6cb5e4a27a266094c8a44a2380fa0da21c5c31d02de0e2a50fc18f1e31286e2db8b42942f14c4250843724ee285446985df113612ea50ac437236e49da509c3df0e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c843998c8899c733cc7928ce3086e3452679ccf3086e359a63dccbb1e4a2c9c8c383df18f533d62cc85a90b7216743a8859b1a322a0c67a8ed70cd21a3c34a89db2b6235a41e389bf095a10dc39890cf0da6360276bc6b31506242c37186e50eea14940448ed7018e01da76bccf52b6235a421b907908264272485c771121626fa76ac9170ee20802769c5cf1ac633443908733193936063598cb50dca5384a728669150a0f1c0698505135e4092680c5311b02340439284a1086e1a1490c42018d2657c2063c0c704010dc61ea83709da31d441c986b31d9e28dc3718695150a0f1c044873106ca1dea767c9db0cd2242a51bca37156e26fa673cd1b1a52339c49b8d249d930d940444e0b8d6a2a8252fc7c30d2219044df8529016a297c573433580ee22cc70583349cf701440dd4859823e2162705c777084249a242cc8591d792a86b3286e70a5226fa549c42b18ed28de320864d0c5e26fc8f18e7b146d297e2738673287a0ada47ac30910e123ceb4c86dd0bda17bc3818ec91d9601540fe8aa0918b297c65e463d838206fca878575183a2a4a17cd4a925fa231212cc04f1c1503e602780f9230647b48108259049600ac17c863d08d20f1c47988f489db3e5c86990db09da2762766c78f0ea21674395931700f600840bd4ecb8ea2167403c4ec98e161c0c683877a9833306460d4ec78cce19e427148678126219a718ce311f7d3b162f181d49b0f06740d18d869d1b16643a885ad1d1a1e9427149839306544a39dc10b0e752abe5578506981330242dc8c0e959b291c5664ac395862d0c2e38b3e97332e6459f85d116b12e662dd85c51679291e5238b690ba62d62523c5bb0b8e2d823cfc79f2bc6291c5cc494f8e32253a34bc0e50d2d219e07988669d53052c7544e2d82de38b26f3c5531bcd22860a588a09d7f02940bd49db8d66276a4f4c69113d1182602986088e77051439d4ebd87564aaa37bc39b0ded3aee0a1934494fb052c53e4a018d66551a465c2531401031e32480c6895b12b44654079892a01e2062c6ad0189016e075805a9d6b0ee4ad64eab8e464ab2754c0eb2afd23ae1ed88ea93571e4c4d54e2b9c5637ba566cac7159a16e45644ea58346069c7b34ea39cee05da659d5e3148e32ca55ece971bda2af47234e1fa8a6387a74fc78f1d2b167409e4e9385c64de2748c04d008e3e32100c201078d29de0a18a769d1b549452d853d0b1527667ad8fe51f2e3fdc4ec88ee869341d47f6834920cd3a2e0d98281896e0a0483a4e81868a0ada713c78f0782389a73ec507204a39e633a866d0a15389e713817a9cef1e4c9384c1d8f260e044e1871c983330742e185b91831307661985b7183939d673a8e77168616e459e4e778b6e170c5b04e7596d22cfc2e78b588357024c0d54e7188f206b2737d3032b91387e70f912c9ae328246b84e6d8cfa078c4c84e6981ca03c47be4dcf97262ad45fd4a1f9b9e3f5a2eace69143e2cf42ea8b4c9cd32d5c5b085c9168535166a292e12de235da731c5f10bde19d4336968c9cc333ec67885cb19dd38ae0bf8e2a85f30be417b80889cbf397c21ccb6908722d5a72fcb8108722afa72ece5d1cbe060c7d24e5f831a39767e7817f2019396e0a58fc49b53062c6d44e579c3e545a0ffcda9031637ba063c1ff018d395651c820c9ca73d6c0c0901c9c6b38d48684e49834e068c7b44e458eee333a721c3cb07920aac1a04e4181d602ba710c2db195d32b61be8cce81db03b4077908293df32b47108fa685230a441e444218e621ddc1b283371bce257a19ac3350842549498c89ee9c7f128400d4e3d831e063478e4e3589e63e42719d3510375352683a8fed208635247df4e3183163cda716c171063600ca713c4b5262d38967a9818b1fb92ca6aa48ad307622ca2711c17f031a403a70fc6a1053e19fa55cce1f21190a062049066830f0a0455c4185830a061c7a04e2183163c9a70fd0430c2a41f26acc6a104da0ada5e1cd59075e2f0a70ec72b25150b5e16b9020999f333c816840f20cd386685c81832039385e07e807a9c2b1c3c08b4e13854a54a2707ce0f1ede067c7f54e11ad4e42324afc71d0ef60cc44af4e0f8332065c7b44e0b81f201ea6fccfe502fe40722edcb891f7d0b1616285db1bf241ca1c6c38d079538267df817f2005352e794895902ea26446a54e079fb638160c58f5098af138c2d74699892a168a305d08f082641aa0a3c6990c1655ec62b84c8801b051c00640bb812e02ea6cbd6f315d1343e6cb8d0e83c344a40f083409c073f8c0c58f5897ab0e641d983af17a936566ca8f5c9bff3cd40c58fbc95d3199433a84de947328e48a44429931e2ba4214492da7520e2c4964a3994720cea6fdc37d079537e6163903e9b731e4498b8db92b6937de039806f0b4537d68a4833b0e320aba006c34b001937ae248951e9bd30c5c1a04de789221084a53422b806208aa6f2cfdb02fe4052205c40b2131376615391e692cb25947d281811e3536360028de51bba05444354abd864e2af26c4d71b1b1205fc6c64d739ae6104c2088fc084b309645564dd79e3e062c7ce4dd584a22ab2162c2c50bb5373e0c58f4e9b97071c0e8896c8577199433b82ba9b874c5c1be96189b7f0a64154867e9b7b199433b82b89b730fd40ba4db7a95e02e26d7cfcb02fe40226d5c9cf164d) (ReplayFast.packedGroup 6 0x2eca1c4c7770dd1070e2cc81c31a5a174c5ce41c38b3216e42e38b9a818f2ea40e38b588037031c2ce85990036070c1c48cd70b563b543758d0503a22ce2375c6910f86471c66b85ab07821e242e18a57040634b46478be11a6a2a8425286b511d630821c4c59907260e243758d37040634146478f25229e4adc42246eb8b3216e46978d03191a3c948a78ed50eae33a4499891a871316641c494fa8ae71c8c62d43898b32173c144c1d1168d070e00d8789018e16742cc87510726070c3488cd70f860efc1e085ab238e3d1476a82890712347c6448d131a3a31545ed85e90e8214c439286ea871316e459e8a41190e314c5ec8aa10e8a0d6c35a95e718310a2634887c31e8a170c2e78a79193a2d646338bef1abe2a8475e86b510ae0a2461641c38036031c1c9858d0712070c2b986f70e421e6c48789091152437c41b854b0dea14c456f8d13229e30b241bc42b116620dc792914f2b7e21161ef83ef230e30da37bc789195234846b18cf90e8a0f7c792914f0a6212846bc8c390bd20864a768c6f077a2fe434688ea8ae7031c00d838907261bdc940890f1212279c86f85b90ae63c948a78757193e30243c1c3e3230d1d5e1ef83ef230e30ba2b9c7510ea6321c27a8829041e15ccb6887dd18a51bde37b8f25229e30fc2dc8ca11ada30c41ef91870432247c48e916113ce4974b688bf1077a31a20e1c3931daa070c3a98d1f19123484351874107be21223a9c3930dee4a0448490df0b72345caf58c868def07445a0438980360e4c27486a907121bdc3c187210b9e33c464e874507be1a2491146f78b86006a1c4c01b018e0e241de85c30b9e2d646b18c670ea632721c4c0c70386006c1c985c30b9e358c5f78c9d1ac21c84639401b8b32006c69c85990ded006e06385990ea20e4c00d83890d22335c3e183bf078216ac8e38f451daa29cc6bf8d251a36322c5ee8c590eae349a1c4c01b018e3cbc1c48d7d1aca348c65585311e4a453c76a8d7b187633ec2f4874907b60864250868929da23ac6158c708713006c063859d0b32166c1c9858d07121a541de88450d663b548a18deb116623d43b888c70dc923d63598ecf146e1b8a422cd291686322c62c875386120d6c75a43898b3a16643a8859b072616341e787dd0ae60e243a988b319ce21143b88859118f144446348598d66550428248458d661cc47678a370dc61dec5428ec887133b540e88b428037031c2ce85990ea20e4c00d869119ae1f0c1df83c10b56471c7a28d7f14e60e246b28cab18e22fec6bd8d770eaf1e2c29887490dd50e262db8a8719462fcc6358d6b16c22a841ad88f50d6a215c6198289907e3cea00dc0c70b1a3cbc54c8d7d1aca2da465587210a62129400d83bd10b231c200dccab1afa1d441c983cf17f61f7418a868b0ae6006c414815f1af6541414441c38d261d4441486af0eae471c0e185730ece307219ac1c106fa06ea144c8eb1875070e34987930ea213d441486af0c761d5c8e385790ae61b944db87670e3a14a41c483790385031e0638cd70b320cd414488451a5a173c6828ed50b55211666b85990b8616ac76a86398b72340a144c335018e1a443e191c719ae16643a8872b0b3a0e4c48582890b563b545228b3f1a3e344c65e8aa102ca1534351853107b21ad4ab48c55183621141e18bdb24ba3222144c6910f86471c66b87510b5631ec2e78b5914f2358455086b5185a0a241e18a5f0c72319a144c39317de0bbc1448c9c95431f0c3488aa098f7173c668490b866a031c66b85990b8616ac76a85b903a22cf219ac599066a34e437bc1d116950cd606386910f86167419a8a9d19b6359437b8d230d66242c37146f78f861cac3a8839316d21534ac38c7111860f0c8e48bfb1e0232aa19ac0c70d221f0c8e38cd70b321d443c7872b0b3a0e4c37b85ab1daa349c5a18d1b197e15343c5853118b2322c186886910da496439283351a491bde66b87c30d221d442d584ad0dee0f0c63d85b7150e31ac5b08c3314be18e608f87290c724f4263dc6910d6a49e4399c4c30dcd1bde8e385b7150e35bc5f98ca30d4a0f4c780886f22c249747058c32895b074459540c7818e166425683c9079627743998d331692330c69b8d2d02ca1bda399c5990e6631ec50985b9191931ee2cc89358b723302399c5990b7234ba256c599072633246a08d3107920f2c5a589dd1a7a1e64484910d10d2324a063c59d0b360e4c2c68f2f07920f2c4ee8cd90e6612b449a80c71ac6344c6688d5f1e4a0f645778d60926b0e4c2c685b919ea1c84940890f121222a486f8c7b07b21bbc8c38ce30a9512b61e483cb13ba16641c98cd90e6656c4398859d0ea2166c2c68ce51da212b43b88d810a22231c6be8b691aca35dc67d89352501231e4638d0103a22dbc49b8b368e673b546728cf30b72346465d87210e66321a672cd1b197e34a45a1853102ca0ed4ab98c8a99b333642e18ed299b30f241e589dd07262a646be8b6919b635946bb8165094a1a0c00d4a998b6e231e0e88b60818f0e4c29880c70e424a0448789091152437c2a5842b11660dbc1ec9187106e3c9467b483799ca10dc68e436fab7232da063ccf919b22a5469086b31e4a35e42f486a30e820dbc6ba80770d1e190406386e50a4a02221b7c5310e4a10dc3428a99106e152c1b788c7115533ce76a8d21197a)) (q (ReplayFast.packedGroup 6 0x3ed2256ccfb01562fea220c243047608d481144218d92549a205cc890b9e327204fc0fb013d0ffe35894fe87ab50fc1bfc6d30cfd0d5e1ab840b20c5069623c847f218906860d281a1033e3e220d2cff3034a3d9a19cca01255e05f20e1c47508f643120bec6b30a1d05a607880eb1e69031624c84950dd101ee002847f08e63b8a00dc169003601ec010806d018a12d489685990b3652cc33a86650f4616ac27185f30bda01c410387510cda19940be87770dc6166c2cc94b311e505f6381877b0dba03e203dc07b02d3335c062407b818a166c2cc801b296619b433a86650e0616743a887a30b5601ec55040c582f2031400d8005007a166c2cc94b30bda05a43b887751e063a5c1228151002605f4b778e472dd62a2c51f417d9f16006a0b4c1791e0e006a07cc66d0cca1b8c3bb91d480f74e8c03d40c5818a16642d6801b1e0e1f040be40c58b3216b400d85ef1e0e1dc43ba8f031d2e0314028805300aa38347328a051dc1031600d859b0b3a16642d68f070eea070c4e187c1000e1c5c2f78751067203e40dd858b02d2031219cc5c30ea612b20e1c3d51f1505f600d8007038616e437a40f98cda110409a84af131503162f18eec803703e42cc875102fa0314395801b19ae16ac1bf83772bc5006e00d80c502fa0efc3a8872b0b3a166c3e18259084103160be80f900360bb42ce85990ea2166c19c83ff1a5a295c1018b9d03962f842ec8d390f821edc4dc8f73225e0f446998c211a0a179c12f80c48bb3174c69643ff81f20ce41ff896d14f20ddc2e98a9c87ff006c2cd859d03960ddc07c83390b320e4c2c683ff0c462ea46b18bef0e421a2c7968d611e4a176468946238b1a166407c833907fe006c0be87930a62188c39086f7121e22a42a5842b1166578c2e98bb3086e22445c746238672252a1ffc393177235946be85d117f614c43908d2323f2243c454854b085622cc6bb843719f616b434d43398c7205f217ec74507be0c2432b417d81f2006c2ce85990ea2166c1bb82fd02ee05f40e583cb078a1cac3e186911d3e1cdc12c8d8712ba577a17ec75106ee006c2ce859b06720bf41e5433986020c0c0e58aad28be0ce4028817b037505f6028804f0042008c4b6817d1b0d0f1e02780550a0d03e61e3859901f2335c2d5801b0b3a1d442cd87c30e56096434883c1077e1e4c21083ff2cf63ca44ac8e7713062654a788ecb0146138c3638de687ff0f1c07c872b0ea20efc00d859d0b361f0c12c84210d9a166466b85ab06fe361c1ff8751078e03e4395859919ae16ac66583bf003616742cd87c304b21084366807b05fe188c38d899b08020e42311c59d01f21f0c2cd872b0ea2006c70b8ecb04b2335c34883c7077e1e4c4cb8f4513263a32210c793066a10842ba8d5681f30ddc2cc85ad078e1e4c3a8863d003616742cd80f90ece1b7c366862303960f3c18a8ce1155a39f4752879e81f3006c1e3863d01f216642d687510b3a166c34086eb0eae0f3a375c30103962ab437546818d02384c27487510b3a166c2b28827079e1cc412c86cd13b1209e18081cb155a01444ec40f98b3216b41e387510c7a006c2ce859b0f3e03e43abc73104b21b3475240f9879e03e40e586eb80a23a921bfc793299246c41bf899a8d9b1e4c74a46818f2658ca31ec3c70c73006c2ce859b0c720f3c18081cb155a014419a46398b3a1d442cd87dd062a33842ba8aad066915363589192895b170c31c44218f2618f21e3c377078d0ffe4b385b712d10f960b289e0878f0f9400d83c70b3a1d442cd872b0f8605dc1ff8e9f0b720964707875687ff0f1c1f28177003616743a8859b0e561f0c12c8e9f07fe2ef45d38ecb1b0e25ea1ffc25912722e3403d819b05fe0ffa1f2c59b0b3a006c1f281cb078e1e3c66b8297084216642d594c903a2170c49d43e580360f1c2ce87510b360bf639587c304b21a443c783e50d6a0bf417f95b51cf60222210c3c70f861cac00d859d0b321d442cd839308420f0c0e5895713d624e4531854d150d10861e387c30b321d44395801b0b3a166c2108a6300f60bfc1f2442180360f1c2568cd70f8616742cc859b0726108417e82ff0112267454382631d9a16ac4ab962b236205941e889e1149910861e383e58036335c2ce87510b361cac3e182590d221e3c2cc83fb037e59ec98b95b51d7e0f142d586c70d9a138c2109114878f006c2ce85990b360e4c1e383e50dd6072c340878385fa0bfc04446eb8b72294a340c681126a16e45ef89fd183d1a065f18cc718461aacb148c9087cb166c2ce801b078e0e4c1e5830105f60c0c0e589bb10520f9494085b9121226c454090df0f050f962dc8a82878f006c2ce85990b360f1c53183d583960f2a1e3c01b0b3a166c1e383cb05f627740e58aab127227045438ab712ae1c941ea8265104d0f1e1e382fb039624e44e08ab713d60f5434041cb86020c0c04440c7954216aa00dc3770036166406381cb173a071c5a441cb83a2072c56240c78b32006c53a83e519ae16ac37580c703961d5e0e88ac68dd73b542dc95e287cb006c53a86eb0dea358c5d483e50dee242486f85d9230e344c7928d608def0e4c94046f58726072c5d792811212437c4928b951e4a2eb45c291868dd7006c53a83930b72174c298858d176e173c5cb872125023b544878b8f1152152c21584371166) (q (ReplayFast.packedGroup 6 0x5bc1c18e6d0cfd0f1e34882f30f861cac3c78e77078a56d4363895e822b009408a83c70b5a23a44b289bd085205640de81bb1cba0a949614429937a444c4dd84471402518a1e3c115004a16842cf88e9078e10a472980fd0d0226fc0e591a92a511a068d893e8885316bc2148680878f1acc2cf85a10dbe0f1c0e586812a0654e44b24115804a04540f98993222616b44748cc507665724b3d94df26063abc3a94993822a00942d0859f11d2264c31c9545198a0ecc73090b9084a5a846e7442586020c0c21281ca9327537c07e9303085346c40e541158b1a04542d6899311d23314b1187212d7a243c454854b085622cc34d8d45086e398208ac0250dbe1d6c3ba85a10b3e23a41e381cb0626537c08a86812a8a10a24cbcbb1030205fc78c490d91ae06ea18bc3c907960c5c0fc83408693518c0df41ff93b23d0207cc8312149009601280f9069203142d181590376397c0ff8965156a23a21a4c99d11d23b543e185ad0eea0d2447440f9804a03e466b81ff921a16aa07cc99d222607fc48680f883ff444c3ba875b0ece07fc486ced511d107fe2d6930303fe369447483571f161acc1be8dfb0d2a56d2371c3fb11e1158604b8e272961111e4de8a8a81f316cc73740258b421cbc01284470f1e1f0c34888e901f21acc76786e3137e1d7c0278e32888f397c22381f3004a23a407c86b31d9e3b542d796cb1ca5111e72f80250eea23a476a85af06933e2c2d786b312ca518c04d89970d2a1494715952c804b397c2cf85a1004a1f0c1799121069219344748ecf137e1096521837d2a1d0d2634882f30f861ba437186b30d6a1bac0fa8d8f07f607020facd8f06690096012844706260d240fa842508510d2622380250691111e0128695088e28ec66787772dc60ae404b872f0dd258ec7ca88270a52134428f94d70ac2167c2d08a5f2c16243251dc6951c8a1ba4b7194dd0571111e01284470e5e258c34a81f314761d7c3bb88e906ae1acc6e14a3bac765b8c36688e8888f16bc212c91711d100963ba875b004a04542124429aa022a0c79f442583ea36949c3950112ba23a20fac68111d10456397859f0b4237ec1e583cf2a1e05c460e898d03ee363c0448335019e23a2012c75b0b421dc43ba872f0b3e04542238a3b02de05c434a826f0572539c39788c1156e08049b080b5084a009404481f508512ade4139463132e23a251dcda512c6025c6cc817b0ac24c5ca478cb4888f1dc451d85ae822b1d6c3ba872f022a0df4a878c1d0aa20d5a08ac7710eea1cbc2cf84f70792277455b8115088e28ee10088e8822b258c1e493370d2a28ec2b083410e26515408a829b00422b164d988e8956f2b1425bc63911d10d2639785a107960d242a88ab72b910d261be950f02de30743b1945111d212dc8a783491361259e4b390b8927724ec85c495f8ef60d944af4ac58792167c04b85af263a05ec05a8e430046249255bd38728ca0cd255aced528c5243604489bb02fa2432555ce231fa12a2e88985a313765a12543cd93037d0c6e13c831b03c52a162f488fb2aae1d046a94a839cc202ac6e7400d81ce00321a4c34920ea0f8c6554a818e624524531c70f0ef5297e382870d0ef5294e39a87a8949b29448524a419aca059466d490d94d2243454e419983324bfa51fc2370482410a51bc7030e2e5c24002460d800a10ac3064a0f8482090c848464584aa39521cbc3972809190e3228643011107760ee96ec9413123ca8f49979412265ca7246698cd219c43724a098d66142ca72863b1b05281628f86b328d24ef24fed09720c2104c83849eb8cba00aca4b49d9834e3aa24e0c66b0ce61b92202d49b20da101483a4563811a158a4d8cae1187526765c08b68932f123428349939a5634e42e58d2c932315a423b859493172fac96b42af855e260e07f94eb245a4c8a4bdc153028a3fd2380c7010e121dfa4b3c18f1eb524ee0c68fe492731d943ac871c904f03fc98147adacce4eb23abd12d09a200a493345c18cd60b921dcc5c107721c0c38c86650f5a19dc75795f7071e270c53745c187721c6433b8757071e270c2e0475787721c0c33287ad1d5e1d5c41349358e861d1464a43b985e60ee2499c68b141d24961b38ec892172f5459448f586ce0d9429348f38bc2178c86a48c7937e1de2293c5290a4e0222424c08525f121161289266906f09b401947ff8bc243723a9c51f29925514339829929fd1bde0fc913287731bdc41b83b90ea642cc3ff88e91cc21acc6e788e9013655bc72f47ff8d2a09bc3c98a6f11d254244a789f7246a1ffca138fef261e15b482684f5192a353c10c8c288ea70ee418988e90dee09bc41b87930d9a29bc34a879304de27dca13816f132207e472f83ab14f50ee63a988370dee209c47485c10f26397c1dc83bb14f62ad4917826f0d2a05bca1381f9136520de37b879311d257cca8147b7aa0623a237bc6f70f6e209e5048d5d0b6a35c23dbc6f70ea61d5e3ab86252cb91d5e1cd87538bc242ca37bccc50dea57dc37b8d531aca14d45b48165076a21a465546f79426327450985cb19291bd63128cda8dd703ecb31437f8d920dfa366c695231d02f633486710dcd026e9c380bd29d6026c28546818b5e18e49c3895c8c7b3b1c27395b483ef0c5c0fb46398b5a16bc2aa9406816702cc2144623a6461b9a257cf310316) (ReplayFast.packedGroup 6 0x3d6c41f8815008e1b7c36d828b03263814844803b047e4b9a1b7ccc517265b3c4d84225877a0ee453485cb14f1028606880a1044a484447487b712ba280435985a7270e541ca0386291cd5089605080d106de0e9c34883f1068e576c175845904ea1e4c4748a7b229e18b44d982ed044a14242e58c950886353a284cc9d1ac2110e35187f4874f1a445c98e611362568c41c872b0f86437c4eb868115bd0dbe06892110143034405083cf074e0dbc1b9c34708b20fc4b4993a905d6263a1b7c3a701420344544836f1aa231bc61c87430a1257a21b7c69315121e4c221827911d20dbc1b943a78142034454483cf2b8e00942d783a707e24e2479f80ab145a0ee2284c35b19510286050869501a209bc3c9850908863312284c69504de1e4c1a3845907e21ad417d94872c8e3eac4c781db056e188c99184dd0cd2114e3b98356888723a453d89b122821c8c34092b48143034405083a7874e2892050c69504de1e4c1a383f105f6521ca8491712c8e0284a31841f056e22cc1a243a794f626c4391893525690dce6308d510d261edc4ae85ad270e0944a038a931a990946221825086df1a4c50388e90b9629ec4ae851f2a06129c9c384e30b5a10ac2218c771abd0b9e35a8fab0a89094639c93a6844742d42b68ff081a3009411182e701a2336c66687430e561a443e18a6504a233441b785cf197a1acc28f91a9094e245c326850b0a12264a1b7ccd10e561f0c5328b270bd20bcc1c98cc322de312463e8aa306b65872128ccdb19861cac3e18a65164e1a8c17986910a5e1d0c3c48cb704a231248b78bd118fa3e64055837318221ad443a83a70c5e19049b58cd506de3d2487688cd119215a430b43a78d6a2864370964f0f020cdc49280771172123c244836f197a114c7a34373ab4620ec92e425194ca2c9c2f4872918fa2a8c9248ebc81a30b9c111802504a2354c69c92cd1aca1cac66b87c30b5629946bd85e901a231c48b78bfb195655dc39288e91aee19048d440d18e520c2c3c685e90e8e2a143f0886d10a203446e9425185ce088c012872b19ae1f0c17985ab14ca0e4c1ec82511a56350c6a796230b9e0594ab48d0b11b246a43178617089e2802128c72b0f86299434082f30726172c6968d612c4617a4128916f17de3274abb87251abe01dc320968884a3588c1ec878d18ce094448242e78dea0e6411187350f86448411180250f8629941738d53195633ec5208d6507a62952173c2230f8624d4173916f1512098c1b986a31a9e172c6b0437397fa2a0a173c22305e61f0c348878f078a0b9c25a86b51f2a0bec13594870c961b9c48c852b2d9659043048d9085cf1a04570803514f5094618687291d7a445c42842238dea33141d382231aa60b9c1e8837304a234e21b9c2e707a2088c1d38cab061a1bc4484910d14820dca173c2231aa632ac17389851a710b9e1118cab074e1bc44888909221a47cc61d86b5104a1a3c03b88b326c207942158cfb13aa2fec17d89dd07920b9a412ccab0de2243c6a9874b061a1e346bb85e70e3e257c47d46f18f3235dc9b0929119f50b2e9b08d7684470b2c111868107a20e9c4128ab50de253cc9bf96be904b0f441d388248597088c1e883a7004a249c49a84f50c761d3c10782cb0e6223da165c5730595249e1118025126a0f441d3872f124d088e1d38025126a088c52889cd1f322ad43908a5f191e34d44ee86a3151529467cc8a51044624d41d38ab50e3e35144ee9361079616bc8514ab5ad2a329c3518aef2bae32944ee8bcc94a3088c01289cd9f321cc449a83a7124f13d431d874f041e23de3bf835911ee241664a85cb193923de186965906a1088e1118935074e3e64412c9cd05975a54ae582ca84470e9c11185732d2a2092111c927074e00941114825992a209462242238bde1ad427a863b0e9e1cbc111877f06d23e641e4807d1d4223dc48296cb26c252624e6c72318da1a8c4e64927874e24d45288ab5074e249c55b8c0b186e5a54351871f2c5230d44ee8bc0956f0e9c03592f321861a243418203061a320c9b08ca4924f13d49878077124e01ac979868325b5249e605892718692ad655a830b061a311255ad2f305961c8c6014a8bac522f82541cc9d2c522fba2b9c7210ae5297e390871f1a651cb63a7872d26d1295629a80749477111c4f749d984ea54824c9c0d50609257e29a8d6492930f2472e47538d6a0beca7f46818e861d046a7444792ca1e8c45244298e1e4d42212c3c12575094667f8caa83eb12b4a808f3e804b0ddc01241158eea0d5a012ce5f004a04540fa8df7222626f412887c305e6335c34885ab084a0c1435a910302b2168c4a493aa884b1e3c25a8297078f5324474425183ea26f48898115004a335c2d58251060a57b4474425199ae16ac179967b0d221f0c3c782fb242212d414b82a109ee532403b952504a2125427393aa84a3444c2d181590dc507d608a80250b42167c3e182f319ae1a448908e130aaa22cc0fa8d8911d239846a286b3084a373c05584290e1e1d7c370810104a20f1c044425184a2338452a8a7a88531cac3c782591c65109618081cb078f2ab473d41f5822a335c2a887c30b3e1684395802511d207d43858007227601e473141f58d660bcc21286910f861e3c1e3870f0ebe1b84080824b0852290c55681f4885301c41288ce1078a)))) (q (q (ReplayFast.packedGroup 6 0x1b24a5d93230c8d069611686b92a321dcc220876911e63794885857d1202069218ec0ff06c5015e3c981bb037a160c18e805705b225e24afc22d1cb9252628484132a3107360e69004923308b44a446ff8d92260a13fc4b91bc108b653386b9045a1b6437f895f04fe014409981b1020626fa13fc22d0db2257c30686ff0d7209fc3d181f107920e042d68537127109fe116895f0d72193431d87710c96190413f8a6b2a0e393237fc22d0db21b0c4af860d0d261ae422388a512320f3c1e484c7228508b635c8993134608b43e186ff099a246237fc6ff133a25ac2d6422d8d26135426c89c10dca1ad4357891909b21e8c8fb8345045a51824d1c95f13261a4c22388a50b5a0f3c1e4919d04de3a024cec2010d261334a56915493271ae4a9f82010f861d1c2d649858f8625f653585ac92d714dc2aa87510b01257e35c84d90f862466a1885ac920b1784856472d8f26570a382c0051b1a21ac0c58da08dff1a4c33484e288c338b44d042b1853e0ac433f431d8a7e0c7408b426d8b0601544d140d388c2034c16c826d1209124e2c2853f0e36028cb0c8e2713460e0c10681e2859701443a886ff0b021c1429e82cb26b20da40a0943308910b2e16584928dff296c1428cb922aa50cc39641cf8dfe1c142c241cd9fd23db4800800d1ff906967d686b90aca0654748895f0ee6368c0d281cd1232073c99394950fde406496b8f9292bf104c284436982660da24aec5e51fbe05fc80c49358aee4092493c9011c6924667eb817f2025240627584f11f1923de48088f721ae11fc86447b78f6e36ba480c481120124164cf89a71c2a00ca35dd22b0d76036a481c1411311240623d848321990db6150836d03c523de23e84852195145e240851723d207b2475c09702f6008c46148c98486567a461d337134604d40bd489d8ea239340a0848c823f302c6108309023d21c62ce859b011121b6803817f1f9120ee9bc964c904b48144e88902902f3f34805481598e231542e78c66823f047ca9e88708feb323c1ef8d3885170f64145463d89ee11a424491550c7a0f7430647b7830606347d146ef87561bba116c07f04591e36923897d15d51d9e99b817b1d5e008c98b876713450e661cc8bc28e8f50c48aa8652891b160c7268585091a4d62058c0fd016213723a1c4c51cad1cd64fe85df1a1d1bee03f8a2284ff1a8413f46f582b6168a2b3c5672b2d1bc63ba88f28ddf0e641d98c4c8d73074401243e18e921a9c1f0468180ee0a84a3546298d6a49e417d869119ae1f0c399461b878a0bca30bc7c30d5e27a22afcfdf03163d522a2c51f23621acc1379177138618341529630816b1acc253878f0f860bcc25a8dd9122d029e349851f23621acc2538793242209bc8bb80051386183421580a713ee02d41528db70b5a3b5451b452f8d1e186a0bec04f00aa05f2053c0d3014d1426aae8fc4897b3f140c58f38895b4644370444392ca0df44b743478d1a17a412f86a7068d026e359938712ba026a1f0c21907b60c241ad8860878f1cbc3bf43b587b61a9c92e43a785de097c146436f875631e21a9c4f726f90d1e9ba95a280eb059403a43119e820604807428f8e620a3a165c649235901d61e98074851f24943be428b87c60f82123c52f048d094637783d9076a24048b28192848f1e34185872925b907d63928b7c83cf0bec8b89647290e518c8948d90804b0ddc01241938df6559a068c6b92a450286387877c804b267406880a1004a1f0c14582f2814300940508d5301a2064c5fd81e7062a07d4a828c3b04be0bbc6be83bb048e4a943cc82cb1a71091e6b283151afa0eec3458007153a1e4c48889c9107e0a3c93185c901520794691940700ee5324aa2842b1aee09ec13c85ad0e3e55d44c6862f06822bac8d441f5814203440128193000e2a740b781710f2623a43db94c912ba16b413c9387006610fca0341e7814235f40c98bfb0d1600940038d5301a21e4c6388d65242e172469194c904f232ac349890f1aa6359429a8d7d18e21e1c3a5830912d61edc6bb82510b59064e01280d104de02840038793078d009606881f5138e07d43e180a119f63594250878b004a03446a981f506222fec2568c7103261a343488007153a1e4c3958a651af632ac4758c3b04ea11641f896b71589064e1d78cfb0d1a1a440038a9b152e057c0b88d650a6a1284a9788bf11861f4444c883f102e59cc25e84bf2b46064c288842b1876073c0e6811f07e21ad4aed8d390e6a156c2af871b0a7247fc25887a309d218b48a786e10ff2083c176862f06c2079c123431181a248440fac0a119f6354c0688d7d068e2fec1dd8d650a6a07d418a83532a0a0c4461d43539afa2fec1dd8cfb02be54bc3e88913252107d62d78d7d17f60eec67d83cf03ea2fec6be8c71079e5ac4ac88911187620fcad1434781422a7406880250b5e0d1c1de83b8868f02846a980d119f600946b285350b5e35f434a8689153a31c4b58890f121223a44f39199129e54bc0af959d19560f443a5835b061222741a9856d1df10bae1a383f12d260bac4db428b91d20896af689e48143034405089c7044a028449a80d111d257b44ae836f09b606d49174225814203444e3802501a202842d78225062a24d4189836f2a0a54040af8cc511d228ac5c98e61229e035495e80ab05da24444898f551e22) (ReplayFast.packedGroup 6 0x1c2c38b87031b124fcc6f1812f0b5a4f7c25a87a3270e1de473c84c92d5617e42c08025190904962a38124825f04bc25a80f4899336d40bf8db0894728dc2d6405d8e161c0c3bc877d04b6128c492805d149d128e46e83ce892744ac441859088bb0aac46544498cda199437342a385464e12220c0ff09aa5b2a214c14502a237f2211c6b524010f1e9878de9044d0db69588eba86c71a4c399867e86231a3c8a343018e6210a2089c7150226586216cc0290042009c13889b2858b12240c742c18d2a1ac4a9680ff15cd0a9e3658dd885232aac7118300831f1354323417988e611f476f40b38b5e02cc2d6411f831e0c42006ce731b823a3c72c800d1c01034e49681710065015e35c80570892034c08f801b0b321dbc3d5411f81a6015c35c801b12761ae40bc80d38d721124160825706d2160c02a81cf00ae047c069878f0ea21de42c286d10e2e14f4949933b052202747138f452b9e124a148c1bd22060d8c96140d3823e1ae422482c104ae0da42c1805501a6015c3a882c50b0a108c389871b013a25f413688c31b4a09e41e782a706d9047e35c84490582095c1b48583039e034c02b8565121a070453e811f0f1e1d441628a590ef2161438b853d0ece1d0c1538335052256d42d594450c3a12cc52e8d111c9a13a47128517078e3d5a160c6b900ae1124162875101a60b0402784410e561de412d83690b06161438b853d0ece11740da809d04da230c37d827919ae4cec3c787a50b560b6489f82e311e1117606984c88883108c0d8897d2b910b16535878d0b490b0635c875101a6112402b845d023e1e3c395877904b60da42c18a6b0b0a070438b853d0a7e1d9c1be8743052205ec34f85ab094656d4303944509cd047e02b86b90892047c0998f810b4a034c160411f88ba1ae4069897d03822f146d240d38892015c35c80d30df652c498186a1023e1d4404b81b1036a073c2c1858504da1de438987170a7a4cdc13c93a926760b64b3d913f1d25047e35c805701a6112437d844126060de43a8815f01520d642b087ff2b8e23ac35d8bc52cf60cd4099890305c20b1408f8c028d77034c22486b900ae24ec2b0c6fb08824c0c1bc85ac888352c43a8872b0ac24a2a069c44900ae1ae437d875101a64e1c05f890d06f2096c3bc872b079e1102069c4490d72015c22e8df928c60de435080950ea2050437d84d5099616b439586bb0ef2034c3c6c1331f01117635c84490ea2015c486825b0ef21694395845c8ed30fac42f4767951a36921bcc53706f1132602b89ee8893112402b84c90d711d0e1be83c48de300e401e8fd48ddf1d4439592930c17006c3be44c98ea21cac753877d00361eaa0c7c183031e3c9a258c3f104ea475a224c6b90892015c25883cf054a1322258c6b900ae12c22a2c0f32939028638380a08993572475385ac89633a9c2d6893a88bb16b46fc444980ae1ae475385ad2141111ea6e8420888316b472e44238b5a2592210ce3d0a650f1e0c58fe08603060c7d342c18b5a5722116c69114a5051e3358ed8826b1acca7186e680af1ae402b813504ae0da43ba81cf0b061b5436d86df0d9608b437d89850ea21f0c2ae86f10b0a571c38987172b6a27640a38da5079e0cd417d82d921f9051ea6f930305460a940a384c92d9240c485b9425214d08b635c837700ae04d4116825706d210844b2422d84ae0da44c240d3809e160c2c295d30e261c5c06941358d720f1c09a8da500361ae411683c7026a369402b87c30daa1b6c36f86cb178a0f241e7875126b23094a87816f02e2450c2c089ab0b0a108c2708133096211740e54135878e1ae402b822d026a03f498194df06021b7c438804f00aa46c449381d1148904d63e1837700ae08b41e386df11e603f498194df054a0a8c14c86db2b8e04d43808c251f9e5b9ca648814845b08b44b2822d00ae397415287c3079d08b602b86db0d720b04223822c86c706ec2c18c1721f90b0602b83770d7210840288133058206fc1b1938728c6072c22e8a008583015c36a86db0d961ae42208793046a0b049f9423581fa08d2220c0570daa1b6c36583770d720fec17d83c5275a4fcc116878f28a5108688181bd03760d8c9c394630a8a0fea1e3c6b900ae1b6c3e1822c86f31cbc9c843638fe24de2165c03d007640da160c7a3045b05e43a8822c846b02c4a96422d878e16b20f8d1b32145015e3e18056814f09bcb07405780ae029c11686b91b4a2f14a8783c9138605c40b78383079e1a5415b827d08860e040f88dff032a05a400d82cb09d23c944d9912903ae12bc160823505ea2134425882f0fd6086c065834d1b2a06c46eb42cbaa1e0d5c4e88aeb0266267c44e81db09e904d67e2818d211d029e35c822d00ae04d43c987510aba0b2c3ba87730ed2050437d94b126061a540538363178a0aaca8780771386307429e844908421d0c37243638df652c413793030282025ca308373104a4c3c09984f51c990b2e116805705962f141ab42cb845a35cc0c6860a826b015c04b822d0d721bbcab2813507923ac43a88766834b054472d40578d72257c00d822d12320f3c137869512ca0aac02b8051034a518c04a80f7136e029c06d41a5845a1ae46f1801b12ca015c0288793037e0de41f881a50d663c94a29878d1291069635c8133045a25942ae894902821bec48182cb034a)) (q (ReplayFast.packedGroup 6 0x1684b45824b15fa2bfc74e8221002601944358ee280f3010417980070b66167c2d0805d00160cfc0208e370e320d0401381cb2a5201e2059c05d00823adc2078e9a80f32c0437c83dc80bb002c2f985ef2766095c003877702b61dd4013870b0e0602cc080807913760172059c0070eee1dd417b405d8bde07f44a6400b8082001c00587752805002e005804181660104003801b0e161c0c4b1805d1b2e1b7406384950de9017602085ef0be2001c00d968b0166030c013805d0eea1dc436f807b19ae5bbc7098719068200141e7827d1dda06946d38cb100264fc202ecf0700831c2c381804100ba02cc36e80c78dbe1dea059c0b3000e1f0400d80271cbd02ce02091d480bb010438587190e0601743bd87a301660cfc1a08005085619d433283cf054a315a032c14b00c902ce332866d00ba1b92032c1511bb90176003804109321dc402e80c700ca001421586750cca59ec271870b0e0616ac2d0825901650176336866500b9031e0138041000e1dc403285ef0be2006cb4580c3000a3bd47258df31c5e3a6c11e86c1052502ce0028ef51ba236b423d84b921d501960208065000d01062f785f1000e006cb4587770eea0a0c0138005085617b468381fd2d322daa003c00701660104b8293c48167001c61280270e3202cc8a491b91c6e2bea059c0070e061c2c3be846f2e0a02ca061c0c710ca3612020c041000e500c381870b000e1df436d8c2480831c0c385800708de1df2005ce8508223ada003c17d0ee60104097800b2826001c061810508921b7c6de41058ee617b408286df050d041615d8773082204da061c0412826002c097817d0fa64f240618179049a001c0098773000a00f4215870b0e2e1c442f685ef0be61c0ca8b813904a6355496283212766393c3eb8d3b020904e633b86650dbe0ad2003ccd70ee604e40034283800a10ac38587170e2217b43818253066e3552082c0051df637b49a08e0c800f1b7c08283370cca009c33686770bde17cc15b93b3079637ec1718abb0f82001c1f18ec08273004c2f980ff0fa659ec22e951726064f2413e84b3018609340bc8f03000a00f409c87d70926391a0bec0411e0d04de00285ed1b3638e41418eb2825f0104783800b0dbe01047838773002628dc01380051df637b4714847d0a8e04e449e8b888083128c17984b5146e002c09780270e1617cc38187a311961de436e8040820b19dc3329127026d002e00593c5001602ce002842b15d228dc01384628017002c05993c10ee628dc9e086330e3216b42d584b50c1a52c4224807f00fa44d2059c00b016605f451b80270e32251c231860d107a213ca6f9133020a12d4ae3837482fb28dc013800508562d244a384631bb61834208884f020a0dd2059ca37004e001421585ed0be62d245b184630c1a11744988f710ee65a7477e400ba216009c0be93c10ee610bc51b8005085619d42f686650be6002c962971909c62aa2005d3ff0cee1c641c780b3146e00142f685ef22662b3c25a85b31b562db4259801327ba4f9ca0086311262002a217ca3702fa18cc9e0417d8cee1c6421784b7071e05f40138b230f86581a25bc42f08df28dc3194463800a17b4b018b488893001421586650be6094c933442f946e009c002842b1ee22d220bcc17900090f7615d8005085619d433284e30bda5c4471c8b3515e607ac56a4375804e00147568e3b1bbd05f60028ead1bbe4f5c70d40c7809a011c6e240b3800a11ec23e8ee8808300142158f712dea2b62013c0c7004e4f849f994dd1d5e06346f640278082031c24a801b004e258c37a93b701fe1c646f191250682015c55e40278bde17c4020801b2d160e4c3368675004e36240af80b30f4647640038a6f00ae00941df85bf0b7223a43128d47221e1d041ba8c268167009c6c485ef0be2010400d968b0e1619b438c80b30eea1dc42d785ad0966150c0be805706820cfc25b87bb07ee06cc231801308521c120bed23d2cfe29ba059c0271b1217bc2f8804100365a2c336867523b2001c4748a6f0a1e443c02781b513860a2c47640278bde17c4020801b2d16031c2f993fd01ea008401384b50165031e0be804100ae031c33687190cca0f743ba8341067e1b921eec0c705ef19b433286e082fb010438587170cee17bc2f8817d0036166c2ce93e127e61f4c2c584691cf2503c07b93871a120bdca308253280505f60be87c114dd05f6020866d23b205f400340c780821dc43bb866d0e32199406380410ee219b48ec800707ba4f8400d817c87bb01043b8866d23b2001c24c870b0e2e1c0c0be96cd0b3a385c224417d9cc6292a063c0570682017619f86e6808328dc002870b0e2e132402093b71df61f4c2c28ded1c1a151c2f0856d1a55010651b842f27c218cc2378a370e1619b438191d90ef21df4552825b00ba031c9e494bb0a4a0102063c6dd000e19d45378057004a0d9c2e180c70b7e05f451e40c78cda031a02ec70b0e061de43be846f154a096c36e842f27c228dc2d989170a5252ec1ee804111c60172237c42f146e001421586750cca138c2d5442f899228dc38587170bde17c409787d327be1614012842f28ee11bc73c940f270e19b43329650885f1c5c38587d30b0a4f7c51b80050cda19d42f6850511c64bd46a68a691a56342c217884f0bf204146e38dc51b6614346e444c9946e) (q (ReplayFast.packedGroup 6 0x223469d8123024a1c2e19080568e0b03944c586968e07091422546ff81d6039479b92af1efd1b460a5817f10cd193e4dd907c8c3731fca2e8f7f0966518a2f7c3dd2ac91766a318f7e8baf206440d88011a7623bca4293148ba71cc47448565188e3fb424d85750af641d463a82588ba305cc564457381e6039484180191efd0f9e00d8404834f08fc11c9029110a410a0b9c17303463fb20b9c195034e06740d48f7f200641d40869207013a32b40b943d79d120b8c71843b582963efa1d7c2e31efd0e5e74480ff09a212da1b8d40f1f6611249574005a7fa03d40c7869500090db6659879e865b1a4423142cdad720d02151c0fd05450a361f683e6848f006c8e642358126041c40c881b0fd620044068d3b1e2623bc0b58121262a1d2c123418983120e5c4fd4065811a011c075803700ca522a0bcc2e719b902c611a80b102f108ee1b688ee8407481cac641cf94de1d342f74167824e0ddc69c412794ae059c66185d9173a00945a48057047634dc1df8d2d0b9e34141668be1039e308435583af1f6e073c61082ef04be323c10181e5261e0a348c288391a6a210c09342cd877e48bc0b886d11f6d08ee2ec8b9d02ce330c64787451692015c0e78c2104762f8493a8d330e3e4ad211dc1cf1842323c3a296ce839f073c5a480570475073e0b38cc3138e2d2469681cf1a7234dc1018a570b96173c9208d2b1a0a242486f85d3173a11943fa8aa6839f059c51a8cc282cf059c1668d3914ae323c3e089b91a66533c0e78c20859b059c5098c8e82cf059c62d873114ae34dc34887c30c2e4a4c69a8393065a0dc43a8801b0dde1de41ac836706ca1cdc64782cd0a4e26fc61082ff234d0dc669580250bae2e72196cd370d221f0c5a492930726185c69a8d390e9a323c69c816718b634dc8b78be104c6447c4379161076a30843da823b838e2e720b3c32106d608ec30d816704760cb461086912cf218a42d5432d82ce08ec2e88d39072a0c845a48057173a175c69586910c2e1bbc69a8359059a323a11dc23b1a6d073e3a687b5039d08ee1908573072a0c2c1019357121e242448a8855221a21ec1b88c8f07a60d6c8b9924d25d60cb411d841482cf0c840b3864f173908ee11d80f105ea4c4c99941679a5a059c10183d70ba64a8469c91c9122a4d5c3de8d368ba31bfc2e892851a0917462e88b9c8dff0c8432745d18ba234b20e7cb9d0406073c696464f80ae2d22280c35b075a1c8c28084150c9e4e2c43c46fb99de074459746d78ea21cbc29b82588da307e433246cdab1a1b6c05044cf9902133a360c6cb050519b66d282f30b5d133e145866c84e309c441b44c1899e130414146bb977a2cac0d28cd28a171acc285467f877a230233bcb2b07a62c620c0c1a9030119d61ee8174850f1a54143466d981e0f4c60a406b873601aa332c751133e1042160c6b1058221d231bc3312235111e223829086eb0274a6b42d986fa0e0c1ba8280800b001416c4441800a110218ec0050639044e002811286c700141b142c1800a0b02180c00506010a9e00282a68c6700143964631800a24d2058c005016108d60028234856300141584625800a1bfa0f3c00503cd188e00287ac8c3b001449c460d800a36fa303c00513050dfe002837e8bff001436642af800a0aba2fcc00515d50f5600283d48be7001431145f1800a387a2f7c0051d4517b60028e208b2300146ec458b800a56822bec00526a1158e0028db88ac300146e142ad800a0ab22a3c0052b69144e0028d9e85b7001416d41df800a077a287c00517e91436002961889cf001431b44dd800a5a4a04fc005013d13260028952896f0014b6544b5800a5ad209ec0050279128e002966889270014ab0446f800a26ca231c0052bb5028e00280a288bb00149a54449800a521a217c005299110a60028890882300143ee43e3800a510a168c00505a10f76002931687330014a444333800a0cca1bac0050dad0cfe002857c85ef001494442e7800a4d3a171c00526990aee002932a8223001408842b7800a1daa154c00509b90a560029322852700146574287800a450a141c0050cfd0966002871c84a31d44147424f800a1e4c3978ea7153e29aa126cae521f22c0a0e7c39b039d08a61f1935e8443227c28d41fd8d6a595a069d3a901a5077634786e4832705940c941cf845228420e5c707159506960b18ba0826f059409b419f94da49b20ccc3d9160906060ce81a31fcd05f612781e082f30aa4a94413984ea0b9a09bc39b04a104be50286e8824f0f6c92e410583020662071c0e30ac5031e1cc8ace802f166c00b40c38d2a253a059c4c1141101ee14a81dc80f300f42ff4065808e144a02ec153024d000e0048002808b1c9450b40418d1620b2013c72f1561005e0e78a5880271c9450a400b820e067c8ac4007820212544d64005804e0104005805d000e02cc3b8806500a601e402a807b000a00f40228051002610a43eb8d3b00aa014c02887190bda17bc19f83411c6e27144ef89e3002e1ecc74c8eb313f237c203cc079048a08e472840799d3208dc73340658166002c36f805d00160cfc0208e370e320d040138005085601945748963000a17b457e8af5086e2bca032c04100f221cc002842b0cea002c33293a30966017419f80411c6e1c641a0800701661dc401385ed0bde17c42a194310b3e) (ReplayFast.packedGroup 6 0x57c70481951f7e052c3f787fb2af21fb4407810902d60e54999872902da14c44028e871d0650641a780bf26e503661a5803e817f1fb440787ef0ff6057c0ca8e871d063efc704814b02124cccabc87a702d605b429883952d0e0f4caa54079a6ce057c704403f828a4b62015c05726cd007e1638fbf007e007c84381550056400c0ca81b3036a3fb48458f7f0ada1784072804317ca420c40094dd103238c40ea4059864208ea00fc03f06b2076405d802b200606d47bf80e5003e3fb401f908b1f7e065401289bd0a86178c84194dd1e6e38c4046941726360d6c2de8c46803f00ac801801f021a10f2015c059005601e4043c4d5211501e603c8f7f007e05440af8087210502e62f19082810f38244334079807e0164015801f06b201fc74493870d42021c03c93790a0617c466740878996422a03cc03f06b23a2415d82df0501019626a84d92106151483d4059805612cc0af803f06b2065479b808f00b23c240a8860f0fca1f9c3f18805101a0a040db8fed02164f342da816c80b33dfc79b802b0966057c00f80871e120414274869301b211b49bb8e748057057c00f803f046201fc04381951d1203b402c8f7f02a20394015852b043613a479b8f0928da00dc38287ef0fda17843ed908b00f2421a015c0e502a2057c118807f010e420c0a68065005613a496b87ef0fb600e47df40659e6e3c24032402ba106054404980bf017200ac2338565043a3fb42bc908714ba51046098594843b039408593cd100e103c990906d055640a210dc64709f612da0a6c47b090241ec84394730aaa422a076c01f13da420c01f808300fe01c40ca85e328c6057c784815113da3cdc076803721061f940ea894509722074191907b211a190c28e4079a9aa3efc83d81092901012e0268231089646ac846847708e6421c1cb907a803f0654043807100fe020c118803f20fa012c03c9003029a3cdc784908b069a3dfc0758037009a086c84682550c8640a400f847708e6421c524907a803f03ac01b815123561ff400f8fbe843700fc02683590462020c043819508f208748438281036e086a1a6c0eb006e05441a690830a5626fc274948321190d3623a8064829b422c01f8151009641f41188087032a3a2400294630b5e420c7bf814d08ea2c94001414d809641f4026803f046201fc0438e89017e0014a3185ab22de420c67e854300ae11d40a68fbe80f301e4025907d00fe4c0c1a643978c9229221a6cf371fda06542b882c7036a3dfc279946d0fde20145f28fbe858f00fc0ecc359050101e601f83591d15012e845804b1e6e12cc83e803f06b208c40a880eb00f2420c266907b10d6150cb3a89bd0177006c667407981d600dc83e804d08ea1464275907c809712cc83e803f09aa1364841907b02a203cc275804d08f600f411887cb111621ac04180872942546c03c9696807f020c03f808720ce2624129825b208640a484681d9007e016c05d9083058e41f402584b32116136483d8e11083210ec44388811066222c9808457057e13a49bc8b248097420c12d805b04a640a403f808701062624821823100fe4c0c80183b501e600ec02587cb0fd636ec2ec42c7a0ce02ec84180f304b600fc02d8253205200ec03f808701062624821804b04620ed43eb912b058e4c0c801834d28e6150c2ed434da11a40a483d942d04fa02fa163d06704a6096c01f908b211a0b1c26c96a6858f419c12d803f00b6094c814803b00fe021c04189892086012c05d908301e608c41da87d722560654a1a832100ae178ca4540bb807e021c05d818f211502ee833803f025e0654274825304b6384402d807f211a08c448b86b3277602ec37f92af20063dfc96b87ef10fa18d2097cc0d0d660e5a02dd08d090611fc23c908320f641f4606841d025d00fe71890671e6e03ac1299029007601fc04380831312410c025825b211a08c40ca821d210e00fc241847f08f2420c83d907d29aa422a01fc1950462419c12d908d00fe021c04189892086012c129902900763cdc075821d210e00fc1da83d123561f5c3fe881314e2016c80181b304373fb453b8fbe80b73cdc04793a51f7e04242d8887702d500fe79b80eb04a640a401d807f010e020c4c4904303b2012c12d908d0462065483a82c71efe00fc10d8fed0362400c784821d210e0d341da805a869b120c23f8479210641ec83e84fd083a15e4a33405b858e3dfc075904300961f2c02d948b105612cc2f183db043e420c4f68ab8843b054c24285e12915086e0ca807f010e020c4c4825b04a640a48218f3720ea03ac8468145069a086c843943b100e15b4098421b825201fc0438083131238c46a48543080a006c37a403fa0ea094c814807f010e020c4c4904303b208c40ca803f1fda0d3410d8833101250647df403f832a08c403f80870106262412d82532052410c0ec803b1e6e41d41638f7f03623c241da8195046201fc04380831312096c12990292086076401d9075058e3dfc0d8900301d6423401f881d0fce075430785e10bc612cc84390832cc627b427480d50d7a18ac83e8ab9106a16fc620403f809620bc3ed9327043a121483e8611007e421a163c0eb2086012c846808d058e51343f7882f26aa08741a6861115723fb401f908702a65922092cfbf08e212542478489210e41ecb3a907d029e1064279856908aa))))) (q (q (q (ReplayFast.packedGroup 6 0x7474480868173007474480b9010f03ac072808680cb019440140b982be007c843801d076a05cc7448fbf1c1200e4084933322b21fdc3fe880d211618fc2f18f7f2106013c07d8495013e13f483e80b91e6e023c0e9816d096616d40258cdf011205647f640b989aa0dc2043c3af1e6d01e61af83d320ce41d40d387772119019e159818680cb29c440780eb0311007e00e801f0aca15b47f68fbf00ca3824718818d17ce41b432c828080cb00742f085d0808727ac7bf401f8bc205cc00e8ac9003e3fb4845801d1d123efc7048e3105c653747bf80432105007e8458173003a0f5c7bf8fbf1c1238c40c6810d29ba5824836908306fa053483a401d832a01e47bf80c11fda0074843801f1e6e03ac0339083211617842b6808713da133483d847d00c9021e00e9087018217842c1802480cf007484384810bca007c79b80eb01823fb40ca856d00cb38c402e401f803a421c00f90830bca019200fc0791efe007c00e908701823fb42b7907d010e27b2032c131003f01e47bf9463003e202c45b8807003a421c0608fed028a012484580650bc2019c2ca401f81823fb40ca8104803b007400f80b8812b025407b9463226e12ccaca9028803f007403c8f7f003e00640ad906705023efc0608fed00f23dfc0da90031c12422c06d89ed0966135479b860f017e1f9a06dc0791efe03ec0608fed003e0654744907d0ae223bc623880910060c841928327106629c4836902901da4ebc10682051896410c51f802903ae0d2c10f8a0d15720afc30283e301b500760608fed00f23dfc00f81951d1204bc841801902b63efc8338125003a506483a834b20860b740aa88ef0ae241f20aac0fb13da13f434984e4824b3efc83380791efe200440c815501d604920aac0c11fda01e47bf840913a641d40da9002825f03047f6814500f23dfc00f819501e63efc09781b520ea1024833815b026223bc4038801114620640ea8e3101ee186c327412f81823fb47df810701e606548018e0927724564a1c87971442150c83e856509161bd41ad9066818303047df41259e6e02549fe908a818301e47bf80c101e603ac8418f37012a04bc09290872cea17843438166824b007c0ac85728183030403c8f7f0362400c0bf814b036e007c0ca81d5050217842f18157210e006484140c1829601e47bf81b12006065440d881d1a76300499985430182421cb3a85e12116264483e9473096613643f28f36818301e47bf81b7003e056400c90830bc60f9c012407980f2400c06081251fda06cc2024125818201e4801815521163efc0a5812501ca007c0ca8e89199e056c0d585d70ede1ddc3b181d5211a178c8418e7120fa535483d847f14ee08fc11c90292086076c3b6822706420ccca7b85d30aa20d4a0d5c471091606b483e40c182aa006c0aa8079200603046c78fec818304a40128079200605548458fbf024a03040ca85e3066a420ca6e8f3701c613a427985bd0b8641f45ab86b71b39038ea3680e30fde09f43fd83c5064204820aad08702a604942f08697103a30040d5848102a906ae092908702a6178434b881d1802206c53888190fd601e4801908b01ca06547438e832106537479b808d015e02b44f9946d0d1a097c356911108fa05562ca81318aca0092092c0792006065484581251fda06cc83a8131210e17840128565029a420ca6e8e30829b17840a984f1090216544578c0110fe51f42ee413180f2400c0928fed036641d402880570e62422c0608fbf1c620634a6e906d2106178c27880250af615d43aa8aaf183a2312092c0570e62422c03c900301ca030474481291c62025ca6e9083024a421c7df818d20da0cd463f85e3092641f42bb8024824b01e4801908b1c6253748418145032a179424080250aca16544578801020b23bc7df4093828a06542f28481004a15941058130808f011c2c98065046641f4a39907a80f3057c7df8e090296042431f81051fda3efc084814b02be3824072801f032a4cccabc8543064201e496b87eb11ae206466781d50da217848419087024a056400d85a280f33efc0a5815f1c124ccc2a181051fda03940ca807903aa1b4427985e1210641f4843848902b2150203ccfbf0296057c7049579018201e41e881be80f3057c704819501263efc0848819101a05b4252807902d6099440d8a710d5a13a47438e830da213cc841907d21160b1479b860f274a1a348b4839c820b3efc084814b0072057c70480790126039402380c1032a3a0c09481b907a2053440c881b103e1fac400880d1a76032439d803f02d61ab43a58235061a041413287b110c105367df81090296057c704809301ca06540ea80bf0fde204406485b702d904162b284e90422085c8d587c908e2114420b846720f902fe7df814b02be38240ca87fb100a4cccabc873b007e150c2c7832106b61594843906702b605042d1407982be03040ca8e871d06233c3f787ed0ff620144078079041e02fc7f681b9028a1cec01f83d10e963efc70493332af228cc0d540ed84fa0aac9d28f36817f057c70488cf1f7e052c3f787fb2af20c8403c801f11ae419c3d39029068a27c48944079919e1fb440787ef0ff6024c0af80c1003e0654821807905c20fdc7df8e0902960424abc86fd02d605b4190839520da02fc7f688d720ce16d42f085b906b6421c00d8c9a817f) (ReplayFast.packedGroup 6 0x35c1bb805510522acc2e3897481af014402781ba818b2a444da89fe8183009402140bf817202fc0e88a94817f02e46e5806d00de01c405f8073148602e4036802100ae0bcc1e180c08187074405c40bf817202fc4e38056817f256405f80b900da008421280c1a25a28ea05fc0b900da008417987c3273e0df489689ee81771aac164840d06a10196342806481730ddc4ab89470b722502059c6a9126502ae3a687bd253102561cd83b31609023639889af04b1021e0f782f680f31a5417d963d03b60ad2033c7c121c5019629884a12435016e0e3804b80962d3c5ac85cd003d012e0258acd0f8644bc0258b990085012e1bb87c30096059ca188ea70b4a096c3c786d70b321d4489085370b0a194c1b486370a39012e5b4804b15da335c5ac85430b56173caf68b3e80971d4439587c305e6185c00d8b650ef218bc2ac8b10808f05e42bd924a8087010c1bb8bb880872b244b68043008e2edc5d483b3026e173c2e58b8b172e2e8c3c9826f018610bc79286d7171e2ed40b387410d4628a401f83d12451011e179861724220f0c5da8b8b16fe1d0435181611405010e0238b8b0f5e012c3e18043008e2e2c17983bf0f861ebc0328b7b065a1ad402d816716fe2ddc5648bb30f9e2e3ca8395e280cb0bcc1df8b7f0c2e2ed45bb825f05de0f845c3405b916602cc297404b80962ecc5bb8ac9176e016c0b392a5122222640328b8f127e2ea2032d5072bb9012e5bb8ac9176e016c0b392a51222012c35a8047171609d41dd87930d1e19044598077050610ac0f280b313aa19a45c784292bb9016e5bb8bb70d162b241dd80651766016c167406595922ddc5db83bb008e2e2c3cc89111392019c0328ba280cf1e4c3a885370b3229ac36b8411021e080c7bc8b7e80cb172c5d4404b96ee2edc3458ac907762dec025879c80b72b24459807726c210ac0f289d5171d012e48490df07de2e1a023cb77008e2edc56483a3170e49fc8e489152579011e5bb8ac919ae185c5da85e90d46011c2d38b8f04262ea2023c36b0f5e127c3e1878f15922ddc1d1826302ce011c0b08ba913c21f1c5cb404782ce185c5da86a306d61f0c348878f16ee1e245648b8f0156011c24e8b970d6622e42c5804b17661134473404b91661114aa189ee808f1a342f48ac90746098c1a386610fbe2dec420889b0d6a54ec63182ed28d62eca021c24f14dd00fe3448e3e803f0094564401d8036444a005c00b2106016c0b9801d00c9002e01f9003003e421c00e80470016007c8438fbf092a019c79b80eb00b600741da8173009641b4667815b0bae075403c85650ae216f483e92ff008501e6083812d188e200c1d497148097007c843803f2006422c24a801d0096006c2d185510aae073a025d08b0016016c00e8173007e400c56084d3003e421c24a80671e6e3a2403e815b05020df403c8f7f013a027c27f82db01ad002e00f9087007e400c8458fbf092a019c79b80eb006e016c00e83b502e63a24259800b1efe013c04e80fb01ae19747d9844920fa021c7f681070ae24f3462388070642012c044815b199e0b641e24087803a00fc801801f2652421a005c03f2006007c843801d0016011e7f6928f008e02ea005c0671e6e0234259801f210e00fc8018fbf01d6016c1da8173020e002c0438565025a311c4018a71015a0ea400d906c810f12542d186f5109213a4667828106fa038a005c0671e6e02347df80eb00b605cc2a1800b262a337c3fb87eb0b7a032203cc3f905f1019e845803f20060074a6e908302e6016c032c5e31591016e01f9003003a05cc744908b1c62537417190831efe13c42f18135172d00fe0af8e090172150c01f80471fda042c024801f210e056c0328087076a05cc3bb908d00b6019c37a8565025a201c21a902904a634249748f7e80cf007c0629086808f007c843801d1d1202fa01fc01f210e007401f8fed199e006c925403fa0ce0194043801f210e0ed4024803f08e2125424884990916420c83d908d20fa00f41228323083201a43f78ccf111236ec04a8f7e807f021c833804900ca422c00e83b502e63a247df803915920b8c0028f7f2106011c01f92b305d2201c1b085152355011e01c8065211602e42a183b506b60d7cabc80470ff901960338f37011e057c00f9087076a05cc7df810901823fb406d806508e21254245908320fa1bb4a4687e70fc620143f5880d0256512c0b580791efd019600f90870172150c03286f481b7419c0b98fbf02123cdc047801d076a021c01b80c11fda02e4033907b01b251ec21880db102205b421b806511662ecc2da8ba481b7012408487fb100a1f6c2d8835d025503663f380db100a00fa060cfbf00ce02e42a1801f210e00747448159017e419c06080bb0b450306043815f003e421c24a84990916420c846907d0dda30f43f340bf82b21dbc09e40679e6e422c05c8543003e421c0b9801d1d12124405f8fed02b2168c00d8ccf00ce16b488d81de817f042c00f9087092210ac84580870172150c1da817300ca26f437a90671f7e102405f80c10256036482180db28f612cc524844513e208aa06dc7e70ff60d6c2d840c18216023c4018801101e20640b685b503a902fe085808f025a4bdc62388030a621ca4538880f0a964e940b595fb114d0196085801f210e0ed40b98565003604b4032906c810f)) (q (ReplayFast.packedGroup 6 0x2b63a88f4314fd02a61018042812331d402081ee80bf16bc2ad404b80962d9a009c01316dd00d601a837716ad00d658f803515b6098c02f861705e62d4c1c986a3252a2c3201acb1f00be0244359878f07b2185c17980b50f860bc45a983930d021bec4238af70e82461c5a884b7006a247c342872726ce27247ca927d0029017e5aa805f163d024659d87af09d21752032c38b01a5017e5098b0c808b10fc0ab401380262d8201fc78f094e1acc48b82250b220f1201bc51f0d661a4c2568916802b0bec13596108027004c00a803700ae069402b8177007e0bcc1e280b506d900feb2e85ad0792403201bc5f5002600dca838e74806f004c34985f51cea147c5008a5b235e02d42d64015806e1e4c009801504de10bc73a4015802a16b401b80130bea225c73a4015806e004c53a87c305e6089400a8b4280770ecc1b7403780ae29d200ac5b70095004e00a81790026332401b806519260c240938d410d0a12841d6835b1d565aec488890f1132215454784bf03162d2a00ac05f086e14c40098065002a2cac02b8c5f0d7655ac453401580be10dc250853102360194393826f002a22fc45e87d1139222a44899277008a153c19496bb00762dd200ac11b00be1284298827d006e0194a99815f002a024402b895512a200fc5ba85ab1e79024613784370d0a05b462f922111562efc01dc3c10d3e462200ac163148d004e01b8065002617ec00a88a7007633b459b80458a62317a01dc015114e225401b80130bf601940f485f700760c2c08d827d0e4e12840228531253a317c491814f0a9612ec0778329090a25543eb8a71280a02b404894f4808b2d2c02b8b9f0b7634e200ac015023a019200ac065006e0dac1858013007617dc0f485fb002a4664ab180450a62128439385e70f1625541d08b750f4224444878899115212ec94e814f0a96120c2ef80ef0ace5252022c06506161c9c2f3878b0a621f8401b8013002a4664ab184a10bee18bc02287d50c262dcc5e98b57250e39d2022c065002600548cc830b0e4e179c3c585310fc2558c12e826526ce046c34f8531006e17ec03285f703ca1c9c022854b1156226494e80a92415011639f862f0b1a077a00ad10d233233b459b92370cbe0112009c0130cbe04648cc801519da2cdc022c5312b35005608c80130cbe1954032830b023609f4393811d2332179c3c58531086e0114470927711fe558c3f081b911a615ac44d88ad0976053c077801503d9047688691991696015c1cf83e903250466009826704d21954032830b006e1c9c466885102d6180c4e59277086610b45a58a6100ae0e7c5cf832f0656047408c82450f8a07143e540138bea004c2988b4b00ae05940d6401380ca0c2c39385e70f16072400987e083930194466816b24ee2d2cb1f91d1246d05ae428830b19da2cdc1cf96b2802701948869237166e01948869237233200dc2f3878b09421a143ea8b4b086e011493b88ff2b6e004c46984850ad6226c25d80ef09de088201fc4370d0a128439383ad0f0a00fc488890f139222644549277097e53140a781e9011e120c0778d0c82370194393811b16962cdc57281eb0d7e235442d83a92a55046e02b80650236076402b87cf038e2de208dcb91039233ea01bc1dd006e017e67d8b3700ae07245c840378a62019439385e70f16128421b8685120e43b4411805f119a234c24085df233222b4a998923029e317c047811b153600dc45a88130b2a17342b596f702d500de077803711461fa428d80ad09de13ac3ea841b04c21f220a7c531086e248c0a7854a80cb31741028c5118e216dc62c85310bea29cc03288230a2218bc49b8c790d221acc3e186e0840b314462e8c710bea29cc21b84a10b1a163c63287510bbe24dc6038c790c5e077e3958214824f271c0ef81730b72049a101c1d102d9077e1bb81dd9696015c0ecc1c7173d066e0cd8a6e83af19040ee408795e22c7c0438b1c828b1494092412f828a021409741cf83a24d9a0dfc7c1225d06be22181af1b2906e639291a50a9506b60d681671aee238467d41ad8b762e7c5c888e11775005600a88b083571ef470e41a781f617b20cdc0571cbd05e60bc8b2c83131a443df8736830f16ac66b41618d6205820bcc1d102cd05ce144816682db0ddc566416189b648bc39887910d2a028c2b1408d80aa0aea010c0210119055e010827082ab008433240d38042034a003c021000d05360108250828b0084147413d8042118209bc02110e104c601088f4825f0084463412580422492087c0210771042e0108526821300843c1410580422a82076c0212a19038e0108e1681b7008423240d7804226fa062c02108dd030e01089ae817f00844d440b9804224ba044c021134901ce01089a080e300844cf406f8042266a036c02113290156010898e80a700844c64033804200ca028c0210111013e2f090be8047111c49d4021818601b4037807100aa02e40398a430042008c0ba80d7017e1e54029804f00a2009453c83b30b9e29148d8862d230a16bc19a80c52099035e1bb80c315390156027805101ae01546c3804280ab02e406b837700de01b4038807300aa07243dc405581b60f4402a80b9017e035c3a086a3224645d448d87cd24aa4afc0e4897112c227744ad40db81ae01bc038806d00e60ddc027805103361ee42dc896880ab) (q (ReplayFast.packedGroup 6 0x125400580110202403c0008ff1032e3ae485c80051e82023c7e8800f0aca1bd484980d9015e12cc17985b28023403c7e88eb902ae3862005c02300161594008802f007a00b47a0403d896600047f88fd1020e050c0968807111e200c5388eb901d652a40578f85011603ec85c84cd0986134c854803d23d6535c0da82d1080900f627484fd068642aa017c00b0aca00047f88fd10022337c2a182f32bf100b6a6e90b8802300040d18ff08017008c85c814f2152012ca6e8f4100023fc47e881070286004401681a3215616d42de800b0a86048c3fb87eb28da3e1427e8b3c8017535485494dd1e8203ac24a86990dea424c01790bb08261b74005402fa1263f440008ff1009211fc1228120805b03ac0008ff1034612547e88107028600e4024945719be311c40085430dea424c66783610dba1f2c23f90ba802303ac0008ff1034612547e88107028600e42b8945719be201c2a186f52126333c38186dd2175003e39d880314e252443074009951a16b2000c00900023ae40088291001e578406040118096002685c85e1216a178c8588495000205642d18fd102961554378872f0202002475c8d8f027615f4807802f02221d8c999945b2176424c3fe87032155002600085430012178c2f090b1216a056434c40098a86000402e8009216a05640088047222626f42d184030922125424c90ab215242c485d804d007a363c09d809f201e00b43008705048608e47c2906d05aa413a023c001032a0674947900e802300046c782908013054c2c6854300020174aec90b9001242ac23b8569132222bc45a888b1146115420b8163008d002690f8e6b050a17ac9d880d08003000400495d9000242d40a985650bc20024854847d0b2a22d4451805d0022011e02390b0802301a400890ab1d72122407f821b00d2000485a85e102ce002426a855a80d3000485a85e102a6159400490a908fa165445787eb002242ac02e8f4101d609fc858806909fa03ec59f94e9023d01a602e8f852bc251b2004c001216a17842b2805d001212cc03490b109a213344b3804a80d3054c079851680130044855841d090e15fc00090b502a617842b28eb90a3a111439c82e7017e42c42408595115e22c460080691a762074a31848101e6150c0a985e11e823f44210933501de00240ca920701f102fe00890ab090e1074222851d0e72000485a81530bc227b47c280691032008c34b4069800242d42f095e100863e140728011215615fc2b2805d0fd621fc96b80cb0bba403c15f87af036604f45264011800242d40a985e10aca017422784770b2a22bc458888b14e20d0c22a90a9082e004403490b1091e02fc3298444817f12cc26884cd1e82259c72040698aca017400090b508ee054c2f08595116a228c023c0f30a35003e0d882e3084100062cc8579215615940c1809f01e2178c85890b9008e04040008473029e42a2000c159000242ec3bb80bf199d00060ca8495009a056402e80692126001c7e8800b0486003c00087eb080a03240db8f84820303ac0958f4080d30914026805d00d2104c449906d08b604041258615209d011e85c8eb9008e1cac2d640f18af2017475c8137216204fc0ca8151201e0a443828f8502ee03c4075816b20da3d0427c84ff0c1a0ce20bbc1372162056402e8151052215e48558183027e0654807870502ee3e120a8c13f026e42c402e81b11f0a42e4a6e81ff1fa104fe021819d2652403a09bc59b030615e485581590aca017475c80f3027e08c409b80432bc206a40ce8aad214a403c00582b70936283a09bc05d0aca15e4855857b0aea060c079813f046204dc2888195243a0544644829100ae0ddc0d984111a4642941f58cbc830700e47e8413f88ea0134a8d80690966224c09f415188ea01740778821103212cc445813fa94250bc85484172aa9027e0a58fd080bb017404f8025013e01742f185e1216242d424a81590b46150c0a8409f80ba027c2f190b1004605b204fc043033a04fc807405d89d2017404f90b50bc2010caf081a9033a429480782d70936333a04fc05d09d23ae42bc90ab09d613cc8588f85092a027a02ec05d02f321cc85c417781f600640ea823101ae207c22590ba80bb150c02e81519fa213a42f185e1216242e485a8495031e05447a08f8503621bac602900e80bb06542b28177216a05e485884f100ba3e140d8829082f3008c0254177832a3f44274857902a242ac7c284eb036242c480782911ab605ae75c80f101d603948368f411f0a518c9bc84c509ae0b4202ec0f3090201720b1c48f0579055e002818482a313a427996d3215503e601c9093082641b40a9915f212608dc11e904f2066076c8ad80f8829f13345248555223616ca095ceb901e603c407290b120da3e14a3193870d42131414c83e305a24de2090d09302a200e43eb8d3b0f9620040ac8ff1020e04847f8909302a2333c418835b214a04ac2a495c4824f187c1ee4041962a2c6456886a3008104761268b74823703fc02840ef81e63b12069c183031a3e82025c377148e007e00f80d316220ddc5b483df00961d143a880ef0a6e29ac208812915f61c8c1d6928d023326643cd40ef803e1d440698b1106ee2da41ef804b0e8a1e4c5ac81670e420bf432b8afb1cea0c1c3988f2500de2d94217918b0d122cca069c37716d22c8c0258a131621) (ReplayFast.packedGroup 6 0xfc2dc8172807f1f0c01f40dd8bd207d201fc0dd00961a7439587a900ce005c01f83c5006a006c377813114b900fe09680dd0d3a4e54025872b0f5205b4033803f01e616dc59d40f3825a012c2dc80f2825b037434e939501921cac3d48067169a1d4400d8779161e18bc7a188d116b503ce06e869d272a150c3a88377029503762a181868113022456a406780ce031e2df804a80cf0374033401786ee005c06383210335031e06382f10191031e3e1916f016b015c09540ab8d820ae200bc0ab016a48441788017063e031c0a0861708d1031e34f87c30ddd02d605a80170e1e1c6c2c3801b05e502d61788135025502ae09582f1016a04d453540319e5205d4086826c802f00c4178869f0f7a06acb4786ef003602ac12d812b0d6e0da400b8e4c80431e3c01040318f1e1b5c178878f0256015c079818700622d840b9872b0ea21ca412c852d0f864844314812d018e2c8414587412c2500c6178805700621d440a5c0130f864e6a018c2f100ae0342010c72b004100a6917817102a9004601880290021050e19880a0827f1714561413d8e1e1d8c8a4413b8bc2430209cc1590af904de18682190d4e45aa09ac7c305e61a44395875100361bbc3c68778825f166405640c787263874063412d8c2e2d72095c07b02d90446485811082470cc436b4121866e491c0f140eb852a209a071c6b50dca538418880ea817f1cc41988258816716bc03085ac81171dd48a4408981162b6201ec03d229101ee0e380a8808732940e88b12803f1b0c36782828013001c00483150dd2007c0038009028e452c18a838f00f6010ca7f80b30e621e4c3a883dd01123eda059c0070012010c9cb86e70d260ddc059407b8dd218ec32581b5036604d403d4043800e0024374863b0c960c540a3838f22961acc0218977036601ee726811c8087001c18a86e9003f1ddc8a44009862a0024ad986b122920484003801f060a049434a93aa803f00243588315003e0484021914b000e14bc89983f5060653441034043870e0b4a00fc3152266001c00f838e80130c5489980070012010c1c74009862a44cc00380092296010e339801f8a5e01ea004c00700120c548a4849b0a9229740218009000e297418a9133032a53dc00f82a30841002605f8565062a452424d8549000e1cc43c9815b024618c43868537002e04240718401032a002427641238ec6096205fca6f062a44cca7b82a30842397a021ce49008502e63c98fb301f6118c0574089862a1e4c0ba94d1144e25fc05140518f26031413d8032800f001c1b388c0800f01441b280070e6219348e683150242022410087810f8223a2044c05106ca001c398864d239a1e043e082f3016501461798007062a1cc43c9810b02461d4403780890dae02e412c85a90a7a452424d810b05e6160c244805101fe14946d294d306fe02fa091c37702160bcc0598007862a048c8a4913302b6001c12980190eee1dd4b718609229625dc17291d90801048e095914b0ce64ea426d8315024504ae24a831507ea047c07f85250a520bcc2d78da51ce9048e8a49133000e094c103877528d5048612b833c823f04948a4411d94ba0092088c3cb0001041e33b83df033104069b3822907b62c6207cc3ab076631ba079c057019103c611d870b19bd03be398877f0e9e0782075c6630b81034e7de8fb505863d72059c5af021d0246a7b930e805f135c017408b8116018402585b50aba2b6a045c0612a0601840458cd716bd022e56e8b3d06ee2d8435480b316421e4c04580910dae012c2df8b4c81172b74064872301162c3a030c06101a6019e1bb8b6080c30ddc069806106d6019c0f787930dae03965ab80dd8b6a012a033c5a7079e039403386f901b903962d380670df2032439180d315ca0474487885526c22dbc043c1eb2a55019e03085a701a62dd49c9894a80c3169c03080d306ee2dd2030c06100ce034c02585a7143616dc56b83a507960372030c06701a6169c5958b1b00c2172401a40618e9a1e440308ad30a86159429b84c9010e07bc1db83cd01bb1f04000406781a6019c1bb8ae480cf034c03383771631019e9b080d300ce0ddc5b7406781a61c7c03391731655034e02585b901ba034c3d78b2115ba1e4c72f93610a6e1d442cc86d716b610440e58a93019103762d380d116bd034e02585a701a616e45af40d386d6169c069890b01b30fac18687450cb5034e02585b9161d03462dc804a8193012c068804b15f203242da8af681a32c0c2dc8af881931ac43e0915c816b1f0c3a882f300363d0c66b85ab016a541a05fc04b14ba1ffc08585ae815f03743598292813f1c1c531408f8e6204ba045c7452c0101e635a807880e31e44160406981a621b202ec6d50c45016636483d4809b0f7c28040478d2604e201ec715060100be07f8756805b0ac46fa40238b3e168402840218ea20962008c0c300421bdc038400f8e121c4c2c2400b8ea2182a002d31927c614dc9c84001800a42d42f080050002088c0258005216a00047f88fd1020e004400593d52b8a06540074011800a42d4240802321610016005800521623f440008ff10022065408380f30bc6456406080570aca0162008c005216200047f881a30bc6010a007ceb905c614ca005c54302f10016005900f092a3ae485c80051e823f44007854303a612cc11685ae801f)))) (q (q (ReplayFast.packedGroup 6 0x3c9473a406b95322d0a01ac0010f82012c088806b0c76170c2df8129250e00d2035c06b025e00043e0811100864d9c0258119025a1a8c94a962904ba04d404680f300021f04025804326ce01ac0978119022204b4351929504ba58a409a808d0e8a0c3408386f313ce1cc404a820f11b60d443178359048e16fc01a409580021f040219367025e044408c806b0d4658a409a82fb0d6a012cb23963d07fa03542e18128811b0bec34a81110d6a023415a406b80021f04088804326ce1ad40258119072602fc0b2869505f609ac15a806b011b44a4b23963d07fa03540a5406b8d2a09ac67586b50c7620a40fe8489063a03fc38a811e8087041c08c82650086044409786ab0e8a0fbc1869295123e24748b089e7026e02ec627812c80870464021839b23e6472448a89210f324a041f78b4b16de4d849488b368087046404a8b1900d6010c078868912122c1c9409361161500060308377011a4d9c08c828d0d2a049c1cd800101e627740218b6f299e2c62021c39b04ca01ac3558683252a010a093c265022204bc355874507de4a5448f891d22c2279c8ef8137025902360f986b500c21a5417d875304d6023418e8ceb01e60cdc398800b0c1258f41f1837711d10466025819106ee2caa078c26507da1aac8de40e9a0fe42140b34089a33e43e4940808881bf037c8fe8390811b1ad434a826b0ea60c7400a40118f260ef400840679632023403386d90d6a09bc3c98695063a33ac1de801501d2046426086210689019e35a826f0f2602342248b1901d213042618066811b05dc58c879301d21174078808c82331e4c074845d05f61ad434a81112c8e58f41f881a705c607f467580150c5e0e4c1de81e501921c8c975885713924714a77808d2b7a2dba074c111166e1a2408c892901d20e4c1de88550192243c5c1411985f61ad43c984490d2a04640648731077a48bc00393250946049c0fe41198d2a044459b868905f61ad413787930e460eb408c8785121e215497581e52c220c740bbc63b03f9046608883ad0e46083c3c98b7303ce1d241e881191dcd03c617d8b730e9217a413781110f0e236446f88bb0f9a214c431818316c205b41758373032a0fc40af8393077a468451880c9041e1c8c184835b02ee23e41aa853501e1060e46f886311b2214c17d8b730e921e4c08881e707a203a410791291dce539c1de80c881d324a44958393077a079407480c8811b2dcc3a48b430d4a02340b6417996961b5c5ab408d85f61ad4137879307e211640f391a1011a0bac10791291ab203ac30c862f03f900f68a4803d02b256320bbc3092b1105d65b081d11ac9046ea6c82b32ae2582c96f84970235037e13a80de818303040254173882214dc091416b828e02fc48240b38a46051200bc0170165017e00b805e81f3005c07c4165802e273a0b1c01723b900ee00b803a82b7005c4be4157802e0c5a0a9c0170c71054600b8312829f005c721414b802e25ca0a3c0170795050e00b8c988283005c618413f802e2d7a09ac01715c504be00b8b16825b005c5b84129802e2d02091c0170b59044600b8b748217005c61c4105802e310a079c0170791037612187d88183065409f40b7802e16ba04cc017016e0a9404c838c817f005c48540ad828e0264b544081802e0f3a03acbcd179601d42db8bc680eb02040df807481032f2c2dc8bce80eb2f2c2da8bc880e30ef4004406780ce1a6c03883f107e60db2038d1c10d361ad413a8793052a572473a40678d6a1a4c26f84e10dce1d4cb304061802e044202dc0170b5a1e4c18a86d7245e016c012801703a202ca02dc017245e01ec059403f993616d4651401780b60bcc3e18017003a02b201bc6b9025500763a8801b011d005e02d82f302561f0c00b803f0d22007435c402180fa02041e88020803b1e3c09186ee802f005c03f807d19ae16ac08582f3003a1f0c52e4021899e1ad40849620802f1f0c02d82f319ae00fc2d5806102560efc1c980370042336c6b28cab02ce098c1e983e5002e348a030c07d0f860bcc02d87310d2200fc3c786b10e9a0b4c2b080610312041425a89ee80c30b4c02d87310f861e3c3a682f30d221ac42b08cd70b4e01c44f7803e806f04ac66b87c300c2005c2d5812f006d018602d82f3077e1cc403082f307261f0c30b87af0d2200fc2dc85cf11d2102c65e87510dde006c0b283590ef21da432581292ba5018602d82f3077e0e4c3e1861719ae1ebc01086910f1e23a43a886ef00361d1c05f808f1e8605cc2d5852d0a5229746688d611abe327413180dc806f1ae401f40178d66005caf68521006d0086010805b816a00fa010c9c700c200fc00b806717de2f5c5e882f30f862f3403a805b0a5a0304010801b0285018666b80610aca02b6033805b0181019e0e8803e80c301841bb801700ce185c5ff85b917ed019e3e1806106ee005c0338bed0b722fa2033c6910e621ea49cb85a70f1600fc00b878f0ea21bbc00d8f43017e04c4517852d14ba059c5e88bcd0e4a21a418695fe80c300fc00b81d117dd00fe030830f007e019c00b8ada80c300fc00b8add009616e401f801715c900fe079803f00ce012c0308b4502e62d2cb4785b7167101861bb80f300ce005c5ab806101e6019c0568b5681e704b40798017015a0186030855c815b16643e180ac825b1ebc72f40f38096) (ReplayFast.packedGroup 6 0x15c91782fb06ee007a013c4cf07f62eaa00fc005239e019c267809900d1001601380050256015c03b8146800b04ac0028057004e03f40b183152a0a0132002c02d00ae1cc49c380270046546402d82bf028e1e4c18a802f00361d4420880470a7a39a402c85090682002c8e688a1078e090400286250c9618ec36786c3003e034c6f2858b094e3fe401c892703863a4447987f880b300b40138057005e006c02c8de512ba015c013805900b6051c017802d0f260c54a8c8731270e026c0dd833f124e0bbc5ed402f80ae00b4012802f00b2379402e877512b901761c496e080b304c4a75402f804a015c013805b028e0c543c982bf005a1cc40ca938706824c3c0178df900b223cc3ad813880b3034c0bf81cc805f00b402b802329d603fc26884c500b20abc362802f011d016e02b805b004d00be0178781128626f202dc1472b1e00aa016c02700ae016c0a34027914a397407a87b7004602d493080bf004e0a4472e8775024602dc2fe8816804f22949c38e5d01ea008c05a926122920cec38a802715021f0402e80e307f6133c03440278c821912011c67b0ce6008c0138e5d114a02c4303922d015a27040eb807f0ee604ac51c8056804f008c0408023004e051c13c831500ea00b403bc05b12c900b6339867b0cd6181c25a89c0804f008c339867b13de181c05640238cfa19cc33d8287089201ec016829f052e259403387c107fe02dc09196e30a52133409880270c9a008a033c3fb099e265a016c67d0ce60a1c03d867b1cba229414c829d005a11041b38067023501d63b98641059901c609880678ee65382026cce10609012e1bd83fb04d6051a023ca0b1a7d00d61fd80888053133c1fd813a802f14e4091401382a623a2000c001027e012c00083770b720442000c0170026012c0008abe802f031c00940018096005c58780130e8a0f7c01a812b00021e4c014801715ba00443a880c90e460134079830905da083c27a8b5d2bd61624891821901962cc45ad93670a5a011c4fa40358256005c00980350e8a239448490df15be57ac2e1936716ba036c59e4035961e005e068801382560004009803506ee00a4025807116c2005ca818a1a806b00049c9804b002600a459b86892522244444c883f006a2dbc5b0804b0002004c18a87930b6a24dc0bc4035800201c4572879300ee1a3c45981e503f610ac1d394bf26ce2d0c13a84590189004e0b680c90e4600a4000803504de01d49c98067163204041ad8087121e245403c885510f6006c975841503ca0bb403b9611012e004c1bc80b6812f4e4c2ae8012810f0324014925280f30d6c487891510aa21ec975841503ca0bb4a73403580024e4c0648ae50e4600a401a890f10aa01e45b7807703ca54aa03cc90f10aa021a03ac001272610e202ac6b10e9a144a028c14722910116022805503f23642022c4e3008a0a0a01dc69504de1e4c0528097015500c63e080a90f2600ec1be805100621b7c15282a70d96029c03c8d4b021a0682018c03b0f821a543c980750d92028c537801b0ea200c203cc0a9035e030203ac7c100ea1acc1b640758d2a1e4c05194e10eca1d6433a405186fa0e041de869504de1e4c05c82e301be19c402880af241a01fc0eb80e72c21014617d80152c8e075c1a2403b8f2600ec1718ceb00e900ee3e08695007604348bf94d100a20db201dc0a91ec61f04054803b00f233ac072407984de01e48a5403b81f2171c01d8029022101e61c287c104de1e4c200897705f6112403c80eb29c201b430e40f981f2012a06fc26f0f2617fc22480de81cb09bc1de914b01ca1002082c37d000d02260c081bd015101ee044807b000103ce01496d110ba1f34929402b820a4e4c3c9802b062a073c0798c3b17821a2c01286d72bea30b40b385cf0e42306c8c58f25186d01c618a8071077a001c0458904820b041435c9366820b1534082810b0b720502079c011004903c63988121048d039e794820881cb1d340b04099acf6026203cc27300f103663a8848c81ab1a4c2f9402f805e53aa065c787123a246c47d87cd0ca21e1205dc5e30bc23f62053c0b706da131ca03408f8e62023c3bd84950249025633e962e811b0a841a0408980ae000203ad20d014d00a604483ad07620ecc1c980c902da53dc9b3808d07ea01d493a802902ea2c3c5ad96d507dd00a604483ad076603240b6807500220ec404683f501ca0ecc068401180521d44008407587260ecc04483ad019205b41d8808d07ea0e6c0f78095071e057c1e894f726ce1e4c56e807515ca1d14ad285cb12362b6c47e86d715b102561d9816d01120ec41d680c9011a0fd4137827904f62b7457281550b962b6a046c39322964ea426d827b15ba055456d85cb05a62b92044c3b3000101ae29c853b033e014a021c6950da605aa020c08500fa16740a640358e460222000c00100961f0402080351632170c5844035806a046402180d907360462021c0010f82012c0358041811a00d400087c1020e046402180bf008203649718ae48087023400087c10086012c04a86d900c600043e08043011a02543b9936704d60bec224845d03ce0ff4b2091290b2e055c9924095a6ce09ac17d869504fa1ad408381fd040202dc04a831d07c6260400a409589d23b0c7828e7f07fa4b9412181951b9a039c17a87f30195023600087c11cbe)) (q (ReplayFast.packedGroup 6 0x140b783150c66109c00b85a10b3e1dd41a08dd5150d005e002800d082218cc03683830e621e4c3bf88f306ce0cdc05b8a87063656a42874015801a04ac00386df0db60014a6f8013000605c40ca83150e621e4c2b2817302aa01cc123801b066e157c703896f06361204ae78d111b2a23cc0e084f1067e088428383df0815001e0098003001a001c0b98453000e003418a800300261cc4039801b000a04ac0b8815502e615941238337002a12c48a7934903624e1cb2f8a7d02d2157c6c58e031bfe375c4798049119100563988247066e0014006817102aa006400d83150f261b5c03780f10c221abc792862708be0cfc52d8125066a29f416580e106ea03dc07488f71c06375c02480dc800f04ac0128003000e1dcc36c87710e69001e095800d272600940098411000600140b78171062a001c00b8053002a13d43579349261e1b9434980b711e61dd41a040198e6207eca554017a53e21644744015801a000c0958013000e27048a58669004a10440028171062a1cc402980150efe23cc09084dd016d005600680130822000c2a88114800f0034208800502de1b4c36480070c6601b42138015002e16843ba81f700322a1a00bc7310efe04c402f4015801a00140038383082205c439887930aa61304247841f028a1dfa009c0030eba004c1ab812b0ea21d6c01280130dbe23ca009c7590eba1d44001800d02564e4c0028793024602dc0098383085e23a2009c693001a01949d4914b000e4d7421f88451381000e0068005062a0df40458005001a041409581b306fa000c0ad8025017606344824003825600341f8802b000a04140da81b306fa4e4c0ca831511e6043c0a88565226642bc8598fef1f060244049897b09e212040a4904d0422000a007c00d0066055400b810e801b0ddc095801f00f61cc4002800d0026199c33786790e121c4c0f993370eea1dcc010802300c61b94012800f0b0206c42858015016e18f427a845f021208ba00ac013004600141bb812b001a07cc3ba8063004a003c086817b0cce0084a8a8da5002a009a011c02106ee003403d81310046009a010c377001a004c0f987750e2604ac03d80052aca0434a98802500c602cc50e401386ee003403d8731000a00840168029002617bc01740138d6a1a4c009402f816e0ddc0068021002a3692016c02106ee003403d80050262209c011c66d002b01ec0a38337002900861bb800d00f6001426783fb004204c4413802280430084014c377001a04ac3ae87510ec60472010c07b0e6200142f780270d260082013c37707f6133c011c0b712dd00861bb800d000a01ec39883dd02f60274052850b0bde0d9499b822709ea03b4091874711d1004e03d8731000a14342a384e70ec21b82006c013001a1b3403d802900a10036009802709ea04ac0068025000a007ca32807b004600bc01080d7005a1e04380958d00860d048a486e5028e0a6cb2383e306e9008607d8021009d00be002801f0256004c0069465004a0704011c027000a06d4011402780f6009c32682492b1a0d02013c07b03c218ec077402387f61ad403d82e52c7a0184025816b22921b64ac6400d803e01ec39880050ea247343be86cf0c76035c0be86c30db6008400683fb036606d404a8276801b01ec39891cd0ea21df436c86db0c7605f400f80d7000a003408681b12aca040a006c07b0e6247343a8877d0db21b6c00f80d70c76003406780d8801b1d440ca807b0e620014081800d0bdd004e095801300361ae2009c0131b4a01ec8a483192aca0012009c07b2292048c2cc871500f604f439880050bde004a00fc07b000a020c03e8367003e051ca588a3922921904ac685a10045007e34a801f00f61cc400280270db61b1c0f9802f0ebe151a017c01f004e1b6c03d8367014200a2013c01f00f60d9c013958d00530d041509148804f01ec00f83670b42009c04f808d1501009e34a802905f6133c8e780050d96048c08981f1029e25ba00fc695005201ec1b38731000a009c31d86af0e9e1dfc2d081230226007c2a3402980f61cc402a8004804f009c2d0812300fa009c0ac802d00f6020c1b381e10256167401289dd0d2a021400284f7022611ac8a4814f1bae12bc25e8dff143e0d2c6a284070ae200fc0a19123192d009e095869500f60d9c0418005004e0094017810d036206cc21184cf0052013c36486d91d7e1c04ac6803d055a0d02017c07b06ce0572016c12b0d6a1acc371402780f60d9c39880050ea201048e681330d86003c2a340238246369200fd1491bde053c6d44005800a04ac02b922f003e0ddc011866f0cf21c54013802d040257b428f89db0a0a282c4c38063004a04cc01a402d804600b409180270e2a19bc00f812b00ae1cc400281f300e2452450e82470c761d1a016ce2b0045009e01180b71c55008e0168023016e2592011c005025600b401786950046009c141801f00ae0c74a3180bd0cd259143b9863b02f900be0168377000a04ac02b922f00ce0fec1a4402786ee00140958057245e1ad405b8026805b0ddc002812b00ae48bc011842f005a1ad441d8066805b007c002812b00ae48bc34a8023050612ac25480c3005a39744b2814f00e20352016c12b00ae001434a8023050612ac25480c3085e0ddc00f81230552131c2618363008a23a429f811707321cf200fc0050256) (q (ReplayFast.packedGroup 2 0x343c98003077a002418a808b000a00c43e08011021e048c01d806b0bf1000e0068005025605c418a8731000600241c1837d006e055400e800b003601fc53281210d6a0bfc0664003801a04ac9c9800502de05c400180130822001c36f8015004a005c00683152752022c00740178db61b54365800d0822) (ReplayFast.packedGroup 0 0x202d400680030cfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34907 : (runProg 6 (evenMask 217) (s34907,get4 s34907 0) p34907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h74 h78 h91 h96 h109 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34907 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R Z7339 u46 46),(R u1 Z4 1)⟩,⟨Z905,(R Z4346 u91 91),Z905,Z905⟩,⟨(R (R Z1604 u91 91) u96 96),Z5192,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2582,Z6200,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z170 68),Z3632,Z7676,(R u68 Z170 68)⟩,⟨Z1087,(R Z4632 u109 109),Z1087,Z1087⟩,⟨(R u4 Z1836 4),(R Z5430 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z6486,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z379 68),Z3854,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1221 120),(R Z4797 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2016,Z5707,Z2016,Z2016⟩,⟨(R u121 Z2931 121),(R Z6688 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 Z654 16),(R Z4130 u91 91),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1479,Z4946,Z1479,Z1479⟩,⟨(R Z2236 u111 111),Z5862,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3103 124),(R Z6991 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3475,Z7492,(R u65 Z24 65)⟩,⟨Z942,Z4404,Z942,Z942⟩,⟨(R u65 Z1694 65),(R Z5270 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6266,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z214 65),Z3691,(R (R Z7729 u46 46) u64 64),(R u65 Z214 65)⟩,⟨Z1113,Z4676,Z1113,Z1113⟩,⟨(R u53 Z1879 53),(R (R Z5486 u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),Z6536,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z461,Z3886,Z461,Z461⟩,⟨Z1288,(R (R Z4818 u78 78) u109 109),Z1288,Z1288⟩,⟨Z2060,(R Z5736 u112 112),Z2060,Z2060⟩,⟨(R u57 Z2952 57),Z6769,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4194 u91 91),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1507,(R Z5021 u109 109),Z1507,Z1507⟩,⟨(R u124 Z2284 124),Z6002,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7059 u74 74),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3534,Z7576,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R Z4524 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1749,Z5306,Z1749,Z1749⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6374,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨Z281,Z3739,(R Z7790 u64 64),Z281⟩,⟨Z1134,(R Z4739 u78 78),Z1134,Z1134⟩,⟨Z1951,(R Z5543 u109 109),Z1951,Z1951⟩,⟨(R u117 Z2848 117),(R Z6586 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z546,(R (R Z4020 u78 78) u109 109),Z546,Z546⟩,⟨(R Z1338 u74 74),(R Z4857 u78 78),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2131 u109 109),Z5788,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3010 57),(R Z6847 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4252,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1535,(R Z5066 u112 112),Z1535,Z1535⟩,⟨(R u47 Z2408 47),Z6068,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7118 u74 74),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3577,Z7638,(R u4 Z154 4)⟩,⟨(R u53 Z1030 53),Z4587,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1802,(R Z5383 u112 112),Z1802,Z1802⟩,⟨(R u53 Z2736 53),Z6428,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z3793,Z334,Z334⟩,⟨Z1176,(R Z4762 u78 78),Z1176,Z1176⟩,⟨Z1972,Z5586,Z1972,Z1972⟩,⟨(R u120 Z2906 120),(R Z6638 u46 46),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z602,Z4060,Z602,Z602⟩,⟨(R u32 Z1405 32),(R (R Z4882 u78 78) u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2187 u74 74),(R (R Z5818 u109 109) u112 112),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u124 Z3087 124),Z6901,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4294,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1561 32),(R Z5150 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u47 (R u16 Z2461 16) 47),(R Z6134 u74 74),(R u47 (R u16 Z2461 16) 47),(R u47 (R u16 Z2461 16) 47)⟩,⟨Z3359,(R (R Z7166 u64 64) u74 74),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3428,Z7356,(R u1 Z9 1)⟩,⟨Z914,(R Z4364 u91 91),Z914,Z914⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z5214 u91 91) u109 109),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2607,Z6212,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z174 68),Z3641,(R Z7683 u46 46),(R u68 Z174 68)⟩,⟨Z1095,(R Z4650 u112 112),Z1095,Z1095⟩,⟨(R u68 Z1851 68),(R (R Z5457 u91 91) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2761 53),(R Z6492 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3873,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R Z4802 u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2026,(R Z5717 u109 109),Z2026,Z2026⟩,⟨(R u121 Z2935 121),(R (R Z6700 u46 46) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z660,Z4146,Z660,Z660⟩,⟨Z1495,(R Z4965 u91 91),Z1495,Z1495⟩,⟨(R Z2240 u111 111),(R Z5958 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7005 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R Z7511 u64 64),(R u65 Z29 65)⟩,⟨Z966,Z4474,Z966,Z966⟩,⟨Z1706,(R Z5278 u112 112),Z1706,Z1706⟩,⟨Z2661,(R Z6278 u46 46),Z2661,Z2661⟩⟩,⟨⟨Z228,Z3710,(R Z7747 u64 64),Z228⟩,⟨Z1118,Z4691,Z1118,Z1118⟩,⟨(R u117 Z1903 117),(R (R Z5492 u91 91) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2820 53),Z6546,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z493,(R Z3978 u78 78),Z493,Z493⟩,⟨Z1305,(R Z4824 u78 78),Z1305,Z1305⟩,⟨(R u120 Z2072 120),Z5752,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2956 57),Z6796,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u47 (R u16 Z715 16) 47),Z4214,(R u47 (R u16 Z715 16) 47),(R u47 (R u16 Z715 16) 47)⟩,⟨(R u32 Z1511 32),(R (R Z5029 u109 109) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6016 u46 46),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3206,(R Z7084 u74 74),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3543,Z7586,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z4546,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1762,(R Z5333 u112 112),Z1762,Z1762⟩,⟨(R u124 Z2707 124),Z6394,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z303,Z3757,Z7803,Z303⟩,⟨Z1151,(R (R Z4744 u78 78) u112 112),Z1151,Z1151⟩,⟨Z1957,Z5550,Z1957,Z1957⟩,⟨(R u120 Z2893 120),(R Z6600 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4026 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1347,(R (R Z4861 u78 78) u112 112),Z1347,Z1347⟩,⟨Z2156,(R Z5794 u109 109),Z2156,Z2156⟩,⟨(R u57 Z3014 57),Z6858,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u16 Z762 16),Z4260,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5093 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u47 Z2412 47),Z6082,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3323,(R Z7128 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3589,Z7646,(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z4596 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1814,(R Z5395 u109 109),Z1814,Z1814⟩,⟨(R u117 Z2740 117),(R Z6446 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3801,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R Z4770 u78 78),Z1180,Z1180⟩,⟨Z1977,(R Z5664 u109 109),Z1977,Z1977⟩,⟨(R u120 Z2910 120),Z6654,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z619,(R Z4092 u109 109),Z619,Z619⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4888 u78 78) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2194 47),(R Z5826 u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u124 Z3091 124),(R Z6916 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z879,Z4310,Z879,Z879⟩,⟨Z1565,(R Z5158 u112 112),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6148 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R Z7184 u46 46),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3445,(R Z7366 u46 46),(R u1 Z14 1)⟩,⟨Z922,Z4378,Z922,Z922⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5228 u112 112),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2613,(R Z6232 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z181 1),Z3649,Z7695,(R u1 Z181 1)⟩,⟨Z1101,(R Z4656 u112 112),Z1101,Z1101⟩,⟨(R u68 Z1859 68),(R Z5471 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6502,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2030,Z5724,Z2030,Z2030⟩,⟨(R u121 Z2939 121),(R Z6727 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z669,(R Z4162 u112 112),Z669,Z669⟩,⟨Z1499,Z5001,Z1499,Z1499⟩,⟨Z2255,Z5978,Z2255,Z2255⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7023 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,(R Z7527 u46 46),(R u65 Z33 65)⟩,⟨Z970,Z4494,Z970,Z970⟩,⟨Z1723,(R Z5290 u109 109),Z1723,Z1723⟩,⟨Z2670,(R Z6292 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z254,Z3726,(R Z7758 u64 64),Z254⟩,⟨Z1122,Z4706,Z1122,Z1122⟩,⟨(R Z1919 u109 109),(R Z5498 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6556 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z518,(R Z3987 u78 78),Z518,Z518⟩,⟨Z1315,(R (R Z4841 u78 78) u109 109),Z1315,Z1315⟩,⟨(R u57 Z2089 57),(R Z5767 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6814 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z742,(R Z4224 u109 109),Z742,Z742⟩,⟨(R u32 Z1515 32),(R Z5035 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z6030 u74 74),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨(R Z3233 u64 64),(R Z7095 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,Z7597,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4558 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1770,Z5362,Z1770,Z1770⟩,⟨(R u53 Z2722 53),Z6406,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z321,Z3780,(R Z7819 u46 46),Z321⟩,⟨Z1158,(R (R Z4753 u78 78) u91 91),Z1158,Z1158⟩,⟨Z1963,(R (R Z5559 u109 109) u112 112),Z1963,Z1963⟩,⟨(R u120 Z2898 120),Z6610,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4045 u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1363,(R Z4870 u78 78),Z1363,Z1363⟩,⟨Z2163,(R Z5800 u112 112),Z2163,Z2163⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6870 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z4274,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1553,(R Z5108 u112 112),Z1553,Z1553⟩,⟨(R u47 Z2416 47),(R Z6098 u64 64),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3337,(R (R Z7136 u64 64) u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3595,Z7655,(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),Z4616,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,(R Z5402 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z6458,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3809,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u32 Z1193 32),(R Z4785 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u47 Z1986 47),(R (R Z5680 u109 109) u112 112),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2918 57),Z6666,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z639,Z4100,Z639,Z639⟩,⟨Z1469,(R Z4896 u78 78),Z1469,Z1469⟩,⟨(R u47 Z2207 47),(R Z5837 u109 109),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u124 Z3095 124),(R Z6958 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z888,(R Z4326 u91 91),Z888,Z888⟩,⟨Z1593,(R Z5170 u109 109),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6162 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R Z7256 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,(R Z7388 u46 46),(R u65 Z20 65)⟩,⟨Z935,(R Z4396 u112 112),Z935,Z935⟩,⟨(R u1 Z1663 1),(R Z5260 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6250,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3675,(R Z7701 u46 46),(R u65 Z207 65)⟩,⟨Z1105,(R Z4670 u112 112),Z1105,Z1105⟩,⟨(R u68 Z1864 68),(R Z5479 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z6526,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z446,Z3881,Z446,Z446⟩,⟨(R u121 Z1271 121),(R (R Z4812 u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2053 u56 56),(R Z5730 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2943 121),(R Z6739 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z707 16),Z4184,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1503 32),Z5011,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u124 Z2271 124),Z5986,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3180 u64 64),(R Z7036 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3527,(R Z7562 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),Z4514,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,(R Z5296 u112 112),Z1734,Z1734⟩,⟨(R u124 Z2694 124),Z6362,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3733,(R (R Z7765 u46 46) u64 64),(R Z276 u78 78)⟩,⟨Z1126,(R Z4733 u78 78),Z1126,Z1126⟩,⟨Z1937,Z5526,Z1937,Z1937⟩,⟨(R u117 Z2844 117),(R Z6568 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z541,(R Z3996 u78 78),Z541,Z541⟩,⟨Z1329,(R Z4849 u78 78),Z1329,Z1329⟩,⟨(R u121 Z2117 121),(R Z5773 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2980 121),(R Z6835 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z752 u80 80),Z4234,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1519,(R Z5041 u112 112),Z1519,Z1519⟩,⟨(R u47 Z2404 47),Z6050,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3261 u111 111),(R Z7107 u74 74),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3569,Z7606,(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),Z4566,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1789,Z5372,Z1789,Z1789⟩,⟨(R u53 Z2728 53),Z6416,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z329,Z3786,(R Z7836 u64 64),Z329⟩,⟨Z1165,(R Z4758 u78 78),Z1165,Z1165⟩,⟨Z1968,(R Z5570 u112 112),Z1968,Z1968⟩,⟨(R u120 Z2902 120),(R Z6628 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z581 68),Z4050,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1394,Z1394⟩,⟨Z2176,Z5806,Z2176,Z2176⟩,⟨(R u124 Z3083 124),(R Z6879 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4286 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1557 32),(R Z5140 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2421 47),(R Z6118 u74 74),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3352,(R Z7158 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3615,(R Z7663 u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z4624 u109 109) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5417,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z6472,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3835,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,(R (R Z4791 u78 78) u109 109),Z1211,Z1211⟩,⟨Z2007,(R Z5691 u112 112),Z2007,Z2007⟩,⟨(R u57 Z2927 57),(R Z6673 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4118,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1474,Z4920,Z1474,Z1474⟩,⟨Z2224,(R Z5845 u112 112),Z2224,Z2224⟩,⟨(R u124 Z3099 124),(R Z6970 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z895,(R (R Z4338 u91 91) u109 109),Z895,Z895⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5176 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2575,Z6178,Z2575,Z2575⟩,⟨Z3413,Z7321,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R Z7342 u64 64),(R u1 Z5 1)⟩,⟨Z908,(R Z4350 u91 91),Z908,Z908⟩,⟨(R u32 Z1607 32),(R Z5201 u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2585,Z6202,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z171 68),Z3633,(R Z7677 u64 64),(R u68 Z171 68)⟩,⟨Z1088,(R Z4644 u109 109),Z1088,Z1088⟩,⟨(R u4 Z1837 4),(R (R Z5447 u91 91) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),(R Z6489 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3861,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u120 Z1224 120),(R Z4798 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2022,(R Z5709 u109 109),Z2022,Z2022⟩,⟨(R u121 Z2932 121),(R Z6694 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 Z655 16),Z4134,(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1481,Z4951,Z1481,Z1481⟩,⟨(R Z2237 u111 111),Z5868,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3104 124),(R Z6997 u46 46),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3488,Z7499,(R u65 Z25 65)⟩,⟨Z950,Z4414,Z950,Z950⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6270,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z218 65),Z3692,(R Z7737 u46 46),(R u65 Z218 65)⟩,⟨Z1114,Z4686,Z1114,Z1114⟩,⟨(R u53 Z1881 53),(R (R Z5487 u91 91) u109 109),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2817 53),Z6538,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z462,Z3907,Z462,Z462⟩,⟨Z1299,(R (R Z4819 u78 78) u112 112),Z1299,Z1299⟩,⟨(R u120 Z2062 120),(R Z5737 u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2953 57),Z6770,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u47 (R u16 Z712 16) 47),Z4198,(R u47 (R u16 Z712 16) 47),(R u47 (R u16 Z712 16) 47)⟩,⟨Z1508,(R Z5022 u112 112),Z1508,Z1508⟩,⟨(R Z2290 u112 112),Z6006,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3200,(R Z7062 u74 74),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3536,(R Z7577 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R Z4526 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1755,Z5312,Z1755,Z1755⟩,⟨(R u120 Z2704 120),Z6378,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z289,Z3741,(R Z7796 u64 64),Z289⟩,⟨Z1135,(R Z4740 u78 78),Z1135,Z1135⟩,⟨Z1952,(R Z5544 u112 112),Z1952,Z1952⟩,⟨(R u120 Z2890 120),(R Z6588 u46 46),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4022 u78 78) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1339 u74 74),(R Z4858 u78 78),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2136,(R (R Z5789 u109 109) u112 112),Z2136,Z2136⟩,⟨(R u57 Z3011 57),(R Z6852 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4254 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1544,Z5074,Z1544,Z1544⟩,⟨(R u47 Z2409 47),Z6070,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7123 u74 74),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3579,(R Z7639 u46 46),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z4588,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1803,Z5388,Z1803,Z1803⟩,⟨(R u117 Z2737 117),Z6430,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3794,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,(R Z4766 u78 78),Z1177,Z1177⟩,⟨Z1973,(R Z5655 u109 109),Z1973,Z1973⟩,⟨(R u120 Z2907 120),Z6646,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z603,(R Z4062 u91 91),Z603,Z603⟩,⟨(R Z1418 u60 60),(R (R Z4883 u78 78) u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2188 u74 74),(R (R Z5821 u109 109) u112 112),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u124 Z3088 124),Z6907,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z859,Z4296,Z859,Z859⟩,⟨(R u32 Z1562 32),Z5155,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 (R u16 Z2463 16) 47),(R Z6138 u74 74),(R u47 (R u16 Z2463 16) 47),(R u47 (R u16 Z2463 16) 47)⟩,⟨Z3372,(R (R Z7168 u46 46) u74 74),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,Z7357,(R u1 Z11 1)⟩,⟨Z915,(R Z4366 u91 91),Z915,Z915⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5215 u91 91) u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2608,Z6214,Z2608,Z2608⟩⟩,⟨⟨Z175,Z3642,(R (R Z7684 u46 46) u64 64),Z175⟩,⟨Z1097,(R Z4651 u112 112),Z1097,Z1097⟩,⟨(R u68 Z1853 68),(R Z5463 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2762 53),Z6494,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z4803 u78 78) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2027 u111 111),(R Z5718 u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2936 121),(R Z6710 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z663 16),Z4150,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1496,(R Z4972 u112 112),Z1496,Z1496⟩,⟨(R Z2241 u111 111),Z5962,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7514,(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R Z4486 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1712,Z5284,Z1712,Z1712⟩,⟨Z2662,(R Z6280 u46 46),Z2662,Z2662⟩⟩,⟨⟨Z248,Z3712,(R Z7753 u64 64),Z248⟩,⟨Z1119,Z4692,Z1119,Z1119⟩,⟨(R u117 Z1907 117),(R (R Z5493 u91 91) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),Z6548,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z514,(R Z3982 u78 78),Z514,Z514⟩,⟨Z1310,(R Z4825 u78 78),Z1310,Z1310⟩,⟨(R Z2078 u112 112),(R Z5754 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6805 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z716,Z4218,Z716,Z716⟩,⟨(R u32 Z1512 32),(R Z5030 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6022,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3207,(R Z7085 u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3545,(R Z7587 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4550,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1763,Z5334,Z1763,Z1763⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z6398 u64 64),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨Z306,Z3763,Z7806,Z306⟩,⟨Z1153,(R Z4749 u78 78),Z1153,Z1153⟩,⟨Z1959,(R Z5551 u109 109),Z1959,Z1959⟩,⟨(R u120 Z2894 120),Z6602,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4030 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1349,(R Z4867 u78 78),Z1349,Z1349⟩,⟨(R Z2157 u46 46),(R Z5795 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3015 57),(R Z6859 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z4266,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5094 u91 91) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2413 47),(R Z6086 u46 46),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3327,(R Z7131 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3591,(R Z7648 u46 46),(R u68 Z159 68)⟩,⟨(R u117 Z1053 117),Z4598,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,(R Z5396 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2741 117),(R Z6448 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3803,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1181,(R (R Z4776 u78 78) u109 109),Z1181,Z1181⟩,⟨(R u47 Z1982 47),(R Z5665 u112 112),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2911 120),Z6656,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z620,(R Z4094 u112 112),Z620,Z620⟩,⟨Z1447,(R Z4889 u78 78),Z1447,Z1447⟩,⟨(R u47 Z2195 47),(R Z5827 u109 109),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u124 Z3092 124),Z6923,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z882,Z4312,Z882,Z882⟩,⟨Z1566,Z5163,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6150 u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3382,(R Z7187 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R Z7379 u46 46),(R u1 Z15 1)⟩,⟨Z924,Z4382,Z924,Z924⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5233,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2618,Z6238,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z186 1),Z3651,(R Z7696 u64 64),(R u1 Z186 1)⟩,⟨Z1102,(R Z4666 u112 112),Z1102,Z1102⟩,⟨(R u68 Z1860 68),(R Z5472 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6510,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R Z4807 u78 78) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2032,(R (R Z5725 u109 109) u112 112),Z2032,Z2032⟩,⟨(R u121 Z2940 121),(R Z6732 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4166,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1500,Z5003,Z1500,Z1500⟩,⟨Z2264,Z5981,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7027 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R Z7530 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),Z4506,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1724,(R Z5291 u109 109),Z1724,Z1724⟩,⟨(R (R Z2691 u56 56) u60 60),Z6350,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z264,Z3727,(R Z7759 u46 46),Z264⟩,⟨Z1123,Z4708,Z1123,Z1123⟩,⟨Z1924,(R Z5502 u91 91),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6562,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z526,(R Z3988 u78 78),Z526,Z526⟩,⟨Z1316,(R (R Z4842 u78 78) u112 112),Z1316,Z1316⟩,⟨(R u57 Z2093 57),(R Z5768 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2977 121),(R Z6817 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z743,(R Z4226 u112 112),Z743,Z743⟩,⟨(R u32 Z1516 32),(R Z5036 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6034,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨(R Z3258 u111 111),(R Z7096 u74 74),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3564,Z7599,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4560 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1782,(R Z5365 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z6410,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z322,Z3782,(R (R Z7829 u46 46) u64 64),Z322⟩,⟨Z1160,(R Z4754 u78 78),Z1160,Z1160⟩,⟨Z1964,(R Z5565 u109 109),Z1964,Z1964⟩,⟨(R u120 Z2899 120),(R Z6614 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4046 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1364,(R Z4871 u78 78),Z1364,Z1364⟩,⟨Z2164,(R Z5801 u112 112),Z2164,Z2164⟩,⟨(R u121 Z3036 121),(R Z6873 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),Z4275,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 Z1554 32),Z5109,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u47 Z2417 47),(R Z6100 u64 64),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3339,(R (R Z7141 u46 46) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3596,(R Z7656 u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),Z4618,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),Z5406,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z6460,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3823,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u32 Z1196 32),(R Z4787 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u47 Z1995 47),(R Z5682 u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2920 57),Z6668,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4102,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1470,(R Z4897 u78 78),Z1470,Z1470⟩,⟨Z2217,(R Z5838 u112 112),Z2217,Z2217⟩,⟨(R u124 Z3096 124),Z6960,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z890,(R Z4328 u91 91),Z890,Z890⟩,⟨Z1594,(R Z5171 u109 109),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6166 u64 64) u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3388,(R Z7261 u46 46),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R Z7393 u46 46),(R u65 Z21 65)⟩,⟨Z938,Z4398,Z938,Z938⟩,⟨Z1680,(R Z5261 u112 112),Z1680,Z1680⟩,⟨Z2639,Z6254,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z208 65),Z3677,(R Z7704 u64 64),(R u65 Z208 65)⟩,⟨Z1107,(R Z4671 u112 112),Z1107,Z1107⟩,⟨Z1871,(R Z5480 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2786 117),(R Z6530 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z450,Z3882,Z450,Z450⟩,⟨(R u121 Z1279 121),(R Z4815 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u56 56),(R Z5731 u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2944 121),(R (R Z6744 u46 46) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z708 16),Z4186,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1504 32),(R Z5013 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2276 124),Z5990,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7048 u74 74),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3528,Z7567,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z4518,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,(R Z5297 u112 112),Z1735,Z1735⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6364,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z277,Z3735,(R Z7768 u64 64),Z277⟩,⟨Z1127,(R Z4734 u78 78),Z1127,Z1127⟩,⟨(R Z1945 u46 46),(R Z5534 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),Z6570,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4008 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1335 u74 74),(R Z4850 u78 78),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u121 Z2119 121),Z5774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2981 121),(R Z6838 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z4246,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1520,Z5046,Z1520,Z1520⟩,⟨(R u47 Z2405 47),Z6054,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3263 u111 111),(R Z7108 u74 74),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3570,(R Z7611 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),Z4567,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1790,(R Z5375 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2729 53),Z6418,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z330,Z3787,(R (R Z7839 u46 46) u64 64),Z330⟩,⟨Z1169,(R Z4759 u78 78),Z1169,Z1169⟩,⟨Z1969,(R Z5571 u112 112),Z1969,Z1969⟩,⟨(R u120 Z2903 120),Z6630,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z592 68),Z4052,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1395 32),(R (R Z4877 u78 78) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2184 u74 74),Z5810,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u124 Z3084 124),(R (R Z6880 u46 46) u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4290,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1558 32),(R Z5141 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2423 47),(R Z6122 u74 74),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3353,(R (R Z7159 u46 46) u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3619,(R Z7666 u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z4626 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),(R (R Z5423 u91 91) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z6474,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3837,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 Z1212 120),(R (R Z4792 u78 78) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2009,(R Z5692 u112 112),Z2009,Z2009⟩,⟨(R u57 Z2928 57),(R Z6674 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4120,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1475,(R Z4930 u112 112),Z1475,Z1475⟩,⟨Z2225,(R Z5846 u112 112),Z2225,Z2225⟩,⟨(R u124 Z3100 124),Z6976,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z899,(R (R Z4340 u91 91) u109 109),Z899,Z899⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5177 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2576,Z6182,Z2576,Z2576⟩,⟨Z3415,Z7326,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R Z7349 u46 46),(R u1 Z7 1)⟩,⟨Z911,(R Z4352 u91 91),Z911,Z911⟩,⟨(R u32 (R u16 Z1609 16) 32),Z5207,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2599,Z6206,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z172 68),Z3637,(R Z7678 u46 46),(R u68 Z172 68)⟩,⟨Z1090,(R Z4646 u109 109),Z1090,Z1090⟩,⟨(R u4 Z1838 4),(R Z5453 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),(R Z6490 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨(R Z1229 u96 96),(R (R Z4799 u78 78) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2024 u111 111),(R Z5710 u112 112),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2933 121),(R Z6696 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z657,Z4136,Z657,Z657⟩,⟨Z1485,(R (R Z4958 u91 91) u109 109),Z1485,Z1485⟩,⟨(R Z2238 u111 111),Z5935,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3105,(R Z7000 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7500 u64 64),(R u65 Z26 65)⟩,⟨Z956,Z4416,Z956,Z956⟩,⟨(R u65 Z1700 65),Z5276,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6272,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z219 65),Z3696,(R Z7740 u64 64),(R u65 Z219 65)⟩,⟨Z1116,Z4688,Z1116,Z1116⟩,⟨(R u53 Z1885 53),(R (R Z5488 u91 91) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z6542,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,Z3911,Z464,Z464⟩,⟨Z1300,(R Z4820 u78 78),Z1300,Z1300⟩,⟨(R u120 Z2066 120),Z5742,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2954 57),(R Z6775 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z713 16),Z4206,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1509,Z5023,Z1509,Z1509⟩,⟨(R Z2320 u46 46),Z6010,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3204,(R (R Z7064 u46 46) u74 74),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z7579,Z88⟩,⟨(R u4 Z990 4),(R Z4528 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1760,(R (R Z5320 u91 91) u112 112),Z1760,Z1760⟩,⟨(R u120 Z2705 120),Z6382,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z301,Z3750,(R Z7799 u46 46),Z301⟩,⟨Z1137,(R Z4741 u78 78),Z1137,Z1137⟩,⟨Z1954,Z5545,Z1954,Z1954⟩,⟨(R u120 Z2891 120),Z6594,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4023 u78 78) u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R Z1340 u74 74),(R Z4859 u78 78),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2145,(R Z5790 u109 109),Z2145,Z2145⟩,⟨(R u57 Z3012 57),(R Z6855 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u16 Z760 16),(R Z4256 u91 91),(R u16 Z760 16),(R u16 Z760 16)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5087,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u47 Z2410 47),Z6074,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3317,(R (R Z7124 u46 46) u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3581,Z7641,(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R Z4590 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1808,Z5389,Z1808,Z1808⟩,⟨(R u117 Z2738 117),(R Z6434 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3795,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1178,(R Z4767 u78 78),Z1178,Z1178⟩,⟨Z1974,(R Z5656 u112 112),Z1974,Z1974⟩,⟨(R u120 Z2908 120),(R Z6650 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z609,Z4066,Z609,Z609⟩,⟨(R u124 Z1435 124),(R (R Z4884 u78 78) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2189,(R (R Z5822 u109 109) u112 112),Z2189,Z2189⟩,⟨(R u124 Z3089 124),Z6908,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z864,Z4306,Z864,Z864⟩,⟨(R u32 Z1563 32),Z5156,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u16 Z2472 16),(R Z6142 u74 74),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3373,(R (R (R Z7169 u46 46) u64 64) u74 74),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R Z7358 u46 46),(R u1 Z12 1)⟩,⟨Z916,(R Z4368 u91 91),Z916,Z916⟩,⟨(R u32 Z1617 32),(R Z5217 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2609,(R Z6218 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R u1 Z176 1),Z3644,(R Z7687 u64 64),(R u1 Z176 1)⟩,⟨Z1098,(R Z4652 u112 112),Z1098,Z1098⟩,⟨(R u68 Z1854 68),(R (R Z5465 u91 91) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),Z6498,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z4804 u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2028 u111 111),Z5719,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2937 121),(R Z6712 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z664 16),Z4154,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1497,Z4978,Z1497,Z1497⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7018 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7515,(R u65 Z31 65)⟩,⟨(R Z968 u91 91),(R Z4488 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1718,(R (R Z5285 u109 109) u112 112),Z1718,Z1718⟩,⟨Z2665,Z6286,Z2665,Z2665⟩⟩,⟨⟨Z249,Z3713,Z7754,Z249⟩,⟨Z1120,Z4702,Z1120,Z1120⟩,⟨(R u117 Z1909 117),(R Z5494 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),Z6550,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z515,(R Z3984 u78 78),Z515,Z515⟩,⟨Z1311,(R Z4839 u78 78),Z1311,Z1311⟩,⟨Z2083,(R (R Z5761 u109 109) u112 112),Z2083,Z2083⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6806,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u47 Z723 47),Z4220,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u32 Z1513 32),(R Z5031 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6026 u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3209,(R Z7087 u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3547,(R Z7593 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4552,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1764,Z5338,Z1764,Z1764⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z6400 u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨Z315,Z3775,Z7810,Z315⟩,⟨Z1154,(R Z4750 u78 78),Z1154,Z1154⟩,⟨Z1961,(R Z5552 u112 112),Z1961,Z1961⟩,⟨(R u120 Z2895 120),Z6606,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4032 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,(R (R Z4868 u78 78) u109 109),Z1358,Z1358⟩,⟨(R Z2159 u46 46),(R Z5796 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6862 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z4270,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R Z1551 u78 78),(R (R Z5095 u91 91) u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u47 Z2414 47),(R Z6088 u46 46),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3331,(R Z7132 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3593,(R Z7651 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),Z4602,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,(R Z5398 u112 112),Z1816,Z1816⟩,⟨(R u117 Z2742 117),Z6450,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3806,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,(R (R Z4777 u78 78) u112 112),Z1182,Z1182⟩,⟨Z1984,Z5671,Z1984,Z1984⟩,⟨(R u57 Z2914 57),(R Z6658 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z621,(R Z4096 u112 112),Z621,Z621⟩,⟨Z1450,(R Z4892 u78 78),Z1450,Z1450⟩,⟨(R u47 Z2196 47),(R Z5830 u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 Z3093 124),(R Z6928 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z885,(R Z4314 u91 91),Z885,Z885⟩,⟨Z1568,Z5164,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6154 u46 46) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,(R Z7237 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3456,(R Z7384 u46 46),(R u1 Z17 1)⟩,⟨Z926,(R Z4390 u109 109),Z926,Z926⟩,⟨(R (R u32 Z1628 32) u64 64),Z5234,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2623,Z6242,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3671,Z7699,(R u65 Z202 65)⟩,⟨Z1103,(R Z4668 u112 112),Z1103,Z1103⟩,⟨(R u68 Z1862 68),(R (R Z5474 u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6512,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R (R Z4808 u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2035,(R Z5726 u109 109),Z2035,Z2035⟩,⟨(R u121 Z2941 121),(R Z6734 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z705,Z4170,Z705,Z705⟩,⟨(R u32 Z1501 32),(R Z5004 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2267 u60 60),Z5982,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3158,(R Z7030 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z7538 u64 64),Z35⟩,⟨(R u4 Z976 4),Z4510,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1726,(R Z5292 u112 112),Z1726,Z1726⟩,⟨(R (R Z2692 u56 56) u60 60),Z6354,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨Z270,Z3729,(R Z7762 u64 64),Z270⟩,⟨Z1124,Z4730,Z1124,Z1124⟩,⟨Z1925,(R Z5508 u91 91),Z1925,Z1925⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6564,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z532,(R (R Z3990 u78 78) u91 91),Z532,Z532⟩,⟨Z1319,(R Z4843 u78 78),Z1319,Z1319⟩,⟨(R u57 Z2095 57),(R Z5769 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2978 121),(R Z6825 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z745,(R Z4228 u112 112),Z745,Z745⟩,⟨Z1517,(R Z5037 u112 112),Z1517,Z1517⟩,⟨(R u47 Z2402 47),Z6038,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3259,(R (R Z7103 u46 46) u74 74),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,(R Z7601 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4562 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1787,(R Z5366 u112 112),Z1787,Z1787⟩,⟨(R u53 Z2725 53),Z6412,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z327,Z3783,(R Z7833 u46 46),Z327⟩,⟨Z1161,(R Z4756 u78 78),Z1161,Z1161⟩,⟨Z1965,(R Z5566 u112 112),Z1965,Z1965⟩,⟨(R u120 Z2900 120),Z6622,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4047 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1365,(R Z4874 u78 78),Z1365,Z1365⟩,⟨Z2173,Z5802,Z2173,Z2173⟩,⟨(R u121 Z3037 121),(R Z6874 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4278,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u32 Z1555 32),Z5113,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2418 47),(R Z6106 u74 74),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3341,(R (R Z7151 u64 64) u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3613,(R Z7659 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),Z4620,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z5407,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z6462,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3830,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1205 u56 56),(R Z4789 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2000,(R Z5685 u109 109),Z2000,Z2000⟩,⟨(R u57 Z2921 57),(R Z6670 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4104,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1471,(R Z4903 u78 78),Z1471,Z1471⟩,⟨Z2219,(R Z5841 u112 112),Z2219,Z2219⟩,⟨(R u124 Z3097 124),Z6965,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z891,(R Z4330 u91 91),Z891,Z891⟩,⟨Z1595,(R Z5172 u112 112),Z1595,Z1595⟩,⟨Z2560,(R (R Z6168 u64 64) u74 74),Z2560,Z2560⟩,⟨Z3390,(R Z7283 u46 46),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R (R Z7394 u46 46) u64 64),(R u65 Z22 65)⟩,⟨Z940,Z4400,Z940,Z940⟩,⟨(R u65 Z1689 65),Z5267,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z6258,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z212 65),Z3684,(R Z7708 u46 46),(R u65 Z212 65)⟩,⟨Z1108,(R Z4672 u112 112),Z1108,Z1108⟩,⟨(R u53 Z1874 53),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2787 117),(R Z6532 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z452,Z3883,Z452,Z452⟩,⟨(R u121 Z1280 121),(R Z4816 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u56 56),(R Z5732 u112 112),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2945 121),(R (R Z6747 u64 64) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u47 (R u16 Z709 16) 47),Z4188,(R u47 (R u16 Z709 16) 47),(R u47 (R u16 Z709 16) 47)⟩,⟨Z1505,(R Z5014 u112 112),Z1505,Z1505⟩,⟨(R u124 Z2278 124),Z5994,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7049 u46 46) u74 74),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3530,Z7572,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z4520,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1736,Z5302,Z1736,Z1736⟩,⟨(R u120 Z2698 120),Z6366,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z279 u78 78),Z3737,(R Z7775 u64 64),(R Z279 u78 78)⟩,⟨Z1128,(R Z4735 u78 78),Z1128,Z1128⟩,⟨(R Z1948 u46 46),(R Z5535 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2846 117),Z6578,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4011 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1336,(R (R Z4851 u78 78) u109 109),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z5778,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2982 121),Z6839,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4248,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1531,Z5050,Z1531,Z1531⟩,⟨(R u47 Z2406 47),Z6058,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u124 Z3291 124),(R (R Z7114 u46 46) u74 74),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3574,Z7612,(R u4 Z152 4)⟩,⟨Z1023,Z4570,Z1023,Z1023⟩,⟨Z1796,Z5381,Z1796,Z1796⟩,⟨(R u53 Z2732 53),Z6422,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z332,Z3789,(R (R Z7845 u46 46) u64 64),Z332⟩,⟨Z1172,(R (R Z4760 u78 78) u109 109),Z1172,Z1172⟩,⟨Z1970,Z5575,Z1970,Z1970⟩,⟨(R u120 Z2904 120),Z6632,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z4054,(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1396,(R (R Z4878 u78 78) u109 109),Z1396,Z1396⟩,⟨(R Z2185 u74 74),Z5816,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u124 Z3085 124),(R (R Z6897 u46 46) u74 74),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4291,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1559 32),Z5147,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u47 Z2426 47),(R Z6126 u74 74),(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3355,(R (R Z7162 u64 64) u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3620,(R Z7672 u64 64),(R u68 Z168 68)⟩,⟨Z1076,(R Z4628 u109 109),Z1076,Z1076⟩,⟨(R u4 Z1833 4),(R (R Z5424 u91 91) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z6478 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1215 120),(R Z4793 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2010,Z5693,Z2010,Z2010⟩,⟨(R u57 Z2929 57),Z6682,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4122,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1476,Z4936,Z1476,Z1476⟩,⟨Z2230,(R Z5852 u112 112),Z2230,Z2230⟩,⟨(R u124 Z3101 124),(R Z6978 u46 46),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z901,(R (R Z4342 u91 91) u112 112),Z901,Z901⟩,⟨(R (R Z1602 u91 91) u96 96),Z5181,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2580,Z6190,Z2580,Z2580⟩,⟨Z3417,(R Z7328 u46 46),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,Z7353,(R u1 Z8 1)⟩,⟨Z913,(R Z4362 u91 91),Z913,Z913⟩,⟨(R u32 Z1611 32),(R Z5208 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2602,Z6210,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z173 68),Z3639,(R Z7681 u64 64),(R u68 Z173 68)⟩,⟨Z1093,(R Z4648 u109 109),Z1093,Z1093⟩,⟨(R u68 Z1848 68),(R (R Z5456 u91 91) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),(R Z6491 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z4801 u78 78) u91 91),Z1235,Z1235⟩,⟨(R Z2025 u111 111),Z5716,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2934 121),(R (R Z6698 u46 46) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z658,Z4142,Z658,Z658⟩,⟨Z1487,(R (R Z4959 u91 91) u112 112),Z1487,Z1487⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7003,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7506,(R u65 Z28 65)⟩,⟨(R Z964 u91 91),Z4418,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1703 65),(R Z5277 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6274,Z2660,Z2660⟩⟩,⟨⟨Z225,Z3707,(R Z7744 u46 46),Z225⟩,⟨Z1117,Z4690,Z1117,Z1117⟩,⟨(R u117 Z1900 117),(R (R Z5489 u91 91) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2819 53),Z6544,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z466,(R Z3974 u78 78),Z466,Z466⟩,⟨Z1302,(R Z4821 u78 78),Z1302,Z1302⟩,⟨(R u120 Z2068 120),Z5746,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2955 57),(R Z6778 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u47 (R u16 Z714 16) 47),Z4210,(R u47 (R u16 Z714 16) 47),(R u47 (R u16 Z714 16) 47)⟩,⟨Z1510,Z5028,Z1510,Z1510⟩,⟨Z2391,(R Z6014 u46 46),Z2391,Z2391⟩,⟨Z3205,(R (R Z7067 u64 64) u74 74),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3540,Z7580,(R u4 (R u1 Z89 1) 4)⟩,⟨Z992,Z4530,Z992,Z992⟩,⟨Z1761,(R Z5326 u91 91),Z1761,Z1761⟩,⟨(R u124 Z2706 124),(R Z6386 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z302,Z3756,Z7801,Z302⟩,⟨Z1146,(R (R Z4743 u78 78) u109 109),Z1146,Z1146⟩,⟨Z1955,Z5549,Z1955,Z1955⟩,⟨(R u120 Z2892 120),(R Z6598 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4024 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1343,(R (R Z4860 u78 78) u109 109),Z1343,Z1343⟩,⟨Z2151,(R Z5791 u109 109),Z2151,Z2151⟩,⟨(R u57 Z3013 57),Z6856,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z4258,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R Z1548 u96 96),(R Z5091 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u47 Z2411 47),Z6078,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3319,(R (R Z7127 u64 64) u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3585,(R Z7642 u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),(R Z4594 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1813,(R (R Z5390 u109 109) u112 112),Z1813,Z1813⟩,⟨(R u117 Z2739 117),Z6442,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3799,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R (R Z4769 u78 78) u91 91),Z1179,Z1179⟩,⟨Z1976,Z5662,Z1976,Z1976⟩,⟨(R u120 Z2909 120),(R Z6652 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z615,Z4080,Z615,Z615⟩,⟨(R u124 Z1436 124),(R (R Z4887 u78 78) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u47 Z2190 47),(R Z5823 u109 109),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u124 Z3090 124),(R Z6913 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z875,Z4308,Z875,Z875⟩,⟨Z1564,(R Z5157 u109 109),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6146 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,Z7179,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3443,(R Z7361 u64 64),(R u1 Z13 1)⟩,⟨Z917,Z4374,Z917,Z917⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5221 u91 91),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2611,Z6226,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z180 1),Z3647,(R Z7693 u46 46),(R u1 Z180 1)⟩,⟨Z1100,(R Z4654 u112 112),Z1100,Z1100⟩,⟨(R u68 Z1857 68),(R (R Z5466 u91 91) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6500,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2029 u111 111),Z5723,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2938 121),Z6725,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z666 16),(R Z4158 u109 109),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1498,(R Z4995 u112 112),Z1498,Z1498⟩,⟨Z2243,Z5974,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z7518 u46 46),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),Z4490,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1720,(R Z5287 u109 109),Z1720,Z1720⟩,⟨Z2666,(R Z6290 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z250,Z3725,(R Z7755 u46 46),Z250⟩,⟨Z1121,Z4704,Z1121,Z1121⟩,⟨(R u117 Z1913 117),(R Z5497 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6554 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z517,(R Z3986 u78 78),Z517,Z517⟩,⟨Z1313,(R Z4840 u78 78),Z1313,Z1313⟩,⟨(R u57 Z2086 57),(R Z5766 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6807,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4222 u109 109),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u32 Z1514 32),(R Z5034 u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6028 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3211,(R (R Z7094 u64 64) u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,(R Z7596 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4556,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z6402,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z316,Z3778,(R (R Z7814 u46 46) u64 64),Z316⟩,⟨Z1156,(R Z4752 u78 78),Z1156,Z1156⟩,⟨Z1962,Z5557,Z1962,Z1962⟩,⟨(R u120 Z2896 120),Z6608,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4042 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1361,(R (R Z4869 u78 78) u112 112),Z1361,Z1361⟩,⟨(R Z2161 u46 46),(R Z5797 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6865 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),Z4272,(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5101 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u47 Z2415 47),Z6094,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3333,(R (R Z7133 u46 46) u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3594,Z7654,(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),Z4614,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,(R Z5401 u112 112),Z1817,Z1817⟩,⟨(R u117 Z2743 117),Z6454,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3808,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1184 32),(R Z4783 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u47 Z1985 47),(R Z5673 u112 112),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z2917 57),(R Z6660 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z637,Z4098,Z637,Z637⟩,⟨Z1464,(R Z4893 u78 78),Z1464,Z1464⟩,⟨Z2198,(R Z5831 u109 109),Z2198,Z2198⟩,⟨(R u124 Z3094 124),(R Z6931 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z887,(R Z4322 u91 91),Z887,Z887⟩,⟨Z1571,(R (R Z5165 u109 109) u112 112),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6156 u46 46) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R Z7253 u46 46),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z7387 u64 64),(R u1 Z18 1)⟩,⟨Z928,(R Z4394 u112 112),Z928,Z928⟩,⟨Z1659,Z5257,Z1659,Z1659⟩,⟨Z2634,Z6246,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3674,Z7700,(R u65 Z206 65)⟩,⟨Z1104,(R Z4669 u112 112),Z1104,Z1104⟩,⟨(R u68 Z1863 68),(R Z5476 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),(R Z6518 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3880,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1270 121),(R (R Z4811 u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,(R Z5727 u109 109),Z2052,Z2052⟩,⟨(R u121 Z2942 121),(R Z6738 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z706 16),Z4182,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1502 32),(R Z5005 u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2268 u60 60),Z5983,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7033 u46 46) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3514,(R Z7542 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),Z4512,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R Z5293 u112 112),Z1729,Z1729⟩,⟨(R u120 Z2693 120),Z6358,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3732,(R Z7764 u46 46),(R Z275 u78 78)⟩,⟨Z1125,Z4732,Z1125,Z1125⟩,⟨Z1931,(R Z5525 u112 112),Z1931,Z1931⟩,⟨(R u117 Z2843 117),(R Z6566 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3994 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1325,(R Z4848 u78 78),Z1325,Z1325⟩,⟨(R u121 Z2112 121),(R Z5772 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2979 121),(R Z6828 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z748,Z4230,Z748,Z748⟩,⟨Z1518,(R Z5040 u112 112),Z1518,Z1518⟩,⟨(R u47 Z2403 47),Z6046,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3260 u111 111),(R (R Z7106 u64 64) u74 74),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3568,(R Z7604 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R Z4564 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1788,Z5368,Z1788,Z1788⟩,⟨(R u53 Z2726 53),Z6414,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z328,Z3784,Z7835,Z328⟩,⟨Z1163,(R Z4757 u78 78),Z1163,Z1163⟩,⟨Z1966,(R Z5567 u112 112),Z1966,Z1966⟩,⟨(R u120 Z2901 120),(R Z6626 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4048 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1366,(R Z4875 u78 78),Z1366,Z1366⟩,⟨Z2174,Z5805,Z2174,Z2174⟩,⟨(R u121 Z3039 121),(R Z6877 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z811,(R Z4282 u109 109),Z811,Z811⟩,⟨(R u32 Z1556 32),(R Z5131 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u47 Z2420 47),(R Z6114 u74 74),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3351,(R (R Z7154 u46 46) u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3614,Z7661,(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z4622 u109 109) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z5411,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z6470,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1209,(R Z4790 u78 78),Z1209,Z1209⟩,⟨Z2004,(R Z5688 u112 112),Z2004,Z2004⟩,⟨(R u57 Z2922 57),(R Z6672 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4114,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1472,(R Z4914 u112 112),Z1472,Z1472⟩,⟨Z2223,(R Z5842 u112 112),Z2223,Z2223⟩,⟨(R u124 Z3098 124),(R Z6967 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z892,(R Z4334 u91 91),Z892,Z892⟩,⟨Z1599,(R Z5173 u112 112),Z1599,Z1599⟩,⟨Z2573,Z6170,Z2573,Z2573⟩,⟨Z3412,(R (R Z7289 u46 46) u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,Z7490,(R u65 Z23 65)⟩,⟨Z941,Z4402,Z941,Z941⟩,⟨(R u65 Z1692 65),(R Z5269 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z6262,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z213 65),Z3689,(R Z7728 u46 46),(R u65 Z213 65)⟩,⟨Z1110,Z4674,Z1110,Z1110⟩,⟨(R u53 Z1877 53),(R (R Z5483 u91 91) u109 109),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2788 117),Z6534,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R Z1282 u91 91),(R Z4817 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u120 Z2059 120),(R Z5733 u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2951 57),(R Z6760 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z710 16),Z4190,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1506,Z5020,Z1506,Z1506⟩,⟨(R u124 Z2282 124),Z5998,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3183 u46 46),(R Z7058 u74 74),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3531,(R Z7574 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z4522 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1743,Z5305,Z1743,Z1743⟩,⟨(R u120 Z2699 120),Z6370,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3738,Z7782,(R Z280 u78 78)⟩,⟨Z1129,(R Z4737 u78 78),Z1129,Z1129⟩,⟨(R Z1949 u46 46),Z5541,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2847 117),Z6582,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4018 u78 78) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1337 u74 74),(R (R Z4852 u78 78) u112 112),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u121 Z2125 121),Z5782,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,(R Z6844 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4250,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1533,Z5056,Z1533,Z1533⟩,⟨(R u47 Z2407 47),Z6062,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u120 Z3292 120),(R (R Z7117 u64 64) u74 74),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3575,Z7637,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z4586,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1799,(R Z5382 u109 109),Z1799,Z1799⟩,⟨(R u53 Z2735 53),Z6426,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z333,Z3792,Z333,Z333⟩,⟨Z1175,(R (R Z4761 u78 78) u112 112),Z1175,Z1175⟩,⟨Z1971,Z5579,Z1971,Z1971⟩,⟨(R u120 Z2905 120),Z6634,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,⟨(R u32 Z1399 32),(R (R Z4881 u78 78) u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2186 u74 74),(R (R Z5817 u109 109) u112 112),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u124 Z3086 124),(R (R Z6900 u64 64) u74 74),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4292,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1560 32),(R Z5149 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2459 47),(R Z6130 u74 74),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3357,(R (R Z7163 u46 46) u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3629,(R Z7674 u46 46),(R u68 Z169 68)⟩,⟨Z1082,(R Z4630 u109 109),Z1082,Z1082⟩,⟨(R u4 Z1834 4),(R Z5429 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z6480 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3841,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1218 120),(R Z4794 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2013,Z5697,Z2013,Z2013⟩,⟨(R u121 Z2930 121),(R Z6686 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z653 16),Z4126,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1478,(R Z4945 u112 112),Z1478,Z1478⟩,⟨Z2235,Z5856,Z2235,Z2235⟩,⟨(R u124 Z3102 124),(R Z6981 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z903,(R (R Z4344 u91 91) u112 112),Z903,Z903⟩,⟨(R Z1603 u96 96),Z5186,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2581,Z6194,Z2581,Z2581⟩,⟨Z3420,Z7337,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34907 ok34907)
