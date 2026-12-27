import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s28325 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 837765192095219756) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 1080987063388209236) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 7305631311597431685142) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 981880385338818606) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 8043591159733843034158) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 15234859020) (lf 46734814781461) (lf 46734814781461)) (node (lf 1024123) (lf 101166210285606) (lf 1024123) (lf 1024123))) (node (node (lf 12013756563) (lf 139646433132549) (lf 12013756563) (lf 12013756563)) (node (lf 1515689) (lf 1035945574119817268) (lf 1515689) (lf 1515689)) (node (lf 1761487) (lf 124807321976894) (lf 1761487) (lf 1761487)) (lf 3277079)) (node (node (lf 1279038238836817932) (lf 1135002771930857500) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 8855365009061525962828) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 14765096972) (lf 15638241449) (lf 15638241449)) (lf 3359055))) (node (node (node (lf 1335443) (lf 102263641554972) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 927843783054671916) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 1035951073959657568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367650955440) (lf 91269800181786) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 79174300680324) (lf 1026919677798285319) (lf 79174300680324) (lf 79174300680324)) (node (lf 1482931) (lf 8265069182209072152622) (lf 1482931) (lf 1482931)) (node (lf 12691792317210304249880) (lf 1044959918052671508) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 139104127525053) (lf 127555160834096) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237015) (lf 1026940570734198874) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 7600977394952135344186) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101206689) (lf 120960238510160) (lf 15101206689) (lf 15101206689)) (lf 3424547)) (node (node (lf 1564827) (lf 1144016568389681180) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 8265123241897275113548) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 108861181181966) (lf 1941731) (lf 1941731)) (lf 3440987))) (node (node (node (lf 581639) (lf 126450682527751) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 1035941170838618156) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843434573) (lf 8486529214475047567450) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 6789194540624220913696) (lf 2007251) (lf 2007251))) (node (node (lf 1140973581) (lf 1135009369605242938) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 1144031964774252590) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853203) (lf 124807187529760) (lf 14832853203) (lf 14832853203)) (node (lf 3252619) (lf 14497054808) (lf 3252619) (lf 3252619))) (node (node (lf 3825475609) (lf 1144039658604183652) (lf 3825475609) (lf 3825475609)) (node (lf 8523341871) (lf 981886979388637242) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 846758103201513484) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375413)) (node (node (lf 11208532131) (lf 119852807913500) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1026938376609890382) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 846764700808249364) (lf 7584194605) (lf 7584194605)) (lf 3539301))) (node (node (node (lf 1187973) (lf 123154228576300) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 1008926169741606956) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353737) (lf 9372026979807314968678) (lf 132506252353737) (lf 132506252353737)) (node (lf 2072821) (lf 108862389141536) (lf 2072821) (lf 2072821))) (node (node (lf 14026940557) (lf 117661569236997) (lf 14026940557) (lf 14026940557)) (node (lf 12819308711) (lf 918833285667848244) (lf 12819308711) (lf 12819308711)) (node (lf 15101288663) (lf 15235055652) (lf 15101288663) (lf 15101288663)) (node (lf 3260685) (lf 14765719640) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707979) (lf 119852807585820) (lf 50031738707979) (lf 50031738707979)) (node (lf 175926021652528) (lf 8486511182484352008250) (lf 175926021652528) (lf 175926021652528)) (node (lf 131407143297191) (lf 846773496364531724) (lf 131407143297191) (lf 131407143297191)) (lf 3473729)) (node (node (lf 10846892702916925472774) (lf 1135026961187029020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13893214411) (lf 9372026966613175435342) (lf 13893214411) (lf 13893214411)) (node (lf 8523751535) (lf 101165002326036) (lf 8523751535) (lf 8523751535)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 1008901980485435436) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 1080990361923141716) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 101165136543766) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403045515) (lf 1080959577006932014) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 7600896323561772761134) (lf 7583703057) (lf 7583703057)) (node (lf 102762974708232082422267924) (lf 1022425976594284558) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2072827) (lf 936852088397889584) (lf 2072827) (lf 2072827))) (node (node (lf 46732801122323) (lf 119861129814106) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 8855419039062914973748) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 15235514556) (lf 1843297) (lf 1843297)) (lf 3244315)) (node (node (lf 1319067) (lf 98961684070428) (lf 1319067) (lf 1319067)) (node (lf 125907840344261) (lf 1008918473160163404) (lf 125907840344261) (lf 125907840344261)) (node (lf 909421) (lf 84671925010446) (lf 909421) (lf 909421)) (lf 3244369))) (node (node (node (lf 1089541) (lf 113258757996572) (lf 1089541) (lf 1089541)) (node (lf 3959808043) (lf 1035930175722176556) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1035953272982913124) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 120958896783386) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 1080962874132037639) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 9371873826633658515502) (lf 1532083) (lf 1532083)) (node (lf 15101272279) (lf 1022407285433204758) (lf 15101272279) (lf 15101272279)) (node (lf 1139548160517701820) (lf 114361557975096) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 152833659912198) (lf 1135026961791287386) (lf 152833659912198) (lf 152833659912198)) (node (lf 9224218816401005428890) (lf 8265060181606887161914) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622460577) (lf 13959651408) (lf 123709622460577) (lf 123709622460577)) (lf 3227943)) (node (node (lf 1564815) (lf 981896874993221660) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093574) (lf 8412724216084984234060) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 127552879132686) (lf 1958115) (lf 1958115)) (lf 3318163))) (node (node (node (lf 1630343) (lf 138547391594524) (lf 1630343) (lf 1630343)) (node (lf 34637904994347) (lf 123151745450028) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843418129) (lf 9371981937213971415130) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 7674638256163890004000) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 112159112200268) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 9298167915131978907694) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569883) (lf 1022435873407041568) (lf 14698569883) (lf 14698569883)) (node (lf 3514795) (lf 114361960628286) (lf 3514795) (lf 3514795))) (node (node (lf 12416393367) (lf 1080990361923141639) (lf 12416393367) (lf 12416393367)) (node (lf 1564859) (lf 981902378993926202) (lf 1564859) (lf 1564859)) (node (lf 9003074085041039229124) (lf 82472767504396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178809)) (node (node (lf 1351717) (lf 131948912214044) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1144031966921736270) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 6493992585651732906004) (lf 8389501005) (lf 8389501005)) (lf 3457383))) (node (node (node (lf 1253521) (lf 138547391594540) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 1026943867054456876) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855378520966094717072) (lf 1022399588180606988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549813) (lf 127554087092256) (lf 16980549813) (lf 16980549813))) (node (node (lf 7674638256168252850316) (lf 1026933973664432206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12013854871) (lf 963883582035181620) (lf 12013854871) (lf 12013854871)) (node (lf 17114603735) (lf 1044959919260631078) (lf 17114603735) (lf 17114603735)) (lf 3211535)) (node (node (lf 12550627475) (lf 139646432804892) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 8855464078357723643962) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 96766418878476) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3195205)) (node (node (lf 15503532199) (lf 1080987063388209180) (lf 15503532199) (lf 15503532199)) (node (lf 13893198019) (lf 126458199326804) (lf 13893198019) (lf 13893198019)) (node (lf 7449927759) (lf 1044938477575929876) (lf 7449927759) (lf 7449927759)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 927840484519739436) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 1144052852273938516) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225344864161882050265136) (lf 108861718052886) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1155085) (lf 918833288956182580) (lf 1155085) (lf 1155085)) (node (lf 131953275027624) (lf 8264979110216524578862) (lf 131953275027624) (lf 131953275027624)) (node (lf 14564384967) (lf 15234875406) (lf 14564384967) (lf 14564384967)) (node (lf 2072701) (lf 990899681972748336) (lf 2072701) (lf 2072701))) (node (node (lf 83418980732527781374738436) (lf 126458199580774) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957843482) (lf 9298167918430513791028) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 193520556703776) (lf 2056380) (lf 193520556703776) (lf 193520556703776)) (lf 3473693)) (node (node (lf 12819112079) (lf 927843783054671900) (lf 12819112079) (lf 12819112079)) (node (lf 1026932878649892996) (lf 1135019264605585484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909411) (lf 91268994875406) (lf 909411) (lf 909411)) (lf 3490133))) (node (node (node (lf 565253) (lf 9060384796) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 1008918473160097836) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 1080990368768327782) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 108861986488346) (lf 974947) (lf 974947))) (node (node (lf 81605370723237347941498886) (lf 1144013270459334708) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 1035923578652622894) (lf 12550824083) (lf 12550824083)) (node (lf 15101272217) (lf 15234940950) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529086) (lf 12752224318) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253401) (lf 1080987064797626464) (lf 1253401) (lf 1253401)) (node (lf 138551150198964) (lf 927843783457488954) (lf 138551150198964) (lf 138551150198964)) (node (lf 811043) (lf 2056412) (lf 811043) (lf 811043)) (lf 3391789)) (node (node (lf 6509830169) (lf 1144026463994478620) (lf 6509830169) (lf 6509830169)) (node (lf 5973286983) (lf 9372081008709192351820) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 5903651739295679725588) (lf 1859755) (lf 1859755)) (lf 3473761))) (node (node (node (lf 598033) (lf 95666437472300) (lf 598033) (lf 598033)) (node (lf 34637770743823) (lf 139646433132588) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573325) (lf 8855473106447699329120) (lf 123709085573325) (lf 123709085573325)) (node (lf 1126034062429536434) (lf 120958896832544) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 5436088337) (lf 981896877879017548) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759972) (lf 9298194936729743179822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766861) (lf 1022408385884373028) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211529) (lf 114362363281476) (lf 3211529) (lf 3211529))) (node (node (lf 14563877013) (lf 1144046255673950320) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 1080981570796257338) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 84671790792716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)) (node (node (lf 125906229436579) (lf 123159664394268) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 8486511193479468286030) (lf 15638077641) (lf 15638077641)) (node (lf 16980517101) (lf 90169885884436) (lf 16980517101) (lf 16980517101)) (lf 3457387))) (node (node (node (lf 1646745) (lf 810743599498428462) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651750) (lf 1080989262411497516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1022408384273760268) (lf 1728595) (lf 1728595)) (node (lf 16443580601) (lf 104464611000356) (lf 16443580601) (lf 16443580601))) (node (node (lf 1812127763) (lf 14362386516) (lf 1812127763) (lf 1812127763)) (node (lf 101167016493206) (lf 9371873829932193398836) (lf 101167016493206) (lf 101167016493206)) (node (lf 2089185) (lf 1022431476434206768) (lf 2089185) (lf 2089185)) (lf 3178773)) (node (node (lf 14698373275) (lf 927837185984806940) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 9298194943326812946490) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 12617613324) (lf 62129454227497) (lf 62129454227497)) (lf 3260743)) (node (node (lf 15503581351) (lf 1080989262411497500) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1008926169741606996) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 107762072190996) (lf 7449731119) (lf 7449731119)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 95666437472284) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 1026919677798285356) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 1080983771698561114) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587536) (lf 6493974574551758274586) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 80999653353768227677749252) (lf 117659824857140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131953274978448) (lf 918829987132964910) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134423) (lf 1022407285298987028) (lf 14430134423) (lf 14430134423)) (node (lf 208915598884972) (lf 114361021104176) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 83572884127876) (lf 139652339056645) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559979) (lf 8855473082258443518004) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305041) (lf 124809335324742) (lf 15101305041) (lf 15101305041)) (lf 3211553)) (node (node (lf 12819062935) (lf 1008908577555300380) (lf 12819062935) (lf 12819062935)) (node (lf 12027736542807803314182) (lf 1035945575730430028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811051) (lf 120958896685070) (lf 811051) (lf 811051)) (lf 3277145))) (node (node (node (lf 1613957) (lf 123154362794012) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 113255335444524) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 1144046261109768304) (lf 13893165199) (lf 13893165199)) (node (lf 811059) (lf 6493992592248802672672) (lf 811059) (lf 811059))) (node (node (lf 113811198697611) (lf 117660227510330) (lf 113811198697611) (lf 113811198697611)) (node (lf 11363716797751741530148) (lf 1008923975952891950) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1558312547387064346) (lf 15234973722) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 140204511707326) (lf 13289095238) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 5972893719) (lf 1035953267547095140) (lf 5972893719) (lf 5972893719)) (node (lf 16912982196) (lf 8486430117691059191866) (lf 16912982196) (lf 16912982196)) (node (lf 1859747) (lf 78074720927756) (lf 1859747) (lf 1859747)) (lf 3522861)) (node (node (lf 123156108083344) (lf 1035941170838618140) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047028805) (lf 1080977167783460942) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 84672327663636) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 1187975) (lf 113258623778860) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 126458199326764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353743) (lf 9372081019704308629600) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566517) (lf 7305793446681575456800) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456911) (lf 1144026463994478597) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 8264979113515059462196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138553499295962) (lf 1022425978070679588) (lf 138553499295962) (lf 138553499295962)) (node (lf 3326217) (lf 14765572166) (lf 3326217) (lf 3326217))) (node (node (lf 7969822190145161576596) (lf 112155286667292) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228325425) (lf 8486484160886587736122) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798918) (lf 990879888347234316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309887)) (node (node (lf 8412526037914533249156) (lf 138552827412508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 9371972923417646891086) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 7010555462912068419604) (lf 16980484301) (lf 16980484301)) (lf 3375473))) (node (node (node (lf 1006739467) (lf 927837189810274350) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 1144040757645852716) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1022425976460066828) (lf 14430134419) (lf 14430134419)) (node (lf 16376463544) (lf 114360215797796) (lf 16376463544) (lf 16376463544))) (node (node (lf 14161191059) (lf 125353251864660) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 1026919677798547508) (lf 3825639465) (lf 3825639465)) (node (lf 17114554575) (lf 15235153968) (lf 17114554575) (lf 17114554575)) (lf 3326229)) (node (node (lf 15944730714125) (lf 1008901980485435420) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 927853679062138956) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 108861046964236) (lf 16175145191) (lf 16175145191)) (lf 3391821)) (node (node (lf 3288670247) (lf 1135039055815114780) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 1135026961187029076) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194287) (lf 14765162516) (lf 16175194287) (lf 16175194287)) (lf 3391869))))) (node (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 95663149137964) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849541) (lf 1135030259721961556) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040714415) (lf 87970996813846) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 1008901983103090734) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 8486313017503677579310) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 1022399588314824718) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 12617826342) (lf 1040507) (lf 1040507))) (node (node (lf 14161240211) (lf 139646903238740) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 1080981570393604148) (lf 1515673) (lf 1515673)) (node (lf 2089175) (lf 124807724630084) (lf 2089175) (lf 2089175)) (lf 3293463)) (node (node (lf 10805797015) (lf 1144009971319816220) (lf 10805797015) (lf 10805797015)) (node (lf 97926090784102505085681668) (lf 9371873843126332932172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145161) (lf 127552744914956) (lf 16175145161) (lf 16175145161)) (lf 3408207))) (node (node (node (lf 1597587) (lf 112159112134684) (lf 1597587) (lf 1597587)) (node (lf 3020251171) (lf 117660226895916) (lf 3020251171) (lf 3020251171)) (node (lf 8707854109071898083468) (lf 1080987070233444448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085497268139327664) (lf 96767358402586) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 918813498284261508) (lf 1035926879268028468) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 8486430111093989425198) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205720621080) (lf 15234924564) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1139548161054703836) (lf 120958897029176) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1252013892092182534) (lf 1026940570868416602) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9224227824150620029098) (lf 918836584202731578) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890961617) (lf 124809335406672) (lf 123709890961617) (lf 123709890961617)) (lf 3227941)) (node (node (lf 12819030159) (lf 927853678659469340) (lf 12819030159) (lf 12819030159)) (node (lf 7896134315035445444742) (lf 8412697194487219961932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056429) (lf 114358739402766) (lf 2056429) (lf 2056429)) (lf 3473755))) (node (node (node (lf 1171591) (lf 126452897726492) (lf 1171591) (lf 1171591)) (node (lf 11068532857727317475340) (lf 1144027563506122796) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412361) (lf 8855464095949909688410) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 846773497706709024) (lf 2007219) (lf 2007219))) (node (node (lf 2214731791) (lf 1144016568860000314) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995749) (lf 8855419035764380090414) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832853195) (lf 1022424878290599968) (lf 14832853195) (lf 14832853195)) (node (lf 3326211) (lf 1802428) (lf 3326211) (lf 3326211))) (node (node (lf 5972959257) (lf 1144039658738401380) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 1008908577555513402) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 7231790286609372577804) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424565)) (node (node (lf 11476967587) (lf 123151745450012) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 1035945575864647758) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 7010483405318030360596) (lf 8389501029) (lf 8389501029)) (lf 3359079))) (node (node (node (lf 1253509) (lf 125353251864620) (lf 1253509) (lf 1253509)) (node (lf 105015240155303) (lf 1026940568519524396) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353681) (lf 9372081028500401651824) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007269) (lf 990906277968871456) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 117661569236999) (lf 11879587985) (lf 11879587985)) (node (lf 12819308695) (lf 963882482523537460) (lf 12819308695) (lf 12819308695)) (node (lf 17114603739) (lf 1022424878693253158) (lf 17114603739) (lf 17114603739)) (node (lf 3293453) (lf 15571058792) (lf 3293453) (lf 3293453))) (node (node (lf 10404224881745549475850) (lf 125351036813340) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 175926021652512) (lf 8855446063959214129210) (lf 175926021652512) (lf 175926021652512)) (node (lf 1071984270166999238) (lf 7231916387398939181068) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3506497)) (node (node (lf 88859811084653856798556166) (lf 1144034160575987740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 119861129461844) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 855787293226024980) (lf 7584211023) (lf 7584211023)) (lf 3506545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1026916379263352876) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 1135033558256894036) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 120958896750614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476885643) (lf 1135002772535476270) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 837765193840148526) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308434414017740820) (lf 936826794463068174) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089211) (lf 12617908272) (lf 2089211) (lf 2089211))) (node (node (lf 46732801155093) (lf 119861129461767) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 9371927873127721943092) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287299617) (lf 16846127292) (lf 53332287299617) (lf 53332287299617)) (lf 3375389)) (node (node (lf 10805764239) (lf 117659824193564) (lf 10805764239) (lf 10805764239)) (node (lf 918844288368394372) (lf 1026932871938080844) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893027) (lf 6493974567954688507918) (lf 893027) (lf 893027)) (lf 3342673))) (node (node (node (lf 106501) (lf 5637373957) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 1080966172666970156) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551622) (lf 1080989269256700004) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 12617728026) (lf 958547) (lf 958547))) (node (node (lf 43433863553039) (lf 1135006071070359604) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466531) (lf 117659421802542) (lf 1466531) (lf 1466531)) (node (lf 14564384969) (lf 1022408384944848918) (lf 14564384969) (lf 14564384969)) (node (lf 9335178535360133824700) (lf 14765457464) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1253527) (lf 1144034161046044762) (lf 1253527) (lf 1253527)) (node (lf 9224227823600260169882) (lf 8412634134196832010298) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013430876934635680) (lf 124809335472216) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260711)) (node (node (lf 855771900466610318) (lf 1008918473160097820) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1646665) (lf 9298167931624653324364) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 5903633724897170210836) (lf 1958091) (lf 1958091)) (lf 3375457))) (node (node (node (lf 139271) (lf 138547525812252) (lf 139271) (lf 139271)) (node (lf 34637904994343) (lf 125351037141036) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 9298239996915272777818) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 96767761055776) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 112155823800327) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025301) (lf 9371954891426951331886) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224362949183415074970) (lf 124809335013408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 14765506622) (lf 3547567) (lf 3547567))) (node (node (lf 14563877015) (lf 1080990363466727526) (lf 14563877015) (lf 14563877015)) (node (lf 17114325179) (lf 1008923976758198330) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 6493947545257412608012) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309881)) (node (node (lf 55528894308389) (lf 138546787287068) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 8855419053356566134862) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 846766899831537684) (lf 8389500973) (lf 8389500973)) (lf 3309929))) (node (node (node (lf 1384593) (lf 139646903238700) (lf 1384593) (lf 1384593)) (node (lf 131404458762415) (lf 1080987063388209196) (lf 131404458762415) (lf 131404458762415)) (node (lf 8855446076609906966672) (lf 1022401787203895308) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443547829) (lf 846773497975144484) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 1080977169192976462) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 8043708256622689763380) (lf 12819161239) (lf 12819161239)) (node (lf 1843415) (lf 15235072038) (lf 1843415) (lf 1843415)) (lf 3244303)) (node (node (lf 14698111123) (lf 810743593928343580) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 9298185936127558189114) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 101164465455116) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 11745419427) (lf 1135030259721961500) (lf 11745419427) (lf 11745419427)) (node (lf 13893197963) (lf 131955757547604) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 12617678868) (lf 7449927727) (lf 7449927727)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 95666437472263) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 117659824193580) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 1008926177660502106) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510795824) (lf 114359276273686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 24740957888523) (lf 927840488210939956) (lf 24740957888523) (lf 24740957888523)) (node (lf 1080961229026295952) (lf 8855274920576303972398) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384919) (lf 16845488142) (lf 14564384919) (lf 14564384919)) (node (lf 1711436586065756268) (lf 107763951239216) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83418980840614172431630340) (lf 126458199597158) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104749883086422042) (lf 9371954894725486215220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401054597152) (lf 15235268670) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490077)) (node (node (lf 1319055) (lf 102260219002908) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1144026463994544204) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 7674638246268285353998) (lf 909387) (lf 909387)) (lf 3178841))) (node (node (node (lf 1155205) (lf 14361526279) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 1026932871938015276) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 1135033564296872038) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 114359544709146) (lf 974931) (lf 974931))) (node (node (lf 11745239183) (lf 918836587491065914) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 1080959575597416494) (lf 1482805) (lf 1482805)) (node (lf 1008925627905540248) (lf 1022405086678351898) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141374) (lf 120959433932868) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1677910037) (lf 1135030260326170720) (lf 1677910037) (lf 1677910037)) (node (lf 138551150198964) (lf 963883582437834810) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 15571116136) (lf 1876195) (lf 1876195)) (lf 3440941)) (node (node (lf 10625756950164750401552) (lf 113255335444508) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028807) (lf 117661569286222) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 6493947549655459119124) (lf 2056395) (lf 2056395)) (lf 3490145))) (node (node (node (lf 598057) (lf 98964972404780) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 119861129461804) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595533) (lf 9371981940512506298464) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007157) (lf 12617777184) (lf 2007157) (lf 2007157))) (node (node (lf 5436219409) (lf 1026932874152804428) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 9298239972726016966702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218701) (lf 1022413883442593828) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 14765555780) (lf 3227913) (lf 3227913))) (node (node (lf 12416458905) (lf 1144052852743716988) (lf 12416458905) (lf 12416458905)) (node (lf 1564847) (lf 1135024766324801594) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 6493974566855176880140) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 125906229469349) (lf 125358687682588) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638143177) (lf 8855446074954330406990) (lf 15638143177) (lf 15638143177)) (node (lf 16175177933) (lf 91269397528596) (lf 16175177933) (lf 16175177933)) (lf 3506539))) (node (node (node (lf 1646761) (lf 837765197128482862) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1135032458745249836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107603027) (lf 1022413881831981068) (lf 6107603027) (lf 6107603027)) (node (lf 16443449529) (lf 990899681167441956) (lf 16443449529) (lf 16443449529))) (node (node (lf 10134659219) (lf 119852807913477) (lf 10134659219) (lf 10134659219)) (node (lf 104465954029718) (lf 117659824455732) (lf 104465954029718) (lf 104465954029718)) (node (lf 14698602703) (lf 120958091026480) (lf 14698602703) (lf 14698602703)) (lf 3195157)) (node (node (lf 981886983751221386) (lf 95663149137948) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 9371981919621785370682) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960348811304) (lf 990896381021896716) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3293511)) (node (node (lf 8486285992611741450374) (lf 1144039658134208540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 1026940568519524436) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 108861583835156) (lf 16175194343) (lf 16175194343)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 95666571690012) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 1035926877187244076) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 1135026967227105370) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919587504) (lf 846764701210902554) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81000833945388945089052676) (lf 981883683739484212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 963882482120884270) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 124807187431444) (lf 14430036119) (lf 14430036119)) (node (lf 1711436586065756268) (lf 990910677089189936) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 810731505810817156) (lf 139652339114110) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 9371981916323250487348) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304993) (lf 1044959921408114758) (lf 15101304993) (lf 15101304993)) (lf 3244321)) (node (node (lf 1269911) (lf 1026922976333217820) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 1080981572004216908) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 12617629710) (lf 614443) (lf 614443)) (lf 3342681))) (node (node (node (lf 122887) (lf 125353251864604) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 117661569237036) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781587041621250719886) (lf 1144052858179534972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 679987) (lf 6789140497428692369440) (lf 679987) (lf 679987))) (node (node (lf 13892968591) (lf 117660227526714) (lf 13892968591) (lf 13892968591)) (node (lf 11363716797751741530132) (lf 1035945573717164078) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1558312547386998810) (lf 1022407286104293408) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3162371) (lf 120960239239248) (lf 3162371) (lf 3162371))) (node (node (lf 2214797333) (lf 1035953267681312868) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 5903624713299868942348) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 1335331) (lf 1080977167783411740) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 1144027563506171982) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 6051252713483388846100) (lf 7584194661) (lf 7584194661)) (lf 3424613))) (node (node (node (lf 1253511) (lf 8926167084) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122137102) (lf 131955757547564) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178579145) (lf 9371981942711529554020) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852564565) (lf 7674728328156437577760) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940559) (lf 1144026464464650316) (lf 14026940559) (lf 14026940559)) (node (lf 12819308723) (lf 8486340042399976734772) (lf 12819308723) (lf 12819308723)) (node (lf 1135030266232520908) (lf 1022431475628900388) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178765) (lf 127556637229126) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 113254932512796) (lf 1269787) (lf 1269787)) (node (lf 4228325409) (lf 8855419042361449857082) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563847118798886) (lf 87970325725196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935)) (node (node (lf 1026919682161262724) (lf 139652339056668) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107553867) (lf 9298194954321929224270) (lf 6107553867) (lf 6107553867)) (node (lf 1135039063399366860) (lf 990888684977258516) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3408241))) (node (node (node (lf 1812045835) (lf 95666437783598) (lf 1812045835) (lf 1812045835)) (node (lf 3288719405) (lf 1144046255204073516) (lf 3288719405) (lf 3288719405)) (node (lf 14698569923) (lf 1022431474018287628) (lf 14698569923) (lf 14698569923)) (node (lf 16376332472) (lf 118758262374436) (lf 16376332472) (lf 16376332472))) (node (node (lf 10403111059) (lf 126452763508820) (lf 10403111059) (lf 10403111059)) (node (lf 3825639449) (lf 1144013269855010868) (lf 3825639449) (lf 3825639449)) (node (lf 1794255) (lf 16845766704) (lf 1794255) (lf 1794255)) (lf 3162391)) (node (node (lf 18143888187405) (lf 1026916379263352860) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 963883583645794380) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404841) (lf 990906276626694156) (lf 132506789404841) (lf 132506789404841)) (lf 3440973)) (node (node (lf 3825541159) (lf 1144046255204073500) (lf 3825541159) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 1144034160575987796) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718439) (lf 127553281785876) (lf 17114718439) (lf 17114718439)) (lf 3416479))))) (node (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 117659421491244) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 1144037459110920276) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762097385646) (lf 90170020102166) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11476770955) (lf 1026916381478387758) (lf 11476770955) (lf 11476770955)) (node (lf 7583703085) (lf 8855247898978539700270) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623812) (lf 1022405085873045518) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007707) (lf 101166881374256) (lf 1007707) (lf 1007707))) (node (node (lf 7748434236364146507923) (lf 139646433132551) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 1135024765922148404) (lf 12416622761) (lf 12416622761)) (node (lf 2089167) (lf 124808529936464) (lf 2089167) (lf 2089167)) (lf 3326231)) (node (node (lf 10805797007) (lf 837768490630152220) (lf 10805797007) (lf 10805797007)) (node (lf 97926681079912863791333380) (lf 117661435068492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145129) (lf 81373390077966) (lf 16175145129) (lf 16175145129)) (lf 3457359))) (node (node (node (lf 1597603) (lf 112159246352412) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 1008908577555300396) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 1135030265761988704) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 101165404979226) (lf 974965) (lf 974965))) (node (node (lf 112159649513604) (lf 1035926877187244039) (lf 112159649513604) (lf 112159649513604)) (node (lf 12148170915) (lf 8855364992568851546158) (lf 12148170915) (lf 12148170915)) (node (lf 1549291054346862616) (lf 1022401787874983958) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 1139548161054703804) (lf 12617973816) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1252013892092182534) (lf 1035947769988956250) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9224227824150620029082) (lf 963882482926190650) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890961569) (lf 13959454800) (lf 123709890961569) (lf 123709890961569)) (lf 3162407)) (node (node (lf 1237135) (lf 112155823800348) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 8855419052257054507084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 118756785979406) (lf 1941707) (lf 1941707)) (lf 3490139))) (node (node (node (lf 1237127) (lf 131950321729564) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786243596) (lf 14361985068) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62128917192783) (lf 9371972930014716657754) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 7231916398394055458848) (lf 2056419) (lf 2056419))) (node (node (lf 3288473615) (lf 1144016568994218042) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447589) (lf 9371927869829187059758) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 1022425977802244128) (lf 14832853147) (lf 14832853147)) (node (lf 3416479) (lf 15570796648) (lf 3416479) (lf 3416479))) (node (node (lf 10268893333) (lf 1080990361923141637) (lf 10268893333) (lf 10268893333)) (node (lf 1432213954964701230) (lf 1035930175722389562) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 130307766132901) (lf 990873291277369356) (lf 130307766132901) (lf 130307766132901)) (lf 3473717)) (node (node (lf 12013838499) (lf 125351037141020) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1080981572138434638) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 990879888884105236) (lf 7315693645) (lf 7315693645)) (lf 3408231))) (node (node (node (lf 1384581) (lf 126452763508780) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 1080983764853276716) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609906966728) (lf 1022395190134030348) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007221) (lf 114359947362336) (lf 2007221) (lf 2007221))) (node (node (lf 14027071633) (lf 117661569704014) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 8043699249423435006004) (lf 12416508055) (lf 12416508055)) (node (lf 1843419) (lf 1022425978204897318) (lf 1843419) (lf 1843419)) (lf 3326221)) (node (node (lf 10404368996933625331722) (lf 126450682658844) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 175926021586976) (lf 9298167921729048674362) (lf 175926021586976) (lf 175926021586976)) (node (lf 1071984270166999206) (lf 7305703363693911605260) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3522881)) (node (node (lf 10847144904496058220550) (lf 1026943867054456860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698520779) (lf 123159664394324) (lf 14698520779) (lf 14698520779)) (node (lf 7584210991) (lf 936852086518841364) (lf 7584210991) (lf 7584210991)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 1035923578652311596) (lf 11879653543) (lf 11879653543)) (node (lf 130306960662733) (lf 1144040757645852756) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510992464) (lf 12617695254) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624369291) (lf 1144009971790233646) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849681) (lf 963872586516086830) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384979) (lf 1022431474152505358) (lf 14564384979) (lf 14564384979)) (node (lf 2056411) (lf 104465416306736) (lf 2056411) (lf 2056411))) (node (node (lf 46732801187861) (lf 119861129830490) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 8412724202890844700724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556769360) (lf 1540195) (lf 193520556769360) (lf 193520556769360)) (lf 3391773)) (node (node (lf 12819112087) (lf 1008905279020367900) (lf 12819112087) (lf 12819112087)) (node (lf 8412634141899923931268) (lf 1035940071327039564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 87970459942926) (lf 893003) (lf 893003)) (lf 3375445))) (node (node (node (lf 172037) (lf 8926167068) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 112155823800364) (lf 12550791339) (lf 12550791339)) (node (lf 12322920481182758551566) (lf 1135032464785244260) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958515) (lf 990896381961420826) (lf 958515) (lf 958515))) (node (node (lf 9961448974183116652550) (lf 1144013270325116980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466515) (lf 981880382318870574) (lf 1466515) (lf 1466515)) (node (lf 14564384921) (lf 1022425977131155478) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 127555697705016) (lf 2089087) (lf 2089087))) (node (node (lf 1237139) (lf 1144034161180262490) (lf 1237139) (lf 1237139)) (node (lf 139100906021045) (lf 8855355991966666555450) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 15235481688) (lf 827491) (lf 827491)) (lf 3309863)) (node (node (lf 1318945) (lf 1026932871938015260) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 9371954907919625748556) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 6789077440436839301140) (lf 1958059) (lf 1958059)) (lf 3408225))) (node (node (node (lf 204817) (lf 139646903238684) (lf 204817) (lf 204817)) (node (lf 26941189316623) (lf 126450682986540) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 9372026973210245202010) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 101165807632416) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 117661435469900) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 9371972905825460846638) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709890977997) (lf 1044959918857977888) (lf 123709890977997) (lf 123709890977997)) (node (lf 3383707) (lf 127556100358206) (lf 3383707) (lf 3383707))) (node (node (lf 10805780629) (lf 1135033558861054054) (lf 10805780629) (lf 10805780629)) (node (lf 12819325103) (lf 1026938375267713082) (lf 12819325103) (lf 12819325103)) (node (lf 8707908163813707907236) (lf 846761401736445964) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359035)) (node (node (lf 55528894341157) (lf 139646433132572) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 9371927887421373104206) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 7231862348601457147924) (lf 7315497005) (lf 7315497005)) (lf 3359083))) (node (node (node (lf 1646737) (lf 139647037456428) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 1135030259721961516) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906933904) (lf 1022405085738827788) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800679) (lf 96768029491236) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 1080977169327194190) (lf 1543675923) (lf 1543675923)) (node (lf 104465954128038) (lf 8486430114392524308532) (lf 104465954128038) (lf 104465954128038)) (node (lf 17114603727) (lf 124807187660848) (lf 17114603727) (lf 17114603727)) (lf 3260687)) (node (node (lf 12550627467) (lf 837765192095219740) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 9371972912422530613306) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 936852085981970444) (lf 62129454243941) (lf 62129454243941)) (lf 3162439)) (node (node (lf 127005338427555) (lf 1144037459110920220) (lf 127005338427555) (lf 127005338427555)) (node (lf 8043708269824413548682) (lf 138552827412564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735119) (lf 990896381558767636) (lf 8523735119) (lf 8523735119)) (lf 3539315)))) (node (node (node (node (lf 1138823) (lf 8925839388) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 981883680853491756) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 1026940576170016858) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856689) (lf 14765178902) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 24740957921293) (lf 98964972666932) (lf 24740957921293) (lf 24740957921293)) (node (lf 131953275027600) (lf 9297996778346138517550) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311441649815) (lf 1022401787740766228) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756268) (lf 990900781484392496) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83418980840616371656237060) (lf 131955757719664) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124557991190806554) (lf 8855464075059188760628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401054597152) (lf 1022425980218163268) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522845)) (node (node (lf 1564833) (lf 117660226895900) (lf 1564833) (lf 1564833)) (node (lf 12027628456416746422278) (lf 981902380201885772) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 909355) (lf 96766553096206) (lf 909355) (lf 909355)) (lf 3211609))) (node (node (node (lf 1220741) (lf 14362402844) (lf 1220741) (lf 1220741)) (node (lf 837765199679471754) (lf 1080976068271767596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448463) (lf 1144040763551629414) (lf 14027448463) (lf 14027448463)) (node (lf 974899) (lf 14765211674) (lf 974899) (lf 974899))) (node (node (lf 13892722831) (lf 927843786745823290) (lf 13892722831) (lf 13892722831)) (node (lf 31339638464533) (lf 1144009971320127534) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 124807187480602) (lf 1794139) (lf 1794139)) (node (lf 1720444884832075838) (lf 13154877508) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 2214797335) (lf 1144037459580928096) (lf 2214797335) (lf 2214797335)) (node (lf 16912982202) (lf 8265069188806141919290) (lf 16912982202) (lf 16912982202)) (node (lf 1892579) (lf 5903597691702104670220) (lf 1892579) (lf 1892579)) (lf 3457325)) (node (node (lf 15100813465) (lf 117661569237020) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 981897974504915022) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 846761402273316884) (lf 1663147) (lf 1663147)) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 102263507337260) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 123159664394284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858316945) (lf 9298240000213807661152) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 990896382364074016) (lf 8389566565) (lf 8389566565))) (node (node (lf 9731956877) (lf 1080976069681348684) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 9372026949020989390894) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232520908) (lf 124807187562532) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260681) (lf 127556503011396) (lf 3260681) (lf 3260681))) (node (node (lf 14563942553) (lf 95660598984732) (lf 14563942553) (lf 14563942553)) (node (lf 17114325167) (lf 1144031965579558970) (lf 17114325167) (lf 17114325167)) (node (lf 65427989127207) (lf 846764700271378444) (lf 65427989127207) (lf 65427989127207)) (lf 3506491)) (node (node (lf 810740302977712260) (lf 126458199326748) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 9371954909019137376334) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 6789194534027151147028) (lf 16980484325) (lf 16980484325)) (lf 3539307))) (node (node (node (lf 7379454317793767374980) (lf 918829990421299246) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 1144039658134208556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 124807187365900) (lf 14698602707) (lf 14698602707)) (node (lf 15638143161) (lf 107763145932836) (lf 15638143161) (lf 15638143161))) (node (node (lf 10403094675) (lf 119855693643860) (lf 10403094675) (lf 10403094675)) (node (lf 104465551376534) (lf 981883680853753908) (lf 104465551376534) (lf 104465551376534)) (node (lf 17114554583) (lf 124809335144496) (lf 17114554583) (lf 17114554583)) (lf 3227925)) (node (node (lf 18143888236565) (lf 117659421491228) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 9298239979323086733370) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404901) (lf 104463000387596) (lf 132506789404901) (lf 132506789404901)) (lf 3342663)) (node (node (lf 1384489) (lf 1080990361923141660) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1035947767908483156) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 990906277163565076) (lf 17114734831) (lf 17114734831)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 98964972404764) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 1080962874132037676) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 1144034166481862746) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 990879889286758426) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81000834017446539126980612) (lf 1008905281503756340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 9371864819434403758126) (lf 3959857203) (lf 3959857203)) (node (lf 972895731106496662) (lf 1022424877485293588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 208915598835820) (lf 118759067680816) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 98966046916740) (lf 139652339056647) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916399648939) (lf 9372026952319524274228) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272273) (lf 15235334214) (lf 15101272273) (lf 15101272273)) (lf 3277089)) (node (node (lf 12819062927) (lf 1035930175722176540) (lf 12819062927) (lf 12819062927)) (node (lf 127007486173379) (lf 1135024767532761164) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 7674701296663068655630) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067))) (node (node (node (lf 188423) (lf 125353386082332) (lf 188423) (lf 188423)) (node (lf 59926403915789) (lf 981897974504865836) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 8855446081551400173658) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 90170691190816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842263877932630150) (lf 1026922978548154426) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716796102272647188) (lf 1080981569990950958) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696388194831515674) (lf 1022408385615937568) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 13960183888) (lf 3195139) (lf 3195139))) (node (node (lf 3825410069) (lf 1080989263820882020) (lf 3825410069) (lf 3825410069)) (node (lf 4228341807) (lf 9298086856935755857978) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 6051198665889813790732) (lf 57731139018789) (lf 57731139018789)) (lf 3457327)) (node (node (lf 2617548835) (lf 1144027563506122780) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 981902380336103502) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 6493974571253223391252) (lf 8389533805) (lf 8389533805)) (lf 3457381))) (node (node (node (lf 1384583) (lf 14362386476) (lf 1384583) (lf 1384583)) (node (lf 97318524510375) (lf 138552827412524) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353741) (lf 9372026978707803340900) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852564533) (lf 107762877497376) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715085) (lf 1144026463994478599) (lf 10805715085) (lf 10805715085)) (node (lf 12416606375) (lf 9371783757939645825076) (lf 12416606375) (lf 12416606375)) (node (lf 138553297944780) (lf 124809335046180) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195149) (lf 14765654096) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 5637505052) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228259873) (lf 9298140900131284402234) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563297027211302) (lf 6493992581253686394892) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375425)) (node (node (lf 1026919682362613892) (lf 1008926169741606940) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107521091) (lf 9371981930616901648462) (lf 6107521091) (lf 6107521091)) (node (lf 1957999) (lf 96766955749396) (lf 1957999) (lf 1957999)) (lf 3441009))) (node (node (node (lf 5033271307) (lf 117659422203950) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688749) (lf 7600869301964008489006) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 124809334849548) (lf 14698569875) (lf 14698569875)) (node (lf 134155989614776) (lf 127554355527716) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12013723795) (lf 131950321729620) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423310975000) (lf 981902378591273012) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2089179) (lf 124807187726392) (lf 2089179) (lf 2089179)) (lf 3211543)) (node (node (lf 1279039888305635348) (lf 1035923578652311580) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 8043708269816829296716) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145189) (lf 114358605185036) (lf 16175145189) (lf 16175145189)) (lf 3457357)) (node (node (lf 7046766631) (lf 1144052852273938460) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531337228) (lf 1026943867054456916) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911055) (lf 84672461881366) (lf 16040911055) (lf 16040911055)) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 981880382318559276) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 1144039658134208596) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 96767089967126) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 1035923580733145134) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 9371756733043346669614) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063486623764) (lf 1022413881966198798) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007675) (lf 855787295105073200) (lf 1007675) (lf 1007675))) (node (node (lf 29139004465171) (lf 119861129461765) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416622745) (lf 1144031965176905780) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465285902542) (lf 124809066807384) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3195163)) (node (node (lf 12819112091) (lf 918833285130780700) (lf 12819112091) (lf 12819112091)) (node (lf 125907840311491) (lf 981896874993287244) (lf 125907840311491) (lf 125907840311491)) (node (lf 8855486620552901755048) (lf 82472901722126) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490127))) (node (node (node (lf 7158066364012550996100) (lf 113254932381703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 1026922976333217836) (lf 3020251147) (lf 3020251147)) (node (lf 44535523139599) (lf 1144037465016746080) (lf 44535523139599) (lf 44535523139599)) (node (lf 1007733) (lf 936852086921494554) (lf 1007733) (lf 1007733))) (node (node (lf 112159850864772) (lf 1080962875541815348) (lf 112159850864772) (lf 112159850864772)) (node (lf 12148170899) (lf 9298086850338686091310) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210304249880) (lf 1022405086409916438) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1139548161054572732) (lf 104465953177656) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 152833727062022) (lf 1080983766262743130) (lf 152833727062022) (lf 152833727062022)) (node (lf 9224227824150619963546) (lf 8043699252721969889338) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890896033) (lf 15235416144) (lf 123709890896033) (lf 123709890896033)) (lf 3211559)) (node (node (lf 1564823) (lf 117661435002908) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 9371927886321861476428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 14765113358) (lf 1941675) (lf 1941675)) (lf 3539291))) (node (node (node (lf 1368199) (lf 131950455947292) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 119852807913516) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8855473103149164445786) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 7305703374689027883040) (lf 2056403) (lf 2056403))) (node (node (lf 5435957263) (lf 927853682350473292) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447573) (lf 8855446057362144362542) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510733439131) (lf 1022431475360464928) (lf 121510733439131) (lf 121510733439131)) (node (lf 3449251) (lf 107764890763326) (lf 3449251) (lf 3449251))) (node (node (lf 10805780631) (lf 1080990363332509798) (lf 10805780631) (lf 10805780631)) (node (lf 12819325103) (lf 1144016568389894202) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 81373255860236) (lf 128108474179749) (lf 128108474179749)) (lf 3522869)) (node (node (lf 8338730055520019054755) (lf 126450682986524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 1135024767666978894) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 87970862596116) (lf 7315693613) (lf 7315693613)) (lf 3424615))) (node (node (node (lf 1646725) (lf 131950321729580) (lf 1646725) (lf 1646725)) (node (lf 131403519221927) (lf 1144034160575987756) (lf 131403519221927) (lf 131403519221927)) (node (lf 8265082710607389065360) (lf 1022398488668962828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980549861) (lf 14765260832) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027202705) (lf 981897977390645326) (lf 14027202705) (lf 14027202705)) (node (lf 12819259559) (lf 9371864822732938641460) (lf 12819259559) (lf 12819259559)) (node (lf 15101255887) (lf 124809335062566) (lf 15101255887) (lf 15101255887)) (lf 3162383)) (node (node (lf 10404369013426299748362) (lf 131948911886364) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 175925618933792) (lf 9371954898024021098554) (lf 175925618933792) (lf 175925618933792)) (node (lf 1044962122311188646) (lf 7674638245168773726220) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3547567)) (node (node (lf 10847144907794660253702) (lf 1035951066443415580) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980235) (lf 125358687682644) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 120958896734228) (lf 8523735143) (lf 8523735143)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 1144009971319816236) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 1144046255204073556) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992432) (lf 104463671476246) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7453250302387237781643) (lf 837768495663366196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318457376912) (lf 8043618181331607306286) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311441748119) (lf 124809334865934) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 7969876242132420296752) (lf 2056379) (lf 2056379))) (node (node (lf 83417800140907063963435012) (lf 125358687952996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909018) (lf 8486511179185817124916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556769312) (lf 1859772) (lf 193520556769312) (lf 193520556769312)) (lf 3440925)) (node (node (lf 1319063) (lf 1144013269854748700) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 1080976068271833164) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892971) (lf 90169483231246) (lf 892971) (lf 892971)) (lf 3424597))) (node (node (node (lf 303109) (lf 5637373959) (lf 303109) (lf 303109)) (node (lf 11745452171) (lf 117661435002924) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 1144039664040001636) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007735) (lf 104463939911706) (lf 1007735) (lf 1007735))) (node (node (lf 9961593089371192508422) (lf 1144013269854748679) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824099) (lf 1008901980485746734) (lf 12550824099) (lf 12550824099)) (node (lf 15101272265) (lf 1044959918186889238) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884832141422) (lf 120959031279678) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1761431) (lf 1026943869269082208) (lf 1761431) (lf 1761431)) (node (lf 12685099188) (lf 9371864826031473524794) (lf 12685099188) (lf 12685099188)) (node (lf 843875) (lf 1859804) (lf 843875) (lf 843875)) (lf 3375405)) (node (node (lf 6509830173) (lf 1080976068271767580) (lf 6509830173) (lf 6509830173)) (node (lf 5436416071) (lf 9372026965513663807564) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 82473304375316) (lf 1859787) (lf 1859787)) (lf 3440993))) (node (node (node (lf 335889) (lf 139647037456412) (lf 335889) (lf 335889)) (node (lf 34637904994319) (lf 131948912214060) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901283135817486237712) (lf 9371972933313251541088) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 936852087324147744) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 117661435486284) (lf 3288604689) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 8855473078959908634670) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218715) (lf 15235022880) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 8560226106682844512324) (lf 3178761) (lf 3178761))) (node (node (lf 12416393365) (lf 1135039056419192944) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866543) (lf 1035945574522470458) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 990876589812301836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803)) (node (node (lf 88255274414891845003001860) (lf 119861129461788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564335817) (lf 8412724217184495861838) (lf 14564335817) (lf 14564335817)) (node (lf 16175177957) (lf 990882087907393556) (lf 16175177957) (lf 16175177957)) (lf 3391851))) (node (node (node (lf 1384601) (lf 810743599364210734) (lf 1384601) (lf 1384601)) (node (lf 7010555477762724118670) (lf 1144037459110920236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855446076609772716176) (lf 1022407284762116108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16443580633) (lf 12617809956) (lf 16443580633) (lf 16443580633))) (node (node (lf 1812111379) (lf 1135020364721520718) (lf 1812111379) (lf 1812111379)) (node (lf 104465954128022) (lf 8855364995867386429492) (lf 104465954128022) (lf 104465954128022)) (node (lf 1843407) (lf 936845486160740400) (lf 1843407) (lf 1843407)) (lf 3326223)) (node (node (lf 14698111115) (lf 918829986595848220) (lf 14698111115) (lf 14698111115)) (node (lf 13624713411) (lf 8855473085556978401338) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 120958896668684) (lf 62129454243913) (lf 62129454243913)) (lf 3227975)) (node (node (lf 15503515811) (lf 1035953265466703900) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 139652339056724) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 104463537258516) (lf 8523735087) (lf 8523735087)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 9060057116) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 1008905279020367916) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 1035947775424774234) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789224625) (lf 127553416003606) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 42334217805837) (lf 98961684070407) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961229026295952) (lf 9371783754641110941742) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134471) (lf 1022405086275698708) (lf 14430134471) (lf 14430134471)) (node (lf 208915598884980) (lf 108863462883376) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 810731505810817156) (lf 138552827486332) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559987) (lf 9371972909123995729972) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305049) (lf 15235317828) (lf 15101305049) (lf 15101305049)) (lf 3178785)) (node (node (lf 10403111055) (lf 981886979388424220) (lf 10403111055) (lf 10403111055)) (node (lf 98531217785703672605851654) (lf 1008923977966157900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 101164599672846) (lf 811083) (lf 811083)) (lf 3227993))) (node (node (node (lf 1351813) (lf 119855827861532) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 1144026463994478636) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967695) (lf 1135039061855010928) (lf 131405666967695) (lf 131405666967695)) (node (lf 811091) (lf 127553684439066) (lf 811091) (lf 811091))) (node (node (lf 11745222795) (lf 102263507550266) (lf 11745222795) (lf 11745222795)) (node (lf 11363446580124630417428) (lf 981902378188619822) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1558312547387064394) (lf 124809334964250) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 14093884496544902529086) (lf 120959568150598) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410071) (lf 1144037459715145824) (lf 3825410071) (lf 3825410071)) (node (lf 138551150198964) (lf 8412643141396086767674) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 6493893502061884063756) (lf 1859779) (lf 1859779)) (lf 3506477)) (node (node (lf 15100813457) (lf 1008919572671741980) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 1008919572671791182) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 990876590349172756) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375461))) (node (node (node (lf 1106053) (lf 112159112134700) (lf 1106053) (lf 1106053)) (node (lf 91277957880799342247591950) (lf 125358687682604) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132505178595529) (lf 9372026976508780085344) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566549) (lf 104464342564896) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805715087) (lf 1135019265209892940) (lf 10805715087) (lf 10805715087)) (node (lf 9002857884217955877012) (lf 963872586918740020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123160135155916) (lf 1022424878559035428) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293449) (lf 114362497499206) (lf 3293449) (lf 3293449))) (node (node (lf 14564139161) (lf 102258474057756) (lf 14564139161) (lf 14564139161)) (node (lf 2089151) (lf 8265123232001670463546) (lf 2089151) (lf 2089151)) (node (lf 57731273252903) (lf 7674566187574735667212) (lf 57731273252903) (lf 57731273252903)) (lf 3522875)) (node (node (lf 1026913085091496068) (lf 131955757547548) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 8855464089352839921742) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 846773496901402644) (lf 15906676941) (lf 15906676941)) (lf 3285391))) (node (node (node (lf 1138699) (lf 927837189676056622) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1080990361923141676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 1022424876948422668) (lf 14430134467) (lf 14430134467)) (node (lf 16376463576) (lf 108862657576996) (lf 16376463576) (lf 16376463576))) (node (node (lf 12013707411) (lf 119852807913479) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1008905279020630068) (lf 1515577) (lf 1515577)) (node (lf 1794263) (lf 11811971120) (lf 1794263) (lf 1794263)) (lf 3277077)) (node (node (lf 18143888236557) (lf 981880382318559260) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 9372026955618059157562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 107761535320076) (lf 15638257893) (lf 15638257893)) (lf 3375437)) (node (node (lf 2751782949) (lf 1144040757645852700) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 1080983764853276756) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194319) (lf 114359142055956) (lf 16175194319) (lf 16175194319)) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 98965106622492) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1144013269854748716) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1026943874704900192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919390896) (lf 87971265249306) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81000834017453136398098436) (lf 1026919680013271092) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3557187603) (lf 963883581632528430) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 124809334915092) (lf 1777753) (lf 1777753)) (node (lf 139104664395965) (lf 14765391920) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 98966248267908) (lf 139652339130494) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916399648923) (lf 9372080995515052818484) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272225) (lf 1022435876628267088) (lf 15101272225) (lf 15101272225)) (lf 3359011)) (node (node (lf 1269903) (lf 1135009369000722460) (lf 1269903) (lf 1269903)) (node (lf 127008023044291) (lf 1144031966787518540) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 107761669537806) (lf 1958125) (lf 1958125)) (lf 3391835))) (node (node (node (lf 319495) (lf 126452763508764) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 1008919572671741996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412365) (lf 9371954915616207143002) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007267) (lf 91270202834976) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 1080966174076698682) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 1135024765519495214) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765696388194831515674) (lf 1022413883174158368) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227907) (lf 120960776110168) (lf 3227907) (lf 3227907))) (node (node (lf 5972893717) (lf 1135032459349426276) (lf 5972893717) (lf 5972893717)) (node (lf 8523341883) (lf 117660227108922) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 6493920523659648335884) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244337)) (node (node (lf 87650737709102135901454371) (lf 14361985052) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047159881) (lf 1008923978100375630) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 6789122476433113088020) (lf 7584194637) (lf 7584194637)) (lf 3506533))) (node (node (node (lf 1646727) (lf 119855693643820) (lf 1646727) (lf 1646727)) (node (lf 105015240155307) (lf 139652339056684) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178579089) (lf 9298240003512342544486) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852433461) (lf 7674737335355692335136) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879456909) (lf 113258623828046) (lf 11879456909) (lf 11879456909)) (node (lf 12416606359) (lf 7600977391653600460852) (lf 12416606359) (lf 12416606359)) (node (lf 138553499295948) (lf 1044959919126413348) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244301) (lf 127557308317776) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 14361657372) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825606689) (lf 8412724206189379584058) (lf 3825606689) (lf 3825606689)) (node (lf 128108608413863) (lf 90169349013516) (lf 128108608413863) (lf 128108608413863)) (lf 3408193)) (node (node (lf 1368103) (lf 1080983764853276700) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 9298239990318203011150) (lf 6107521035) (lf 6107521035)) (node (lf 7584211047) (lf 7010591491709087449108) (lf 7584211047) (lf 7584211047)) (lf 3457393))) (node (node (node (lf 1812062219) (lf 117659422220334) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688745) (lf 963869287981154350) (lf 62125695688745) (lf 62125695688745)) (node (lf 981902380672499858) (lf 1044959917515800588) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15571026104) (lf 96768163708966) (lf 15571026104) (lf 15571026104))) (node (node (lf 14161207443) (lf 138547391594580) (lf 14161207443) (lf 14161207443)) (node (lf 1515701) (lf 1008923976355545140) (lf 1515701) (lf 1515701)) (node (lf 17114521807) (lf 15235219512) (lf 17114521807) (lf 17114521807)) (lf 3227927)) (node (node (lf 1279039888305635340) (lf 1080959575597105180) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042054213) (lf 8412643151291691417676) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241481) (lf 118756651761676) (lf 15638241481) (lf 15638241481)) (lf 3490125)) (node (node (lf 3288670245) (lf 810743593928343596) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 1035951066443415636) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 6789122477532624715798) (lf 16040911023) (lf 16040911023)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p28325 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d27f4c0db00e93f9e77c83609fcb055c03a4fe3844a0c4262fcf010cae317a25fc3111fba12fa7f0c5cb0d313f7e15882af1f010d3e3458601069d3f763ab87670f4d3f6e34585fb0d713f463428fd09fb31ed43c34fd782ae086407380749fab1d9c3ab47c98fc21f227abc59d1eae1d4a7e9c27b04b13f4619f86b49f9f0e842b14fcd900a1d34358c6830d6218d41864fcb92961fda7e4c60f04f209c27e3c0e708de01cc14c4f638b823d8a3c0c8070f013f1633685e70d5d3f0e2d7864b09953dde3d98f769f83025c1c083fa9f7f201c3ae4fbd88a610ea7ddc27b06c93ee61e680749f6f1b5402a474b8f521d2a366c6cd0e5d3ed62e986188ff3178435747d18fa21672362c6c50ff13ece22086129ea70aa47ad479f8d0a201440486cd0d8a1fdc3cf8f530b1a1a627bec22d1ef93ec611685b69f5f1ecc40087a51eed3eb6403879c9eef1a1425d84b90b263dda7d5c6830d693ea63d685109f4f0e847734fa58bda1ad27d1c36518c31fe43fd875e8f671a0440288090d9a1b143fb879f18c11b2636487b29e1f1a3c7874fa1846605b47b9c3491ee53e7e34782a906920c927cec3411e090a567a6873a85230a5403582909f3704bc17a4f998b921a4a1f4c3eb07d2009a349c6830d263d647cbc6830cda179c358455d8a5e15727cac5c90d3b195c34e434f869e1ae21aac3550d713e4e108820b0a953e4629a853903e51f3636687cd0b393e3e2ce87f7100e1f327c6c77f0f6a1cda3d2c6c90f493df6154815b0d1e3df27c5c5c91f131a0c7c286931f0f1fdc366879d100a3cb27c2c3db0bda1a0c312862b0d5e11ac25b4f838ff61e7a7aac68f05523d527c0c3e707c6009a235c46b0f3d3dfe142860e9efb0d341954f7b8ada156a7bcc7c710153dde31986ae9eeb14dc29c80269ee71a3c154832a8efb1f843be4f718b8211041eb809707f13dbe3078f6d8ff21fec3ed4f6b9dee1f627b4c5c11e92183c39d88070fb13d9e2f08f658d061ac27b1c2850c253d8629986670baa152a7afce571bde05ec6ba4f5d817608b41a682729eb704bc1774f599e9a201235bc6830d6d1f1e3f887c69e93088413e82548f9f1f3c2ce46b784420d0413d86b71e9209527abc7e10fa13d561a483229ea71a1425b862b0d2d1abe34186ae9ea31e7440387769e9f1e747a6c8070fed3d2e3f0873c9e931cf43f0880c8dab1f5c36a4f47855a194407f82ee9e8b0db41d242d9806e082c0e081d8859f0b3c32182d89e87038c0dc47198fea1c6207bc0f901ee19427a0c2a3064502862fc80a70142174c043822f0b6d3cfe15082ee9e7b00d4332811e9e77123432844c98206132423f4f39806a053c03a4e5f8382075a72dc66505a5396672c83af075a396a72cce5f076a396279bc3c107861062795c5fd1e430f842db4f17808e083c03a411781ea045a78ac0f5029e045a789c3e50b6d3c3624b86509deb01241e380749de739a43058e649de314d434586509ddf00cc050476d8fe61db234dc6cd0fee1a6a630c4b9097618ac62fc58d0d351b1e0e686c6988f1a242ea86670d4930261e880748b17162c34d87f70d9a1d343f3830d0b3218f22c5c58b0b1e18f41868b198fd61fc43a8477b81e60472363c3810cb6025c29685430f761b1c360c7330ef61b042cd83fa959f01a4259494b900e1d32235c6c510111196232806d08d50a2e1458f2b188d252621f8510928b0cd4758428b93ea31844a586cd0eba0a2c0ad815d16de1a3c4a482a9065608b456783411289252619d834d159e251653b873f84f63bca145cc6113ea252c36687ab0eba1c2c58c828b16dd1b062e68f1485171a0c4a28949035e0cfc288850f02fa05fc1b28363077604fc066820500aa1b4c360873f0f12302414585ef04521ad478e8310981303343418f17012e12ec1ed844e963331844fa894b0d9a1fdc58c8f2118bd2c6663089f512961b3438581af05523024196817d1e262c62776c52d0cba171c7864c098d063bc477688090d8a1e7c77a494b900a1e74341894b181211cc25b84b90b26056c0ae86b516de0cec34782a918620cac09782f5046208b47774f3585460b5a78bc2250f4a1b243aa879f0d8a202419f8f169e6714cc2a44f318dfe1fbc3754f2f8d1a0f942654f2d8d0617b41ed86af0c6612da795c4f718613c5e3418f1706193ca619f8f108ecb20441b286cb8d961d92793c3cb0ced3c9615486509e173bdc3d54eed8d063bb47854f238d32163c1864f218d061a5c32b8c089e3f19642e586949e331a0c78f474f8d063c6436687f71e121d3c36288091e3f1acc35a86250b121a52784c30f0c5a3c2278ec8091e371fec3a74f198d061d34402830f1e2f18d43594f15812e090a789c10d18113c4614e830c9e1f0aa411683229e1b07342a14f0b868e2b3a784c3110b1e1a52783c6830f3a1e7c36686c50fee202434985890d5d3c1634186b310121b143cf83d90b9a3c0c31b84b69de31a3c77883229e071a0c2f782210d62167440487cf8ff61f3a780c6851dff11cc25b4efd86da0f04331838e9df709ec2f7834106c21ac477cc75d1def201c4024ef18d1e3bc41924ef5897211cc6044ef1845a08c47784ef3835e0d92778c94b03360bd4777c2ef041e07ca776c5ef06821ad2775c0971aa93ba604b817e9dcf14d42ff81f10ad13b96034806f0531) (q (ReplayFast.packedGroup 6 0x22f419f8eb09eaf00dc7ab8e6f1d62073419f8854a06b1d1439ac7e10e693bfe32c80391d8e0cec67e8eff0cb200dc2e18f570d2639bc0e688649eaf00dc7ab886a9dff2504827886299fb17e42bc856504c64122676ce6f1bd60ad4752491b846a08b41598fed2075221e019803908ba108a11ac6b500723b1c7f6891b046a407c81f9042846b1ad432c891b046a14d401c8ec71fda33b444288870b8640d477f888c99db08d448d82b3066216a40308035007201946818c9b19fa0a3c30d8ced0cea09ec683848310b5344e1ed8f00923708d429a86b51fda246c6894d5582f232ca689c0391d8e407c820889f10de228c45685c30caa412a67ec035006e326c66a82b519f9246e35a8659046a14d401c8ec71fda410448d8d1306760d0444288870b863552689c3491a25246e02b80651f2219341a48f9b123508d635a8fed046a413281fd0330d02227c437888f0b86195481f5053806a00dc3328f34a09b0184032901f209a228c1479048a09b413480f886f068200e4763889f1f7f19542e186928e773efc39d50519c3236f40bc8d52a09b407c821ceff11593d7e77c83628d2f1a0434b4f1184523c4270dcdc702f2356a39ec5791ea108d611a86b50cb200e4763806100ca0a3c824873d110a218c49c83410b961a4a39ec5c3209a07341598037067239ba11acfed046a386c01c8ec712823fb411a873d1c37065480d473d8d6a3fb470d8061006e0194820888d051e410a11ac6b50d0200e47638fed046a221477f894106821cf47af88bca09f172c34989388e7b17bc01c8ec704520a7418687530eae1f843b3873d10223e5c49c85791ea241240ef827904a93d7e01a803310760d247af50459b8e356c0bc8e1e846b1ad432c82b300c201947f685c3051e41248228331209e170c2968037046a3d5e0e68e6e846b004400682350d0221ac42a885110ca17d4114829d067a17ac2db830d07aa3d5a822c06100ca0a3c2e1865920824114827d04d039a413a22cc5f708b2187a827c0371c7a39b413d835d0d26221a826c65910a22194825c3410d2541262bc90478be6186a822c06100ca0a3c01b888d208721ac13d81cd1cd941061a5901aa07f17bc1148fcd8d2a3d367a68fcc8f0b1f843c250358d2640ce1a0833f10e5386e44688c3067a40ca6aac2a900ca015c008855303e61a4c1a08f9b10f935366a68d5502f2386a6a6c17502f63532819c5c30cb21a04461888d04520a74186869b8d361d32815c803203b1b2c1b0500989064022794c1df04e11f0e0e690328d6b00e4763893f206a17e435a8579129a3fb480e902f10d2171c2b5852d0cba15043db83552056201c4a982790e9a1f0c40286830cda179c2ad81df207e09c410f822d1e52230281fc33b1f2d40f62928f42a06f0ae43dec7bd0fc21d12815c8690b8e15ac2969037205622ac32e85410f761fc4399823f043e0894460903b85520d1c81cc339064540de2e3856b0a5a190c32986710a821edc3dd88070fe21f0c399823f0b2a0894460834f068e254c176866d03be156a81ad02f00723b1c49f86b50ad6222c80e88692067197429685c704f608842a0823f20631eec3f88732a05f22ac80fc665205523be13d88ee96332c6431e501da03e40ac45580391d8e407449f502b806a00dc150902aa05b201c39d502b85fe0b5280fc0391d8e24fc332901ea053073466a50218a7a34ca674c1f719d11ad601c8ec7127e1ad433288ff1156407c810502784c209a4195471980aa1c6404f5025845a0d1c13b502380c2019414750219b96212280fc8ab203b0734434501b8bea1ae26e5c035006e043419c8dca9ea317cc2b246b59fda1ad44a98eff8bea0d5c35c492992961d72477c22104a91ad601c8ec7127e1ad447785f70c3210f422c84530cee24a4031806709651e763ce88070f561432494c8d70b8a1a0c47f838109e624a41ec8eff12673d441fb46b58d6a24cc33b84a9122d1ad62128509203617e435a8618a037222c28484250d0619e417b83411f4a2014403875d0d6a188c13c83608d6b018403386b508cd3b1e299901c8d6b24cc22988ef0bda10f401c901b07aa16d42d585af0d6a25347e2880d0fc21e1421680a9122e3b1c49f901d8cc615f42a44ec7929a19b42968ec711160d0443485c71e053b1e1a98037007209cc30b901d1d9a3b1c29e8e70a03b0cec19f88c105523d547ad878785fe0ce235ac5ed0d0615e42b18565072610ac3c387b5101e1ad41a081f11115406e2f686831fda406c7e286b5129a0d0429a85790be61594445861b04ba16da80dc805100e1eac28881af109140663f087bca02f0d4c14745598bce1562369c7ef0da6015280ac7bb0fe21ff2809c14900e9404613181f2a01f3fe47fb867aa01b1e4c37dc7f30df5402e25880749fef054c7fb47e98ff61fa431e4fff83663ffc37f5009894e04443ca86f38fea1bca253c3b7094d1c667fe86d0824b03b409246dd8e321b72803c4b1200b118c03a5003808a011c17a50018cba1fae3f887eb0c791c5e38b86e78fe61b9a3cbc1b30f2e3ffe3f7871a9ffb1fd436e4ffb825e0bc27fcc1551fef038c03a4ff5808a011c1784ff3879e19da7f6cfed1a213fc636e87f50df93fbe34684d89247248c49080748dab129c02a86d50f313fb634783349fd7010c13b47238fde1c8a4a1c9411286) (ReplayFast.packedGroup 6 0x16da858c2a30ca142be0428eeea14f11cc85350ad86e20e2a783cf07096e16342c990ab8d2a3d6435750a78cae1fc478384b71012429a854cef7096e429e2c986aea14b15ac33b50a38f4a12e2850c10d02f9427e7ac8694a13b07140ea509b81b609ca84cc36d0745425e2699076a12b17ec1e283d30ac5424e1c1875b00a942462ea86670d4515262bf85488713175c1c48f328fd31fa440450798baa41e2847c3811e4542363308fe107a619ea845c21d0b0d42260fe86d2a10f053c08d5085a02212ea841c29d061d3c262e28f089e473c8c40350818b961a523f8cf830d8a1fc283fc6bd0dd141f6091907b8df61b0a83cc6671e6541de2ec86a28f231e443df507589ae1a8a839c5c90d2941862ec84d10d45409e7a78696a0233d3c34a50078bb21a927fbc3d9096d3f8e10981dc9fc3198433c4f698436161a7a4c3db096d3c8e242878f0f413c462b5853e9e130e0429f4efb84520c526e5c2210f75317e1b683a6900f0f6478048058cba201238cc02b0e311fee1598dca897f1a1c25f458b8d02162a3fac6811e451fce23090068fe31a0462f47ef84fa3da2050c03301411fb63408f088fcf1a0c77d45498a66152235bc5ef0d6d1f86297906086ab1a2c1aa47df8d1e409a3ebc6871e21049601e81248ab314bc2ac47d5808e40423e9c2191fed1f463438fe28f971a047f047b98bca3d22264c48d09911ed606f829886231a1c188453f8a5a14fa087c02d021d073e01781ce870b00c41c2438380620e0a04ec02b013902660158098813700ac04d409f8056027a094c03d0251049e01e8126824700f40914113805a044a056c03b015902c601d80b0815f00ec05741e3807e078a0f2c03f03c9078601f81e0822b00b408a41e7807e079a088c02d02210e5e0208396873301041cc439580820e52359c6830d65156e297855a8e631fec398470d8ff61c323bcc7fb0ef11dc63fd87b88e3f201c38f46d7900e1b5a395c7d70e551b863eb86e08ddb1f5c376476f8fae1dc235fc7ef0d7d1ca63f787288dff1fbc37f46f58fde1bd23b3c7ef0edd1d1e3b387468e731d9c39c47158ece1c523c8c7b50f211dfe3da877e8e271ed438947bb8fc21f423d4c7e10fbd06fe3f881be8e871fc43a1478f8fe21e3a3b5c7f10f751d6e3ad876a8f371d6c3cd478b8eb61e2a3bac75b0ee91da63d487ca8eb31ea43ac472d8f521cb235ec7f50d791c963fa87688e0f1fd438346bb8fe61aea390c7f30e4918f63f6863c8e3f1f9c31e459d8faa167236cc7d30b3906fe39081be8daf1c7c0df40558db20152368c6d700a91b3e36880548d871b3c02a400b8d86002a35fc6bf00151af635e800a8eaf1d5c3b388111ec93dee2ef852f1ef53e963418fa4861b1a1c18643158d0e0c52187c687061d0c4e34383128d331a0434c44bb8d0a12ea25bc685096d12e634284b8897b1a1425e45418a5a15022a1c52d0a851b1e2e686c6a0371a2c80d4f518a6a3d427e6c5d31f99221e2e988869fdb1a247f6507181be3bba7c9c5331f253d160248f449ebb180c7ae4f418d1e3d0272fc20b1cbd3c5601a8f14822f00d408b506f81063bba0f9c04703e50e9e02483a6874b01241d243a380920e8a1d4c04907511ae634586b883af00dc0eb432b8d1e0caa265c68d09951a9e34486a6814b00cc05241c78a72071a1bbc53706ed047601a811c823300d408c40bd808602f22b4c5350ad11dee01a877a814700cc05140a78066029a08dc0350235047e01a811e8a9714cc2a5454f8a66153a2b3c5350acd159629a85648ac714d42b141d5806e07520eec03703b9076601b81d883b700dc0ed438d80720e321c5c03907150e3e01c838e872300e41c843238d1e0c8a192c68f06490c9e347832686531a3c1944f1f8d023c7a2a6c5330a99154629985508d571a2435546a98d121aa2352c6890d491a8e34486a29d8f173c7634fc38d1a3f0a7c8c0471f213bf601c8efc8d771aec005506d874e14dc1b98650a0cb19440829064a0d716c411982310ca241a623b8479004d419e7298ebd0a163b02832c5b120c9402609f8031201141962d7808f1ee9418e7298ea506be3a2a1f6c37507da006c23f50618bce156a82fc63f0ced1cf629a81f10e794176331857d0ced416e2e381cd047d416615483491f353f3e2fb85350af23f3a82bc3d7087e10b282ac66d186540fe181903e8a93198c7938548a09b41341af904f9c4605dc6b4504d9bc205d4712504b8c8219ea568c5ef0bce2b42821d00b0a5535ce6b98ded02f63952820c1550371402e257900a9a9f05d40bd8d4ea07f0c0403a503b8b0a0c0433c5039831214aa7e6c5f708a6187a77fc30302560bba22bc5f70b06115c30c469b8d021a6a67ec22912370d0c2f7874d8d023f32366c6cd0e99123e320848f0cf5201629687b70e82150415c856b05ee19e235ac6550b861a563408694866314d439e4235923600e47638235203e227a11ac6b50d02170c32a86950fee201c80f8805207208d477f891b111e0cc419f8cfd1d6140e611a891b1fda407c2fc835511593bfe80f86b51fda08d448d834f1dfe08b434080391d8e227c32a85c30d2a1fdc403880519fa0aa481c4cfd86763e5c451853519f93bfe80f88ac92370acc77f891b1eaf0cc46874eff8d6a0acc11a8fed12360cc42fc80391d8e0d5477f8f571282))) (q (q (ReplayFast.packedGroup 6 0x3dfa8f3c213051d47963198f4912ea478e2808970a3c305c47cf46d98cc21b628efc0e7051d47767b2859506194746142823ea397040c23f4f7f8b823dfa8e4c1c9039a152c4bd4f118aea17cc30c47bf8f9a1cba36cd09712de25cc36c84cf12ee11cc1ec87bf1e220de41c0897b1d8e3ccc2a884b712fe15ac2bb81c90f4625f439a87a90bbe16fc4aa8285048a0fd43084f11a12e25bc36c84cf12ee25cc23986271e2216fc2e2897f12f63c8c24f905c9e231b64267897712e6425c4b791c912fe0f642398627096e3c8c3d1849f2032189c82e86771e2225ea8e4d09712de1b64267897707b225cc23986272392472c4bd84b71e461e8c3d2849f0efa203c1fb844112e219dc2bb897d1f8a13b44c151cb8c4e14fc2b58677095225d28e4c3d908e61edc7d684b69e4f40643d147bf92e6425c4b785d512f60e0436c86a11e4e3ad23bfc77f0f7d3c9e1c883cd1e4d1b6684b86a30baa17444aa897f0db20a44142897312de25ec1c082ff211a0e4474946d992e625bc4bd838112fe25544b581cd0db212bc1c88291050a3a4a8e3c21703b91b6633b86d91ce70f341c846d98cee19ec10e81dd1ce5189e8e891cb0c4e25bc8e389790ca6425a313c653239226042ea862712fe311c4b9865f12d615f42a582c51fc1189e8e489810baa471c4bc86530b7e311c3518973099e197c4bb896b07b20cb44b68955044a189c8ed89828c4f471c4bc86270bc613b44b846278c52189c31586d90f4a12da8edc5e1067e455a8e7c5770cf9471e8e591cf130614248e385d90ba225bc4aa897f088e0a441428e990a0a11928ebc2f7093e19ea8e3c6530d4a25548eb896d065a471a8ebc309239e260c329832f05fe438484691d912fe0a148eb51d986ae406a8ebc2a10d161424303829119f23cec259814b06ae3cfa8eac68b22e11f8e3bf87e2a39f473c8e8c97b0cb625ca8e7d1cf238f471c4b551cfa39226042ea91d1239e25528e9c5e10b7e111c30651d1a392260431286530d4a0cb44b6833f0d65473e4048f1b2392260431686530d4a0cb44b6833f239b089418651cb9302472632b8972a38f197c4b951c585463cd4168814f02311dc63b887da8b033bdc7b2457f8bae10642108f3301c216042bf8074a38716f434c51c185fe3cfa8dfcf6b0d5d46f60a884b298a33dac306428b851631428ddc585046a01d28dcc46d0af20ea28dbc66f0ca103fe07b91ae81fb03fc07e8650a36b00240008429015e0e54377c7750ddd09c62ff8270a36703b408944238b3e16ac20e441b8846169420d51b1882e101c2db51af829a04628d6c55703c546ae37d8122a35300ac06686c2a34f169c2da841ea34b05ec04f51a382f604428d0c0ef02ea0442164c2c90235467e291861ea33b19ac2a8519b8eea1c123adc48306d60e0a372c3830eb61b928ccc40f08dd465e039806f0965446e037911aa32b048c00381e0a3270a5c10c821b0cfd46460a981b8a31f01b40dc518d8b3e16ac20f40f381e604628c5c0e3052e01bc0dc518981ba41028c3d1350232199407b4f6f8b7a3dba8c2c3b30da5460e2de90caa3030a84176517f8bfe07c42b2517d86ce183c3d48760a2f7100420885b6a2f30804017803d026e3eda8bbc13f024904060808083063e05ca8bac1010ca145ce0768110a2e30a84328516f838a07628b6c0f502310b7e16f8650a2d710241c551698106028a8b3c6fb0249459603c80af0136458e7fe86e8a2c3043c8958122a2bf0ab4013515d81e2059409186ff0e111ac677b894b0d61456e3af875d1e363bdc35851598c9a0bc28abc68722a645563dd8753101a1ac28a9c6310c7245467b28f1d9e3a0c327b7cf6f0d29453e10a81d6a29b04d48a5d14101e244fe89f86ea9f7300e47dc51498a8e0e428a3c47f0ca12c6658c87d6a28b18d4186514381e2048a8a0c07f015d3a3e1dd83b51d1d44fe37f81228e771cec1b04c5f8782317a89ec5c30b96295a89dc03900661072785cfab1e16144289cc68f0546199419485b10ca144de3478f24a26b054408f51339eb21a62898c2a9223144be7ac8696a25b0374053512b8de61bf2894c5fd0b6d449e06a80a6a24b19a419682a30d4a169c1945123821a0aea890c43f1735447e1018fb6a23b195c84050fb85520d2c87d90fca1af171486b46e18dc21bda88dc069052d44661a3822d0655445e1ec83faa22b0434245510b9f6e442a889d00d094544462f78ac6a21f3eb4385510d8bba16da885c799094544263308676a20f41ac191510583e20bd2881c5c90d3144063198593096d43be17f90ee9e33203c4008f18a1ff189434a4b2d967610fc59650fd86961ae287dc5ad065543e624f90a4a1ef199487050f580d204621d0c5fd0742158a879c1cd0cba150218ac6b30b2a18d418a50f18bde3eaa877c2a11cb543b61d08ee715a543ae7d28b3aa1d3195c34b50e78cd21a921aac60106a94396330867aa1c70aac0f950e185fe19ea86fc2a105fe0b4286ec66b0ca1436e25a84d8a1b311cc25c50d78702150a86ac31f0ca1434e72b831b1c3d43461f485b6a19f41ac19450cd8102009a865c6590d2943262f78aa4a18f172c11f4dcb8be2372a862c56b0ac9430e32c8696a1831b4c37550bf82b612ea85ecfdd097542ee2398beaa173175c1c750b78cae41cc7a78806a16b163434a50b38c06) (ReplayFast.packedGroup 6 0x38492a52b1878a0554248851f096545d68c286eb22811e6e08191748e0b466c1cc46f987321dd4382812289471be43cd84a2a55f006c77752ad898a1362955c6710ca14aa60bc9298a54f0f341c752a581ba028a951c0dd1ddd437615090dca5430db41e0838aa53f102c233529d879612ca94dc0cd07ea026a94cc07b01354a5e1d78394a4df087403a4125826649bc092529580f2030405752938afa173c30d5291878a0e8a16dc2db0ca14a3e07a9270a30b01048c2528d801e005c03a528b801a005403a4f3d9e7a0462944c0f70231424e08d8f3d9e7a03da165c04106d6424a160c11b05820b2c32851a182764682943c2c71e29021604280870b6d4a162a3838ca507094c056520b8416482a940c429015d1bde01686f6a4ff0dac2ab8396a4fb0354777442f885e10dc2db527b867a1f5a136c33f044a1ac2130c26104da16da93cc0ef056a043a93bc23b013949d639681e4a4e700bc09c803d077e447a7ffc13501e23ffc091527182a20462567c06d159d073e0fb81bd039d49be8958110a4db11b423385d3084149ae1e08439213130260738c08a4d300c41db8fb6a2d70f248b5526780fe02b2932c2cb243d469606491a4a4c70bfc90f514d818645323cec4730f3949860618c8ca4bf0bfc909525382660492674c64d0322062c17a4cdfa4a633a466f46f79f6e1bdc088525d996a05dc63a5167a2ce1b0a92dc0c900f6026292cc11905a5463e038918ea4af034c0628c8c828b0b4c17780f3828a03ca92ac40f0145494e10181fd19a14946018802f19ad493e0a7916c98f703240688c7aa49b006c08c524b98ea05ec64d5249810202f2914c3c524511c767db871d0365491e3808122a48b05d40779008a4871eec3a98312a483053408f523f8c7e19e291ec0f502391b7636e81b2a42714cc29c9212a477252c3a052398036028a91bc135024548d632585350a6e127421883a4a4670c4c2cd84bc83b314cc29c821703b148c668b84831a5948be6618483199148b62998537071d48ae299853521163da488947698ed21b42914c5350a6e12441d3522785ee0d8240fc81d103e01d240cc819103601d2912cd2d1a4e142c66752238ada34ca7fac64d1fe9051e0dc806f028e488632685350a720bbc178835303e5487e0a7811ea43b0a74186521b90123c6c18752198a6614d402f805d0b0d485e63e817b193d4856299853707960e3a8ccc0e123313fce31f83d11fe505ae0b7816b1ee9484e10a81d8a41f047c6515113999e33fc1af8cf8a0db14cc29a807100de161a6d2c06b037136863d38fd5061d367e1ed84ba9b2f05748414d9187a2185c6c7c0e708d92286889812285d300f41748d86912f0ec41b584830732128c3b7879885d30ba4332803f1b220b946cb82e9008236843bd8d85112e369477e86630cde367c16c88a11b51225e3bd8d85007e36441728d9705d2225c241906d1b3d225e01f8d91112e0ad46c7866305b141b617480411dfa3682649c36d071d22866c782b50a7a2282174c03f1b2201046d08c93241e12541e2804505d20b9433c855f20d9483e01f920f1b2148466ca835f1b2d483e172867aa41707040ea5209855e08c419151ed8aa2085c799497181be039c20e496b81c64102313c21503b9091631382a312ea1a3c33290e11e761a3c40d8819048a25fc4ba8627054625c4332920912fa481c4c1867512d60cb44c091ed19fd25c633286770cf212b42558f3b060a16842d480750c36039c30c496b8d1e0a8c332906b0652438487784ad22d9189e4b59207130625d4122897f0c4e1a3c905897b12aa07342e389711302174433091df12fa3f144068ef7203220142a0829b0ad619dc81d8f3b03ba33828efc3312092483410691de92e3171c0e686271e3e1ffc3fe87f720321d0c77b85411f8a15ac4be85f31f9e158c4b884910bda19fc85582f70c6a0ae2906c5f30af21862905c5330cc641742469136a41314d42f985791e1a158a903c50312e948162e890e7865a439a901c351203548062e891ff8cc21a92311d0e912e51886311859f0c4147f62e9845d0c3147ee7a784bca3f33e0c7a451e58d2a3d3c7a4479d8f3a3d228e4d0811eda3dfa122c975048a140c4c151298cc24182867c47b08fa05c419582310466009a84fd09f1ec9091612289790b2f13ac4ba42458bc20914336897d12ea165c4c091c30fee3eb44ba84f723ca25da2cbc2a90a6a206440d868f0cc247e489b906b12ee44a43d2880f1f560cec195816d20b207bc83442458bc21abc40687a9048a25bc22385bf0c260a144aa42458bc21abc40687350f5220247c186c523862604330824510161a0c313881910361a3c2ec86ab12e613444bb8473096e12e42cb815b0fd60a6c8678974848b0cb44aa896b050a17047bf86130ad610f4222844712e225bc2ec83e1239208fc122859b0122107c26889771e0225ca8fcc4750a6a47de3309136a3eb11141ed842aa253206440d868f08e2193c7fb906b12de17648944f2b8a6a3caa894c5351e9212dc4b883d5225147ce27b84d8a3df3bdc7e251eda3de16f44bf82f723e615f44bd85c323d947ce17b862723de170c4bd86631d8e0de44b9867d093e43a43fe878f090a11cc4bb84f712e947c617b8fe0a3df0bdc8f6c6270d260cec19f896d05523d6c4ba51eb86ae1ae28f4c56d0bbe)) (q (ReplayFast.packedGroup 6 0x3dcc0b6900302d23dd29d2c22104f64cfa9d1c3391f3d3f261a98fc8a6834d0418953a1893e4e5a9cfc5990c720c32371c2fd0dc6026a9cec6bb0db54e6e07991c0a733407c19c53978cca0bfc33e432786560c9c1518338a72b14f41c253938cc647b26acc1791ab14e469208e50a71f0434456538d845a4e2e0b88f72a713056c7b946e38e961b8a9c3ca750ada29e212dc03f0076096a9c2c3d70f754e0e2f887baa6db45040a0936ca70305749a2530f844a0a143e8930f24b14dfe2b5917ea6fb011c02485688e570784395870095872a1413d8a1c94cb299413d8ac2a6f70f641fc53798702122a9bbc5bd0d394dd60e081f28e2f1c5c0d946dd80f603240bb86dca6e703bc0875371805a00c4245536f8bae15329b6c3bd21814dae1ad817ca6d303dc08e531385564c4a3c8c7910a85437e33290dea6cf0d4c8825365867a08a41885363844a4cfc04b87d106ba05fa9b0c33d04524d7e0ae934d26bb3f74188535b88ea19421c3c025070e47b29acd20b05563e6a9abc35304e14d567c18f1b26a712f42cd8310a6a30d4c179534fa2fe27da919cfad129648ca9a6c15d266d4d2e3cd817284831cd412053499bb64ccc6a24181a66e443c0c047718ee2183239bc24102fe1c4c39b53479e961ea412a860f218b077c862534588e60f6c25e519d850a0d922a5c3f10c250e2e8ce838b0a954d0e1b8838b879a0e2a9a0c6390f753c4e2e98f12a67f025c2e68240a67b01bc034828ea677037c05153399bce35bc0bd8e509f67086414744158bc63eca202c405082a16da99ac65b07024cd499bc47307b212f299acf270a854cce06f80a6a663167c2d58418a6471794307531583a2009a787c3491d0d1e2e1a38f0e889b0d3498a405580aa1e2c226531da6464c7453d532f80920e7c013532d841e07ca995c0e120dd4ca607982d4a64f16ec2b691e90ee243ca992c43d083509c60f88270a6470a1413d8ad483db17fc0f681c7238e1592990c47309794c7e073829886eb0dd423f531d8502283a98cd1ed00e60f3498c531ba006009a7c9cf9303e54c660ea854aa4b3170412051ed8aa247b40ea51c5810602928a7cf7f1e6b1f343ec42d38546471407a8f35229e0b4a8e2c2a3238a075c037821524b14c5e2b5860ea62b08b47a05313845607ac0e3531184f21882987c17706c94ade2f292b6a61b07bc0e352438d0e490a985c5bb260e1b348e6530984f6088482d5307839a08948e84fc98bfe45fc0f8856b1f914bee3fb859525f54c16773917f26070f1c1d153018bde0a043b28faaa10b0f6484252ff8b3e1ae2967c22104fa3c7c82d87391005401623090049f97432c7e587d6a39b0a748e651bb8b0646ea2bfc6630afd441e3479106a37314748dc44a3827e128a165c3ad05951d2609b87488583053c160506b8d1e41aa7b6c5bd1ed94ade2de92cea36b03c495b4897827e225a8a9c0c7236916462c891529e4711cc791508f8cb6423a3f7c5e50fdd49e609e9278a503031c9405277819649da93fc3b924fd46b609c8122a34704ec8d15165818245923adc3b10eb514c60fe91ac837f14c40df46d78a621b5a979c0df25e54b9e1e392e6a50b0f34942525b82ee496a164c14f0591460617f91809e23173c78852d98426075a3f0c66d0fc1156633685588fab08343ea44c986e213223dac2190f6925b6122896ca4fb020493e42e980760ba2649c3c11925492606a9248a1330f0484c4f4587823d1272fc0371cbd40ae140902b23050a9e15392d88d6f1adc60085c114914bf63aa87a509794bee4a5830ca5f3057425d512fa3b2301286ec57d1d8e17cc5fed2a10ac52e268978f648d6f1adc60285f5149217345c485c717fa172c601866720c22fc46238355155e437487e8b42a1bb270c52485c717fa14cc2e58c030d1216342c7830902ba0cf419783110eaa1e9425e847121b91ade2dc8a490b9a2e242e38bfd0b96300c333909125f62ffc4e1906117e214cc34492f916861adc55785f9045a16dc2018ec6a5f715d478884091e651ade33686b703be41645f252f98b1a163c19f815d217a0c4297bc7a509754bd62c4858f22a13f9610c8fe4a5e7084c14c52f184260752932c14f24c94b161c592c5071d4bbe07080a6a4cb499494452ed80e601b414b52eb80e601b414785f905314ba6331854a8ecf10a406386df0db61d9c3738395000a02c2973c55f07494b96301843aa2930f348a452e381be41ba970c0e503714b7e070840f22d146e6218849123714aee0a892bb02310dbe1b7838aa5bb03948204c0981b602f2046c21b1811022e046808b0b6d4b6e1f792a0a5b30a94013516b86da45aa96bc43525ab036c23352d38bee0f842e985b6a1631a3c85852d187ae0fda7b6c28521023db430952cf8502183a317c661212d09d61e183a484df09d42d6826e84b3179412c459d8c6218bc2ce52cd8a5e177c3e652cb8aee45fa964c8111f5542e685c841ea357190c17750cf8c9e433a735c1cd1cd504960768124a2e704cc8b9474985fa46ac3a452c780f24b1a6d2c06f1b494b1e060809aa58b175c2a5529786d64a5a961c3b91f6d4b060de81e0a57f00c41da8fb6a57b10948a052bb802e003c0a883cf00e94ae61e28074a50301fc94052b78056034409a92b2a56b19cc07b46dd8dba026a251c4a302214ace01e907ca4ab) (ReplayFast.packedGroup 6 0x4de611493828dc703240d886e2a2ab11cc9bc45738d0617b41eb915489170f6423985c507021a0c2968b73100e423c3d187a120321df43dd878f1e120fec1fb85e70916080c1de80cd027e15ca766c56d1d9924ce2dd838107b2201c2238932a9070d043dc54818bc23eaa767c56d1d9d51fe9fa869ca86350c4784547d88e6170c8f2547b88e64792a3cc5f91e2551de99b8f4f1f2951d60978c2ea8e717bc11483431e9b3d348745471808200fc2ae546f8ba64ef2a32c33f1eca3d6487452938bda1aba937c7ff0f524ada3b4c6630ed13f5e2be86209eb708e41fd47698bea2d622b9c7690ae531462328e6496e7201c79390d696e30f141d34b6f850210525b0c5e118a21fe25acc5cf0afa4a4c82e85490c323f5c33c4b4f81c60a625a2c3d124dd2ce6142841495b70d04980450f835e143a4cecb4f133a13ac5b04a298ad643ca4ced46f1452127c5a28b390a062dcc68984731f0a1e843d2878f101e121c7d2833b025e470456d810d133928a65a28b390a062dcca328a290c9e11d45ac8d131f0a1e843d28743101e3e94357833b0c6a04bc8e08f5b15b60bdc891899c945313dc5ac8b45167228a45b8850316e61984a3283db1a261e8c3d28785101e3e9419d812f238212741c9842b088a2dbc2e8832f0d4928a659c850316e628a43fb8fad1dee3cb4a37c4f716b128a65a28657210228a2a36c51106ca10f413c861ea8d73eac3f88808a8d307247b05467803a00840b954658a062dcc2f68b398a022ce2a31c0bb0875465637f87292329518603c80ac898f19443cd84c702e5517e33086a2a8bb0f2c01c804301b23f92a2dce9d1bba120c7494ea786ba3a9a360c0970b9a1b02a2cc0a5238a08cc19454578ba644643268fdf2779515622985f71f6942ce11690b2a89b1d543d2815d07b212ea9f5c7a90ea54f562e9944c8acb3d849058564a77b1a3c9ea53958d124faa23dc4e508f549b61dc9394870f175c1c34f138d1a3c4a3b3c3af0ecd454e1d79152910f221c93650d78cb6435a2aec66d0ab94e9e2e993bca61b16c49d34f098cb63c22155c2ab261943ce2e390f2914304e445050378b8e43cc0e69036a8a7174c30d54518b8a50f2a27c3cf08cd463622e841f083646341f192a723f9513622e861ea89710f420f46698cd241daa24c56b287513e627c8466a88f19a484b544588e63072a21c5d52629510604b8a42a87b0e04a1e543f80d2119aa1ec43f25a150ee2f184450c1950e603f915ca86f0de42b59078a86b3eb4689543384520c3220ac5bf082950c680a8694871b0db41c6542f8bee10eaa16c4450c2550ae22385bf0c2550a62f0860ca1a317dc86853858b924e12788c45d1e21509e33486a6a84311142238b7ea3f347e4a1054259e62499a22cc5d108b1508e184832ea84317b47b2541d8bde5072a0fc5a50b56186aa0ec5ed154d506e22e86208cd70e4c215438b8cd60e2aa0cd2f5213d15d62f98574a4db174c9364ad9944a3c7c56c526d807200cc9de926ca7bb4f7435754178b7a1a5279cc2191e7150562f085ed17a5504e0228043035550468ee86aea81f11cc60942bb821a1c7c15d45758b9e15d2a06c3d108cd502e1149400a8130cb47a085a721cd0aee3a082baa6b3199c2a8935923d9022e0458172a68308942e09340a80f397c1785031a062416a952c08325491ef60e690f30f7a0af2988cc9308311aae2ec86aaa4770a7411281cd062648ec15e43fd812e0e042e390190efa1cd478483fd267e15ac21e9310a2a30d0c2f7822922a1501623584b8a807252c3db45758aea186aa00c5f107ae1f329ffc56b0ab54e0e1ed9382a7fb1ff43c78486a7f70ce43c5455d8bce15729fcc325247a379a48dc2250b96246a85acf830d8a42d499053f78f1648240f941d38cd6074c16a53f59e9e436298cd319262a01d28afc2ab22bd4fce1a98eb08e9f0cfc3a753f1a5de4ccc30f53ef84da1cba1c5d31507153d7e7af8f96a7db1bb405653eb8cd245c29f4c4df1d854f9e1a093d6a7cb02948e282331ee52ff62f98bfc83a7074c0e881f297fb15d45fe8f32a0eb19a483a4a6b8f4a201a504ca0914d609ec56353e39bf23b842418ed2a7c303748c8531b82e24462355c4d10d551646341859088f717641a482a907ca4e2c0b884d1046608c426584fb08f611f4936931aa7bf05c49d153d78bde3d928eec5ef27ad1fae154834727aa400c7ba463d86a63cfa2ccc1cd1ba116462c8863d0fd63f5440591dc8b2316642c853dd88d643629edc10d1bf14f669e68b6706822a428fcd1f910114f5e2f68aa0971317bc1a08b88a7ab17e47d853d39d823ad42418deaa7a301e4060809ca79f399c755835f1d3d4f3619f833d15954f2e106828ea5d74bac31053c98d1618047d853c7821a4f16755921f1bf14f0e7338df902f636029e0c66920c14efe0ae84bea4db019c01c803300c249b489d53bd88a649961f0841c87230f241c84a09850a0a04504516181da04cc8b042d785a2499416b534b81164d2a9ddc3571eb54ee639c87a6a76f17ec2b1532385024c8a9dac3cb07214ece3d487b0a763199c2ea8550a75f0a042f28612a62b00e401b855087174c541c5508f88e6423a9d6c3e5083d09062e5908104f6088412087fea75714bc2f483db0f754ea62ba917e8e8f1d1c4015389a7124d129d3c2a90692)))) (q (q (ReplayFast.packedGroup 6 0x4bc8e082f709ee13ac6088b1f09b24f1c4fe40b381260d2409791c10552400c348829f0d1e0aa41a48f5301264c3441184eb0d2204bc8e08eff20b2083c17b900309ee1904331849d192602cc03a83ab09b23b849e28e151da603b424188a089ab135476540b38d1e0aa41a48f5301264c34411812f0c8212743318c93238219c427585030d2213dc0598e9103123a5619c83249d230d2409791c103560cac6bfc3391ea9287e01281ef074913561ae8e66865705a40b6809320b20d247a9820f064208c499793f6816703640cf80b301b6035419586210b4e16d420e931d09aa3a7a411c6731e750a7e19c91068127158404993990f1508e601a8033006e37446af817b1c79024e097834905521584882822d0f16140c0318061006a00dc03390591ea6083c80184f70d1e0cb4330829f04721c4404988ad10d6240c15d89428e2300d401b885f124223d444d82bb839a099e0868dd08473018c3308061006a00dc01c8067102a20fc40f882d10764c9c0e688450ba217e46e886a319c239d42db83810906208c73d83ff0cea1862049c2a90692400c82c8f53041e15843c5832d0cc20a7c01a8039025e4414116871102b600cc01b868f0126225442988a3113e19b411c85c700c200cc01b8267266a357c448817b0c5e464471e426788e600cc01c82f704ce35dc241853d1afe19d46c14267847605ec1b390a90eb908e62e385e70a5e1a0c17b81df1ba2328c9e28d471be21a8411d82390a7a37743f082670f8a16dc1ea87ce81270aa41a4900320b23d4c10785610f160cb4330829f025e44143888093143d0a7e03180610022175498c409380c200d40198037012623e40e68dd11abe05ec04b8e3d119218bc8c84093848e00d4019803705ee04346e881cd127214bc33682bb053e351c6d78093012a08ec0948ddd0e02099437680ad1b09376e1dc907a912f372c3d1473b8bde0d0413d873b11dd15862b08ddb0cc2225a6edc4f709d6136244bd05906923d4c1078f9100c23ecc154868f112e3cec33b48978692018400890591ea6083c0f98f91226e225c01a80390e22003403386750abe287c2808c99017a13ac236945b1b2a3a6474b842911bd225e2bc85f3262515861a48f5300c23ecc09791c10022416410781f30aa63e4438882a90d1e376c2d685f30ac23d5419c86611e76225a6edc349025e470400890591ea6083c0f98f9100c20aa43478e91299a376c74a4e9b8c8219da74acfb31e1a198419c8e949d230d247a980611f6604bc8e0801120b2083c0f985531f221c447488e9b0672198489b93130cea157c44bca1f1932225a989c4970ac53a6e1a48e95a9923a7a748c1890e2301841a48f53055204bc88c87111bb713ac8c84c9984f60a144444897806a00e474d8e951bb6225c748471180c200342808710943f287c89b885b203e214c40a810d02b611c4275881509ee217c43081af02fa1c2c7d684b8943f0d247a99059025e168429985af261a397c4318067007200d480f8853102a216c0868c9d19320e0429e8857194244ec33a92348e2302f40d542ab869213dc097850923820aac19c870f89b23b0a155d059069204bc8e0920b143e21ac98682a91ea60bdc0ef90030cc244dc835896908e23dcc0d78a5102b605b432f810d20d205f415593130e221c3c53c8a0f0f921e3c3a185eb090e448c24f863527fe19daa6bc5830b0a01d2a6ace6702f605dc6fc916d1c69534e7e2899ca9a33e0c3628ff70c5641caa67c05f00b612ca7dec5f70092010c1f08fbca0ef198483b5301835e4c02a66c5790ac53f4e1108fd2a267172c1a0913327ad3e6647e86571f3123b647688eb004d3e6646a8f99128d532e04b8bae8e8f196489187470d2d41fe83f80aea993394ca63c35d1d614ae602492b8a98b44c411685ff03e244140cb82769d673acc6f384831d7d530e4048f1b29830cfc8e646cda4f61b3498454bf8c6612f2a5ec225068652ee2f7874ca97309ec74642bb8d0a11cc32f82baa96f197c89154b58b2a3d92a59cf971ef21f82a58d493101951a61e183a6a29f18b434a4f8f8f9a453c397856b28d2474234dc52d0b863e3c35a46398d360c4a2c5c6370c5218c431c858aa95f49ec9f59322a95b406487954ab844a3c7619f874d8e9a52ac3168f1ca9573d94312874ca9531e9440787a71faa50f2a53c21703ad0abe15782310655318604b8d5a8b0317bc7dd8c610eba18942c04ee987b23ba2887cfad1dee12ec25c85930c663d92774c4bb221e3ba2a52c65f021a0af2a0cc5c921954d6e04180269df71a349ad47578c7618cc1a187571df54bee31d86330c560cfc97ad2f528324bec34a50c58cca00dc01a82d485af199416b47b98bca16f434a87ff1e9609f43dc90c51edd3ed62fa8fb4a94718ec25e4c61a10231847dd4dcb8a5a372a3bfc5c50efe3c22a05c6872815525ea4b8f08a943087c7b9549f85224c74a4ece930a7a39b2a4dcc53035e27daa4cc0d904ca4f2aa4bd0151f294c462e983e10176114c98892e4a92b090c065823ea1533eb4854446b9a2611ac9495493a0323c226e5c5c71b9552462f685ef1511523e2f085ef156552368bf8abea9171fdca44c94b1dee50f2a43c34121e150f619f91449eb33d647d5477f8efe50f2a42c51b09953d6e2cd8f5a9e033c043d28f18a28b3eac35985952289) (q (ReplayFast.packedGroup 6 0x14cc29c94a6892b18fc33d43a78a6a14dc24a83a68eb7334429e8ce28e7716a42d086191fe6039c81f44a78c9a14d429c82ef0faa4562224c5df0bc62f721e6c7c50a6614d439d8a150a122a0c836908b0cea0bfc92f83ab07a20f1c1e69251154233846968d271a3a345c020811f194604fc24184a715f61e543cc81cb0e4a3edc224875a95432a0c39d85330a6a422c1e682ff0cea41b42998c071a5a345c241920e950b18bc5288381146d2a0e39d8a150c7e2a1433b8a831a652a16299905f095230ba540c29d0571285639d85330a6a28548458675149a0f44540873b0a6a14cc17f87c5189e314c589932714dd28563e285330a6a2854627922318a5285639d87c51a660c0450a828519f21ed414c80d91902039c0718c911a4e333c2238445035e4592541d25f19c214f490a8d1695034644912473b8c9a18fc39d4a7d99c233e411d8c80949b14cc29a806d00d6161a50dc5330a6e4a9a50ac5330a6a4e1a508c18d05d928360d78cba9203182c67c48a18a6614e496c48978b5216c41a99221031609ca411c64d10451f164a887c5261a2dda3e2c64d0c7e1f1439dd23f0e7619ec17682f107a60634915482385da202e0c682f08f8f0a7432e8225039a416c81a82b88f8b1f1418482ff065d1f1617f853318ba484c58e902914f51d6633d83d31ed11cee29985350c7e084433d873787a6161a386c3cf08d915762998537199a19d4953922e87bb4e3c4264367895244221a2c3cf1fd1095e2de8f8883df3f147bc855c816738f46ad823b1c95025604982a90692400c12b866120d64c3434790591ea63bfc27584f7012a04bc8e09093226e3dcc23b816d08f2009c0f581ef068a135c1b392d307ba02ca302c66d23f10f7617b81df09ee0f74302873b150629f42018a808c0b286c508840314290f7617b81df09ee0f741a0873b1bde04344b2895b12c2100e336846a87bb083c347830912da04346f78605051e526407180e71b0a371c7868df7035e37cc2148aa086cf095c1a48f53055213dc801905903be024c9868095025e470477f868f2126198489b906b1ee611dc0b68479004e07ac0f7815b05ee0c2414883670bc202cc1ee866d0ade25b4201810d1bde18166ee835d0312371a2b7c34109ab0a047464403a7ba2a021eec3dd0806043450d873b1505100e4b6873b12c90f766f78ddd06820a145064367812a41641a480930552095c275850320064c34330913708ee41ac7b9816d08f2009c0f7828b0cda04bc0ef91c102b607ac18480b306ce1f842b5848d0ced0d9e3e287c70e1a202c9f3896d158e2a140bec10d035e05f21a2d45f0ba20624148829e84af095c1a4812f0657470419c42ab9cce3b842858edc853f135474f425781260aa41a490031ea604bc7cf8f55220e0cac3208673093902ce04a8093261a0d2415490591ea60bdc0ef900309ee198483591371ee611c423b847902b605b401381eb03de13ac059825706821cec4ae8a4d035e3d7a12bcab1155a179c33694050d5d02ce524873b155d025682c82a90692400c049930d0166198489b847720d63dcc0b68479004e07bc0f581bb02b611c42818f53025e470417b81df09ee13ac14f8bfb180a2bec4828901156a30344e68a51035e09ec11085eb06ce1d843af8f4b1f061c3412b84bd02fe05f41ed83df07ba0254083907e853f41641a48f53041e024c1548eff09d6400c98680b30cc244dc23b906b1ee605b423c802703d604bc8e0868f2126482c28184f706120a7c2e886a309ae4b4c1a28403055615bc58b8c4f051e038c08681af1b8d15be18482a9069213dc28180b320b2400c049930d0cc244dc23b906b1ee605b423c802703d63bfc275829f0d1e174435184d725a604bc8e0920b068a100c84982ab162e29d4566810d04f63772155c30905520d2427b8503016641648018093261a198489b847720d63dcc0b68479004e07ac77f84eb053e1a3c2e886a309ae4b4c09791c124160d14201909305562c4c15d8a6e85570c24154834909ee140c05990592006024c9868661226e11dc8358f7302da11e401381eb1dfe13ac14f868f0ba21a8c26b92d3025e470490583450806056c84982ab035e0aec5858af10d0a0f6c68987a30f4e372c38a90a1150d100e4f18969137a25b44f9868507b6225c68943458afa3d8214fd0590692024c1548eff09d6400c98680b30cc244dc23b906b1ee605b423c802703d604bc8e0868f2126140c148829f1626100c4f6429f869204bc8e0850301661a3c049930d05523bfc84990592006198489b847720d63dcc0b68479004e07ac14884f7263a377414f8b0b021a278a14fc3490166140c82c82a92006024c9868661226e11dc8358f7302da11e401381eb025e47047a9868f1dfe424c148860505564c7410784eb03de056c238910724160bdc27b83091d3e1a8426b829f068a0f84886434587de1a142e0812f263a39b467b8e8d1c0e377401e813324a61c0c37e87010eb23ff41a282210ade263c0e689f326b23d847c784131f720f7c6b480bf013515be01785c1021a06bc39b8b1b22fa0254101856f1f6d18161488b1d13f6100e98e810d1bb90a7e34282910c0a16dc8d883d508060ffc25e85510f461ea414f882317c22b546e58c5c904717042228bd91552527c991429f9d3239e411d8d7c816702cc28183491ea6) (ReplayFast.packedGroup 6 0x1341329191190901462418124809b29dc66884e701122f6464080c101020134028804f14361c143ad8cbd116233141b583990df21dcc00392748eb733a4648470599020304040864d194e1c1464140898c96022424e470583220bd2273c4a1017e41040408cce8943320404084a10e0a14a42918cca89433204066864b094212742738e791a4d128664080810eb629dc3c984a11992149c695479394360de42d785a10842149c66744a18a12032c0608081009a014450d85330a6a2b1c6428cbf198a3344132836b11620e645cc8c290eda0e043c984a0958f149c6974a7799021c1606580c1019a0204382475b9902032c06080cd01022f64382ccc7191a336c6784089878648d2040c051143603240618a77010231ec6328cd104ca31fc638875b18f20dac2ab8ac718d2022463580f10732466c91b408994361d6c63c836b0112319c3829252958f020406480c3034a3192040ca7701022b1c6714897809a014463940818186020464847df9fca129a3adc4331cf1020604080fb14ee14c6326826519ad03ae50d8379112e155c3ad4081808600cc0408f7514ee099466885390a664b6402580bf0c9a334c21a80bd048e1f7c67a8e79025a03ac50d85af0c9614d46528ca9195632b44629255037a0dac298899d099631043934e798a6a14dc13a4cf594ee33446994c41943600c42998535037a14f435e8161188133461e88cd099a729dc040804300663dd429c853325b203ac92a8cd298e731cc0914ce786d60e5266ec04d0245334e53b8265009a013c05f8cdd19ce06f466980bd048e1cae395812299a701340288a1b084a10cc68c812306d631ce380876f072929de06780d114ee31cc678808124aa33d2101c1f5040e080c66946e1819246843708d149c7b0ebc7db4d5587663eda669c5330a72075c6694d1d82ee3ffa68bc6cf1ffa34560bb92988def03bc37b4d038b5216c429a8539041e07cc78b82e101ce426a675ccb702ea327a639c0cf019231ca672c041007e339238bc71724cd338e068926099b709946744cd9867e267266bc19d05e9062e29c8537008602040c54a1b9a2e485450d418b804e192c326818b030a041250dcd171436417a668c5330a6a185c7b449019a6624046934cc380b606e2657cf3124a5327628d81b895cf14a496e40fb808a03ec5734c97a2c6026264ac64b008a012424e4c7780864332637c1fb05f9059e383816698a7168431f877f0d49313e20792ee981b49347774bdd829a4b82044c04301112f6629a853728d12c7e52a8097172d2b9e29c853700664d6a132c20d04ca3e42558c0ef15612b5609b914a958f02048384ab18276043a541c1fb03c11d963b28f9694ef030c0678c86942b17842f38a768eb314cc29a863f0eb219e23f5c7eb008e16a42d8834d1fd61faa506d0c124cd1fae32687ea811300d429c8537011203d4013493782aa40f2462ccab195e155c65648b191623312461c1531e8522c665e8557199921b64368d32912f345429e8cd890db33ac2ab8d1c8fd7157488c47c784324c7a3bfc2c7243d1cee6998d170a7a33822aec16902da3dd21e6cca3248a32e21d3c1a106510a3610e85330a6a18fc845900f142908ee87994032399060e29c853303060f3431f903b03ae16842d485af0c9a08ec39d8ff5094e423433c867b02960e9c91686170f8e535c4b880df01b20a3421d9329079a060c846922d0c7e14e4299903b03ae51d431f86790ad619ec299886d0fd62b9c5788b0709522bec3bf855c90db18fc33c856b0cf628dc5218a5f095229443bf8a6e8fd71f0c0e68a8315391f1e2d7864d0a66168401990c5128221ac456913b039a2a0c46d473b847614e42998183079a18fc81d81d70b421a8c2d485af0c8a0bfc181886d112e186482f8ff301ce148c4a1928b251a0a3c7a189370e761fac456884d039a283239dc303079a16842d486191fe614cc31f903b01ce250c43682ff05ee09e4458873b11861f1c45648b1918a22c249bc3cd030616842d486190c7e1a8c82f8523126a24dc39d489784760bfc90f83cd0b0648b430b863f20760c0c5428675112d2a1606f928b1ddd21b618182ff079a18fc0c1903b0a6621ac4368a750e76185c2c186751562403c916922501be29bc542811f12d231dc64e817b198508ee1e681830b4216a430d861f0a7214cc31f903b03ae1a8c11d909708c6467c053867b060629f4558c86b10da535a11dc3cd030616842d4861f0c7e1a9411d806101ca444c17f930d065d15765378c4f16261f0c565423b879a060c2d085a90c36160c31f903b0d4a051c88982ff06060cbc945928d1dde421c11d8935126e535a11dc3cd0b4216a430d91130c7e15ac29c85332076075c651823b035e2134986423b8aba08ec52847c58f8a2a860bd81771929051e8c881469507336c63783f519ad28562d485a10c3d23163e388c4942331d468183f51a09225e2d785a1083a349c6408d17112e1e569188ca283071e540c182ff1ead225e1fa8b92847731b465f823b19751e561e685a1046a4c320c1c1830f2a444a411c21103e51e563ca8d0e8f8b355464b4795894e1e54326863f26520ce20c1c5350a721f142538823041a07cc6878335030644c2411c7c5094e193450847c5879a14d429c8823112e08443e248978b52168430d47c5912e07ca3cac63f0cf2))) (q (q (ReplayFast.packedGroup 6 0x20b437c85d110121a947c1942310aa44c40ad90d9098a217a487cfe71f55221e00882670d6a1fdc77b86f90f260184032829910ce3f14a408865067e09c442a46f9921e1e4a02bc267105a004432d87930df2170c02b88871f2a1fdc77b890f8e7a3f1443240578022099c37c890f00ae219c2b68c64922f229c0868844921f170c416865b0f26525c34a87ff0f52221c019803910ae219c20d843d2851221e41680330072215c9d3888710b20f94a3d885e80af170c348882d0cb61e4c031806100ae00cc01c856b292e1a543ff87a910ae106c21e942910ce174c8dd48498bc2183a37cc84904ce1be4008882d0f26243c4a785e122fe15ac491880d1f560cfc48b80951181248e2dd8033007240643d48f090c1a4c9446b490f921e15ac42482670df220b4008879300c2019414c88670b7609c4491885510c20cfc31794812962215a491c79304e2215419f9481101a21743d48fa728762162487d17f1093099c43282670df21e4c2f38267002220b401980391f8a203480c87a910ce16ec2b68f090c1a10f420d8856907f1e4c03280611f8a20343e48347226219b4133801110ce0a647bd81df033e09ba37cc8690bb71744a2f42678022171c2ed81cd04ce243c37c88490e7a1e4c78f87f71dee3f1441f46f9905a1e4c0318035006e00e403386890cc21744a2f8e751ba233841bf837b0906042c0848e7b0a2e12cc24884931e7639dc702829b0df247bc402490f905a226e01a80370575099e2ed8011039a226c41681cd006a00dc133884484e308b41a382709137018401b80650c0e0a1414c8e6c8bb700440318061006600dc03280670bb622ac44d8299114e0a1448788910c5e227440f81b9035e02ca487c82d0072237e1c08e929137176c45580110b8e20b432d806300c2019403388df101a202480c877d1f06226c448838121ae3d6c1fe881e913720b4019803908424e9c44d8d131125176e008882d0cb642043fb8ef70bb6229c46fc7930e7a3f1445145db905a196c84087ff0f521e4c2f091e923924dfc4514011905a1e4c01b80390022227c1c68ec70cc6153c45588a70ad6214c32b85e1239100460088863105a197c3c9803700720e3476386630a9e15442bb85b910ca21a450a866d215500463c980370072176c48787d91dee00441c686630a9e15dc4a6866d11bd00463c9890f0fb63c6ca6080111f06176c416893f12462b1c46949238bb231da487c5db00c601840328067128e24fc5ec88d30842248c4878c41117931de031806700ca01842108923105a11cc3448033006e00e468984b711d20f5430193a70b6e0a6453e490f8f2620b4239865f067e0a74a5485911a26243c33688e91f4e24e25ecc5db128e20b4563c83b006a00cc08680971a8d28a674983f51ad1251e3c9803700720e34331854f18e615ac47f45db806e00e478f87ff0f921ea44a38a290cc615442eb85da9453251c78f87f71dee1ffc3d48793127a23fc2b58ac6928f3c7c3fb8ef70f2600e4763873d17b1176e2d3859f0d221e4c03080370072019414c85db0cc6153c2bb856b11fe3e644a3833b1e521f8247fc5e11efd23ee78f90151dd923d62e68fc08917196c24548df8f263f14357894d0bc21cf44a748c9a2fe07c433a835305d920b6416901f0f26225447f885b1e3e1ffc3fb90191dee3f1447d92cb22fe28a447c482d90b631dc80f8895039a237c4648033006e20b404b8d5e91bf1e4c478885b11ea17842f685e711fa237c7e788fa91eb10844788095116e23d480f88950f26530c7e84c77871a23e2639c039127e3b1c4a74011802200e42d3822d272622f2638c5790ced31a62e7854c98cb45fc43244218bb200cc01c83e509a21082620c093121d2f667e28938958f3f148bf893894ef14b480049358b9242123c9c3550f251f7e6d084b88fab37146ac8e1c8f27407c3c983dd90d6240c1ee884d071a2504456806300c200d401b81cd0d8e236c3178935037206bc6dd47cd82ba48ea3c9c84d203e240c4a988ad21d21fdc7d6810d006a37ac6fc83332262056c26290d912551dd61c080971ac51dce19690528eb706bc6ad47279a8237040bb8db48e0b22f41c688c08d7b01e40608c9728c114c629687cd0e5e416a273d03121e5129e2eb8663262912862208ece878319941508efa87330e04776438d8cce510a158c047008a193c17a418b808e010c2da85ab04ed051e1e0838c815705a41589118809f031c95f404b932a012c28089908097265432986610cc6267c4c9899b28fa13dc4cb400b9962002c0258ac7017e051c005404d8a4e4642025c00b009a013c02580bf0a364642027ca1b06f216bc2d08419224e348c0638c8e8097129c025800b009a00cc0c5804e8097002c02591ae809f495c64380c719e1012e05f92af0099002e0268081094202042988cb301e2139c0408cb3009a00cc05f85330a720e6464280c500fe32fc96c8cd11976012c005804917b20f0c3ef8088809714e41cc85350faa06aa005ca1b010233141b58ccd0096013c0188cbd116206f400586bd0eea1c9c93f80ab03c514c6040804d0a621c1466345318102031c0698c850a6232fa382d2df1995139e040804d0036495466544a1998e031c93e8c84873300cc29c853718ed0136640804d019603046438081032632fa026c4a7094232040608081017e) (ReplayFast.packedGroup 6 0x1744a2f84cf0126089c46d892b047b145c40386770f4615aca494227801e1744a2f80110bea1464811861e812700a42788902801f19841c6802900ca019c049890309c6003c2c3836711e1024e0e7862f005200440308065044e223446d8951109a21ac149827d0125089e0e7862f0cc20e34032806709c613b400785870cee127c11388c7211e239a113c065071a019c33084e3001e161c030862f09da11a40e78039044e2344493892507021282007c4ed001e004c03385fb1fb613a423f83a31de20b9c2b44227839e18bc330838d00ca019c2c3867706ce127c84788cc839f0e34014806300c2019403384f11285045633291d4812700cc01c877480af171c2984035868608a49df4029844e00d40e78281002201840328029052e024c01b8039203e015c13388530b765274a574057844e00d41148309039e0a0402b838d0bde170413691db0e5e1f641ea9259275e0fc421e823d022a234a11ec0330072176420e4035a03e00d411381cf05020d04008806100ca00a414b8057012600e41338855047a18bc42d88df10ad08f62448f0e806b073c1138281002201840328029052e3a2c11381cf05020044030806500520a5c02b838d012600d4019837f047a1c1412d883a86ff089c0e78281002201840328029052e00d4019888f103a096e6ee8d690ade05e418d8e22847b073c1138281002201840328029052e00dc01c949d0f85073e008806100ca00a414b8057071a089c01b8039127a073c45f8773114e219c3e18223993252720e7c057071a00a449e8661044e17bc80f88a70cba49ec14e87530ea23f540e790190f1e1d0c4088633108a23f448b9123057a0bdc1118f0911aa10847e8892680af015c014801100c200dc032823d052e39b211ec0930052253c140822680af024c014894f044e0a04049901f1156015c434423982f2388a02bc0930052253c11385ef0d06004403080330072019411085c1039a0a4c49f8e931ad233dc331823900ae1f6c46b83f30f9d08e601b8039262a153c2dc9316839f0a748a84115844e08842f788911166416c1a186b10e5d00a611382390682116411085ef04f615349f3880d1e96095412d8fd310221b2c0089023006a00cc0148037007239b46ee8e931ad233dc3f38365040208f40608079027a05ec78183f301361b7c37a87230da604541bf81ce8a9b08e4049902f0cda08e400885d123be407c451423988b2089c13d83410bde024c11c866d0a9a17441c68011204600dc8ef8e6d039a24e22a6c607129a31cc198930903be1cbc81688ee8473089c22c8011204609ec1a0860701261f9c9f3880d10221cd4365930906ca31cc1c682391075116622c8093240221a222cc09308b221a211cc035035a0d7c11c853d856a377222cd01f10a617441c682270022408c1a0945f23be21947cb88091f063c6c3eb8855102a1224267845910b61c446898858891320540318061006a00cc43081b9035e386c8694227a03e004443780931116018c030806500ce214440c887b00220e3444d8884844715ac29e867d093e1222049c0110df2178404986310a9a21ec80f886f0022214478f87ff0f521cd480c881300c2181c03282930b7a1a4401a8033005200dc14291c91eda175c2b5822704461e4c44281cd1dda1fec6ae8dc906f64a6c084939c8a9b153415486f9012618c42b090c505ee505c4018341050240722b0c54d012618c437c85e10ac209f47b7856b0ca64b3c6208793806e00e49b746538f2615322b0c54d0022158442e454d812618c437c85bd0a9a194c67e88548ca70044428854d8df216f42f080110a9a21cc11290330e99175e00880370072183c82d856b26de22122a6c0930c621be42de85e1006e00e448d827d203e223c34a92cf0ffe22f43d485d7262e1532318c6530cae195402b88f8812720b41a088990022024c2b088cc8127407c04988090d8a3e54a0c8894812720b444c86f90b7a17843418f671f2e1894318809311e224443dc88b512111ee69c585ad0f72217245acf950ffe0f64a3b87bb02b65282049c093113120b6008882d1133004445a887510e6407c4379033002221ec7ca87f71296226245ac6f90b7a221c48a83410df222dc7ca87ff0f52195c2de8693133a22e414092b7082a15ac1d088b4922b1be42de88b3110f0d0c44348fb8b9214b40e689151dda3c7c3ff873511f61eea48ac76b0ffa3c7a47dc3f3048520fe2f994cc8df320fc37c885a910f08a4a5d483f8b961be4008887b0bde08841a0874d116e024c47846f98df220fc80f90e90ffe1fdc39a894b002240cc443887310de22668e68850910f004481985ef110e08a4358488780723b1c45e888f2612215241fd0e90fee3bdca43883e90fb14fc428483f802220b62b0887c8f27024c44c46f98022222487487f71296245480f88a70df2158445f46f986861f5a2c8c5d310ad14fe1c088fa8903198c2a74271927a129c46a426790d20e344314011a03e004202bc0370072175c2a8401184ce214c3c9806100ca015c14c886704e2215419f829d2902202478d830d043e00449ab886480230194033826700ae219c3c9827110aa0cfca40880d2032214c14e80110b7620b432d853b006a154c336856d0b0e508c2c8853f090237a2138c06500c2015c14c826704e220fc432405784ce221c434866100ae)) (q (ReplayFast.packedGroup 6 0x1fee81384b88f9f163c2ca8f590d291f367ac94168f1318042fd81f2889f04dc09140b180f2030436f86eb0f120274058827d089d1ef61a09300828b19940a2454f8082153a3dcc65d0f991e5e34088fa8f27196ca3e47758b1e3d6a3b9c68526f11d5e32b947a88b3010422c42c9a42a0b22323c64705251d4e34790b2809f00ec02747518bde1d5a391c65b22a9192632f86488e2f195c85a45c58b8a4cd2087c133021d1c461d68ce687d705d4558406787d6019a0fbc1f725811c1606192668df30304a3046f78cca42c2168c66505a11bd60a781510cfd0ff632d83fc8d371a1c9a0414585420512169c66505a5194e2e9918c83db08ac0f64649853a448a320c65d247518c634293828c2b173c5fe45d78b8247422dcc3d123710b2e01882ca8b2300341e9821b1ff1043e076810e8ac30dc4953454f81a238f22a6c3f5071914fe09980ed000a491a298ce5306b63a9227cc6c51e360a74865858f061913b687b9125065a4a3c87744e9865a1e2a273c6410939138e04b8d56894f201c7938f0885ab199416a44a18f2e1292244c00d22be3e6a240c57b208d11a60068b4488b30ecc04744218056345a1cac0c30e2d0016376876f015e00141ca4301876a00c406881410d9d0b260a883cb096619cc33a92b505820b2423b92c485db0c041764415825e12721f9c2f321c60bba1f8c00d011a185c77243dd8176180c812438d819234521c1c02d005634ea149c151230d09c617f86650552397c16a423f980e073432e85c7053a089411f90f30f7a1edc3e0894b0e720c4c1218179139908fe1128c07039a171c2b582710d9a2ad414987450e6a08fc9838279181e17442fc861a85270a74603865d23e20ae2138cc070b8e304448290cb04cf089414e81cd0cba171c3ff87fd0fee406439a874312963bb411f949504862a0415e8313077208140bc813d0ded08ee32e822509ce40dc1ac823a84b700343248fdf1f6109466f5817b1ae1092600f802302e508d61118e5706b23932111c35f1d4d02e61db8382811f00bc88f4067845e02e40474065888e110459a40638eaa3f543d28803097a01862c686988073003403a8fe5043619e201bc00d01ce02347f28678806702549c5847e8053173c2be92e8802704fc252900d24a5004600680452025003e32b90112641003680f800f0026019c031826700520034019856b0022253c46b8793127e15b44a693b70a060e8a008c0330ad6003401b80390446004424088d280230034111806311aa004443a828100660184032829704b5088e019856b002201840328063052e00dc01c87930446219c428886305025272111c0330ad61e4c008806100ca018c14b8037007208d41118884846b00cc2b58793046a09242f286590052099c7b692cf11d21114278892e849300cc2b58793002201840328063052e08d40078037127a326419c8e6a8067018c00682350066092443387c304e10926019800d046a003c12488d710d21f0c253893e849349bc8c140338022018c1338235001e222c44488770cb2178c8e48850801b018c0088061006600e40328249001a0a5c514400d84ce003403188eb00220a0443b424984ce003403188eb002221dc140806100c60044032829704ce018c030806707de11a474c400d801a004403188890bc608d4007888b0cb211047b68850801b0a4c031800d087e24c42788028801b018c0078293129e172411a86590d0217c4030806704ce0fbc2348029001a004405e806504a2322c83987ff0fee4e14a058297117e364c1a582491b3909461498063001e253c2e482350cb21a04030806704ce0fbc234838d049e09441ee94010fee1a521eec06300220184032829719dd0e36031800f129e1724030806704ce0fbc2348029046a3f2c45f83511d910a4e030806700c6099c1f7846908820a4a1bfc5bf049e094420a94010fb10a4e031801100c2019414b82811d31099e28280298052018c4a8800f12a60044446823523061ffc3d492b70ad601840328297006e00e413384811281099e0148011111a003c4a991830ffe1ea495b828104b700dc01c949c846b00a4456850500c6229c008886f001e22ac2de8893046a227422293af0fb61b149bb8894846b00a427888ac80c7096c007806311561a04008886f00723b1c2bc889f046a228c32a85d30c2a17ac4488853044209ec120869b07e63a4a12dc06304b60044437902310a609ec750425b80c600444378037007215ac12d889f2046214c13d949c84b700dc01c8c6880c7003c014801100723b1c0318953111624fc80d88690d9a0d2c4604063801e00a412d890300c6236c2e9823480c700a4032806300c2019c01c8ec7128614fc435425b80723b1c12d826711f242dc27e892084cf096c008902304ce21f443d4267801e08d42e985b920361964030806704ce216ca1890b70ad6217c31084e309f1099e366853f069622da12dc00f046a174c80d80391d8e00442c888d310ea1b341a588b2844f47340e6894b1009003e008806100ca003c12d8296801f0044113825b1932003c745425b801e4802113c00f044e48044334227801e004442882811d15003e80f800e839f108c26b409382f605d46a5400f865e024c330800f071a018c032806706a2406c7ed85030b0e12cc33b4093a03e00a41ee400f8052198431781cf001e) (ReplayFast.packedGroup 6 0x8ea2a5c5e1044a0a1419f826d1122455c3ec854a9137085c10e82d49133009c4ce4895853a29da013c1f1004d224e16281d4910b04e4252900d23591fee06692a88dcb14440bb937a87eb4a6c1fa86e48e7f03c40b2472b8a66198c328439d8e7e19b4154868f012a217c1a48eff12261cac6198661226e275452c8857182e22148988f9f15760cb42f7827b073a424c5f487fb021a2e646ec862f1e8630840d78dc2910b19b404a872b186627541a4891310be198489b8857182e296439f863302b62064610862f09da2e641ce809717d204340c04819a14605f2395c66d012a1cfc3128a5921021fdc77b872b226243c455d472b812a19b40ad81710e551fee11083d9274a173439c859c8faf29ac0be473f8cda02541a0873f22622aea39fc66d0e7e02544ea833b0552400c330885f226e215c60b86350c660d0455d878b0fae0cb41ce47d782b612e43d087a70e861c545f48763a96e04349b5473f855219b404a8c3306822aec898931b02b61cae60b86250c661fea385c17d0d663eac3d29100873b02545804231894e43e484740ad8f461e9c7ea869a800707e48ca86eb015a0004001872a825b054494e40278bfa15a41ce80bb06a609dc117822b10c2009c096936682fb203c7d5823102fa0d4c7654231901e520478c82310bda17bc3854315878610cc96a4231901e3e9439f8231101e3e5c5ed873d06291cfe39f850104621d8c2bc948c8ec71404118880f20aa1aca39fc80f21e108c60be85da83db0574188417d8e7e07b43eb86a102fa203c7cb87630d663eac31985930bba12dc7d687ab0462271c3efc6610af24124906937d1fc219dc1e78157006d1cfe407817d0e7d1f5e0f6817d101e480439f475582ba1f4239fc5091f2e5204356828b1f4a3eac5dc948f1f4e2faa188c80f0eaa0c3c31d8310846718ec1874231835e51b20f6c80f290220041188fa50d663eac31285890bde1a5411981ed17be3e9c61b423395a62a9c7e78abe8463203c7d5880f1002162411890ff0d6508c64078f97181605f628484b502fa13620f6c5ef0af252347e7873d283905f60f6817d240107b6407817d100207b411894810a123e5c356828b08e63e947d585930bde12dc11994a911291c2e552850115790c661a99180846314247cb94810d5a0a2c7d28fab17be17bc8768c3683db51ac2c4869c82fb0c6440090e902fa056c40794811f2e1d548a28fab03da08c44ce873d113108c628484b52262135c2e9823115a21a7c18e423189ae174c8ef41ed8bde177421294811f2e142425a86ad051614d49be870b0d1e135c0f684d907c21a8411885b68e17224c5494319901e52043aa83190e164514875470b8a123e5ca4086ad051607b440c431982fa056c4078f970eaa12d48a28fa51f5617bc18c870b0e7e44c4551473f83da1f5a385c99d0e7a524218cc50909b105f628484b502fa136218ad41d1f5505f640787df096a0c5444d817d0a12135c347869f0d421c2c39f8f2b06320c84717473f901e1f7c18a889b02fa520439f88199f4a43247d5473f8fbe12d418a889b0a12135c407817d0d3e1a843eb870b901e52047cb87630a121ab41458fa5063a2a8c4dc873f14810c7634785f707c2114ca2a8fcd04360a3c03680d912e2221421d922d25a60c74786417d896a142426b868f29023e5c356822d03da0a2c0be87eb25a505f60f6910f0e163e5c28490db065a3e94576817d137107b639e94810a1212d42ff937d0a6a08b43478fa509b21a7c350832d0b6e4b2c26b83e710320f8c795865103da23b423c8bc49137203c7cb899d29023e947d588990e7a224a44cc5ef29222a347e78a928fbf0c5440787df29023e947d585890bde51fc119889516a62a547d38b3c912b22549008a92912b4804449cb3b1f4e2d42119c5ef0a1212d426c878b112508c611882330d1e2af433088531e49224e900809515791f7e4078f970a1212d43568fab0bc20a2c3c6d20109b10c564078755062a203c7d543118fbe0c4431a94b4890f1e343a0865f021a19248eb8486912308942f0828527de4962447d35d268922361ec91fb20e5095619e825483a307447c9488b9f9a135a444c20b26e91f5e2e891de8af73cc494a41e983d215ec7a8458b86ca24a43eb442787a211ba12cc15d289a0c4a12ac58b04521a042de85e505021a643ff87f710063d2c3d487bb12961b2c12c8255275e4c8c9b2836506c2031c21381fd26d922161f0897101b2317c21d47f5814a029c00d90f4805f00ac0178031005a373c69e84131b9918b619f8f6510123c6c36286970c5a1fd243ec7ff0f9521ee87b832e8d831e3c3604877836a06dc03a48758c760c4a439c2bd206a090a437c0f10dce1bec66e9266801b00346814345801a0d123f5c00d0fd51576006855c851b0034146486b801a535a434c00d25711da6006876890cf00345ac4865801a515a431c00d21a12186006915e90bf0034986485d801a4cba42dc00d20090a9e00682a690b300347f24857801a433a046c00d011905ae006816a8aff00342bf4855801a441a429c00d20d121460069064909b00348214845801a40fa41dc00d201520b6006900e903b00347fc47d3801a1f4a3f9c00d0fe520660068fde87d300341f44815801a3e02409c00d1ee9201e0068f16900b003477a4027801a009a03ac00d00e9))))) (q (q (q (ReplayFast.packedGroup 6 0xeac84a8a8106ae03f216fc4d915a903f653a88af035603f417282df08fe0da41cb828106ba25ec766897c872f3a5c7508e7f1b2a0e5c74c4a8194ea22bc5408175154d2f661aa8abb168a248440984fd06ae1ae40d5814b09660f2c84684d926612d1655d8357232e3f6c35c842307962d142594bcf9c960d6c74248518c7e193432588509287033c4a14ba982f235ba5acc1791ae12ca67ed8b28968f05ec6a84b458296055c5944b3d9c2e381c3058e128aaf39fc2ab8e96957713c455d46a78cc21a9a55dc4fd06aa14143038acf15a2465c59e868b052e2b1c1498aba967b147c49049bb9376394259ac0df00712cb66b48d830c1635f2594c35507e52c866ee8dfb0c1637da576c665058e19e256acedd1d3e182c7714ad39a5e0a4a568c3cf08dd2b1e30385350a661cdc4804abb89ae181c2328aa1117e3b72558c0d900712a9e6ee860b1bf5295e6e3835f1bc11f5652b87d4954739946fb81751c652a866fc8e6702ea38d2540c8af14ea05d46fb4327864e0cd253bcddd02ea388a53acef31c950b0e161909c94e3390c5388dd692cb15b44b24a73866a4ce2538c17b1ac10f9e20d801f07ce42e2535c02508fd29a61519458937735bc0bb8e28812726ec04981771a7d0b3e2d085af08310a9672d82a5059d0416326864b0209298e0bd88be94b3010401e8e0094af353c6db81771a8926ee0498db28f8b1f146368aa118ce05d4635479ba4ba332a18dd2290875022e3cd831b0115268ea108bcf284211045d448c19bca05d4713413d937604f245fc607117e230422289a294970f141d4493192621bc2519c225248511262f0844893ff0a1414089fe8aa30a042a84a29a766184a50aca331451194601680310056350a16ec1d522de2852139c2dd0ca216c4139496392c6292a09ec13d1b5604dc6df4963819e258a525c96301a6032c6ab427384e63e42520c4910ad1204e2829248820b0414409489781e2225a519c35f06ba377a4ddc13b137528a66ec835b1ba9289e0ff82051c75286605f846f12c5285629c8650872f155c1cb413d827a04ec0998dfe941b034474c4a0b808e01d2503ca071dbe0ecc76b4a07877a0ebc76d4a039b2a45946b4496392c603240688d6692c7354c0668e489237258c6c580c11aa5244e48d89129377050409a8dac9357010c06a807492c703240618d3692a70bc472f857703a525461428281140d253e2d185b3083d25362ff937c928f3aa41af8e64928703140658d34928301046aa493f8de60c0249ec6631e6524e601e802d22cd24c637d9252925f16842d7841c8ddf10a494086ef0e2124ae06686c30da61b9c36f9295087e026a0fcce8103f23a12494c36b112d1c9e01291ec849b35343934003849a000a491c17702ea351a490cacf20810fd68048483000200241fa41cf89e219840e786a30b3e24920e7c9211246073a492c1950d71248e3308923031213f449288d0924f36542148e96924b43dc87d832e92470f2c281858a838f071c42949218cc219ec1ab8fdb0d721804820818f00d60fca48dcd85085237ca48bc201040a39b248ac4f709ad244e6f08d851b722b546d74239847235a20e7c4fd232203949f081cf23d518de34382290bca3cd49d746298b96088434083db0be218a43dd87a30ffe3d2431590808c5318dc31491e4854f16dc11782a692230f2423748678e7a477a186c2250b96453c186442d8cc6219a144c2890859243e1428a028ea71fac3a949098b7e1ea43be83f7286e1832482c65f2229240e332853522e111a60a980e508d1096e326825a91fb43647a7911c91f7172ca5e434580860d120e1c1c303a9221607883bb110910ee2d785a908750e5e21492810dde0e5a47cc0e107924a7a478c5471cbd23b6076923691d703b4251458b82aa12ca2a8c33d0b1507162998551272600840e2914691d3180ca3148e79caa37b40ba8e2c91bf168435148db835602ec283469b8a8e471a179c045008e0bca304c0970b8208941ec934d02ba1e8c3d3877d0e6a3f541fc933f0c121a6a46bc047042201d2243c29d08e60574919848691ab3ad41c88ebc83db057497b81ec8dcb1df47c186c90dc9234e0868db4844f0a7411348d18d4e233680384d6918f11cc52248c1888e10fc4dd48bf93d226ac22089b69167196c2a0406580ca2cb45b1406580ca2ca42228b20915f388c719860b1c6d08fe57d8a51047e2d1a456cda30df235f22b2c5770ac922964529471115d22ae291944e82e74a2c94681728f7304343dc48759e363e0c0ae92f90972166c43a44d58b1a18ac25b4311916622b426a8a751496258c18888ab14c522b65258a73115a135453a835328e6282a456c8ad144e258c26a8a75118229cc3448661067e292c45f8a19065e043468093691bc523064568a2709aa29d419f88ad0d22251245fd1c101e622e245ed20903ad22e68c08e5f11391b961ec85bf088e1b9425d42a5854a075a2b7c2910add13561ab84d4916f199417f867889ab0d5450584d506aa282c19e88b2916b4e54197442d8f521e14222943b050e10b421583b3141922ce51388ad812a295a455c4f714ad1356123901b14e20a4426a48a784f2243a451c661200d227e16b866500de08549448e5a862311cc19f815d103229a4188862f14650c460ae833f266e1e94188489d85420bfc16a423b853a) (q (ReplayFast.packedGroup 6 0x1e2ab8da28003124c05a86db0956181c0008a751c0646642798409070600f46ad8dc71cd2392c72e813324a6081c0658dda800307fc05a8607017e13cc2068409127a12ac8cc86db06fa000409a803d1bba35a47508e9324a603240bd83b90e0232340478939056639b40fe82d91cfd00062068409127a12ac36d80cf07de181c8cc80011b0637ec929817b0dfa3ff404f4001819e04d401e86072332102432883ef040e0ecc20b8d471be20ee436886cf0d861cb47fe87250df6048c00080070012027493b838504fa37442b68e5f03c6374a20bc135007a494c0bd8701258635da1d9c207019e04d401e860723320fbc20483b31a8e37c41dc82850e310ece10380cf026a494c49c86fd07723ff46bb809f850a027a1becd491c0e1b6c4a18281050a0d7435e8e0f033a361a0ffc6db164200b459e8135007a494c38086fb03fe3a6475080d1077a1b0c04781fd041239b473f8e85058a482a0ffcb3d016a1b6c59092530dfa1bcc7fe8701005a04d405f80cf06fa2cf401e83b31dbe07fc26284d683ff104c20b893d1daa4afc10281ff1d5a39f416286268767081c30589411f6e3b5c1dc897d08264a821bec0cf164203b409a8b2d23460a1c142837d127102fe05a86db09560ecc701860714ea46644578d531c3236f492986fd0e023ff4376876f124602fc48d8a190e1a102421284331c8a1c447234923a5520fbc568846501b610948a08d8a915f387c6ad80cb0706356c6e38e6924a604cc10386fd0e0224e44a08ffd0772398495492db1cb90ece30384ab016a12b436d88af23320ecc05f80c9019e246c386846f1a92352c2128433081203c46b289291ac50ece05a86db0c0e12ac25688af23320eca457ca81164222bc0678a0c915f2cf492987010dda04d401e88af016a2b547ff8b2d1246449c4d5841303ea25f449c92bf07723b7a491c9231d3236542229140924704d4143828112721c142258da28db72bb489a43b3924602d430383b309e60fbc36d8bdb194e388a5edc6f919551b6e6fe8bdb0db513ce26b84f308c90ece6a48d691aa204d430380f1246e1c0437682870502351c6c189390e0a0ecc69c8c971af132ae30380f1246e1bf47fe838d07de2b4423280db084a32aa653c1350c0e0a1c14082851c6e36e449c86bd0766362464b8e308df303c491b86fd1ffa0a1492d46db871a1b6c37386df0056181c70b8e07040e46141408e110df2361c64bc43319150df68d28a0706fa0fbc950897c95ab29d44578c97167a04d407881230dfa3ff456a925a992f2cf409a8c9701e2329c0914cbd992e494c653c447194d32ee9298ff1255132ce0789236995b10d46454caba29a3652654c35f1d551f362f087cc994b1a149d54c97819234723efc5d10fbd152e2df854a8b030d042c04c79826646ca620c0dd1881224e10a889297b317949a34037879e00da210c0c908412eb65ea844117592b561428e9895a705dc63e453d9cda323429e8e8492f712349ca40b5816a19d44bd8ad5016a055c30380db15a20d1483b8305067125ee05a897b15ce19d456a497b816a325c64c8d311a5e19cc24682da91db04bc70a40b5816a46249e748df82a2303205ac0b51a622b4a374c63f11bd0c9e344829283231a6432b93fc816b140405a8c7903221ba405a8c79279e469c0ca83268dd331e405a897b0836064676e8bd9117d02d605a8ae7053d02d663c8ca50c0e1ba40c880b503462b441f78e151c6a399c6fc8d8111da329e7f8838c8dd331e46528ae7084a1f5448d8e351cce369c3748e9e994b181c65293ce81af035c8204ca5879e03942364c99892606aa0e3c235140505b6347816d06420c7c2ae81c7236d15ee6c08df91b4e38542bd925298f3325c0c38c78992f068414f4a039d32249c5014c91a4220d7c35e8d6a979f08d45e78e8c991b381c8b08ddc92a70d4c15089531139322e06d870c990f1a3c86a4c859e7e0cba641d2530dfa1c047fe86ed27a209f437c4c81846a392a63fd21105020d7c1ca8e2492fb3b544be8e928e7f01fc39f46e980fe4504374828506be3ff404c8d6a98f70d64765497ba1220f2c4bd93b498f33b2c75583591d3d1dc63b88540944f289c71c82011c8131de777806b03ad31ce7b38f6b109131b61408285140931ae6f38e5102ea38a2634ce631bea05ec6bd4c67a37e184a4b2c965062131967338d8102ee38d2620d239235d30ce53b8e4a9823190c1784c0b818e034c6ca40cd8196033474c425184a2394a5a3d0451247248c5a38db8928735240bd8dae9237250c48d4bfd959e1c325efc52308c92f6e09d81351b5d2f6671a8df902f23602409ceab06b6399a07ec4f101f90fce0ab84b285bf18fc836867881fb181c07e8acf102503f616f80fd034219d40cd8fdb06aa465c1f94b4582f635a255dce4b1b1a380c0018e3e85bf03f416f8aa781062b3c77742df954e03f40d086b906aa13f43038423079612cc0ab911b1fc20b7a553c0fd03421ae42cf84fd0c0e465c567829909ae517c16f4a639cce360476e8a631bf10dc61b8847e92fb182c76840fd89e203f24bdc41b0bb2424420f83e3071d03f63038acf01fa204e282870c8aaf182c6d4439782ea38aa049c09320a10e262ab8ea081fb2aec5a28921232e181c1aa8acf052e2b1c40984fd0d160a4c5ec867502ae19cc25988690712) (ReplayFast.packedGroup 6 0x3aba050c0a114e5164e38c8b4a80cb309c5fe928f159e1d640328eef0b251d9e19f921b1f5501968b48d7318d20cfc03247599d861c9e8e083328e331d3c612470d8cea22da37dcacf232e0a622d5c5311d61027633a809c8b4b16942d586188c4f189c5f246f98182452a36dc1fb040a39fa368ca1b06f224ba367c21503a9071639381c486df0f241b746b3982219ea213c0e70c2e109a34cd33b003a4bc2328d4c71d15189e0868afe8c17505435745b399264b2c62f45a381c24bbc857917a8b2717649d6438581c245a205ac0b50709161e33291708af7195c32a865915f1155ea078be48a7b0cfc52a87d11faa2044a408c2289f306bc4d344f3972a152c52944d58d0e2252263c2a105fe501c86f445f8b7a1784a55445b816a315a22ad0f7162510de2e594aa87071adc1c14223860e088a182c307060a10da225c86b0ced10de22f845b00e9108e038943e8837068420bc19b23810f9e1038fb6876715e49cb40098012108c9a54385975e10fc5f04383910e2aba1bece151cce38d46c0813501e20e347f88122864f179c2f691dd1dce2f4218bc6b310123c6c3628211062e13e41868a16862f2c448e68a6c84232b645b2410187a60f3c31040bf94360ee41d68d1a807313dc18b81010072005402c8eef095648b42d785a109ae107402c85390a6601740eb85a90b4212ac280846d1fea19d405f861a807313dc18b83270956040491685a90b5e168431f84ad09ae084401c80d68423040442f8101065e22dc32685330a6a12ac33a858704223fea193c4f7064d00e64b88038864f136418bcd2f02010b9e78087f10b2620247d542d99faa4b22161c6f706710a1e0ae888e85073f3c4ce427fa952344a135d27b1fba344a080c095020109a634c84d50d2d099e32c8af684bf06bc4e042398d0619b43f48fc481af174406b410182020cd2030d2fb067e1c2ca548809096e1b140304227867a50ca111c30500e9080e7c28f870d2d07fe77b8f2c83c70cec09791c0838f21d419f816c81b304bc06c417b867e0d04549416d90121c2a06cc2ff116e254c8e040d7a8a6187c22f886a8197171c11340038ffe099ca5640018196000c50d83790002228430380d70eb21ed449740d79a4e286c1bc85330a6a18fc30384ab095a05b47b4831b0e76268a05fca1b06f21cec66885330a6a18fc05f80d7009221b449d40038a02036430380010196124c0bd868905263b942558291048e19844b5816d20ee4ccc9e188bf000505ee06c86890d3e3cec2468493000224dc3038ee5095605b445a8c87062e06aa0b6c0431561036628080cb0002036499984df02da25ac76e8d81117e078c0ab94d482db071c00086072316036426f93330196298c6988292816b02d45d684451705036606580010c0e05b406c904102f609a405b907109ee136420d945d03c7204c765417b81b24bb492480bd23e60f9a0b6c0cb000247cc0bd81e3129e1244149849302d9078e9719189193105ee0bd81c7869a0cd20bdc0010c0e0a420b6cda71db23b74214857a827b136420f410192f60cba074c25f04d616da06bc4ad006d032e3038001079e14046c740bf879e18fc256800d0cf1000600080bf12021b6c50d803115ce124c0058d331962328c6678203077200f409a9166817f000430383d320da29340dc922a816b111c5d640039bee22b46578e128003000400180b523e61a243378675017e063c79d82a9190902fe0ca8002816337bc6ba81791c5d00be11c8ddc8013168c2d9841c800704bc001400781b62b42001c0010cde02d40018007091a13dc643808309b2040434484c6800f02d448a802f000219d405a8003251e181c1f780070342002411181e2800f322c1e984ad08aa235c206866f0086001c1a284370d1213dc10b816d269500be000867500064a3c25683d3005e258c09e80b1033a03a446b8abb013e295c1af817b1ad502c66408235013f2d146ee402f816a000c00089150cea0fbc24881a1033e071a001c0b5122a181c00083d3016a027c8cc80bf0cde02c433a84f709b21a242488f3b04fe00bc209813d1546000c7258e0314b2396451380d320f6035a001c13d14ee033c06581ab05ce000a04fc0b5122a02d400080b1017e19d430381ff195a246c1f7809e83ff0fbc33a8963013f413404f40bf816a245405a80010cde02c433a84f709b21a2405f840f0826124479d827f0cea14f406581ff1b1a399470f8e5d0dde398213fc217058507fe33a813d019e07fc0658947050e295c63f844b1271032e0d48234817f0fbc05f827f1c96356c065809e84ff09fc7038d6917b6388a13fc1ff06be35ac5ed8e2483ff0d7c70440bf892202fa06bd253024603c46d840bf92c602fc04f80d70352280c14282811921035e11a8a1501ae381a0f1ce8506b63a3206bcd69197a388a05fcd7d1c26399474c86f91c65000e48981751bfa36240018e2081630a4c1938fee813f371c6ad8e1f1976380a04ed04d208900267258dc71ab6380c6418d8c800f13640b883348003000457380b5122a124c000800723122cb2003c0010922281c59e80d70db62c8406680071d32249c74b853f1b29001e06680010922281c36d8b21167a04cc01e80d707de00b400380091dbe3b6c21480b10da609fc141876727a1002606686db164204cc016860b040e3b5c4a0870124a5))) (q (q (ReplayFast.packedGroup 6 0x29546098faf0f950cae6128a5522662ae2120c06501460a8c98d92050481028e1d980a2848313eca08880d10121cd436282410f960f92120ca6d220628c204ec0e901421a3c120809d062e0cac3f5822d25a6141a195c0a101d2090404e80ab862e141c2e886612402477c18e409d81d209040508405065617441a687eb277a062c055822d0d1e0274283432b982629545cb8ab9065608842e683d90bde0d0439c859d1e091016050816f048303a40508339080a09043f580ab069a51bc904818b1029090605093df184a29543e587f71f5a2bfc6098ab90cb23ddc2c081770481101605093df0672136c76143e597564e94564439782021a5a0edc7eb045a51e2074c0a101d2076c196844d0522282455c83411e1d0e1e19691e086ef4cb417a41db81d202846118aff02de29543138661050a0d24154885f23ee3bfc08f839706ee08b40558033004a0e1c0ed8599183d0dde52a8c23050a2ae41488376872f135c58f934887070f843a94377868237620b7c34910be47dc096c2b110ad03a603290f700ca308c6128aff0c4e178408085bd14aa42ac6118c2523061ff43a1863501460af409681cd183d02865a5816f014203a403290f7180a30fc3308487162505be05080e900ca19840b78c7101460cfc5f28c131842503c0ae85e726aa20247b2416f867e308ca40833f101a202440887351e361b2c0b740a18142309a193c7db0fca3c6c39886cb261d0c5e26885da8143028403280e9060b21ec90040a181d201940508661060a308c5cb854b14a90c1626883e50d560cbc1a982a1272e470477f900301e6227445c85470afd0286074806501424f643308c2315720a04114915b0d620d843ec82f70cfa15ac47f8a5485870e4c47442a7865e1a9a074cb4b184a03a46134267977e080c60940e980ca43dc07482670e7a028c19f8101054e163c2c48f4d0d6d0a9e97a909f053a179c5874267870651cc55c40e980ca03a41338b6706a6315c62c85bd06762b2c7e5845484cf099c5a542a5839222ca133cc25184603a42de888706a62ae2074c0e9184d04b6331812c81d3308c0748c250146178435788090d8a20343e48065230643a457b85e1272e46042b581df0ab62ffa096c5770ced03a65a58c2300ca43dc61285bd110e2ae496580e9067e1f32080c65704cd03a632c8655161902c633191ce810f029c77785a3236210142e980870831027643181eb07b9019603280fd23b2308a049c85f23ed01964e88c2700ca248404980b101d2198490085db0ba248144339135299e2b3c8cb810109ae029c27d84c30f8a22ac9de828f013a1882080c5d109a2219418e850681d302c4049806512422b3c8cb80e9025a1f540a884b3023202ac1478100825b0a9405840e99242136426f84c30982174c15280e9232e2b3c09692bb08390a965678fa11ddd03a612687c5058502c60498065124202c428382a50d12176c2e8845709ae12cc7e683e108a6052c99e88e911b648a407442a58162019449084d9066a31ac6858d09052508466758cca8177332c5698cb68163024c03289210d1a13eca678acf0162198490085db0ba2418426184c111564834525832f014e02ec2fc86190afa39cc435837702a21f1415391b6817717448cb8acf051e187c2d493948163465c56794cf0126019449080b11f860cd463581512576191c43585a5099502c68cb8acf299e024c03289210986137c19a80b10176174c33a8223060a4bac30c40b1812613ec03280b0832337ac1cb8e52817702ec0968413049902ee2e98ec7054a054495d8c0d083902c619a8acf124244d41268eef003e4a4441f80a3062e0c9c35788090d8a0cfc10840a38cda3082049c0b10146141c032892108f6176405d809320ed02ee8cb8acf025a054495d8c0d24c9024e058892100ca028c23d85d9232e2b3c14c86890a0e064430180bb0a7a024c611828514a914f62078eef0636021223dcacf09ae029c6324191a32e2b3c14b8c2315720a0461940b181462b3c032892109b22a8446f8c648147028c2c9847b0b26028c27d8bfd232e2b3c0328921093e14f426080b118460a6456386f68163308c058860b0c662f9461286270b7a06422c9c0a300ca24848948acf066a394c715839702ee37ac46f8d708a7b3f0c7978647154102c640486c523863092051d197159e0194490853d0146029c14c80b102a244d408c832d01f244e2058c093208a28241ae834d016114f64908065159e028c0538c65098214f40a8913509660f4c45b453d8f8a22d412844c9a09e392a051c4df18ca2a84051815124990cae5cb93a5157105be9878a5481431784888406593a2066c0d0815b00ca141c05085f70656060c6028c3f21b21e843d387430e2a3f540b78b670d1e29bc47e853d18b10cae49081a1299e2b3c0328507014217dc947819b09921a3c2ae906f065614f690085db0ba2135c1908f2086574ab419593388993019428380a10bee067c12484c90bb61f7c26b8b7107c2114ca1744c982b6164a050c0a1184d05be8e08b1302d70a743b1908281434a3c0d0892101424f0c971829e814301942838acf299e4ab426b85d90142157483791f707c2068432784c9083a0f3c77f84b28143056c29e8b4a80cb4a3c56794cf033606840ad89210d1a131427d817102de05ac03285db0142164c5b393cd0e4e) (ReplayFast.packedGroup 6 0x1f241a4885f0d1e460445b90f70526077c138856b0aee1f8460b447b88f600d404e84e506920aa474a816916162fec08e810d067237aa23dc035013a0d2427283391d621e2c1a08ab6861f0c3c7fb428788f64a4c143905489770d047d5847b90123e0c6898bec87670d047dd42f98bde0d041d988ee80ab16f486188030d961ffc3d4865904060d045c48281275e4c8c81583650c660ef4068814105f2223402a444d85220d04743437596fa025c51e433d821a351a187d3b9274908c61ba88fe806b02742778034836b13cc60e40ad8492472a01ac09d09e202b45aa81b5015a00d404e86610c5e0c3c5a88b3311762cfc59285d11a261e94407812b046226745a6866d085a4f9c2fc8a8c861f2d445a484cf0bb506d60568035013a2d5459985e10c5e19840da83db167e2c9468987a304fe08c45a641b589ca2d22056c09d09e202b20b5c7bf274902b601a809d061e1394226816b0c5e02b419e847b097605749c087a30f4e1cd438a8fd5097e4d8c0da8bae897f06d453d44bb836a313223dc1b5181d0cf60da8be0815b0cf42f18bef08f605749c083db015a297a23dca67174e08941428454867b2f345dd8b830c12290a187c4e5089a05ac19e848708f612ec0ae847327021e9c7ea833f061e18d48fc44bb836a3062243c1b517890cf6272862f0bc20cf4243445588aa4cfa243cb7b08af152c51d444d82d6115c22684bb090e099c58e44878976198425f848704ce313225fc267181d12ee25d84bf16062ba457e85f90fbe0cfc2398605160112fe330848704ce306225dcbb308f72f8c0f6c3db067e07b222bc457089a19845f78c1d090e2c1a22bc44d0bc218bc22b833d867a13ca22bc33f17662ba45de8b7b1b2e3f749a6444d899e0a9a11cc52f04710cf60ae833c85eb476c309809107aa512a143cee7260a0dcc481427f888224220b5c4e5050e09fc5548ac5156a4e040ae87a30f421e9c39a87430e2a3f540b58a87288e283c9b18a9c84ff2aac55b827f153d0a1e27282870c5e2fbc2268b9f26c20bd4533444d889a2e0a143c62f09ca0d0c114847b08ae0a1c5ca8a5305eb4e942e682f50e5d115e23d83430452115a23dc34304522ecc5c28be307ae05743a884be88af2ef49af8b7a88ab3e347b8444d979a4d845dd4449a7d64eba202ce531ae205dc71543978cca0e5a1f2c3331d850e5e111867a86b717f45ec4035806a0c0e277809c84af226c39b41e9929a009a01ac09d09e2095c04e84e5006a07a461d8b53060605745e385ed067b0f6ca5494a30ecd0c0e1cb8b5c83d3139418181e916a90c0e181815d072e2f241ed891f0bf21cf40da8c35085a2c1c29785e9227a0a745198a5e86070e5c2728bcd125a17e439e81b5189210b458585e9188a299c112823b0f2e15ac8fe8ba680c7057497d833f00c61fb47a78232836b0d4c8e088b701e615f445c4035836a2d4c0da809d09ca30ec60d815d178e2afc1ed8751006906d604e81b516aa06d427281e99692080c59941b589ca06d45608bc9183a08a40ae833d111e2fba0dac4e5036a080c55b947317c506d61ad8a9e82b31a1c14e865f163104ae0f48579241a216c3f98303025606d437a8158872f0d4c19f894486eb15ac45b435ba8e62eca12bc09d09e2095c61c8c3b16aa2f242de835b183a05741ed800e86b730ec5aa8bef123a246461c818304aa0dd45608b0706660d4c14e8747021a3ac417b8deb248214c212bc35b04ae30dc5a99055067e3d9c406880910221cd478d86cb261e297212bc35b013a13941cb8b511666095c5a4439789ca0e5c5e28c310bda19b4316439788920f943368397040651945f143e5982e080c5e14397a8ca2eca1bac68d066a43dc14990ee86b70274272835b16aa30740ae8bc907b630ec61c85bd001f003c5f7435b86b6306c5a98bc704fe2fb21adc35b1832080c5e2435b8b7a0d6c5a48f8916650d6e2de888706b617842de835303e24b2c8c0857b0d2a1ffc3d48fc9043e3c721adc5bd153e3e2455b434d843e3f2217ac94b067a4e7ca0541018d8a470a04ec9d100cb0274080834d00ca198433b867b043a0d4435c85a909fa43ec15491f702d2066c17a8a6b0f110d3604e8505013a019427e8b4b18262efc0ae83db169643dc1aa8aff157242f493d432b85020d820a2d027028908ce1199352828b05741a6858d0975040608091d9013904066118c25028a0cac04e84fd06a21a2c03282a910be3bfc79e81010cca4e5c8c082ff0b0e22741388f4706ea15149e481d28203027415485bd09fa0d440808e950d2a056c3fb8fad06b6155c25c435b95fe13645f8810d06724fe2195c09d06a23f6a0a2c09d06560d5c17f833502890d3634a87f71f5a057425d84b90b3618ec31c432b984a2d2c04e84fd06ae13641998eaf072e2bfc3fe874317ca04343248de706b64e42133c32f2401027604e89d084834da46ee418b89ae176a04ec09d184d03a659c87e31ee1028e3f5834d28de062c43240a18cb224d204ec0e90142027490283e501d20904032809d01460284347832b0fd608b4969826718490f96120809d0cca02841f2832d0d550f96050809d05464c6c03280e901460caa1d9c1df06924602120c06501d2027405180a104820ecc196844d182629545cb8f9d15710ece05080e9013a090403280a305460cac88c815b184a)) (q (ReplayFast.packedGroup 6 0x6d4086850903b607aa0dac267021b043461c810d035e06d40e2823115820a047d081fe846314241188f5d07ba07bc1068b9f14be4f947e38b4f088e138a118cc1d1792111428887ad1f063df46cf41ff8522392c0c49241254600ba086c1c5036a06bc0868b0315fa17840ff8ae904622b6c53f42319eba09e40f78ae30b7e09fa0f7c5d9070504360da810d0692296c0f78abd052208c20f7c1b514b6071460c81af0a1244c40ad8ee9173607ae2ec83830a0d04360da824102d2056c0e281af0f7a04340f58ab715363ba450241eb8bc206bc14381ff03d628bc51d85bf088e3d7413c830e83d706bc0ff85e1050a1704774830f119e2dec21e83dd004e077c0f58b9903de0fa41614287972a0a24529410d8f7a06bc12082fb050e0a44555923d021a06246de42fb836a17641c181c50a12141a15dc2850b820c3a144c5cd050a09fe223830e848306d434487bd2262217c143829115560434330824084b30d041d98ef927ad07160b781b5835e09fc0da8b0718722d542a88ac1038a1984144825914bd0a263018b55183a05740c18b070d12176419793692696234c5f741c5983a2f2443a84451f5106d613f82890bc207140da8ad715c62bf415d8fd0836b06bc0da88bb16922c9415d8adb03fe3f145468899166506d62f0829d05f606d2144cb51038e30620e2c27f0bc2071456b8afd10ea20247e841c58bc2176413f81af0d120a2445d8b4915b62a340ff8b3307c2009c4ce8a23264e0a142e08b4d061e199c21e88e90b6607120ffc4450a221eb43d58f8303fd0a262f0827f035e0a7419f855105120bec4868ab714a6009c1428765182d0bee0ae8766851306bc2a8833f053a17843b38fab02ba203440488111216241c5de8f1b0d9648741b1828906c909fe17d833d16aa13ec61c8bc9160e06bc5cf844717de09fc3a287b10c92145417b849f21c909fe2f183d70efa09fca288c2e867b0bec19e8b51164a13ec59980e914450cf617d81af067e0cf427d8303178a17b4785433d8bc206bc19f8f0b09f60c0a17dc5d909a20cbc35442898b1e166c17d8288861f28a4288430386062dec2238bc48607111489042df8be61f7a16cc34305b250ca12ccb9f16aa307414e822504b10aee40688090dca203a0c0c5bb0ee105ae1e984b2812f003c04b8035013a0c0c374909109ca1a3c330862f0bb64da40c082bb07b6424416f816b1a261e8c3be830f27b62b8a187cf7111ea30aa16fca451bf204345094181890e0dd20b5cbeb01d22e1204bc00f0d420274269803509ca0c0c0c0886705be0cf418783db06de05ac68987a30f4a1df440780971f8a2e6204bc0970b9a23d41fd83791d8e3f14614416b801e02742698b85006a003c04e84e509a60cf418783db0d062fa40b5847b15550dbe1ed88c7096e1e843c78a45142628bc08689050e460de47638310861f28ec5d98b7b0d060f645748bc30d8e05ac5e0830f153d0cf65ca8bbd14a62f8c34183d7182e2bf40b586c7156e3054187c7eb061d0b7e52f8bef288a2e7c58386c705be30ba187cec70afa4ef41b785a485bf3b1c014837903921b0448241818d3e1a8426984e50d1e0b7c19e84bb08aa0f6c25f90bb1e921e8c3d0877d0f1e132c5f58b9b21761a3c04b85cd061e445c47a8379030204340e28b148303025c0c0815b22622af2265d0bb143a293c51a810d120a1c8c1bc81c5062112fe25f80e9170a344c3d187a90a2e429447f44bf945e284c5228441021a14646fb4455947611545dc90bb15de2e04187810d012e2a947be818088ab2ecc5bd8285012e2ba40868454857728ec15d8bb915de2e043638bd685770a145d984bf15be0aec5bf44bf97821b1c57444bb89a613941ba8c1909ca134c52980e91729121e5298be3090e310c58486c71749121e14280e917462b9415dc2bb021a3f8c6ee437595d628f45e58375176a043414284559bba4ccc6a3433d8d1e0b7c60e833d14be2fbc5cf8c39050a3dc422a8777043e3eb49c4433d95e22e0c5218bbb012e4f9419e447b8fd64ef41f691f685bf047c90f82df26d10be67aa85a723fd0a5613d8a5a850f31b455e416b8b9a14bc11085eb02d508c61a094b883a712bc42c400f813a13bc00740578a9242b4395400f813a13c40078c3b00ae00d423d800f03a61a3c1438bc683a7015c9fd803480af003c23d8c3b283a2f1c25d8abe80ab1e9440793e6801f11ec01a805500ae074c15191191792297c0ad83db0b96003a0e9c20314761f2c3ff87a90462121a02bc03527f6015623d803500aa015c14a8a5f10fa2b041ed81830d0a372c61782a30d1e0d2445b82ff21ee46042bb829303a50a5652187cb0ffe2aa4521822104f6132a02bc203153e28ec3e5829505f1015623d8685013a01542988b0717922b041ed85f114be172c78f827b04421ffc65280570e6a30d46178f11097d14c601a847b00aa2c1c5e48ac1187216f48c187ff0a62087c31883391a1914c68c187f71f5a4e245f7412b8cc6071202ac47b006a027402a820315d2239454f8659171219b45e1812b0b4e35fa02ac47b040600d423d8ae911c6238454f8bc500aa13ce0ad93a288f7027423d84e5183511ee04e847b09ca3072265c735218e0d240e484c3a736227220fc45d0ba6107a25fcac1173e4e9452f447b813a00d423d84e5097e43a45f144bf8ffe) (ReplayFast.packedGroup 6 0x204629814e810343dc08b85091142002450d803106f214cc6968795199e338465183b7027e262441789c50102072c36a4117a1ee18fc33d921f0b52168430f811682f3217c19741178c7e19dc0ec8a4d0012045c1ba811994360de43ca8a7d12b9045e50d83790b5214cc29a833321fa060c3ca8ccf19f2271c4e289cb06ba3efa086c3ab0012286c1bc8d2d0f2a328c4758cb080130434004811917ba168406e8009021a25ac2d4863f0c3e045c33c8a4d2081046608c810d15ce037208cc10d01ba00244b585a90c9a14cc2d085350c7e187c013811704ae19e2086c0dd02f2084408682110232313c684421181ba05e40a88119079e002401c84b282f304640bc825101c241bc108417982f21f140d0819b2382009a0bccc4f02310436947810c8233009c45b823101ba19d40048a1b06f216bc2d08119083a0b0c143803909be05e43cd42c381ba08c40a883d3001212ca08cc0dd02a20f4c33a80090b52193429985a10a6a18fc161811909662cd401c861f05a2085c39b423181ba19d42d4864d0a66168429a802711360b5439b88a10c3d053e1638338822f0bfc01340dda1ee009a05dc509001d002606e836f0012145c11880ba801318fc33d8009029e0bbc87b811685df18fc33d8329001318fc1b7836301ba286c1bc864b0b420bbc12887c5098a146400484dd21ce009a194c3630b6219343bf832886df0dbc1c2c5171a5d0dbe2d485a10c7e19dc1b7862f06ea4fc4526436f86de0e141b143a589ca13721c2c5b10c9a0ca487b833886df03741b7808324aa18fc33b83630b521684971861f243215721bbd0f7243d0dd631780a686df16a429985350c7e19dc295867b07a233441c293d521150d8e28484eb006908c612881798c7e4a3c927867a81bb286c1bc85af0c9618fc28d851f0a42417c33d82cf043a054c118817901ba31049529127100a521421d8cb71a4634ac64f8d19191e120c2148bb502ba2cc20bcc51f0c7e19ec28d852102f23422118c51b14360de429082cf0a3e16c4326912d046205e63bf9039196e31f40bc8c9e8233005c02d811886871cec53e8310867b025419a43238e0246b2187d12b18f10bee07981aa83f31b6c0fc42f98d420ce2177d24b1981094690b8cca84930f242334131800203f2048cf370749009e0138095012206240988f15065e094409882490ce6009c19784f7012213ac8e290070e1d09261978091033606840c481311e2a009c28084eb09ee09441979467049241bc9718083265601b402c885310c212248338e8b082a4b9c1d28621220a28220b3c1fd12810246013809502ce0b0c197809082cf009c275813127c2009c04a81668587487c098428989524392143c66123fe00e433d4131804e13ac09884f70cc219ec01c88d082cf0cbc0b38190849b393471281771ad5090606892be84630e9c191417f943e05fa098c02709d604c401391f31d8507fe96f825083d704dc95941c5838a3a620edd04b0939071674b8d951d261bbc711417f8abe208a0b3c11f023a01a495740098da2321c00441318262009a0a2c4ad095601d209ec577127904c604a833282372304727410da4ba3302083c50b110902d605a845a820727fc5614097878611b2048c1071c55009e013835501221a2c2788065035e040c2fa901b124a0d440d08097066633040869093029e054437a90630c2e419a086c5f50ba61a2c635824d080e104c04292551f6a187c2c28971051d040e01384f106aa1a2c1ab91eb0b52040c0e78189231643ec1998eb11d1638ac1ac8ea52322054c06e9093020f2d646f54103804e13c403281af012e0ce47294097804e47ac2d483571fb60d5404888a3065e19841ab84fd226e43ec154810308fe066c012837705dd0246013809109e20192048c02709fa0244013810d012d028628484650606399204bc2a728be0d4497f4091804e13f4007850909b6024404b846501420ccc1818eba8143003c28484db001e4e8c0d781891ccd025e01384fd001e142426d83e52406009a048c505004f009c5838027012e003c0d78107183a30ec8618659028a2d540508b9f10021b24288843d0e26142419c8090814330ec27980a0820f025c9ef8097001e009c61d90c310021b240d785110ffa1d0c5aa829d09f62f242228c3917de297ca5281c9039a00a46174027804e025c0078107160a2bf43cf82031f8a1c2c5748b01068207a453f4107812e4f7c0138097160a2b5c57980aba91643a2013c097001e06bc2848339004e02ac26d85071ca210948968d6f035e39446848d0b032606240c78d991c52382c5d486f91bce04c409b813902363a8c95a8ebe804f025c19c800f035e14240558027020e430c40086c90e26144421e80919f3e3d540ad85a70b6a05fc048813c820f025c00783390156009c0d78c1b14ba3e7c3c5815b157e0d041d9910f0eb9009e0d78167218619643fb8ef712963f14a1e899d169222ec51182030b02041c0138a8c82cf2d4c0e38c1a8157025c19c800f035e394c0c48f9f0155041e5e38b3321860cfc3fb87cf12964872055c0970666003c0d78e53096a14249208deb020e3b0c72992ad031e06540c98e2b1c1a3ac46cd9253067e01fc0b386fc812f02ac04b82f9006906d602c8cc2821b142426b40ab821a06d4055850902de062a055c1c5036a043428480aa838b)))) (q (q (q (ReplayFast.packedGroup 6 0x2e6c232830301fa0a0474c919301c613e405043c18a120eae01a89a682d70a8487b88b71dfe05aa122c24513020eac3fb8622875725b49039489130509161d38977048a0b644ba4245874e25dc9038983048a25b43308955065e1aac900896f0a9625fa1d3c96d240e260c19f859712f205f43d2897512e6344c8f143a5867e2e9a1c2c1af06ca1d7c3ae8f1b1dee45121bac19506e90dbe1b78377832a009c1bac18f23810dbe1ba91c506de1fd4635436f86c648041b784da86eb0dd41b7837686eb0d8c900802709b60dd21bbc02706eb106c4dd4363804e0d8c902818286df1a34260830585ba009a002c0c708520012177c691066908f628b805480af015c9c9405580aa0bbc26780dd09d6273a095c95114c9015627882ef00aa0c14095805501ba0bbc26984eb134e275c4ca854b12bd04ae06e84eb13b5015606e82ef09a6133c095823d012a48142e8866105be4174049839d08e219dc2b584ef07da0b3c36c8055130e25643e189ac80ab01547fb423d89a626c4330905d06dd04ae06e82ef09a6198404a84ed012611c433b9343134e0bbc267812b0cc219dc2b580dd06de3fdc3d187a906ea08f44f888ff06210dd64e488ff12b90dbe4e6823d13e504ae34485d502550d0e140890e8653199c30a42d3988e0b4c89241ff83fe064218ec2d9004d0c6e332867b057e0b5a177c5190155021e04a89908013002404342e180124aaa16ec0090b0d022e004808a85b7002444f42d980120f02149c00905250b5e0048efa85a3002416b42cf80124ef2162c0091e250b0e00486f6810b002404242c1801210ba130c00904c10a3600492888513002416d428780120b02139c009256903fe00480fe822b002408a4265801246c207bc00901ed095e0048f4684a30024786423380123cea118c0090b6d084604a800e81570e9426681830422278427884cd1382278c10e80ab132d087604a89ce842313c40c18211043905e617f8178843b13ac4ec4211874a060c10e82310422174c90684ef214e19b482e89b90f2627ba108c4eb0422275a118c20309de26ca10ec183139a13bc4de87570b9625a2108c5bd1f12083e27789b483b33f144ea41cb86820cfc4b641b5a26209120d8c5a70b5a18620c1c50909d6003a0bcc2a105e105ce0ae8232827f002489b41198c8619ea08bc5ef05b104361448286820b05dc8b240fb825e18f2075c13718dd02fe01d892a8113174c18e408182861282026c3b111d500e65c58fbf1719003626281728017039c1e788588013013400580090a5200e2004c08114360de4167800d0086013418d8009070a20e44148825087e348a040c08100162b9c0264081809a003402e800b001216a42d089370c3e2b1c423404d801a32540048834807300340da800a801b0224005803915ce003201cc49500160034072804c801b022401c80810016149400680090c9a14cc29c91891b4a075c16880fa801b002c46186750b52168430c89010016002429985391b4a075c00640818c7e19ec040808980723422040c0810c7e19dc005918f0519020628d800a8073002c0408ae70071020631f80810cf2020401c808900160e148c4896b0305020601c800b0b5214cc2d085350b22187c39b8d2f001614946d24039a1ee05e2006ca1b06f214cc39d89f08017343c6978081006e18fc00581510efe04fc0064037895200e2006c4b307a619e2005c63f001600dc0068cd10cf100de01b863f001619e201bc081017e00dc006813f021902fe2d485330b4214d445082170c3e1cda01bc0090016020400685350a6e04fc01c8b710232286c6678d2719c2328c65c8cff040224fc93c400da226002e04080090a6614d429b863f02ae19d40448105022e148c1e7800d0072337c5b880bf039600dc0228843107a20e400588b1118a03ac0d889391941072e96f86750112060e50d83790a660d0a08bc105010219d4044800914360de42d485af0a66168429a85390a6e186409f8039022e2dc40c189ef13e221b4480932d04ca4b8c972841d2842349a0c1ca1b20423382082c081020a148c01c814f879e0fca08bc675011200240a74105827e14d429b808100722dc433a85a90b421864044800914360de429981050f6a045c436873b13dd053e50d83790a661cec4f24105810219d42d485a10c32002432586450a6a14e431f890113ea211c43682e5041e4cb40c180b7020904fe28b80808233053c1328ce48103125493180808113192c32285330c7e085416282dc810334bc04480810c7e19dc29c853325be3344a5380090231020669785a10c7e02043528089189e002429c863f112619dc66881188103020426f83ef0112313c3c38a1b1982341c64d8cb518ea120c370410d898a286c1bc85af0b42135c368897120dd022691280810012286c1bc87951385020624a80810012286c29985350c7e19dc7f9810d2116052422e8089134e274c1c089be821b002429985350c7e19dc7f9821d2116216c64a8834810318fc040867a81f7286c1bc85af0b4210742998a1119aa26b44c381cd12b102061bb80fb0a12020409f80091436341c6828c7507ea326a07dd05f0b5214cc2d08535039603ec971861f021a422a0e5c509199e286c1e68d2c83070b84139414f808200ec644413f94360ed41db8d1e822f1914023826505ca2142040c63f0cf6) (ReplayFast.packedGroup 6 0x904749402f80e60fbc1f282f71ad2025c0178e4b071a1b7c37f8bcf034602ae6598e06812f03346ca82e91ad201cc1f7804107ca07d4035811f0282041436e8421084a110c74c80970ba612047a28e9307720edc75085b91d3901ce02083e500d601cc08f80ab1b2a00bc05f843108cd02fe725814102b607d40358e99026e029c7258d69099202fa09bc3b503a502ae037806b023e02ac0dc8e4a8157010408f83151d32449c6b481f5034a381c05591b480830104066c02f1c9501060de8e2300823a5c1f282f703ea01bc035805d00e606b40668d69209e0b2c6ca83011d320ebc8da81371c0d0c06039805d00d601bc0fa83e51d2e01040de8e23019a35a482782cb1b2a047c96b42cb819200ac0a0811f06023a6423382cb084a45d47504301875e02fa165c11f10d611ba066ce9f0596047c62784f71d32027428580cc8597010408f84d6837b06f40c48e4a837b06840d6818587ca0bdc5e7413783462f3a020c0411d3d03368cb8e9c80833a5c02083e503ea06146b4802b037a392c0c78e07026e0b2c74c80cd075e3edc0c487011c4603c422742cb87ca06f4725818f1c0e04dc0c28d6900563a5c2048e930312388c07882cb0182064c6ca42cb875a01040fa907c837b06146b483ef1d2e01041f282f703ea01bc08f81ad028203240de8e9908123a4c1d682cb0842388c8b6945b232e085e01b9062837b3a5c02083af084246a471186e7037a4a540cf8d94837b067c493418587de3a5c02083e503ea103c2098e991d260ed401881851c96050406881bd07da1b0c7368425124e1c8410b820b249239fc1c4824703cd061674b836b07ca063c703813703c20fb46058185112e388a0f0c193124d06f674b836b00620ed402083e503ea01bc03580730282034418086c30e4a1c849368ea111ae39fc0de83ed084a249c924824703c10fb602083b5006207d4361876d252d07860fa81e087cb3a14035805d00e621121c7ce4b013e13249438e8a85db00dc1f9402f823e369200cc019005d06661f784d6832f08244a0414d9c0e06640cb8bce823f047c74e85171d3d047e74f849f00a903fe0a6811f0cca03fa167d26b2132365460592bc851f3a5c0e9d2a11d25065e17182e5032e3a3473f8d9504de094c12240ab87760ebc1da8e9d1d2e3a4c21c84912131007e070840b014d00666278e9e802f17441674015803e15f400a823d0ca500560558015003e11747f6828f0a56074c26684eb0ce2016c02c80170032160c2c2847f051204fc0069412851f02ac31784a9017620d2055c01f0c5e117400a8585051e02ac33780df27aa15f47f68675047a4cc42b082dd027e0cbc83140ab815614aa147c62f109a20ec0554015803e160c2c28877002a4a8a0e9c045008e1aca00fc45d283616941f2841f071e11742d283e5083e506c00f80df0ba618642fc81d30c860a3c7d993cb10160bb21f4c0df23cd074e33b81d30cf10e3e02d805d00be2a1200fd41b08ba16941f2841f0a5612c4257801f00ba2a1200fd41b08ba0f9429584af0b4a107c2e9841901be20ec10992e9071e007c83843e58a2e117431780aa8617180435c40bf80f200ec064802b017e1c72131c037188e3f84148821b0e6e098c185430f895203f2185c5fb148109d6218827484730c3c9294227844e2d0c4e1809500c9089e113856b047222dc57b422784722bdc15082ff044e4eec04e422784722bdc17f830b18021adc602833f07ca212463987db0c6a3c6c1138be501f62aba1f2c30b18020a1452443cd8526396a1e0c54b06310eae45b90ef21ee160c8de430ba25e0c2c35b8887155e1cf45ff85e7086e2922185c23915ee300c2e891ff04a2027211cc2b3079908ce281809c83b7025404e41738a0213ac0ed84f704660f040b98bd303da27a20b9c33f282a05cc4f29415067e05cca4088091f0608e4315865b075612da11cc5bb0a5a50544db833f2902203434383db0ee61eec10f833f290220247c1880d0f52270c1d38473097a0c2c11c8fc913cd0f0627584f70782076a119c233078330f419f9481101a20244088f1b0d961cd44ee8c3d067e4c3c5304251806e43da119d4150466078c12881739f5620247c18f1b02e509464f489b7067e52044048f831a26270a119c02713d2263419f948110123c6c93d89c3048a0a74239865f04724b2c4f341db89d6140c1e084eb0a0613dc280812f17aa30fc8e083531596076c62c862914dd076e15082ff0cca1a24128823303b50f3601389c28783009c4f643ab87b62eda18cc5e10b82089444882850fa2175c1b0861306ca08041de8141084109f61d5827d01c62e7418c84e915c50ece159802687570f04050431985660c6213ec9a70756009c5cd8a9b01c62e74517827d0142269c28482911d160cb401a43ab814214241d580e3173a481418cc027134d038e34880a10a12003c4d340a1814228bc4d38027172e038c19d833f06822c9454d84172261038e4d380e31f2e2e6418c875f0d8a1f2c5ce82df29022e6a18cc9a701c63e5c5cc81af0766467454d873d1735038e01381af1012204436286cb0f960ecc5ce8a9b01c60d948ce82791736174416f85f90c362e642b594b303be0c62071c33f09d22c92050cb9f09e22e5c27e8b95014217d480d892506a2068459289a7035e057470f40a18a0a13c45cb83551536)) (q (ReplayFast.packedGroup 6 0x17cc2b440fd89e2016c02c81b901fa0d5ca0940fd81fa211c0d0901a81fb00ec1aa881a8077181c02c805d048e0a0401d40f98bda10da072c5cb019b221c12240bf8bc650b205ec607039e439435c830f01fa04c4131906281730a4498e8018815f09ec4b340ab852a2af2054c2810489027e679844707b218da04bc1af1f46470a047c5bf088e112493d408588e20562041c4450bc60aea03ac5bf0bca0a0413f40738bc21704142822504da22443ec82f480cf0214033406fa5fe1a8a027c09d0466089c4f6806f02e6013a037c2df13ce19b403784f713b901be2358501136d01b6140806b85220062027c0951331010690085d10afa41742a482ed1fc100fe2f0833f07823dfa01dc297003100ae01b8ace803700fc84440198076365400c819f1c45006601d8d9500d63a6406d80191c96013c6b480c9005601b47fe801b1d3a01047038135007a047c0788177071a0fbc18a8e97076246b43808fb7035210d496b8651281a0f247508e9300a2023c0fe8ddd1cda01bc73f406b80363a7400c8e4b008201ac703406d8dfa006472580411c0e04d4093401b8032392c0208e07026a00ec6ca819f1c4603c400d86fd0245006e67d82930e0e1bcc7fe80411c0e00ec6ca80191c96006c74c819f1c4603c424f8ddd186646841f5865f009e35a403d87fb0a9a3c8c0b2404f807649f46ca401b803200ec6ca801b068a05440ab8e85179e37740208e070076365400c8e4b023e06747118c331d3e013c18a83ef081e35a41c680730dbd013e01d8d9501b60104703801b19f6494c8b0870305660ad43968e6d241607740ea81c31cfe1b6c00e81bb03ca2a0c1c482470a8a0b0405e4041807606946ca403b80760104711801900da392a01dc04f006e00ec0208e23003205340208e23009e3a7c01d811f098a020c03a8aa71ad1020e0208e2303423a7c2628121009e02a400d811f084a141c7ed8a4b124e3a640a78b28809f010471181a10032392c32880411c46006474f804f1d3206840cd8e07098a00ec08f8bcf250e3774092945b0812135a03ac19922c901b60d08650809f00647258e9d0076030c28583bb010100ee0208e230076066c703403b80763a140278e9d0e1a009a027c0411c4600647258e9f00763a141c792df00d63a6201dc0191c9604d40138e9f0082388c061803b009e4a3c74e806b1d323a2c1668e6d122e01b4380812680db45e493483b11d2645ac74b406b826a142c1dd8127201a1292027c0411c460bdc00c8e4b026a009c1598e9f023e377404f802d24a6020c96f86fd0e023a643798c79009e07e410489171d4241bc0e08c7700da01a42a3945b01b212ca027c03b0a9e025c027828e8083010403a80ab00d63a12055c041056602ac70380f1003201d417b9063059a245c3a44041823e006472580af0156381c0138041026a030c1ab8cb322961bf421287070a0e12d439f4041804e00640558e0701e2392c09a80af067601d4020807f0186140c6598fff229a50e437e870702c602fc07c83db0be200647258cfb019a02e41398216819b1e0c7ec8f831e3605f4689927b15f502fe08e807481733a7420a850b0cd502be03a815b0152006417d407580ea381c055c041034e00647468bcf04a60b9473f40759bba03bc00c8e4b0276056c619804100fe030c03986eb0e1202bc0b1816500ea1bf437991a104d64dca03ac0191966392a039c0191c961bfc65940418032392c38286eb0dfe0104055406f859a482a035c2c71d150106020801900d60b945e7406b85d60106054804106a609ba020ce7f0032392c38286eb0e5207dc736824502b60064725802714ee0b34745401f804e091200cc1891c46064c6ca807f031e381c07881951d1a007c74e91ad0e021bb400c8e9918164a049419267015e3a5c73f8247084a0104035817f0312388c0c78e0701e2007c74e91ad0e021bb40c98d9500323a649408e9718160654746807f250639fc93382470082125c2818885015e111467d8ea10c4249cc7368889012a240c0bd802713f501ae1e3839b1d4222249398e6c80830624711818f1c0e03c400f8e9d235a1bf408f80191d3222140c98d950e021bb403f8c0b015e10fc21292811d2e1c94167918f1d263a7467d83a306d20dcc05c82dd2482516a00cc1891c46007c00c8e9c803f063c70381891c4603c40ca8e8d032636540d6801b023e33ec24f81550082007c21e80e500ea282c73f826f04a6220c43f886f0252144c27b8501091a1bc41798f9b05ba1c0c3d7888110f20bdc14d802710e21cb43a1879d22e607dc15b401f82aa006c08f801f10d21244567401f83263a64605818f1c0e062471180f11b2a047c67d8e97038a07841d7801f0a7e1c046ee844f05923a12020c3cf07960f140e2401f8dda1dbc94a92810e2235a474c801f1d2500be89f92948033063c70380f1235a1bf437980e502b6127c08f81b923222f7474280191bba45cc8b092791d3e3a2ca2d82b31cda10244889149084617dc17c861a8037047c035806f0372061400d81a11c45006e066802f00e6006c2078e9e803702fc6ca82e907ca0504017807302b601040fa806b023e3a640d1809d020a3bbc74f8a770036104c04b9271026d068e74c811f0a163a742489196826f1e6474e8e8f094904160618fff0936381a05fd27d005d025e20784131d32) (ReplayFast.packedGroup 6 0xd0c05f824512ba271c4d9822106b5058e2b580272742143a08fc68929020cec08f8027065a0a8c16d88bd05a1000e2dd80030fba1f643b58ef70ff2520431285410392058c0bbc027023d058e344832d05460b42001c5e123a6183ca1d80030bb20d0c1428383147100e61138021007203f429d80191fc6009c4ae8989068e0734738811f82c626fa07ec60700c500863178607065a13a41699409284e449453482910042061c02a84a924e231b453889be80e311143368b60806b055c038814e803f2a2c08f8a95003e1fdc874401f803e2a3401a82d9151d00d677b8fad151600d45498a8d01fa2a5c6898fc505062a2208fc01f006a2a4c54681158ba20bfc0864035806a2a4407e8a97003e091408a948110221b2c5008117835e467208ac1e315190376303828500d500d62848035095203741224035806a091207ec0fd0a0a2a2207ec0fd09e22a4207ec4fd151e2a2c6898fad0f56476454984450a2206bc90340cb8cb61e4424240678d7a415a031c34300d500e6142802712b9000e001806300722e440338b2309d20452033c00300ce032c5c9403980ce2e4c01c8b23012a2e12033c3550006018e303806d1531000e5c791d90006018c54c8b9300ce2e342f5866d06822e447b288090d8a1f2c5164067971e17440338ae105fe04345c2406785660452031cb85171e045427580e31722045c05e80671646018c1aa8b9280cf2e3c27580e317221a3c161847108f211dc033834f1725019e5c785f900062e343368f071f8a19547c287b317162de40ad85cf00ce03f208bc4eb01c62e4433284f505ae2e4c15180391645038e2e89201006e0c6c83a4003971e038c5c984f105be2e4441f92a11d8e2e2c08b8b23023e2b842e188cb2196000c516411f907e15e43328c710cf212448cb8acf060e21a208bc0e324062e4a071c2df1722038c08b80951645045e16f8b9100730cfc08b88091f2e2e3401c8b8f023e05e45c54039867e045c4048f97171a1f6c01c85e10b7a4adc3a6834d1531045e19f8f1b0d8a05da065c039145a00ee2f0803a80730cfc4658117171a19b401c8b8f1ece203440488110e6a1ea478d86cb02fd00e6516811f171600e42b5833f116e032c57041178ad605ec08b88b715c1045e14e811682ff0c64516417ba2fe2a6201cc661023e2e2c19f8b91007205e62e188870e7a2a6208fc11f10120cfc7cb90dd1719047e19f8f1b0d8a047c5c88177861a28b208fc329171a0cfc7cb88091e36269419f88cb023e2e3c2f08a2d044a0c9c47f826d22b61cbc18c411f867e047c05e87551459047e2ed84cf0081045601389a4820304bc9b34063817a018c10189b30a0226fa05ec0d7017a05fc19a40d782fe035c28484eb006a270206bc22702022fec0bf8b41138206bc0138a4701ae2e1c26b854b0bb62fda06bca4702022fec0bf8b41067e04545fb82df17ea19b43b2825904f22ab42fc835305423bfc06b41158202067c5fd410186aa05ea05ec0bd17f2066435340bd82fe2d0405e8a4709e22fec47d8177086d02f60808bf7022a02f45fd4115822a20240bf8b410d220cfc0bc88871f2e2ab439e8bf4822b05fc5a08f1b0d8a1ad45f9811f17f60cfc1868a468203045408087da822b089c0d1817f168216f419f811517f5068e47b88f302fe2d0412a93f31559066611e819917f61e345fb822702fe2d0419f93f3155a0a042f0817f16820cfc12f83650eca1d848ad8bf50f52087c2c782291f922ab20cfc5e102fe2d0419f8225050a456c12f8364833313c405e4115948e0a1405f8198817b089c05e8bf9033e047c5f986b5148e047c5f9817f168223dc0018af5022a0eac24690f6833f05fc5a088f311ee2fdc12a8355155902f690088a323fe2fdc5c38a470b3e0a1422380bd1d161f1c75e417ba3b205ea0ccc50517690616095806a82ff02545f1417782ee2ab20bdcbf700da2ab20bccbf90b96291a0bbc5e70bda2fd40f48bb482cb45fc1224163867e02544c941598392175a07bc32d188d003607b9086801700340054157801a0e5a0aac00d08d10516006814482a3003479c414f801a112a0a6c00d0445035e00680d6828300342164137801a096a094c00d07e1049e006886a823f00343b44105801a218207ec00d07150236006885a810b0034046405f801a215202ec00d1089016e006882c80b3003440e4049801a1f4a021c1ff1d8500360068043004d011e2f08c66808b1f64a15403b84da1f6447f400d801a0d4c1228357109e03f4410803b1096012402288470ba220fc421852f0cda20d401d884b0cc2003419d868900b6016402e805f021a0bfc1448831010a207a022c0fd104200341a9824504520d5c42785ef0676011c022828122b60d8417b82f10536045a07ec3490019010e023804502f1003607e804300b6016402e805f001a3274a0940fd8076212c021804523820a9a021c03b10961984158813e80770414423804300760912021c04302b603f44108171106e041442385bd008e0f744148757106103f607e874f109d010e07e884f020a211c2f085bd008e010c022811f10420cfc443881b06a64d4413782f7114d047e07e884f069244c4a098245035a160440b4105820a20a408f8834820b03f4427810510863f144048fbd09f62094a688836823f03f442784f7040620da082c049008e))) (q (q (ReplayFast.packedGroup 6 0x52043578245067653141ce40638bc2018c19f8faa80c700fc4ab405f8bfe07c4773810104ee0e7c05b810480af0cfc4ab404f92b600fe2f0803f00ae013c34880710ad60a1430383490072027427289cf00be3d2c043833901261abc0318809226226fc0ad8716810f1e2c226824480bf00fc02b804f0d22018c04493fa809f00fc4ec804f0f52017a027c03f13b217847b1804f013a18bc13e8441041d013e01f80388097180c118403f809601c42b5804f101a202440887350f523c6c36580bf0742209c01f8086817f02fc02788110d96202478d880d0f521cd4420803f021102fe02788110d9620343d488091e361cd43e49471007e012c09b404f8096520419f813680970374038856b0b820a142f0917f012a012c0278445017e011c3ec866d04da2672025c09506a604bc8e080710ad61704142804b0cf20bdc09f8361021603f4222866d008d04fe2f0875f0eba1b14136899f1e3e2612085c09506c20cfc275899880970a142f0804b23560cfc112915b244d013e1b3804e80e3170414288490fb63e0c3ec8ef7021604fc0af86c50fba1dac01d8095025e0d4c8e08985230643cc4cf899b09d64b2c02780711339057e2f08057045a44c49c5815b139e1abc1ed94be827f042c2e0828510921f6477b803b026e26d40f481d8826f1404043411f809e27aa085c5c1050a21243ec8ef7290e0912084c095133903f68bf8cd881f3240c8bf8ee7020207a41b9930281ef42bc3da8fb30bf20022072c9f3002e278a066c0a313b603341aa80d78c0e01b412240cd8146276c8ec89d681970d5490340a3932a257c02b89d70196028c2fb868905be48044ea832f0bce09b43db90f7116e0504149856b13a622744df85c70549032e02b89d70196174c4ec899512be03942fc843701f2179c4da89d508a600542bc833113a21874030825d058a273a065c9d904fa033412280cb13a619542e4805713ae265419f86930e7a2752066c5c9110e2652065c5c9132a03344ca80cb086e257a065c05713ae179c9d489d481470cfc4da82df0bb6257c4ea852f0cda032c13e84d10145032e11289b50b9a15ca051c9cf08d626fa049c95f0cda27548c0917f03be520c12240898ffe257c03184e913b244744df406381ba257a02bc05713b2265422f895e80af265402b803913a1015e4af854b04fa176426980728073018c40486c5101a0224122805713b216f401c4089811226541a482470c0e15ba044c06310221b2c4048f1b101a1ea439a8833007e257a031d481039617841a981d90ff207a48bf81f10c4a26d42b58577230211144e9898b030207344af405f901a018c122805f03b1018e406948680bf1a240f4917f1dce257c982856b06e6240c04992cb1316265411d89d280af017c4ea87a90bc2028c2b5856d13a641e462f805704fa257c03180891ec5028e3d487c90bc2474c2ac827d0726257c2e080630c1a02264da843d07c223a2031c5e1088a3d8a02fc7a912be170402f84fb136a51248bf405f8f0a17844e781e91dce26d41c991f480af1ea42f084471ec6257a01cc69d137d009622385bf0bc21eac3ec87f70a1a1444309860d1f2a0efc0a180cf040e442a010c025065d005e013802100ae005c3fb82670d6a27f200bc0571342263c01c801700420054239853b096a3eb44a58f4924f626f4122931104ce136202bc027006702544ed402583de0222010c0b9004a008401389fb13ee4c9c4b44025802e015c2ec8025070608b434485ff026e08c41f1834703e23e6c98240258066009202bc03327f60092019c027131e27ec4b486cd04764c9c122856b269d009601389a0802f0094010865d0a7614b43428033047e11cc02b88dd11b228dc59785c7039a0a7411287b900be028c82d94950486081c03180170136042c36f82bd0c821ca43a2874102be40644a5871f0a8647341bd86bf0dae092c06540a3853a07342b5865d0e661cd43a187ff05720bdc78f8fe11761018e3dc8225053a07342e384730cba1b4c36186df0e42018c08480a304861ccc397876b09aa252c18981610d9a032c2a181bf06f61aea065c55503cd028e3dc80170135018e112829d039a171c32e864110e6058404d405f88e60efc1dc80ca802f01ec1ef801680af14ec019823f0042015c013896880af07345b940338042009c4e689b112d207341cc85c50f82056c39c93090369009601c84a7004e26c2010c027131d005e2398225053a4bf418940038006005c04a8bea802f48140018021002e13ac01389be802f176c16f80250ba2035c26b802712ba271c3368fc510123e0c00b83a70fce0bdc08689be802f005c05183d5217d009601c80032406008601389c88007000c1a780fc800700840018025004e2712012c0250c0e44c403140258baa0084344805f044e18bc6238321063e05a40498057004a00ca02fc0d700be008407b87a502ee05f207bc0d702b6198425c8471027d017e01c802181ee035c00182a3065a0c446038021044e017c0ad83250676520440886cb022e271202fc22705460cb43328be70586017c238833b1031000e3038003069e018a001c00314a2047c06e4165898e058e07990ee823f000c2748039804e2732001c0390a76000c2b6811f101e1b2440687350ad616ec0b18179065a25744c489c7261205920bcc78b02f20d044b941798f52) (ReplayFast.packedGroup 6 0x37ac076802d05ee02fc0f5402f8016383400d8deb01da04cc02c802e808704941d982388023004c284800b1c1a006c6f580750086004c28480750016383400d8deb024a062400840438086049203ac43d000e3b0400d8deb27a6120c761840902122352029c013000e014c06d843503261424003801b1bd6002c70680431d8604949e984090491014e0c99066802701d402980071d82002c706801b002637aa029c0071d82002c706801b1bd603b4099805307760edc1df80871d7a3ad4762804302aa3a9409187030e9601dc67682fc80ef4a142048ec280eb001c760800b1c1a006c6f580750dfe45da03ac01b1bd6002c70681330e3601d40d98e5280eb3b0c28d8066800f001c11e8ec280b3002c706801b126237aa017c1110766044a003c0070016383400d8deb005e0f141e98eb91d86494c7628ebd0016383400d8deb026600b437e87010de601644a0816708b2065c1038e831cde3a9474581c1118601d403b819080eb043c15986ce80b30344063809d1ca500be0038ebd0016383400d8deb01da04cc016803d005e048c38187010e9601ec752805901d63a0c03a801901a608147db83af25623ae203dc00b1c1a006c6f58133005a00f4024867500323b1406983bd07cd0166159800b1c1a006c6f58133005a00f47528ced00b2006406982051f6e4afc1de8eb50d363b12002c3af000901de0498665004d00be0178e2b1d86024c33092ac805f3b0c729801b1bd605d40058e0d00f6394c00d8deb000e3af40058e0d01da04cc016802f02461c0437684911d724a042a78d9b03ea03540a2402f9ca6006c6f581750016383468883f322c2418c1598ced01960fa2003c00715ce394a003c007002238ac0058e0d01fa3b0a008ce2b003637ac0088ec2800f006c0038ae70085001e96e8e53000e01dc0178d7080ef0fbc0058e0d003637ac076813302461c043b786fd1ffa344406492c70136366c03b8ec308120ffc2068eb5010a30240ce82610ca1021621284330e223ae2003c00727d100be96f8ec2800f002c706801b1bd603b409986610d4e480480392df17be001c6b88425005e366a00dc01b1a2203fa00dc00b1c1a394c04280c31c5603bc284801b1ffd03be0618e2b010a03bc729800b1c1a3b0c033906701fb313c03dcd7119661bf47fe813500f60e348ae83ef096a135a061d24f034216aa042c085247a030c11e94270305030e042923d0cca3b0c049d2ad098a2332042c0ef1c5610147618c4f1ca6002c7068ec1020e3af200dc0d100363af2040c0c901fa35c200dc0c90186006c6b88d9b08a2449a00dcd11019e03240618e8b1ae2366c8939249080210441304011989e2d62005c18f1ca604c4085850900163b048338ec3020a047c0cd82e31c563ac40d281490286366c1ae8e8b0022021475a8ec5006204bc93386eb0036024a005c1a5033638ac72981311b36020475c80ef1bd600b409d811f05c63ac41ae8e8b00163af41d792810dd619d41728ec500363a0a040c14b0216142404083c50965042e729810b023e066c1718e2b1d6206946cd8137027637ac17f877a826f0e54097c253012503be6888292817f3a9410080bf1cdd020608f812f1bd6124c760849b1d720ec472981310216066c0d38e2b1d620204077835d20ce3a2c00893d3094504c606181a51b3504be24c8d1105ba1dea08fc1a70b55042e079819b0321042662384de820b0edc1df83b1010e3ad47628eb90812051c2188275084e15d423240fd818649f46cd40cb84261a6497981c30bf2099205fcea503f6082474188f11d8902760c98d9a81270b94741408787620edc75c836d1d6901661098058802308641e480e7002101d6106805880cf089c0ed8999046627b403189dd023e0cfc173406389ee0272027c1af067e3c2a012c075010e018c0128067009e20247c186c51f2a02fc27b8092817f344c4f0409390121b1401280671f2a2762012c067009e272c03189bf1f162704417882b1dee00942708226810f019c043804f0bc627f44e686571eda25a203ac3ef00ce01d411e84de80eb019c03a850313b101d6278804f010e0fbc303846500ea022628189be80eb1a041eb85e30b7e3e5469087ff0fee1df43d487bb1f5a0fe430982371a2613f44b0406d807e2572033c0670cc202243514067847a1a4408f806d009e0f5c2f180870b7e01d4049803f00c620343be878500ce0fe2049c3ef122a276a03ac06d009e021c2df8b6f0fb61f643bc8ef725a2018c1bc809313e601d483c40938702273203ac04f00da2dbc3ec8ef700c61a4408f80750c0e0fbc0498087019634a405f40cb8a5a14bc4f98577293502fe036804f16de1f6477b80630b7e5004110896880db02243308691009e178c04385bf07de181c352806d08ca047c098910921ca34a4692856b05ee50ec3ec87e506aa1e04365824520ae0dfc195408981121a8404383ef0c0e3af4049c46517be0152044c0930112147404984f10cc217542cf804f07ae178c04385bf017e00fc14289f30cee15ac30887dd0ed63c244e640bf8bc625a4031880d0f0a1ea42159429072615ac2b18964816f258401f89e281270fbc30384650113021c76e406d861e0152027c607009e091c036404f809e032c4de40878882021c4de83ef09e222fa043c441009d01c601f895e80c7018c15485e1290e)) (q (ReplayFast.packedGroup 6 0x1fc000801d015d000600e801500021984005834b09ae01ba005c00100fe025403e4001808e11cc054802f00161f5c7fb87a30f4a4064407833f1f8a267405582df00020e64040400b801600bc00b80a9008e173400a83d908e6011456e8b6d0082017c5bb4045801600bc0548047003a0054022804101c901161128017003a01142a980ab00a601cc047809a808b005c239804501762c72022c5cd07b21a1414280451636316c02fc4b700ee1e8a017c0a90016011c04189db008e02a4041800b0b9a268400a801d09ae0bfc01780fb13f6091402f8291013d020e23986890fae3fdc19f80b70f4a004c060400b803a0054344866106aa020c04380bb011a0b7417f90750016123c2ea84c6810f020c0178266810747641aa8291010d02062398ff70f421e3c3d187c90efa1ab432d893307022dcc9b88775091622a416f88a4808f01fc02380bf135d01fe00e8015031501de39a877d0566111c48483f70b2a17742ef83790aca29e40ac93b080e7005c58b4001862200045b44063a3b201da027c0150df5013634488b70afa0162023c09d135d00e600e8689015a0b7200ec039004e0b6401c8027070e00e4023804d003a13ec03185d909a206bc0278b330106288a027c5e100e628ec222804e80c700e400e80470bc2013403184fb002a0284181807f01d2013c5114039808e013400e84f7007101fe22b8b32808f01fc01382d9003a020419f807f004e01340d7806309f61a245e28fa5070a20244078f1b0d92252413e84d114b600b43e8815b05ba0d4c23e8377008d020603f80270cca01340d78063002a02045a8832d0d5629a41bb8a5b1dd60282040c31d00ff018c27b89d680c713dc16f8063003a0cfc184804d09f6005403f808101462ecc5e18f97101a28ec11283fd00822f02040c3090bda10fc02780a280ff176c268827c80c705bc031801d09ee028a031c317004e13ec031807f00c6020440786c9004e01340d7894905b209f2040c689003a009c7e29487010101fe16c8b3280c7009c196836e809b0054031401d802a018c00e84fd09ee276a00ec4fd035e009c33284fb002a0074355920108ca02d472780270cca0074355801509f6480405a84651b4a009c03f8b4f1ada3a2402682852995013616c8a5e803b009c9e08027035e13ec00a8093009a13dc3fa9333014a029c977801d159e025c05a8e64812f1a242ed8fd70c42130404b94a705c20b52026c093004e13ec00a80b1016a00bc3ad804d087e09f2058c1af016200bc13e8c6114bd02c60d7801518a1025e15f8118812700548c7802705b2162c87b408d8522040c00c407d93ae01c603889da80970bfc15086650d12437c0b183cd098e0bc42ea80b103a1011e47380f32382047201fc2850b82178411288910076152c8ad91db261601f42b8811706c21b8c1b24001811a059400083390002024c1974001808e000419d80ca8003011c1968015007e000415082ff272e03ec7fd856b03be00ec3f7801e808f012c02383348097012c19f80c716d5011e04a803f8096011c2f08c2d002a0cb460f803f01862d32025c04b0d220a14177803f001e031c04b404b8d220cf2023c047066a012c04a8c2c8097011c19a803f042200fc02382850192025a023c221044a087c14285c10126007c02580d1008d012e00a8b5f0d1211142238b3700962caa068c66d133a006c5a640cb81261a2402c832e81930cd4063c33b0d1e016419c40c3a2b6045a022c5df259a0112060c80f29a502fe1aa80dc81770acc01440ab8baa02ac950813c815715dc2b3920b1ec102a6033801589e20052014c32f000d005605d80ab005212d405484eb017e0394038801513ad02fe2758029017602ac25a80a901ca02ec03885db13ae02ee0558026816f0cfc1a0801e80db01b44e4402989ca02ac0138029015f02dc4ef40ab847a01d2054c23d212102764d8803f12b1026e62d8acd003630ba049c32d011b009c01f4015802a00a426e4087805a0062042cab304f6293a040c01f0026267203fd12d238a4bbc3fa811a809717640254025935200944ef40298bb6198428b80290cf501ee1a48f4080bb0cd4003401b80360404773822b045e0ab442e4055805219fa029cc4d002e3172026d441170500a6277805502a6005427580290a4e01340938e9b0b4a0d8c02984dd290a05c406640538cc2053a026c1b700a900a602a81b700aa063c02e805502a6049c2ed8029043202340d888b71ee6014a014d26300aa054c09385db09d602ec00a862108c202340a68807042a0cc401483a90722013202ec18900ab017402a404d8672379c75f8e0b1d6e3acc026405d88c6118402e405580aa14aa025c3e1009501de1aa807680eb01d415086650d46174433490910d120bfc45b90f70526226c39b889d03ae397c00e82f1014a23240c693c300ef0a4402f801880eb4244344805880bf091405480ae80b343dc14988b880a70cdc00340358cca00d2017c4eb01c500b663680aa80370d4c02f4013854203e2008c21b024e0a62004d0af0011002e01b867a800f001c00580811ca5002e00381931b3603046b880c71d7a313c7614007805a3a9400980071d82004483380531b3614240058e0d003637ac07688c3003206240ca91ad1c563ac4380807f049e4fb2016c01b000e00bc9e98ec100223af41dd800b1c1a) (ReplayFast.packedGroup 6 0x6009c33280010a12003c25490e08003000404a834902d6009a000c035004e43bc00080050d1a00ea002c027052643da001c00300560014001800702e2002c0048f9e800f005c0338015000e273c0218037068220241228fc500262752002c03f00061f2c01187f71dee0d2400b800700060014122834127ce00341ce40058006001c0088004802f000c00380170066000a003c0150006001c0384005808e0012006c00d0009005e901800480271cf400240118bf20012005c68f069204b416e400786960122002c00b0a06002c0028c0f000e001400882030a022ee2005c00517d5001e00380050179001e002800b181e00141aa800680170014005800706a600f49c6802880170014020806c800f0a440184005800a0c240014005800e13f40024007800a004432b800716b6141434b8b3b286a1fda003c01b02b644c4002868b0036056c1a882af012a0aa47b980390b4e199416182ff1e7e4604261825701e6082c0f9827106e204f2002c01b02b6004432b8697000e1fdc7d68ef70016004c89880170a1200841488019000a00b2009c01700222d6c5bb84731e92011459d8b511f4e007a005c011002e195c28486970fee3bdc003801b02b61a3400e8b77003e3f1414580130015007600886570d2e1fdc77b9131005d006e0088657003a006c01286970fee3bdc017c4f70172521c55e401f803e521c5bb402589fa007200dc01d0022005c284865709fa1a5c3fb8ef7271a2ddc7e2828b00362d4200ec0110cae00749fa8696803b2d6c04a8c18802f005400789d6802b02540014011809a00bc0258011003a00940278017038e025400a404f8a060072026c01d095243dc01380248097007423a868d060a0092024c30b203601ac80d8503061600b2023c68f02820162018c0310031011601b80611012534a021c03702d901062848040807f1424275803e8083009c16c800e807f003c4af403d85b205aa01dc0211a1500ae04a802a806f3e0c362826880630d0c04240238012001a006c57900aa145c7654005806e3b8428488ed024204e400281ad05561404006867f0cee19942738efd004e0f0c018846708da008c0a88df927c6010a011c5d307de3a6c33f8d31283e00ec824809100460a1a018ced301b6039c0188f1500a237e2006c1ad11da04a400c80cf001a01a406d80e11b4e3604a6a807906ba3b2c0d08e3522861bf43808ffd0dda026413d9266801b00641e885011a6223b40ab846707de00ec0068ca8807706b40908df900864f8c14f88f903420df2002c03b1cce14244768121007a086c2808193032a364401f83c71db2369c0028edc807f016c02491aa807b23b409c8019007a055476e80d3032606240ca8da71c6a3b2c1279425228500f6755819518f500ee47681210cfe19dc2738efd1cce064c0c4803b006304e401e8ee31da6369c71a8019077e00c406280f1040e41f201dc50911850036338800c800300040c1400f8002003a01cc0011d2900d60008334805f000462a402b80022762012c00113f1008600084d8803b000461b40178002318a00ac00116e900460008c4a801700041994005800a454c191400980020ce2001c05d00030004004822d00060cb4025400980060004196807a800300041ba80028003002400080f524e200aa004c009000200e4001400981b2000a000c009002200040058b46801300440048ee500061994344828c802300640048001002a005c00881af02e60192008c0110002002400b801d1c3e0574095835500120074626833f0041005e00a8011001228ac13d801f00022d8c0d7801700430d4c72b4017802a00840088009145609ec00f800116c606bc93e833b06b209bc0d582e51c99004600b8001050a00440d78e1e802f008400b8003189e01d2008c01d002a298451282330021005e0018001002e2a8c4a382c7000d005e1428015002e28942228a210a02288a00bc285000200740ae8017088a28f42808a52804300840008003001200745a38405058e2f3c126835f1c3e05741a9818480430024000801500420a145b181af080a000c0008b47059a02ca010c003001200045158281003e2d1c20282c706a608d200bc009003a005453082851879004600a800100ca29bc0f68501147d002e00486891dca4ccc06f80110bb203dc33f810d009d00263448001002e002c2fa8009039e000c01a92010526007433285d12036022c5a3400b8006480400b8025003a0054010800b0a0d00ae87b8002804b00dc01a40218006005c332903b202e013200bc0032402005401590f68017176c00e80151115000e013800180c600044af8001003a258400a8067000225740018001012a015c0be87a51a2614044ad400392d20006000800301122732001c001137e01b408a8001003a000c133806c800300042ec86610d4a002c00b809500fa275c1a780d6802f005c00085d921ce198435282df2406008404a89db136a100c4ea4017803a0872005c32f04a20332000c01d002a062c000801d13be00040058025003a005c2808b48802f00040058017004a00bc01d84ff019900ee2a5801d0a023072017c01d002a028459384ff044a2e9c1d285e1007609b401f856b0e5e2e8c0ac8f60804b000400e8024802f007400a8ba116ae30f42a58233187d002e000807f00160d3c00e81848017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28325 : (runProg 6 (evenMask 217) (s28325,get4 s28325 0) p28325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h86 h91 h96 h106 h111 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28325 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5059 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,(R Z5770 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2847 117),Z7195,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4224,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1191 32),Z5200,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2145,(R (R Z6026 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7587 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4585 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5385 u43 43),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6534 u30 30),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3427⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4782 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,Z5659,Z1729,Z1729⟩,⟨(R u124 Z2707 124),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3996 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z5104 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1975,(R Z5797 u43 43),Z1975,Z1975⟩,⟨(R Z2910 u128 128),(R (R Z7331 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4291,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5261,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2264 u43 43),Z6162,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3204,(R (R Z7687 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z493,Z4626,Z493,Z493⟩,⟨Z1481,Z5521,Z1481,Z1481⟩,⟨(R u111 Z2489 111),(R Z6657 u46 46),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3481⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4825 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1808,Z5680,Z1808,Z1808⟩,⟨(R u117 Z2738 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4031 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5143 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2033,Z5823,Z2033,Z2033⟩,⟨(R u121 Z2933 121),Z7423,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4414,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,(R Z5284 u43 43),Z1317,Z1317⟩,⟨(R u111 Z2322 111),(R Z6310 u30 30),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3322,(R (R (R Z7762 u30 30) u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u4 Z563 4),Z4690,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1562 32),(R Z5543 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2582,(R Z6738 u30 30),Z2582,Z2582⟩,Z3563⟩,⟨⟨(R u65 Z840 65),(R (R Z4860 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R Z5719 u43 43),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),(R Z7072 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4162 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,(R Z5165 u86 86),Z1158,Z1158⟩,⟨Z2073,Z5865,Z2073,Z2073⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7473 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4517 u43 43),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1372 91),(R Z5353 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2428 111),(R (R Z6398 u64 64) u128 128),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3376,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z619,(R (R Z4760 u78 78) u86 86),Z619,Z619⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5567,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2658,(R Z6819 u30 30),Z2658,Z2658⟩,Z3617⟩,⟨⟨(R Z938 u27 27),(R Z4881 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1900 117),Z5749,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2808 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z5066 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,(R Z5779 u106 106),Z1961,Z1961⟩,⟨Z2869,(R (R Z7247 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z212 65),Z4238,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1202 32),Z5224,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2160,Z6074,Z2160,Z2160⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7646 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z450,(R Z4590 u43 43),Z450,Z450⟩,⟨Z1447,Z5393,Z1447,Z1447⟩,⟨Z2454,(R (R Z6554 u30 30) u46 46),Z2454,Z2454⟩,Z3445⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4789 u78 78) u106 106),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1750,(R Z5665 u106 106),Z1750,Z1750⟩,⟨(R u53 Z2721 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R Z4008 u78 78),Z35,Z35⟩,⟨(R u53 Z1038 53),(R Z5110 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R Z5802 u43 43),Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R (R Z7358 u30 30) u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,Z4299,Z281,Z281⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5267,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u124 Z2274 124),Z6178,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3208 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),Z4642,(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨Z1498,Z5525,Z1498,Z1498⟩,⟨Z2498,(R (R Z6671 u64 64) u128 128),Z2498,Z2498⟩,Z3501⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4841 u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1816,Z5687,Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1131,(R (R Z5150 u86 86) u106 106),Z1131,Z1131⟩,⟨Z2046,Z5831,Z2046,Z2046⟩,⟨(R u121 Z2941 121),Z7428,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4474 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1328,Z5296,Z1328,Z1328⟩,⟨(R u111 Z2334 111),Z6330,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3337,(R (R Z7786 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z580 68),Z4695,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5551 u43 43),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2607,(R (R Z6763 u64 64) u128 128),Z2607,Z2607⟩,Z3581⟩,⟨⟨Z864,(R (R Z4864 u78 78) u106 106),Z864,Z864⟩,⟨(R u68 Z1857 68),(R Z5724 u43 43),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),Z7083,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4182 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,(R Z5172 u86 86),Z1163,Z1163⟩,⟨Z2079,Z5962,Z2079,Z2079⟩,⟨(R u121 Z2979 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z384,Z4530,Z384,Z384⟩,⟨(R u91 Z1381 91),(R Z5364 u43 43),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2433 111),Z6442,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3384⟩,⟨⟨(R u79 Z637 79),(R (R Z4767 u78 78) u86 86),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1659,Z5573,Z1659,Z1659⟩,⟨(R Z2665 u123 123),(R (R Z6828 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3633⟩,⟨⟨(R u91 Z952 91),(R Z4885 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1909 117),(R (R Z5756 u43 43) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2818 53),(R Z7135 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z5077 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R Z5788 u106 106),Z1966,Z1966⟩,⟨Z2882,(R (R Z7277 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z228,Z4266,Z228,Z228⟩,⟨(R (R Z1230 u86 86) u96 96),Z5228,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u111 Z2220 111),(R (R Z6098 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3158,(R Z7663 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z462,(R Z4602 u43 43),Z462,Z462⟩,⟨(R Z1471 u30 30),Z5401,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z6568 u30 30) u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3455⟩,⟨⟨(R u79 Z739 79),(R Z4815 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1764 u106 106),(R Z5670 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2726 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4012 u78 78) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5131 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2008 111),(R Z5807 u43 43),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2920 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z304,Z4312,Z304,Z304⟩,⟨(R u121 Z1280 121),(R Z5272 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2287 124),(R (R Z6230 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3233 u64 64),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z546,Z4658,Z546,Z546⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5532 u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3528⟩,⟨⟨(R u32 Z777 32),(R Z4848 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1827 4),Z5707,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z7053,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4122 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1143,(R (R Z5156 u86 86) u106 106),Z1143,Z1143⟩,⟨Z2058,Z5843,Z2058,Z2058⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7449 u30 30) u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z352 4),Z4482,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1336,Z5305,Z1336,Z1336⟩,⟨Z2382,Z6350,Z2382,Z2382⟩,⟨Z3352,(R (R Z7807 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z587 68),Z4718,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u79 Z1595 79),(R Z5555 u43 43),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2611,(R (R Z6778 u64 64) u128 128),Z2611,Z2611⟩,Z3593⟩,⟨⟨Z899,(R (R Z4869 u43 43) u78 78),Z899,Z899⟩,⟨(R u68 Z1863 68),Z5733,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2781 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4192,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1177,(R Z5179 u86 86),Z1177,Z1177⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u124 Z3093 124),(R (R Z7538 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4554 u43 43) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5372,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6470,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3412⟩,⟨⟨(R u79 Z641 79),(R Z4773 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1694 65),Z5579,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2679,Z2679⟩,Z3647⟩,⟨⟨(R u91 Z961 91),(R Z4890 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1928,(R Z5761 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2822 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3982 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R Z5082 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,(R Z5792 u43 43),Z1971,Z1971⟩,⟨(R Z2906 u128 128),Z7295,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z249,(R Z4278 u43 43),Z249,Z249⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5248 u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u111 Z2228 111),Z6114,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7677 u64 64) u128 128),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4617 u43 43),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1475,Z5408,Z1475,Z1475⟩,⟨(R u111 Z2482 111),(R Z6638 u46 46),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3470⟩,⟨⟨(R u79 Z743 79),(R Z4819 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u43 43),(R Z5675 u43 43),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2732 53),(R (R Z6997 u30 30) u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4024 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R (R Z5138 u86 86) u106 106),Z1082,Z1082⟩,⟨(R u111 Z2021 111),(R Z5813 u43 43),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2927 57),Z7399,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z323,(R Z4386 u43 43),Z323,Z323⟩,⟨(R Z1310 u30 30),(R Z5278 u43 43),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6290 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R (R Z7753 u30 30) u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4674,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5537,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3534⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4854 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1834 4),(R Z5713 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R (R Z7067 u64 64) u128 128),Z2753,Z2753⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4146 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R (R Z5160 u43 43) u86 86),Z1153,Z1153⟩,⟨Z2064,Z5852,Z2064,Z2064⟩,⟨(R u57 Z2953 57),Z7461,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4509,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1340,Z5333,Z1340,Z1340⟩,⟨(R (R Z2397 u78 78) u106 106),Z6374,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3359,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z595,(R (R Z4756 u78 78) u86 86),Z595,Z595⟩,⟨(R u32 Z1611 32),Z5561,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2634,(R Z6789 u46 46),Z2634,Z2634⟩,Z3611⟩,⟨⟨Z914,(R (R Z4874 u43 43) u78 78),Z914,Z914⟩,⟨(R u53 Z1879 53),Z5742,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z7109,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4212,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R Z5186 u86 86),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z7556 u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4566 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1405 32),(R Z5376 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2441 111),(R (R Z6490 u64 64) u128 128),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3420⟩,⟨⟨Z657,(R Z4777 u78 78),Z657,Z657⟩,⟨Z1712,(R Z5653 u106 106),Z1712,Z1712⟩,⟨(R u124 Z2697 124),(R (R Z6868 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3672⟩,⟨⟨(R u4 Z976 4),(R Z4899 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),(R Z5766 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2836 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R (R Z5063 u86 86) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1955,(R Z5772 u106 106),Z1955,Z1955⟩,⟨(R u117 Z2848 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4228,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1195,Z5203,Z1195,Z1195⟩,⟨Z2151,Z6034,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4586 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5386 u43 43),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6538 u30 30),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3428⟩,⟨⟨(R u79 Z732 79),(R Z4783 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1734,Z5662,Z1734,Z1734⟩,⟨(R u124 Z2709 124),(R (R Z6883 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1030 53),(R (R Z5106 u43 43) u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1976,(R Z5798 u43 43),Z1976,Z1976⟩,⟨(R Z2911 u128 128),(R (R Z7342 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z277 u86 86),Z4294,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1268 121),Z5263,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2266 u43 43) u60 60),(R (R Z6166 u64 64) u128 128),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,⟨(R Z3205 u128 128),(R (R Z7693 u30 30) u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4628,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1495,(R Z5522 u106 106),Z1495,Z1495⟩,⟨Z2491,(R Z6658 u46 46),Z2491,Z2491⟩,Z3491⟩,⟨⟨(R u79 Z748 79),(R Z4838 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,Z5681,Z1813,Z1813⟩,⟨(R u117 Z2739 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5147 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2035,Z5824,Z2035,Z2035⟩,⟨(R u121 Z2934 121),(R Z7424 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4418,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1319,Z5288,Z1319,Z1319⟩,⟨(R u111 Z2323 111),Z6318,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3327,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z564 4),Z4692,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,(R Z5544 u106 106),Z1568,Z1568⟩,⟨Z2585,Z6740,Z2585,Z2585⟩,Z3566⟩,⟨⟨(R u65 Z843 65),(R (R Z4861 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R Z5720 u43 43),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),Z7073,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4166 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1160,(R Z5166 u86 86),Z1160,Z1160⟩,⟨Z2076,Z5871,Z2076,Z2076⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7475 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4519 u43 43),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1373 91),(R Z5354 u43 43),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2430 111),Z6418,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3378,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4762 u78 78) u86 86),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5568,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2660 u123 123),Z6821,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3618⟩,⟨⟨Z940,(R Z4882 u78 78),Z940,Z940⟩,⟨(R u117 Z1903 117),(R (R Z5753 u43 43) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),(R Z7128 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z5067 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,(R Z5781 u106 106),Z1963,Z1963⟩,⟨Z2878,(R (R Z7253 u30 30) u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z218 65),Z4246,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1205,(R Z5225 u106 106),Z1205,Z1205⟩,⟨(R Z2161 u46 46),Z6077,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z456,(R Z4591 u43 43),Z456,Z456⟩,⟨Z1464,Z5396,Z1464,Z1464⟩,⟨Z2472,(R (R Z6556 u30 30) u46 46),Z2472,Z2472⟩,Z3451⟩,⟨⟨(R u79 Z736 79),(R (R Z4790 u43 43) u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1760 u106 106),(R Z5666 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2722 53),Z6934,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4009 u78 78) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5111 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1998 u47 47),(R Z5803 u43 43),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z291,Z4306,Z291,Z291⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5268 u43 43) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u124 Z2276 124),Z6182,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3209,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4646,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1499,Z5526,Z1499,Z1499⟩,⟨(R Z2506 u128 128),(R Z6674 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3503⟩,⟨⟨(R u79 Z752 79),(R Z4842 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1818,Z5691,Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z7038,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4044 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1134,(R (R Z5151 u86 86) u106 106),Z1134,Z1134⟩,⟨Z2047,Z5833,Z2047,Z2047⟩,⟨(R u121 Z2942 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4475 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1330,Z5297,Z1330,Z1330⟩,⟨Z2346,(R Z6334 u46 46),Z2346,Z2346⟩,⟨Z3339,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z581 68),Z4696,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1592 91),(R Z5552 u43 43),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2608,Z6767,Z2608,Z2608⟩,Z3586⟩,⟨⟨Z879,(R (R Z4866 u78 78) u106 106),Z879,Z879⟩,⟨(R u68 Z1859 68),Z5728,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),(R Z7085 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4186 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1164,(R Z5174 u86 86),Z1164,Z1164⟩,⟨Z2080,Z5966,Z2080,Z2080⟩,⟨(R u121 Z2981 121),(R Z7502 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z387,Z4538,Z387,Z387⟩,⟨(R u91 Z1384 91),Z5365,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u79 Z2434 79) 111),(R (R Z6446 u64 64) u128 128),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3385⟩,⟨⟨(R u79 Z638 79),(R Z4768 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1663 1),Z5575,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R (R Z6838 u64 64) u128 128),Z2666,Z2666⟩,Z3641⟩,⟨⟨(R u91 Z954 91),(R Z4887 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1913 117),(R (R Z5757 u43 43) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R Z5079 u43 43) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,(R Z5789 u43 43),Z1968,Z1968⟩,⟨(R Z2883 u64 64),(R (R Z7282 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z236,Z4270,Z236,Z236⟩,⟨(R Z1231 u86 86),Z5231,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u111 Z2222 111),(R (R Z6100 u64 64) u128 128),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7666 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z464,(R Z4604 u43 43),Z464,Z464⟩,⟨(R Z1472 u30 30),Z5402,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6598 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3456⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4816 u78 78) u106 106),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1765,(R Z5671 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2728 53),Z6976,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4015 u43 43) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5132 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,(R Z5809 u43 43),Z2010,Z2010⟩,⟨(R u57 Z2921 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4374,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1288,(R Z5273 u106 106),Z1288,Z1288⟩,⟨(R Z2290 u106 106),Z6234,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7744 u30 30) u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4666,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5533 u43 43),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3530⟩,⟨⟨(R Z780 u15 15),(R (R Z4849 u78 78) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1828 4),(R (R Z5708 u43 43) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z7056,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4126 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R (R Z5157 u43 43) u86 86),Z1146,Z1146⟩,⟨Z2059,Z5846,Z2059,Z2059⟩,⟨Z2946,(R (R (R Z7452 u30 30) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z353 4),Z4490,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1337,Z5308,Z1337,Z1337⟩,⟨Z2388,Z6354,Z2388,Z2388⟩,⟨Z3353,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z589 68),Z4730,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5557 u43 43),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2613,Z6781,Z2613,Z2613⟩,Z3594⟩,⟨⟨Z905,(R (R Z4870 u43 43) u78 78),Z905,Z905⟩,⟨(R u68 Z1864 68),Z5734,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2782 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4198,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z5181 u86 86),Z1179,Z1179⟩,⟨(R u57 Z2089 57),Z5982,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3094 124),(R Z7542 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4557 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5373 u43 43) u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u111 Z2438 111),(R Z6477 u46 46),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3413⟩,⟨⟨(R Z650 u78 78),(R (R Z4774 u78 78) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1700 65),Z5580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u60 60),(R Z6852 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3649⟩,⟨⟨Z966,(R Z4893 u78 78),Z966,Z966⟩,⟨Z1931,(R Z5762 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2833 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3984 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5083 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,(R Z5794 u43 43),Z1972,Z1972⟩,⟨(R Z2907 u128 128),(R Z7297 u30 30),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z250,Z4282,Z250,Z250⟩,⟨Z1235,(R Z5249 u43 43),Z1235,Z1235⟩,⟨(R u111 Z2233 111),(R Z6130 u30 30),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7678 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4618 u43 43),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1476,Z5411,Z1476,Z1476⟩,⟨(R u111 Z2484 111),Z6646,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3471⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4820 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1799,(R Z5676 u43 43),Z1799,Z1799⟩,⟨(R u53 Z2735 53),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R (R Z5139 u43 43) u86 86),Z1088,Z1088⟩,⟨Z2026,(R Z5816 u43 43),Z2026,Z2026⟩,⟨(R u57 Z2928 57),Z7400,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4388 u43 43),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1311 u30 30),(R Z5280 u43 43),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6294,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3317,(R (R Z7755 u30 30) u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z557 4),Z4676,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨Z2560,Z6733,Z2560,Z2560⟩,Z3536⟩,⟨⟨Z811,(R Z4855 u78 78),Z811,Z811⟩,⟨(R u4 Z1836 4),(R Z5716 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),Z7068,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4150 u86 86) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1154,(R (R Z5161 u43 43) u86 86),Z1154,Z1154⟩,⟨Z2068,Z5856,Z2068,Z2068⟩,⟨(R u57 Z2954 57),Z7462,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4510,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1368 91),Z5335,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2398 u78 78),Z6378,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3372,(R (R Z7832 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R Z4757 u78 78) u86 86),Z599,Z599⟩,⟨(R u32 Z1612 32),Z5562,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2635,(R (R Z6792 u64 64) u128 128),Z2635,Z2635⟩,Z3613⟩,⟨⟨(R Z915 u86 86),(R (R Z4875 u43 43) u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1885 53),Z5745,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2805 u86 86),(R Z7114 u46 46),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4214 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1184 32),(R Z5189 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z7560 u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4570 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1406 32),(R Z5381 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R (R Z6492 u64 64) u128 128),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3422⟩,⟨⟨Z663,(R Z4778 u78 78),Z663,Z663⟩,⟨Z1720,(R Z5654 u43 43),Z1720,Z1720⟩,⟨Z2699,(R Z6870 u46 46),Z2699,Z2699⟩,Z3674⟩,⟨⟨(R u4 Z978 4),(R Z4900 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),(R Z5767 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2843 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R (R Z5064 u43 43) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,(R Z5773 u106 106),Z1957,Z1957⟩,⟨Z2857,(R (R Z7214 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z207 65),Z4230,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1197 32),Z5204,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2157 u46 46),Z6042,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7642 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z436,(R Z4587 u106 106),Z436,Z436⟩,⟨(R u124 Z1435 124),(R Z5388 u43 43),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6546 u30 30),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3430⟩,⟨⟨(R u79 Z733 79),(R Z4785 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1735,(R (R Z5663 u43 43) u106 106),Z1735,Z1735⟩,⟨(R u124 Z2710 124),(R (R Z6900 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4004 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R Z5108 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R Z5800 u43 43),Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4295,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),Z5264,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2267 u43 43) u60 60),Z6170,(R (R Z2267 u43 43) u60 60),(R (R Z2267 u43 43) u60 60)⟩,⟨(R Z3206 u128 128),(R (R (R Z7696 u30 30) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4630,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1496,(R Z5523 u43 43),Z1496,Z1496⟩,⟨Z2493,(R (R Z6669 u64 64) u128 128),Z2493,Z2493⟩,Z3498⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4839 u78 78) u106 106),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1814,Z5683,Z1814,Z1814⟩,⟨(R u117 Z2740 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4034 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1102 u30 30),(R (R (R Z5148 u43 43) u86 86) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2038,Z5827,Z2038,Z2038⟩,⟨(R u121 Z2939 121),Z7426,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4420,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1325,Z5291,Z1325,Z1325⟩,⟨(R u111 Z2325 111),Z6322,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3331,(R (R (R Z7768 u30 30) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z574 68),Z4693,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5546 u106 106),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2599,(R Z6744 u46 46),Z2599,Z2599⟩,Z3568⟩,⟨⟨(R u65 Z845 65),(R (R Z4862 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z5721 u43 43),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R Z7078 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4170 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R Z5168 u86 86),Z1161,Z1161⟩,⟨Z2077,Z5954,Z2077,Z2077⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7478 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4520 u43 43),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1375 91),Z5355,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6422,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3380⟩,⟨⟨(R Z621 u15 15),(R (R Z4763 u78 78) u86 86),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5570,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2661 u123 123),Z6822,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3619⟩,⟨⟨(R Z941 u27 27),(R Z4883 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1905 117),(R (R Z5754 u43 43) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2810 53),(R Z7131 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z5068 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1964,(R Z5782 u106 106),Z1964,Z1964⟩,⟨(R Z2880 u64 64),(R (R (R Z7256 u30 30) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4250,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1218,(R Z5226 u43 43),Z1218,Z1218⟩,⟨(R u111 Z2216 111),Z6078,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7659 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z459,(R Z4592 u43 43),Z459,Z459⟩,⟨(R Z1469 u30 30),Z5397,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z6565 u30 30) u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3452⟩,⟨⟨(R u79 Z737 79),(R Z4792 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1761,(R Z5667 u106 106),Z1761,Z1761⟩,⟨(R u53 Z2724 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4010 u78 78) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5128 u86 86) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2001 u47 47),(R Z5805 u43 43),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2918 57),(R Z7366 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4310,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5269 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u124 Z2278 124),Z6206,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3211,(R (R Z7732 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4648,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1533,Z5528,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3505⟩,⟨⟨Z758,(R Z4843 u78 78),Z758,Z758⟩,⟨(R u4 Z1822 4),Z5692,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7042,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4046 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1135,(R (R Z5152 u86 86) u106 106),Z1135,Z1135⟩,⟨Z2052,Z5834,Z2052,Z2052⟩,⟨(R u121 Z2943 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4478 u43 43),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1331,Z5302,Z1331,Z1331⟩,⟨Z2376,Z6342,Z2376,Z2376⟩,⟨Z3341,(R (R Z7796 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z583 68),Z4702,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u79 Z1593 79),(R Z5553 u43 43),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2609,(R Z6769 u30 30),Z2609,Z2609⟩,Z3589⟩,⟨⟨Z882,(R (R Z4867 u78 78) u106 106),Z882,Z882⟩,⟨(R u68 Z1860 68),Z5731,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),Z7087,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4188 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,(R Z5176 u86 86),Z1165,Z1165⟩,⟨Z2081,Z5970,Z2081,Z2081⟩,⟨(R u57 Z3010 57),(R (R Z7511 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4540,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5368,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u111 Z2435 111),(R Z6454 u30 30),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3386⟩,⟨⟨(R u79 Z639 79),(R Z4770 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1689 65),Z5576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z6842 u30 30),Z2667,Z2667⟩,Z3642⟩,⟨⟨Z956,(R Z4888 u78 78),Z956,Z956⟩,⟨Z1919,(R (R Z5759 u43 43) u106 106),Z1919,Z1919⟩,⟨(R u53 Z2820 53),(R Z7141 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3978 u78 78) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z5080 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,(R Z5790 u43 43),Z1969,Z1969⟩,⟨Z2898,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z242,(R Z4274 u106 106),Z242,Z242⟩,⟨(R (R Z1232 u86 86) u96 96),Z5233,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2224,Z6106,Z2224,Z2224⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7669 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z466,(R Z4606 u43 43),Z466,Z466⟩,⟨Z1473,Z5404,Z1473,Z1473⟩,⟨(R (R Z2480 u46 46) u64 64),Z6602,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3458⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4817 u43 43) u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1787 u43 43),(R Z5672 u43 43),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u53 Z2729 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4016 u43 43) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1070 u86 86),(R Z5134 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u111 Z2012 111),(R Z5810 u43 43),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2922 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4378,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1302,(R Z5276 u106 106),Z1302,Z1302⟩,⟨Z2295,(R Z6254 u30 30),Z2295,Z2295⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z7747 u30 30) u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4670,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5535,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6716,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3531⟩,⟨⟨(R u79 Z791 79),(R (R Z4850 u43 43) u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1831 4),(R Z5709 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7058 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4134 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R (R Z5158 u43 43) u86 86),Z1151,Z1151⟩,⟨Z2060,Z5848,Z2060,Z2060⟩,⟨(R u57 Z2951 57),(R Z7457 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4498,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,Z5309,Z1338,Z1338⟩,⟨(R Z2395 u106 106),(R Z6362 u30 30),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3355,(R (R Z7817 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4751 u78 78) u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1597 91),(R Z5558 u43 43),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2622,(R Z6783 u30 30),Z2622,Z2622⟩,Z3595⟩,⟨⟨(R Z911 u86 86),(R (R Z4871 u43 43) u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1871,Z5737,Z1871,Z1871⟩,⟨(R u117 Z2784 117),Z7107,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4206,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R Z5182 u86 86),Z1180,Z1180⟩,⟨(R u121 Z2121 121),(R Z5990 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3098 124),(R (R Z7545 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4558 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5374 u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u111 Z2439 111),(R Z6478 u46 46),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3415⟩,⟨⟨Z653,(R (R Z4775 u43 43) u78 78),Z653,Z653⟩,⟨(R u65 Z1703 65),Z5582,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2693,(R (R Z6855 u64 64) u128 128),Z2693,Z2693⟩,Z3651⟩,⟨⟨Z970,(R Z4894 u78 78),Z970,Z970⟩,⟨Z1937,(R Z5763 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2834 117),(R Z7159 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3986 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z5084 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,(R Z5795 u43 43),Z1973,Z1973⟩,⟨Z2908,(R Z7303 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z251,Z4286,Z251,Z251⟩,⟨(R u57 Z1242 57),Z5257,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2239 u123 123),Z6138,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7681 u64 64) u128 128),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4619 u43 43),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1478,Z5414,Z1478,Z1478⟩,⟨(R u111 Z2485 111),(R (R Z6650 u64 64) u128 128),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3472⟩,⟨⟨(R u79 Z745 79),(R Z4821 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1803,(R Z5678 u43 43),Z1803,Z1803⟩,⟨(R u53 Z2736 53),Z7003,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1095,(R Z5140 u86 86),Z1095,Z1095⟩,⟨Z2030,Z5819,Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z330,Z4398,Z330,Z330⟩,⟨(R Z1313 u30 30),(R Z5281 u43 43),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2320 u46 46),Z6298,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,(R (R (R Z7758 u30 30) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z560 4),Z4678,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1555 32),Z5540,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,Z6734,Z2576,Z2576⟩,Z3540⟩,⟨⟨(R u1 Z814 1),(R Z4858 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5717 u43 43),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),Z7070,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4154 u43 43) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1156,(R (R Z5163 u43 43) u86 86),Z1156,Z1156⟩,⟨Z2070,Z5859,Z2070,Z2070⟩,⟨(R u57 Z2955 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4511,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1369 91),Z5339,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6386 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3373,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z609,(R (R (R Z4758 u78 78) u86 86) u106 106),Z609,Z609⟩,⟨(R u32 Z1614 32),Z5564,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2639,Z6794,Z2639,Z2639⟩,Z3614⟩,⟨⟨(R Z916 u86 86),(R Z4876 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1888 53),Z5746,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2806,(R (R Z7117 u64 64) u128 128),Z2806,Z2806⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4218 u43 43),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1186,Z5197,Z1186,Z1186⟩,⟨(R u121 Z2128 121),(R Z6014 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7566 u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4574 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5382 u43 43),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6494 u30 30),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3424⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4779 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,Z5655,Z1723,Z1723⟩,⟨(R u124 Z2703 124),(R (R Z6873 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3675⟩,⟨⟨(R u4 Z980 4),(R Z4903 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1950 u46 46),(R Z5768 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2844 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z5065 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,(R Z5778 u106 106),Z1959,Z1959⟩,⟨Z2859,(R (R Z7237 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z208 65),Z4234,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1200 32),Z5207,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2159 u46 46),Z6054,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7643 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z446,(R Z4589 u43 43),Z446,Z446⟩,⟨(R u124 Z1436 124),(R Z5389 u43 43),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u111 Z2448 111),(R Z6550 u30 30),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3443⟩,⟨⟨(R u79 Z734 79),(R Z4787 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1744,(R Z5664 u106 106),Z1744,Z1744⟩,⟨Z2715,(R (R Z6916 u64 64) u128 128),Z2715,Z2715⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4007 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1033 53),(R Z5109 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1981,(R Z5801 u43 43),Z1981,Z1981⟩,⟨(R u57 Z2915 57),(R Z7356 u30 30),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4298,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1271 121),Z5266,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u60 60),Z6174,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3207 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),Z4634,(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨Z1497,Z5524,Z1497,Z1497⟩,⟨Z2495,(R (R Z6670 u64 64) u128 128),Z2495,Z2495⟩,Z3500⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4840 u43 43) u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1815,Z5686,Z1815,Z1815⟩,⟨(R u117 Z2741 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4036 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R (R Z5149 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2044,Z5828,Z2044,Z2044⟩,⟨(R u121 Z2940 121),Z7427,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4470,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1326,Z5294,Z1326,Z1326⟩,⟨Z2328,Z6326,Z2328,Z2328⟩,⟨Z3333,(R (R Z7775 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z577 68),Z4694,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1590 91),(R Z5550 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2602,(R (R Z6747 u64 64) u128 128),Z2602,Z2602⟩,Z3570⟩,⟨⟨Z859,(R (R Z4863 u78 78) u106 106),Z859,Z859⟩,⟨(R u68 Z1854 68),(R Z5723 u43 43),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4174 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1162,(R Z5171 u86 86),Z1162,Z1162⟩,⟨Z2078,Z5958,Z2078,Z2078⟩,⟨(R u121 Z2977 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4522,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1378 91),Z5362,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2432 111),(R Z6434 u46 46),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3382⟩,⟨⟨(R Z625 u15 15),(R (R Z4764 u78 78) u86 86),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5571,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2663 u123 123),Z6823,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3620⟩,⟨⟨(R Z942 u27 27),(R Z4884 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1907 117),(R (R Z5755 u43 43) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z5072 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,(R Z5785 u106 106),Z1965,Z1965⟩,⟨(R Z2881 u64 64),(R (R Z7264 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z225,Z4258,Z225,Z225⟩,⟨(R (R Z1229 u86 86) u96 96),Z5227,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2219,(R Z6086 u46 46),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7662,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z461,(R Z4598 u43 43),Z461,Z461⟩,⟨(R Z1470 u30 30),Z5398,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z6566 u30 30) u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3454⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4798 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R Z1762 u106 106),(R Z5668 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2725 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4011 u78 78) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5129 u43 43) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,(R Z5806 u43 43),Z2007,Z2007⟩,⟨(R u57 Z2919 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4311,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5270 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2285 124),Z6226,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7737 u30 30) u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4650,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5531,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩,⟨⟨(R u32 Z774 32),(R Z4845 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u4 Z1825 4),Z5704,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4048 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1137,(R (R Z5153 u86 86) u106 106),Z1137,Z1137⟩,⟨Z2053,Z5842,Z2053,Z2053⟩,⟨(R u121 Z2944 121),(R Z7447 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4480 u43 43),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1335,Z5303,Z1335,Z1335⟩,⟨Z2377,(R (R Z6346 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3351,Z7806,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z586 68),Z4714,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1594,(R Z5554 u43 43),Z1594,Z1594⟩,⟨Z2610,(R Z6775 u46 46),Z2610,Z2610⟩,Z3591⟩,⟨⟨Z888,(R (R Z4868 u43 43) u78 78),Z888,Z888⟩,⟨(R u68 Z1862 68),Z5732,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2780 117),(R Z7091 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4190,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1176,(R Z5177 u86 86),Z1176,Z1176⟩,⟨Z2082,Z5974,Z2082,Z2082⟩,⟨(R u124 Z3092 124),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4546,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5369,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6469,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3390⟩,⟨⟨(R u79 Z640 79),(R Z4772 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1692 65),Z5577,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,(R (R Z6844 u30 30) u46 46),Z2672,Z2672⟩,Z3645⟩,⟨⟨(R u91 Z958 91),(R Z4889 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,(R (R Z5760 u43 43) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2821 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3980 u78 78) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z5081 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1970,(R Z5791 u43 43),Z1970,Z1970⟩,⟨Z2904,(R (R Z7292 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z248,(R Z4275 u106 106),Z248,Z248⟩,⟨(R Z1233 u96 96),Z5234,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2226 111),Z6110,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7672 u64 64) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4614 u43 43),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1474,Z5407,Z1474,Z1474⟩,⟨(R u111 Z2481 111),(R (R Z6626 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3469⟩,⟨⟨(R u79 Z742 79),(R Z4818 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z5673 u43 43),Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4020 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,(R Z5137 u86 86),Z1079,Z1079⟩,⟨Z2013,(R Z5812 u43 43),Z2013,Z2013⟩,⟨(R u57 Z2926 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4382 u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1309 u30 30),(R Z5277 u43 43),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6278 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3237 u47 47),(R (R Z7750 u30 30) u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z554 4),Z4672,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5536,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6719,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3533⟩,⟨⟨(R u79 Z793 79),(R Z4852 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1833 4),(R Z5710 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R Z7064 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4142 u86 86),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1152,(R (R Z5159 u43 43) u86 86),Z1152,Z1152⟩,⟨Z2062,Z5849,Z2062,Z2062⟩,⟨(R u57 Z2952 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4506,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1339,(R Z5331 u43 43),Z1339,Z1339⟩,⟨(R (R Z2396 u78 78) u106 106),Z6370,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3357,(R (R Z7822 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4754 u78 78) u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5559,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2623,Z6787,Z2623,Z2623⟩,Z3596⟩,⟨⟨(R Z913 u86 86),(R (R Z4872 u43 43) u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1874 53),Z5739,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),(R Z7108 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3823⟩⟩,⟨⟨⟨Z175,Z4210,Z175,Z175⟩,⟨Z1181,(R Z5183 u86 86),Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R Z7551 u64 64) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4559 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5375 u106 106),Z1394,Z1394⟩,⟨(R u111 (R u79 Z2440 79) 111),(R (R Z6489 u64 64) u128 128),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3417⟩,⟨⟨Z654,(R Z4776 u78 78),Z654,Z654⟩,⟨Z1706,Z5583,Z1706,Z1706⟩,⟨(R u124 Z2694 124),(R (R Z6862 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3671⟩,⟨⟨(R u4 Z973 4),(R Z4897 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),(R Z5764 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2835 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3988 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5087 u86 86),Z1023,Z1023⟩,⟨Z1974,(R Z5796 u43 43),Z1974,Z1974⟩,⟨(R Z2909 u128 128),(R (R Z7306 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z254,Z4290,Z254,Z254⟩,⟨(R u57 Z1245 57),(R Z5259 u43 43),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,(R Z6154 u46 46),Z2242,Z2242⟩,⟨Z3203,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4620 u43 43),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1479,Z5417,Z1479,Z1479⟩,⟨(R u111 Z2487 111),Z6654,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3477⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4824 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1805,(R Z5679 u43 43),Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4030 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5141 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2032,Z5822,Z2032,Z2032⟩,⟨(R u121 Z2932 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨Z1315,(R Z5283 u43 43),Z1315,Z1315⟩,⟨(R Z2321 u47 47),Z6302,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3321,(R (R Z7759 u30 30) u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z561 4),Z4686,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1557 32),(R (R Z5542 u43 43) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,Z6736,Z2581,Z2581⟩,Z3547⟩,⟨⟨Z833,(R (R (R Z4859 u43 43) u78 78) u106 106),Z833,Z833⟩,⟨(R u4 Z1838 4),(R Z5718 u43 43),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),Z7071,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4158 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1157,(R (R Z5164 u43 43) u86 86),Z1157,Z1157⟩,⟨Z2072,Z5864,Z2072,Z2072⟩,⟨(R u57 Z2956 57),Z7468,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4514 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1370 91),Z5352,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6394,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3375,(R (R Z7842 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z618,(R (R (R Z4759 u43 43) u78 78) u86 86),Z618,Z618⟩,⟨(R u32 Z1623 32),Z5566,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2649,(R (R Z6805 u64 64) u128 128),Z2649,Z2649⟩,Z3615⟩,⟨⟨Z917,(R Z4879 u78 78),Z917,Z917⟩,⟨(R u53 Z1891 53),Z5748,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2807 53),Z7119,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4220 u43 43),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1189,(R Z5199 u43 43),Z1189,Z1189⟩,⟨(R Z2131 u106 106),Z6022,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R Z7577 u64 64) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4582 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5383 u43 43),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u111 Z2444 111),(R (R Z6530 u64 64) u128 128),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3425⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4780 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1726,Z5657,Z1726,Z1726⟩,⟨(R u124 Z2706 124),(R (R Z6877 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3677⟩,⟨⟨(R u4 Z982 4),(R Z5057 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1952,(R Z5769 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2845 117),Z7191,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28325 ok28325)
