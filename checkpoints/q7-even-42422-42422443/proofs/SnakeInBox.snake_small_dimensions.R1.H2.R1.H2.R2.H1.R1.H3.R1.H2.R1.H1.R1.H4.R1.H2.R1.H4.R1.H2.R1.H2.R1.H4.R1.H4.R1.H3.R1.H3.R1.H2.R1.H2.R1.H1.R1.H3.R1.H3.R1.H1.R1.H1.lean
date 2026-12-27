import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s15472 : Store4 := (node (node (node (node (node (lf 155659) (lf 12550824099) (lf 1080992019110461608) (lf 3539325)) (node (lf 1204243) (lf 8523341879) (lf 62129454063665) (lf 125358956118106)) (node (lf 14832328845) (lf 6107537483) (lf 9335178535360133824700) (lf 1022439171270885398)) (node (lf 7046766629) (lf 729161) (lf 3244337) (lf 1044959920468590648))) (node (node (lf 1384601) (lf 9002857885867424645268) (lf 1941731) (lf 8412643138097551884340)) (node (lf 98966248267922) (lf 175926021652528) (lf 13651140117477859147826) (lf 1022431474018287628)) (node (lf 14966595739) (lf 121510062301325) (lf 17249059056) (lf 1022421579755667488)) (node (lf 1417387) (lf 9224371956933029609626) (lf 3547567) (lf 1022425980218163268))) (node (node (lf 11610988683) (lf 3825655861) (lf 7315693645) (lf 126456051843126)) (node (lf 12416393367) (lf 125357748953282) (lf 958565) (lf 1022431474152505358)) (node (lf 158331889188880) (lf 114912858267791) (lf 3244301) (lf 1022431475628900388)) (node (lf 103915460010125) (lf 139652943790286) (lf 3490139) (lf 1044959922079203408))) (node (node (lf 3288473615) (lf 9224227824150620029098) (lf 8523751535) (lf 1687630)) (node (lf 1794203) (lf 5973286981) (lf 1007707) (lf 1022438071625023508)) (node (lf 1026919682362613922) (lf 941365585509941392) (lf 3293463) (lf 124807187660848)) (node (lf 3288702993) (lf 13208364209916567371846) (lf 3391859) (lf 6789194543922755797030)))) (node (node (node (lf 1597579) (lf 11363716797751741530148) (lf 1080992018976014504) (lf 3441023)) (node (lf 5570256915) (lf 140200551866551) (lf 141303419314353) (lf 1022398488668962828)) (node (lf 14832378005) (lf 14698520779) (lf 1720444884831944766) (lf 1022413882771505178)) (node (lf 11342766245) (lf 14564262040) (lf 3473717) (lf 124807858847814))) (node (node (lf 1138699) (lf 31339772698647) (lf 1958091) (lf 131953475846196)) (node (lf 1253401) (lf 13624713411) (lf 2007251) (lf 1044959917515800588)) (node (lf 12819112079) (lf 8707800064226900869260) (lf 3326211) (lf 1022435873407041568)) (node (lf 1400995) (lf 68725718605901) (lf 3342661) (lf 1022439174357893188))) (node (node (lf 918828891648401546) (lf 101717107974297) (lf 7315497005) (lf 8855473083357955145782)) (node (lf 14563877013) (lf 12027736546106405347394) (lf 7852564533) (lf 140752723230734)) (node (lf 11208532131) (lf 8781650092566125297806) (lf 3211535) (lf 140752723410980)) (node (lf 8707709976289488486540) (lf 1892579) (lf 3457381) (lf 1044959922616074328))) (node (node (lf 5435957261) (lf 9224227823600260169882) (lf 8523735119) (lf 1785946)) (node (lf 12550627475) (lf 7047159881) (lf 2056411) (lf 1022401787874983958)) (node (lf 1324114368224616482) (lf 1728595) (lf 3211553) (lf 1022431476434206768)) (node (lf 132503030833297) (lf 9076870068535266394278) (lf 3375481) (lf 855787295641944120)))) (node (node (node (lf 204817) (lf 103916265447573) (lf 893003) (lf 98967589650476)) (node (lf 7748434236364146507923) (lf 1564855) (lf 9445818464107210014896) (lf 1022407284762116108)) (node (lf 12684796045) (lf 14698504387) (lf 9445881521099734106302) (lf 1022435873004388378)) (node (lf 11879653541) (lf 104576584825608357357961290) (lf 3391803) (lf 124809469460574))) (node (node (lf 9597722763) (lf 105015777091751) (lf 1663147) (lf 8855464075059188760628)) (node (lf 5972893719) (lf 1459208065542299714) (lf 2023603) (lf 1022405085873045518)) (node (lf 12819062935) (lf 1695823) (lf 3383707) (lf 140752723378208)) (node (lf 12550758539) (lf 138553297944780) (lf 3457359) (lf 1022435875957178438))) (node (node (lf 148439304372239) (lf 101717040758936) (lf 16175177901) (lf 126456320278586)) (node (lf 1269787) (lf 126457260597442) (lf 17114783975) (lf 1022408384810631188)) (node (lf 55528894341157) (lf 12396576851988690042896) (lf 3195157) (lf 1022421580158320678)) (node (lf 12819243175) (lf 107598678076773038304280644) (lf 3391851) (lf 1044959923018727518))) (node (node (lf 9731956877) (lf 12685058221) (lf 1974511) (lf 1966192)) (node (lf 10805797013) (lf 15638012103) (lf 1711436586065756268) (lf 1022413882503069718)) (node (lf 1035927981128999074) (lf 14698569875) (lf 3195173) (lf 1044959919931719728)) (node (lf 3959857203) (lf 7047274597) (lf 3473785) (lf 3959857203)))) (node (node (node (lf 1188989886728962064) (lf 9002857885867424759972) (lf 909355) (lf 119858310889516)) (node (lf 1243022086067363858) (lf 4228325425) (lf 9445818463007429755056) (lf 124807187365900)) (node (lf 846764701211852940) (lf 51132458688581) (lf 141304359002353) (lf 1022408385615937568)) (node (lf 15637815465) (lf 104576584825607806998102042) (lf 3350935) (lf 1022425979815510078))) (node (node (lf 1155085) (lf 9076653869361651925142) (lf 8389533805) (lf 113261912113206)) (node (lf 3825475609) (lf 125907840311491) (lf 1728691) (lf 1022418280012775438)) (node (lf 14966513807) (lf 100949364644900102929465414) (lf 3260681) (lf 124807187562532)) (node (lf 11068532857727317475340) (lf 69825364451407) (lf 3424599) (lf 140752723689542))) (node (node (lf 1695887) (lf 11585104751532957909018) (lf 16980484301) (lf 138552156323916)) (node (lf 1270064576834265098) (lf 5436416071) (lf 206715971502136) (lf 1022424877485293588)) (node (lf 125905692598437) (lf 132505178595473) (lf 3162391) (lf 1022435873809694758)) (node (lf 1071953479747289230) (lf 9003074085041039229124) (lf 3441009) (lf 8560181050895361425440))) (node (node (lf 14026940557) (lf 1135011022429913260) (lf 17114718415) (lf 138553766936676)) (node (lf 10403094669) (lf 14564335817) (lf 9445872513900345131228) (lf 1022425977131155478)) (node (lf 3825541159) (lf 6376071191) (lf 3162407) (lf 1022424879901212728)) (node (lf 12148170899) (lf 132506789404901) (lf 3391869) (lf 12148170899))))) (node (node (node (node (lf 286731) (lf 12550824083) (lf 8855486620552901755048) (lf 3359103)) (node (lf 1543675923) (lf 69823216705591) (lf 13577312605488510992464) (lf 8486529214475047567450)) (node (lf 14832607387) (lf 6107553867) (lf 2089087) (lf 1044959918186889238)) (node (lf 3825606697) (lf 729113) (lf 3309873) (lf 140752723574840))) (node (node (lf 1646745) (lf 1499191) (lf 1941707) (lf 8486430114392524308532)) (node (lf 1237015) (lf 175926021652512) (lf 2023669) (lf 1022435872064864268)) (node (lf 10805764239) (lf 121509793800333) (lf 17249042672) (lf 1022424878290599968)) (node (lf 11611234467) (lf 9224362949183415074970) (lf 3195205) (lf 1022431477776384068))) (node (node (lf 13758472331) (lf 3825655861) (lf 7315693613) (lf 131953610063926)) (node (lf 14563877015) (lf 125358017388738) (lf 958517) (lf 1022435872199081998)) (node (lf 1319065) (lf 122609573945487) (lf 3260685) (lf 1022435873675477028)) (node (lf 6936768500368374268044) (lf 827491) (lf 3318163) (lf 140752723771472))) (node (node (lf 5435957263) (lf 9224227824150620029082) (lf 7584211023) (lf 126457662455886)) (node (lf 12550627475) (lf 7047028805) (lf 1007675) (lf 1022439171136667668)) (node (lf 1026919682631049378) (lf 1080978823360118928) (lf 3162395) (lf 1022421580829409328)) (node (lf 7583703085) (lf 13208364209916567371814) (lf 3424627) (lf 8560081975002093977638)))) (node (node (node (lf 1597587) (lf 11363716797751741530132) (lf 909421) (lf 3473791)) (node (lf 10134659219) (lf 1564859) (lf 132506789224625) (lf 1022399588180606988)) (node (lf 12684894349) (lf 13758980235) (lf 14093884496544365527102) (lf 1022418280818081818)) (node (lf 11879653543) (lf 52233044189211) (lf 3408183) (lf 124808529936464))) (node (node (lf 1006739467) (lf 34638307581975) (lf 1958059) (lf 119858847760436)) (node (lf 1677910037) (lf 13624729795) (lf 2007219) (lf 140752723214348)) (node (lf 14966595727) (lf 8707854109071898132620) (lf 3416479) (lf 1022438072430329888)) (node (lf 1532075) (lf 14832853197) (lf 3211591) (lf 1044959921273897028))) (node (node (lf 1171471) (lf 833265998702641304) (lf 16175177957) (lf 112162668904506)) (node (lf 12416458905) (lf 127007486173379) (lf 16980549861) (lf 1022401787740766228)) (node (lf 12013838499) (lf 8781650092016033906830) (lf 3244303) (lf 1022413883576811558)) (node (lf 8707709974640019669132) (lf 1859779) (lf 3408231) (lf 140752723837016))) (node (node (lf 3288604689) (lf 12685107381) (lf 16175194343) (lf 138553095848026)) (node (lf 14698111123) (lf 13490512069) (lf 2056379) (lf 1022405086409916438)) (node (lf 10847144912192706764834) (lf 745555) (lf 3244321) (lf 1022435874480783408)) (node (lf 1080961228892078224) (lf 8781695141208057757862) (lf 3408249) (lf 8191345261806441168952)))) (node (node (node (lf 335889) (lf 134702859493557) (lf 892971) (lf 98967589650476)) (node (lf 1220629) (lf 17114325175) (lf 8892402629997261095088) (lf 1022408384273760268)) (node (lf 14832279693) (lf 14698504331) (lf 9445881521099733975230) (lf 1044959918455324698)) (node (lf 12416524453) (lf 104576584825608357357961242) (lf 3440955) (lf 127558584074344))) (node (node (lf 10403029131) (lf 105015777091735) (lf 9224444023323630321834) (lf 8855473082258443518004)) (node (lf 2214797333) (lf 11953940561512800755778) (lf 2056419) (lf 1022407284896333838)) (node (lf 14966546583) (lf 44535523106831) (lf 3178761) (lf 1022408385884373028)) (node (lf 1417261) (lf 1826911) (lf 3178833) (lf 1022438074980466758))) (node (node (lf 1171595) (lf 101716906541208) (lf 16980484325) (lf 138550948364346)) (node (lf 50031738707979) (lf 126457663250626) (lf 17114783927) (lf 1022413882368851988)) (node (lf 10773132750418941878306) (lf 12396716465226405969936) (lf 3227925) (lf 1022424878693253158)) (node (lf 11879637135) (lf 107598678076773038304280612) (lf 3457387) (lf 140753059471464))) (node (node (lf 11879456911) (lf 139100905971885) (lf 17114718439) (lf 2064508)) (node (lf 10805797005) (lf 14027399365) (lf 1711436586065756252) (lf 1022418280549646358)) (node (lf 1384489) (lf 6376071251) (lf 3227941) (lf 140752723509296)) (node (lf 3959873587) (lf 7584161895) (lf 3187075) (lf 3959873587)))) (node (node (node (lf 1253521) (lf 9002857885867424759956) (lf 811051) (lf 100067638165556)) (node (lf 151736094490645) (lf 4228325409) (lf 958547) (lf 1022421578413490188)) (node (lf 990895282853200012) (lf 44535388872717) (lf 141304291885296) (lf 1022413883174158368)) (node (lf 15637881001) (lf 122610379350171) (lf 3375425) (lf 1022431477373730878))) (node (node (lf 1206988890464952330) (lf 9076626847213796245654) (lf 7584194637) (lf 119858981978166)) (node (lf 5972959257) (lf 125907840344261) (lf 9224480056518695862450) (lf 124807187382286)) (node (lf 855771900466610318) (lf 100949364644900102929465358) (lf 3293449) (lf 1022421580024102948)) (node (lf 103915728511141) (lf 8523604047) (lf 3359067) (lf 1022435876628267088))) (node (node (lf 1187857) (lf 11585104751532957843482) (lf 16980484269) (lf 8486529206778466173004)) (node (lf 1269907) (lf 5973286983) (lf 206715971371064) (lf 1022425976996937748)) (node (lf 125906229502117) (lf 132505178579145) (lf 3211543) (lf 1044959919260631078)) (node (lf 1071961176731369614) (lf 9003074085041039229092) (lf 3457393) (lf 6789194542823244169252))) (node (node (lf 11879587985) (lf 1564735) (lf 2089199) (lf 131956831289446)) (node (lf 12684845205) (lf 15638077641) (lf 9445872513900345131196) (lf 1022431474689376278)) (node (lf 7046766631) (lf 5973270551) (lf 3211559) (lf 1022425979412856888)) (node (lf 12550856883) (lf 132506789388489) (lf 3416479) (lf 12550856883))))) (node (node (node (node (lf 548875) (lf 1482805) (lf 1049465172316979368) (lf 3383707)) (node (lf 1812111379) (lf 12819325111) (lf 13577312605488510992432) (lf 131956697071716)) (node (lf 10805747853) (lf 13893214411) (lf 1720444884832075870) (lf 1022405086678351898)) (node (lf 7046832169) (lf 1777864) (lf 3375413) (lf 124807321976894))) (node (node (lf 1646761) (lf 34638441930791) (lf 1941675) (lf 1474612)) (node (lf 1252030384833749010) (lf 4765294659) (lf 2056437) (lf 1022438071088152588)) (node (lf 12819112087) (lf 8707854109071898132676) (lf 3195139) (lf 1022425977802244128)) (node (lf 12550774955) (lf 9224371956382669815962) (lf 3227973) (lf 1022435875822960708))) (node (node (lf 13758505101) (lf 466999) (lf 8389501005) (lf 138550679928886)) (node (lf 10805780629) (lf 1630279) (lf 8389566565) (lf 1022439170734014478)) (node (lf 1319057) (lf 8781650092566125297862) (lf 3326221) (lf 1022438072698765348)) (node (lf 8707709976289488486564) (lf 843875) (lf 3391845) (lf 1022438076188426328))) (node (node (lf 2214731789) (lf 9224227824150619963546) (lf 8523735143) (lf 119860592590926)) (node (lf 12550627467) (lf 5973352521) (lf 2072827) (lf 1044959918052671508)) (node (lf 1368103) (lf 1080978823360086160) (lf 3277083) (lf 1022424879364341808)) (node (lf 11216124826914660876304) (lf 13208364209366475784230) (lf 3539315) (lf 8560118003799113007142)))) (node (node (node (lf 1597603) (lf 11363716796102272647188) (lf 893027) (lf 3539327)) (node (lf 10403094675) (lf 17114325179) (lf 141303419117745) (lf 1022401787203895308)) (node (lf 14832377997) (lf 14698537163) (lf 141304358756543) (lf 124807187480602)) (node (lf 12416524455) (lf 51133398278171) (lf 3424567) (lf 124809066807384))) (node (node (lf 1812045835) (lf 11437260579666835947558) (lf 1859787) (lf 125356405981236)) (node (lf 2214797335) (lf 14161600707) (lf 2023651) (lf 1022398488803180558)) (node (lf 14966841505) (lf 8707854107422429315212) (lf 3514795) (lf 1022439171941974048)) (node (lf 1400971) (lf 16980353243) (lf 3293511) (lf 140752723673156))) (node (node (lf 148435143614474) (lf 101717040857256) (lf 16980517101) (lf 119859250413626)) (node (lf 14563942553) (lf 113263121064130) (lf 16980549813) (lf 1022405086275698708)) (node (lf 1351717) (lf 1712209) (lf 3260687) (lf 1022418281623388198)) (node (lf 8707709976289488437388) (lf 1859747) (lf 3424615) (lf 1044959922884509788))) (node (node (lf 5436088337) (lf 12685107373) (lf 17114734831) (lf 1867876)) (node (lf 14698111115) (lf 14027399367) (lf 2072701) (lf 1022407285433204758)) (node (lf 12282290339) (lf 679955) (lf 3277089) (lf 1022438073504071728)) (node (lf 1466419) (lf 9076870067985174806694) (lf 3424633) (lf 8191345265104976052286)))) (node (node (node (lf 598033) (lf 101716973625493) (lf 909411) (lf 1409068)) (node (lf 1243022086067363858) (lf 17114325175) (lf 9445818464107209818288) (lf 1022413881831981068)) (node (lf 14832607381) (lf 1679437) (lf 9445881521099197104318) (lf 140752723329050)) (node (lf 15637749925) (lf 104576584825608357357895706) (lf 3506491) (lf 17181728956))) (node (node (lf 10403045515) (lf 101717107859607) (lf 1941613) (lf 102266795671606)) (node (lf 3825410069) (lf 1459221259681833026) (lf 1859795) (lf 1022408384407977998)) (node (lf 12819062927) (lf 52232238784527) (lf 3211529) (lf 1022413883442593828)) (node (lf 26941055082509) (lf 6376087631) (lf 3244369) (lf 1022439174492110918))) (node (node (lf 13892706443) (lf 1531963) (lf 15906676941) (lf 1671244)) (node (lf 1270064574753816586) (lf 1646665) (lf 16577781943) (lf 1022418280415428628)) (node (lf 10773348927599102173218) (lf 132505178595533) (lf 3277077) (lf 1022425978204897318)) (node (lf 12819243151) (lf 107598678076771388835266596) (lf 3285391) (lf 7305793446681575456800))) (node (node (lf 14026940559) (lf 16980091061) (lf 16040911055) (lf 2080894)) (node (lf 12684894363) (lf 14564270277) (lf 14020088513050675347548) (lf 124807187447830)) (node (lf 2751782949) (lf 5973368855) (lf 3260709) (lf 124807187726392)) (node (lf 12282405043) (lf 7584161893) (lf 3219847) (lf 12282405043)))) (node (node (node (lf 1384593) (lf 9002839869819446395028) (lf 109412288176133264657432618) (lf 8486322028001467220020)) (node (lf 10268876947) (lf 4228259873) (lf 811059) (lf 1022424876948422668)) (node (lf 990895282450497676) (lf 51132727140365) (lf 17249059068) (lf 1022418281220735008)) (node (lf 1400875) (lf 9224371956933029675210) (lf 3408193) (lf 1022435875420307518))) (node (node (lf 1207006482650996746) (lf 9076653868811560468630) (lf 7584194605) (lf 1490998)) (node (lf 5973155865) (lf 112163609419970) (lf 2007157) (lf 1022424877082640398)) (node (lf 999903581619568790) (lf 100949364644899552838074382) (lf 3326217) (lf 1022424878559035428)) (node (lf 97318390243469) (lf 17114587355) (lf 3391835) (lf 1022438075651555408))) (node (node (lf 1140973581) (lf 11585104749883086422042) (lf 15906480301) (lf 8855464088253328293964)) (node (lf 1269899) (lf 7047028807) (lf 1024123) (lf 1022431474555158548)) (node (lf 810742502202319010) (lf 132505178579089) (lf 3227927) (lf 140752723427366)) (node (lf 1071961176328683662) (lf 9003074083391570215076) (lf 3482023) (lf 8560081973902582349860))) (node (node (lf 14027202705) (lf 4228341815) (lf 1958095) (lf 138553901154406)) (node (lf 14832328853) (lf 15638143177) (lf 9445872513900345000124) (lf 1022435872735952918)) (node (lf 3288670245) (lf 6375923735) (lf 3309863) (lf 1022431476971077688)) (node (lf 12282388643) (lf 132506789388457) (lf 3441021) (lf 12282388643))))) (node (node (node (node (lf 1161964990027153418) (lf 31339638464533) (lf 1080992019110232232) (lf 3408255)) (node (lf 1812127763) (lf 12819325111) (lf 141303419314385) (lf 1022395190134030348)) (node (lf 12684894357) (lf 13758980291) (lf 1720444884832075838) (lf 1022407285701640218)) (node (lf 7046897705) (lf 1777816) (lf 3424565) (lf 124807724630084))) (node (node (lf 109962438312080) (lf 34638441930775) (lf 1958115) (lf 125356405981236)) (node (lf 12282159251) (lf 13356277955) (lf 2007267) (lf 1022439170599796748)) (node (lf 14966595735) (lf 8117504253868195217548) (lf 3260675) (lf 1022431475360464928)) (node (lf 11611234443) (lf 1810525) (lf 3293509) (lf 1022438074846249028))) (node (node (lf 13758734477) (lf 466997) (lf 8389500973) (lf 8486529194683838267446)) (node (lf 12416393365) (lf 6912860231) (lf 8389566517) (lf 1044959917650018318)) (node (lf 2617548835) (lf 8781587041621250719886) (lf 3162383) (lf 1044959919126413348)) (node (lf 8707655931444491223180) (lf 1876195) (lf 3424613) (lf 1022439175700070488))) (node (node (lf 3288473613) (lf 9224218816401005428890) (lf 7449927759) (lf 139651802185806)) (node (lf 14698373275) (lf 7047094345) (lf 2089211) (lf 140752723279892)) (node (lf 1324087979945549858) (lf 1080978823225868432) (lf 3178785) (lf 1022425978875985968)) (node (lf 16174686381) (lf 9076870068535266394310) (lf 3252619) (lf 8560118009296671146032)))) (node (node (node (lf 106663500726410) (lf 103916265447589) (lf 1007725) (lf 7527082324569524437036)) (node (lf 10403111059) (lf 17114325179) (lf 9445818464107210014928) (lf 1022405085738827788)) (node (lf 14832607393) (lf 13893197963) (lf 9445881521099734106334) (lf 1022424877887946778)) (node (lf 15637749927) (lf 52232909905947) (lf 3359035) (lf 124809335242844))) (node (node (lf 1812062219) (lf 11437260579666835947542) (lf 1859755) (lf 8486529193584326639668)) (node (lf 3825410071) (lf 1613893) (lf 2023635) (lf 1022399588314824718)) (node (lf 10403111055) (lf 8707854109071898083468) (lf 3547567) (lf 1044959918857977888)) (node (lf 12550758563) (lf 16980353229) (lf 3342663) (lf 1022431477910601798))) (node (node (lf 1216014781417381898) (lf 101717040857240) (lf 16175177933) (lf 1523770)) (node (lf 14564139161) (lf 1035941177416278210) (lf 16443547829) (lf 1022407285298987028)) (node (lf 55528357437477) (lf 62127843434573) (lf 3178773) (lf 124807187578918)) (node (lf 11879669903) (lf 57731139018789) (lf 3457383) (lf 140752723869788))) (node (node (lf 5436219409) (lf 16980091067) (lf 16175194319) (lf 1884262)) (node (lf 14698373275) (lf 14564270279) (lf 14020088513050675347548) (lf 1022408384944848918)) (node (lf 15503646887) (lf 14698569923) (lf 3178789) (lf 1022439173015715888)) (node (lf 3691421747) (lf 1908841) (lf 3449251) (lf 3691421747)))) (node (node (node (lf 335897) (lf 6936804533563976614036) (lf 909387) (lf 125355869110316)) (node (lf 151734215417874) (lf 2089151) (lf 9445818464106941382832) (lf 1022418279878557708)) (node (lf 14832607373) (lf 44535388921925) (lf 9408965512754617893054) (lf 1022407286104293408)) (node (lf 12416589993) (lf 104576584816600607743361050) (lf 3522875) (lf 1022424880303865918))) (node (node (lf 7453250302387237781643) (lf 9076653869361651925158) (lf 7584194661) (lf 112162400469046)) (node (lf 5972893717) (lf 1459221259950293061) (lf 1859763) (lf 1022413881966198798)) (node (lf 12819030159) (lf 52232104501263) (lf 3227913) (lf 1022418281489170468)) (node (lf 11068532859376786292772) (lf 8523604059) (lf 3342673) (lf 1044959921408114758))) (node (node (lf 13892706443) (lf 11585104751532957909034) (lf 15906676909) (lf 125358016593996)) (node (lf 1270064576834265106) (lf 4899528773) (lf 7047159865) (lf 124807187431444)) (node (lf 125905692565667) (lf 132505178595529) (lf 3326229) (lf 1022431475763118118)) (node (lf 1071961176731369638) (lf 128108474179749) (lf 3375473) (lf 8560172043696106668064))) (node (node (lf 11879456909) (lf 16980091053) (lf 1958119) (lf 126459138850916)) (node (lf 14832378011) (lf 15638012101) (lf 141304224522429) (lf 1022424877619511318)) (node (lf 3288670247) (lf 6376071239) (lf 3309861) (lf 1022421581366280248)) (node (lf 12550840499) (lf 7047258185) (lf 3375485) (lf 12550840499)))) (node (node (node (lf 1646737) (lf 9002857884217955877012) (lf 1958125) (lf 8412634130898297126964)) (node (lf 12147925139) (lf 3825606689) (lf 679987) (lf 1022425976460066828)) (node (lf 12819112091) (lf 121510062301381) (lf 141304291885296) (lf 124807187529760)) (node (lf 3959791659) (lf 9224371956933029675162) (lf 3522881) (lf 1044959920871243838))) (node (node (lf 1207006484530069517) (lf 1515577) (lf 8389501029) (lf 125356540198966)) (node (lf 10268893333) (lf 1026932878649893058) (lf 1024117) (lf 1022425976594284558)) (node (lf 1318945) (lf 122609573945543) (lf 3195149) (lf 1022425978070679588)) (node (lf 103915728511117) (lf 17114587343) (lf 3473755) (lf 1022439175163199568))) (node (node (lf 2214731791) (lf 94905178124557991190806554) (lf 1957999) (lf 119860592590926)) (node (lf 1532059) (lf 5436416069) (lf 1040507) (lf 1022435872601735188)) (node (lf 1026915284316102818) (lf 1080978823360118984) (lf 3277079) (lf 1022418282294476848)) (node (lf 1450033) (lf 57731273252903) (lf 3359091) (lf 8560118002699601379364))) (node (node (lf 7674638256168252850316) (lf 8523341883) (lf 1974385) (lf 138554572243056)) (node (lf 12684845197) (lf 5302231115) (lf 9445872513899808129212) (lf 1022438071759241238)) (node (lf 3825541157) (lf 1540282755110715414) (lf 3457325) (lf 1022435875017654328)) (node (lf 12282388627) (lf 1080992019110461640) (lf 3473789) (lf 12282388627))))))
set_option maxRecDepth 524288 in
private def p15472 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x142a446c5370a95222e0128021071120960f98258872b20941ca488981960942443c15b0ba918161368604910b056c22b83dc910716dc2c948818356099a43fc43f098a13d243ec45d008e0caa43dc44709e10f462e483d087cf0fbc16283e690f320bc2784877854e0b32415c83b0721204e15885990031203622984cb09f10aee22a82bb07b1201e06783889007066c20147ff89820fc426c4605834a099a203c19b080d17ee29a857d02cd145623d85148beb12fc2f9c445075217b441284f48bdf16c42df45ed86d60ea418083908bcf066420145e586060e422efc4eb100d0dbe274836e8bbb103c40145db85061ffa1f1c3c507c5170627385c0839f13ac0e7407b832e01ea2eac45d1055171e170881280ef01dc406425b89c6096a1e8c3c307a1142626f85088b8b17ec2e2453b8c0a14ea293c5d50a4d15d62ea85748a8717542a1454d8baa15322d2c5e70b49154e2f38552883b177420e45c38bba176a2dbc5ef0bd9161e2f785868b5317bc2e345998b3216a22d7c5990b6d168e2cc85ae8b07170c2c1457d8b8615f22bbc5c30aed14962fa85248af317d42d1453d8be615e2250c5e5094114ee2ef84a0803314f400c45358a760062299c535003114a62998018800f14a400345278a4e001a292c525000d095e271825684bf138c12f425989c6096212ec4e304b913d626e84f4872b13841ca439989c20e621c8c4e107210e5e270839687a70f0c1e94865879221923fbc4eb0fed21460d088508a63139c298483188fa20c240dc4eb10351f660c487d89013066c404451389ce144a288c4e70a21145627385148a1f139c287451789ce145a3f7c4e70fdd0e8627483a084d313ac13443a589d20e921cec4e907390e8e27483a289fb139427e43ed87920fb21edc3c707b50fae1e483ea87d30f241f443e787920f9a130c4eb04c10996275826484cf13ac13343dd878e0f72280c4e50a0113fe27284fe89f7139427d44f989ca13e220bc4e9082d025600c80950aa214d243ac2d107960ab425d48738976024442fc42f085a00dc41b43e388ca0f8a187c009061e217a02ac30f00aa00da301c4dd0c0521c6262843f09e31374278457f8bba15fa411c6d70e72081c3ba44f389ba13ca301c4f11046180a2d8c5dd0b6121be1db8504907b137441e84f090db07c4104486b833e211a2f1c5ef06d2178a434c1750eb5199e3338018839f073c0ea826890cf0064333803e90cb11ac1f448639002166a2e4c5dd0b9114de2f38537003121862e385ef0bf915662f9855880f7032c03d45e18bf6178425045398a72006242cc1410abb21642ae45518bea1542333c8570a6919961d486548a7f0edc1da866687770eec33240d981b214fa42fc2d1069516362f7858c90bb132442dc5ef0bc7178c25045678ace151e2f9854690b3179c2b548578bea14fa03dc07b004d14e629c80970baa15522b9c5e70ae5215603a80268fe71fcc1504853819e009a428c1e7109311c40ed439f89d20e841cf842910911fde06f826d0fed213e10182011071213627384d108e614422dcc4e3050614222d0c5ef0b71165e2d085968b9f17742e7482989c60a0c41446038c0620ca425c8010bed21262578516908f138c13e8828908b01f41b3802503d50f961e283e4908711942824417885a12d41d143e1858e0f821c3c387082d20860cb82528bf30bdc01345d3889a14822b1c5f30ac516f641080188b771184282441d8ba61072298c46d0a1d0c4627584b90402080c18883a48a5714ac2fc434980b20d22131c0df04c5142e0d5826d09df117402381c8893718142dd441789c20e5420b85048727137c285438789ba180c30385310a5617dc2de83950726104424d84ee84c713ac0fd828704c50e161c28023070d2106275828b04d120fe275828f08f6145a41ec82f0a0f137c23285068b830a4c288452d8a5a170241dc5fb0b790c46188800e90730c2c183800e86c70d8c2de483787960f3400745d786e2175a40ac45d102920d6230883389be141a413c4eb104d20c602c81ab0516076a417c8230c0517362f785cc849f093c20e43e5858e0f92416c41d0b7e17742e9482b808e072a414c1f304ad141626f8504904f037c13448258b76208e30285f68143022c05048218baa14e240fc2a7059d08860c4814902c1085e10b84ab044120762a880d98bea15a206bc0d90002035a40dc1f704c11fc626a87f09033031c01347d98292057a3ebc18b031207123eac7d50fb20b5c3eb47d585ba0b8c3ea481785d60bb4192481589d606942194813800a0ac2408c18d004d203e1788026901b06fc0f5480b820a042c10f480985f6121c20345718bea15c2403c1a503960404133480589ca114c26584fa8b1f17dc298858f0bbe095c20d84a09007103420984a104ae178c2f7859281db11f41a540eb81d603b400748018c0a163a3ffc4df03e6097c3fd850686c714ac303435f86be007c1b1436f86de0e921eac3c30992110c1ea47fd84820a8a04ec143013a04621ecc3c707b1167e2ae85e70a9514be297859e8ff7181c2c8c5fb0b210f560a883d48ff30bdc20347f7834a09922e8c41d0c0e093e2fd85d0849b093c010824c8feb130c12384da8fe7166c1b8c6050c050dbe1b78371001d1fc61e4847702de0fb23f7c4d30a2d100600d802103d50ffe1ff80250801) (q (ReplayFast.packedGroup 6 0x25ce0f8897184fe22da406c615088619b42238673089219541d7880c916f102c20988b692df13541f64853832e214a4b6c2fb0916066420443d785ee0f5a4b5c0b10a6d224e0ae889302bd25a623e834692cf02f429b4965868601d41b0496388de0c1422784328a2311ec14b851092c30ebc45640e581ca038c41b455985da0b3a027c5470ab2013c00080a491c7114c471495f87e619ba4aec66d07f219ba20fc4bf083d04861d18121073922ee04188ba8b0302ac2c0495b90ae2492026c5370a9601324a0c2cd12820b424acc02b00ba00f24abc14702cd255606482f9004d24f6017893c92a701b4056856c92a3020404b45698ad205024a7c315007915b62de856d028110960d081c48387070c21281cc87af0f5c20242c185ee0b024a6c2f105a123860ae88e102c1252e015804c854f0a9c17582bc9293063c11b4925805a00f245dc0ab117624924a3c0cf04a122fe42b88be928b0a944094943833610124a0c47507d122f605988bc927f0cd4027493d8666013a164c2a507be0b2249dc4bf09e11fce14082410fe620ca460c2731181216633486650ce50ac604282b0903b02141038098810f02b40438859014905560ba814702a9025e0a0881d012d24e6017804c926f0a6c3c2493586f61c0a14ec29d0ec11f5e3eb81d1047205c2499c761053e1dd2498c035106d24b6217892c925f017c360492d839622cc0e4492b89021c9a342c6cd016e1ca2272c68504ee139438f492987e619da272c45b094e09dc280842f09f612b421384b5096e139407b810d0212072c0e481911166086c44481e70522148428b8127025621ca493c0ab124b020c0524923895a12dc11e80a710bd246e25684b70252048c11e468588b6129c13b84fb0d0a246a489c1d50d791a161e483c712421e4c0f38631878e0f243188677078e18c4342438985f20e22318c3c907ea0fc433d462f878e0f2431783f30c61244648887ab05be1f02434c91310d21d1a490c48907fd246e1e3845b094e09dc28083af07960b0c2178427096a12dc1e481c9038a040402081131242246c47d819504361014011883704a2024411981d6923f02ec05986de9237246c48f4921885e12d425b83c707920f3425387d702e2088441b821b046a024248fc7930ec21dd438686d70f0e061403588f10166021417182050129247611a8170923712dc1e383cd094e08fc05c821b02c205cc41b80810f261d8436b878700d60b8c29c4919805a00ea459c3c7079a22ca48bc06f00c21b0248ac12b03b922ae12688ab04a1244e0c0817b0e65244617382e30f4524364868532921f019403686a0917f154445f490d8aa2026a485c3230585085610a88f09213120429a474b8e961dc40bb875a8e9706140bd874a90070bbc18f42538916200a00dc01d0036094a483c023004a094a06cc065005a00ec06c8140920b0f1c1e4819b080a008c12948f1878e0f34478468587e61a12481c77d0ef20c6c34b49018e161c1c10386ca91ff0f3c39147cb8fa61f2c26b878291fb1434290461f848e187a47dc3c7079a06540b048a3878e0f2c160431f8792228a15fc31f05e60afa47cc2290dd523de3a386e5040e1e0247ac781053e1dc2479c07906c123c60c981608777140c29f83ba91df1c7438b82070d991f1e3988783053e1dca380c7b50f8e0dec38048ed83ce1242475c033106d14c628c853091d309ec28b48e788f61fba472c27711c7132c280447988f20efc3f74627899e189a0a4c2210292238622b83d891bf0a9c16048798aa20262282c18d02e1028605f80a0829305240ae449987ba06541ec436f88aa0ae41ee431181de0c44077836f04d10c4625c831086df10c40d781b106dd0a2614487ee892f066c0658252883f21e428243e18932107c24b4313878a0f82188c3a506260c4246ec5970c1a20ca46dc52b09e1236628c84fa8b8b110c12381510b89235e419841904ad235626c85b70bb1234e123886c8bc3091c0f885e10bd61362431c24504fa21ac43182a091a3139c26988cf83ea12ea465c19f04ad223e0ad84570389220e44186088be30fd42e2c3d309b217142f543d187a217c2443c1a5110d189e22b888e884711dc0eb432f8c4e14a2193c32f08460c9a158c2d7054a025c46582b0919b0f7c0b446278ab202922e3c5c70079160e0498207043a189a29ac5350b060792453c025114d225e465809688bb117444b48cb8b32155a28ac2970a2923262cd82a2918f0b7429b48c5898e13c2461c4d508ee05bc1f448c188b622b6266850080e301c445645818106025a2a9c5530b01052e0a58160917f0264000803a917b021404b48bb8ab6154404b48b98452051c0b545498056013c2a48857007908ee25b84ad0475127624e88b790661fec12b48b5834a181413681f7040207240e588b383220582458c19302bd22be0f78241041122b60188048910716dc26c45e99106136229dc53b0bd10b9617287c09157031c10f48a98466030412848a7804609420a9c14702a52296027802f0dd106f60de815e91470f2c168481b8356206a450c1810b7909660f88258913f05bc11e489d82a213241e9489b899a13ea2e0c4d308f6170244cc1a10391225e0d08432912b09ac0fb8880903709ac40d482f848a136a27ac4f5105e1422449c4cf07b12246018800e911f056c1ed450b83be) (ReplayFast.packedGroup 6 0x148a2e8c3bd0931171613484b10a2d13f627e85d30a0116560cb88888b1f03bc21e44df88de0d5424944a189be12821fdc8b707f50d8e1b185e48837164c20d44a18676128442d85970837182446b433b88360cea223c4470c05162617b88a28b0b036c04845678a461702215c3bd051e03bc21543fd848e0ff2257c28f103504fe09f8118842f11ec25741c38386044c10b40e781ce225220ec3c508ce0c0c20e44078342079c148840687b3030441042a7854e0f6229dc4dd04fa07cc2ee858f09e114b621684ba8a1709ac13145078146059411e42b3879e0aca27fc84b10f50e7e070839e89e7159c0a044c587661262257c2970a2d0f7614883dc88b3003415c815c83ff07fc007444582de08da1d0c0d10741102646184090fe1098622c826087fb054422243db869e120a15ec29707f90aa60fa84cf02b60f6a0fcc165047e08da0d2c1f9078e115c0d282a9057912760f18862893311ec23ec2930fdd0af60d2862705ee0af223cc28b103510c614687f6885709a421584310a2e12bc1d24445886e17c21d4c53b07510aa6154843284a3065c12844418b5e0d42211c4290749101e0b7842287bb135444f407d80fa07aa132c0df04c90f6e1ed83dd05ee1fe42038948850f077403981ea83f7037c0fd415d87ba12640ae41fb83f60a1c134434988fa0d2221ec1ab108110d6437836b076e20ac303440983360bc4204442582de1354461823707de08fc26c425b90e217dc400837104b610644194411887e13141e943a987ea055a1cac30107520e5443f440f87ea1036441883487fb090413e87e887f713c42fb880104fe211c20c860287af1fc446182cd85e20b321cbc8d509090e460f888ca871f0fd449440e389be038a1c6c2d71289025e059809686df13242e241f984e207e219dc41509390c9e05a881c8627018c49e430980c624fa164c2e30591036605680d8857701742a4426d82f62332130c27512c1095e066838882a705d40a94209884224b20fbc467062506f60c881bc80ef065c03b41ed85d6237a0f4c29508f1069e17a88a2834b133c44241a385d621da0c4c2eb103d056614188dd1051038e1e285d10a0d027621a809d0ce210dc21e843b087219b430a865501c619ca0abc24509b104f626188d281c70ebc472409d901a0274327826d027a038c312888703ee05644608672827b203404e864f086a19b42208655008e037c45a40e3901a0274327826d034a13ac21a83c7027a19d42368433031219cc22286550baa213c0ab860501c620e20c4c519100904f6261880d013a193c13681a50822102c13088330c12181c41d813d0ce6238c1d383ad0cd2062424f81ed072e03443024189881e10340a1c36b10b504f6205880d013a193c0d2826d04c220cc306852f048e111432a850b0541027604e880d028609dc33984450caa0e9c0d3409d901a04f43128247028609dc33981e703e225c433a846d098e10d4209809d092206241f7827b0bd2095a04ec13d0c4a07c440689710cea027428681e7031304f431281f1101a050c13b867312e219d423684e7088a1954023843f0cda0f1c263809d076610442058435082606840eb885112c6071c0c4804b0cc2053446985890b0a16c4400833b067a211c1a682c50c7a0c9c24987f107ad050e09e8625101a10d40d189730cea050c33984450caa011c0e6c1e71131068e1d381a30ce6111432a81a7875619a409e8625013a0ecc263841109e617dc24d836b0721068e09e862503e20ebc32a84410cda201428c81e8827b203421a827102b219cc4b084cd0caa13ec220866d0c4e056c2448424813b203420584350826027409e862504e2056433984cd09f6146433a85db0c7a07d4460880d04e205643398435099a13ec1d78655088219b4313815b09120734089821e82b32034138843f088a19b40fc8654827b056409e866907560eb432a84450ce504f60ac83a7027a027412c85950a5a10441b5839682b304f404e82591002166c2c9858703e2203421a89730cea091c261820b041205340a18673087e1114336865505420a8c02381df00d602cc0e38431034e068c19682b912a2003a0a1c2770a3213fa04ec89b013a056431281f1028607a64b886748287226c04e81590c4a07c40688309028619a20acc80d04e223040fc8673087e19b20a1c13d0826050c2c9825682870814207840d048e130c42d838d071e1fb43f582950499027644d813d101a104c1d383af0ce60274138862503e2131c12b85970c0213ca09ec27b04fa09fc31e88e70ce9027644d83af0ce610fc33683a701a2203420981f90c4a07c4263809d094613cc4b885f70cea200423688e904ad02760fc8047086a104c04e814d02b207a409e81450286009a09ec1f10232024c050820d027a161413d880104ad07a61fd82ba813b011c1ee83db0baa0dbc0e683fd034e068c00781e9013a17e20fcc4cf02b617541b781a70346003c0fc809f043d226e06883090cd2102c32a84450ce6203413b84410cda201428c867504fe20cc303883b11c60e9c2088971093e0edc1c84309901a0c2432a8445088219cc33682770bbf0eb4471430986120eac1d0427384e6226a0fbc1f7086a19542ef844102b619b2130c27b050209840fd863c901b18542238449088619cc32a866d101a146433a83af11c609d413786250c9e))) (q (q (ReplayFast.packedGroup 6 0x3941334239895a12dc11c81d10475112647f871681e30414078885e887f10bc21081e7038d10161e683cb080910e6103874288571ebc3d0831b0d3d108e21084a702160434280441f895a12d425b84b3094e042407b8872882b0434192440f8e921dcc0da86aa88131d243c182070dcd047e25684b5096e12cc2538125023e21ca116c3c9079608b2202c0eb082d0fb625684b703aa074c11b43e98116217a1f2c9330e3d06ee1e383cd03760f8e0c8815e87b71cbc495871a874b10b41e3842107960bcc1cac32b05850e460478930861b0bec142430585f22152125c211049503b61a4830d01d9056621c84bf02b224ea077c0ef085612c425c8304870f05943f5435584fe0e42071c465033e11240714311860610442f7833c861b0bb416842cd89d214b41d242ab877e1452142c3c9078e10120adc5c902b5096e1f683e905560b32100c19502bd06be10081af04d107de23383e481cf0a1426e825b061a0f0c25e864f10e217f42c680e70c7a07cc13e82b307ce0dd442d40e7850a0c3443885fd0b6e17fc2e780e7097a12ac0f482950cc210940fb43058846145a0fbc66f07e207da142c4cd0ce5096e25780e682af118c0ab422d85e20b3a0e6c4510399084e19281170651039e073867483f309fc301415988c217fc2fe85f70b8616dc1b8848509b20a6441a40898c9e022431e415787ea0f6a073c15707660564073827b04fe0c4432740e782b21334339809d02ae0ecc18684bd0952039c327860304b611a406882850cc105660ac815782ae0c340fc8469087e107a0fcc1f9042617dc1b884da8427055c438830c83f3055c186843f03f2118420f41f982ae0c3443881f9099e12f425585fd0bee16dc1b88509108609ec10983a7045a0c1431c84250cc50c16227830500b20d543f7896884270c340ab84ff0bee0dc4421849b0bfa16dc0fc84ab094e129410983e3087a06ac0688387045a258c32f422d8c86102433d4213890618d20dcc1b900ce06da0abc4cd02ae1424421827f050219f432982130c89055e0fc83950a060c34266860d0a5e055c1f783f10cfa11ac20a81df1186191414082450541055e30485b70c16173c26684bd02ae1364322823f061a133425584a304590e5618684cf099a12f425584a308de19fc2dd84710c1608fc12285cf0c8a08b614884fd046d07e60fc8395045a1334285864483f30e5411684cd097a12ac322865304fe142430485b7052207e4212867c872b0c341ca84ff081d120e25e84ab052207e42128650872b08b418684ab093e13d4283863709060e52283c50b093d13d624f822d0a1618ea24fc30d09fe19342fa864a845b127c116830d087e133425e828110b213d224fc089081f12ac2c7864e845b022418684cd097a12ac251865305020914284840f0c12181c33f858d0b6e20ec0ab87ff07de19f44328165045a127c2c780890ca61964335830107320344135888087c712ac2c741f9908618242db85cd061a12ac25183e303f21ffa27fc8710bee0dc422244fd82ca05bc1f1867c89b70a04284444584fe14221bfc50706fd1026267829108121112241c0d108790c36267866c850b0c341d24213850a098c10984458956128c2224471910616ea237c67f07ea19e222fc2470986136222dc2950bf10f8624983e1089a147222cc1410aba249a225c2f500e6214a1e8c7ff07e20f4204ac0b7010a025220ac44f0a3a1242209c30506aa0c92208c36b076a17921fdc41110c221fa1fcc0830a710e8627f886a86170dac29d42b3897e20bc2f582a38b2214ac423841309e1097e1e387f884b30b8c159422f88aa11620adc4431139050e11f858281db01640764089828602242dc8159876e19a20a1c15b061a0c2c1d6830b011216e41d98283106610640ac850309fa12f40a1415b81120a0c41984690cc1050e1d0825e8113181c2c8886b0c2a0c2c22d81590a0602243f48521028613043368627091220120a1c1590c1216dc044830b1182116c3f485030a42056c2f481f309c619a433683c30285056e31383ef0912136411f815a811302242618624811318242db81570b1a0a0c0f98245045a05ec117882f01620ba4306852f0c0e16442c3862504b20a8415184a1041602240358538825b04b448a43eb88a211c4476433988de0d1a12fc28303e6138c12f85db0672164c20a85e2872716dc20d436387260ee41b1427388b609ca1f3c245045d05660ac830b8ce612fc185415984ea0562153c3f303ed05661f5819f02b2118415383e7098609d431442a784ea0a9c1f5c3e709860faa153c28303e6106c2c683e7097a1304122822d02ca218c0ef819f02b211a4232845f12ba1134249866d0cde19841aa82a687cf0f9c13a862487d709dc30843e7850607cc250841b0b6e163412184db06ea08ba1c9c46907720e4a185c1f305060fea15cc04306160caa0e1c4551072003c15c832482b7056c0e142a788960fe41534339850607cc1ce83a3076603443fd8508854f0a9c1f542ff85fe120c1f38338900b0684447426584de09923fdc7fb04bd1fe61e483ff0fa51fbe0f683248fdb09d445647eb809607721cfc3ad077a0e7a3f4c4cd04ea13ea302c3711002235a1f1c3f107c517e626985128be3018449c41ff83fa07fa2f4c3ad11811776226851909f1174e1ce81030749144e289851708da) (ReplayFast.packedGroup 6 0x88447d81630f0e1d4c3d581b3038203c434e8857007504be0768555009a04bc3bc41d9809a1de404985050e7a04be193812f0e1d000e026877900de018c3b286bd00060762076c02f03ae03b20ecc1d30ea503b601787a300a201343bc80b50b79014616a82d9063d00be0268779016a024c25b84a700a21c3c042802f040a087404c85050a9e1d942a380ed0be21af2076c04d012612dc253802f043a14143b28779053e0a6439181290f2d00be0268779005e1c8c2f1802f0e4601343bc81d901da1af20ecc29b03aa1e5a076c02f0e4601443878085009a1de405a81d90132153c2a3805f127100be028870f010a01343bc80b503b202642a78563084e10b41e483cb03c2000c3a9855d04720fb435e812708fa00bc06a87a901da14fa0f0c1e10e7a01443878085009a1de405a81d9013215542a187650bea1a740da803a83c301443878085009a1de405a81d9013215542a18093078e0f3428281630eca06cc01d869d03821e1a01dc02d00ce00ea0ecc0510e1e01343bc81d9016a024c1e383cd040e1cf43c3850511f6058c0e087650f5606cc34e8067123215042b7853680a31e1c028804d0ef20a6c14f87970eca0744001875283b30f1c1e48173030e060c3d5876509160bec201404d8f5a01341e383c910121eac0b3c66f07e219b2098c1c704f1014607a8722809b01443a981d7009a1d940bb81e10e4602cc3d183f7026214dc2a58535036603043c3869d085a108410980ff00e21c3c49c86bc81830f1c1e681b3036a22c439e404d809a03040ec87228183030435e804d0d3a00ac0b380510ea6075c0988857016617bc39e81750ad9013606086bd00a21d4c0eb8131078e0f340de873d02ea1e1c07f870f005e042c39180b3009908b62168421037e045c1928070818301443a981d7045a04c40f087230166030211bc4bd044b040c3d340c18e7a05d40ea8797044a088c11586f701820942116c19702ce215c1e383cd11e2057c0de820503661a7445f891901561c3c1c886f683c317d40ecc7870d3a059c0eb885701ea043c38787a7097a24920ebc7a300d201b4301405182621e8c028806f00c61d940e986bc82630b540ec405180a213fc11a86f70156088c2de855f124d01461e383cd0262157c2a681d70eca074c35e894b00a21a741988333037a1e8439e822d03021eaa0ebc3c702fa1cf411b822082cf156c0b38131826213fa0b3c75302ce075c37b80ab03c209ec29984890b2a1e8a244c1d70dee122417c82ed082b10543d2459580de01b43b285950e4512260eb86f7095a12dc25983c9094e201c3d28875082b0dec3d0427b87920f2c16a81d9099a1eac16e824585a21e820ecc3c7079209ea0ebc1d7048a1d920ebc1d70f2e109c21781df026e076213dc9431221075e13d8427085e09140eb43f7878e0f2423f848107fe1eaa122c0c104a2059e3a982230af607840b381470e7a23c411bc20f0f0d07860bb817b0eca10543d54131846a088c49386f681e305ec2994003848a000c05c80af0e461bdc045812301e1000e0f08131091205e41e383cd044a0f8c0de81b30d3a14cc29488570a7a059c001803a844b1cf40a385fa826312240bc8229044a1bdc3cb8237026e04c439186bd0e1e02e41fb888d1271122624487ac87ef017c4894245847e141412283f689130f1c1e482d50ade12243d5456f85aa0b7418fc31f0f41141625b84a70376086c45943f78db202d40bc81650e7a051c10381670af614f42b8850503c2105429483f70f5510561e383c912421eb211dc2d5050a24420f0c179082a1cf40a386070eca17e40f087230a7a059c11bc229044a1bdc092879683c315bc20a873d02ca091c12285050476054c37b81e10eca08dc39185f98536017c4898796846f08fc25684b702461af403187a30bf2049411b4415882a1d94303c06b00ce180e391869d0beb042c3c3441583761e1a11dc23f02ca028c11d8245048e05e439e8505028e054c0b381b303c215f43b285610bea1c8c2fc87a300d21a7420a80630d7910562168421082a01c22fcc3c7079225b43d583f107ea1eb424686488beb01943c389270d3a044436c44898332122420145ef87c606cc01d45eb89fe15743bc85e3853e1d922edc05f00d61ada020c42f084201022ddc9370ee9063e0c7830c8b731bc404586d28b2310bc25b88268b1f08ac379458d8f0208943ad45838daa0a7c369455d87920f340c581708a17142c38e452d879a0f2c01a808d001d0fa625b83c7079a129c10c821b037a0fa2295c6ef0e060f7c37c450b91f21c6206ec0dd106d0ba628587ae85cb0b9417482e70f750b9617287c8857f0f1c1e582be8a171f041ef875687570f1c1e583ab0585141e18a82c289eb13d43e945058e7a05543a944ff87920f3428244fd8f420f3c39f44f58eba0f7c3dc44e9832e01f226ec7d30f5a0f3c3a4444988921cba072c42f096e0392129c3c707920bec12944db85fa0a12267c4270842124424a87c7099b066c186428583320a121f1c3c7079a0f8a25ec69d063a1e8a258c6990f0e0c6c3c544af92421e52254c1d504791296347871b036a1c5a24fc15f041e0722241c7090e160a7c38241cb8e0e1c240da868c808301040e54471848e240a237c26904f111ae39983cf0ea5114617988a284cf12b425b84b30792129c176887481cb)) (q (ReplayFast.packedGroup 6 0x1be01a802b021201ba039c3c90c5e0fc41fa863280df0f341e5805100a6003a015c0350056000c037810f0d7501be0378073078e07b42568427085a12d425b84b3094e037435d810b023e21cc09386c50a2e0d2c045c3bb0ce901ce21684b5024101be22880c8806b00ac00183c707961ac416084510e5e048c38b818107920f3439382e7006a069c39480730e360f6c112806f015615cc4b586eb011620dc01884a50422063448e42118e32054c10280a0815701bc2da83c70796141c1a94073834e1ca4397807309ae1c72039c03507960f3439380ab00d21a3c018800f01161bac0d3872900e6065c40c82eb024b0dec39240b184fe1942055c1230e2e074c38c8035034e1ca4296872f0e4e0b9c0c083cd079602ac3478031001e020404586eb01620912055c7050e5e1c9c173871703020f1c1e5802d015614cc42b894f058502ae0d38729017a02c438e86eb0142084438f40358e5e1c9c17386cd024a1a3c03480ab006a02d405b871d08961ca201ac1230e2e1cbc0c083c7079614cc42b80350e0a141c492403583a61c641e683cb006a0e4400786eb0102091619782378456075439040ab8e4e049434780690d9a1cbc17381230e2e0604252823707221bac05583c70796141c43342378d1e1b3438289190a8208dc29b41258d9a049411bc0b7046d04961e583cd0062003c04086cd0e4e1cbc0918717078e0914037871b03a61c640a3824b04f602642a7853d04da049213dc20507b223ba125c4b5096e0304048424587960f1c161872f02461c5c0c0872705ce14dc2da831505ce0f1c1e4838f06a508de0d38728844b1c740c4c4d70e5d048e39781230e3a069c26b872882471cbc2288727078e0f341e5819311e208540af8205041e1b340d38729016e048c48581b305ce10bc210868f039201a445f80f103a61c62091c42d10fa023a043c3cd079600c40078051896a12dc06e8123012100ce21383c708420f241ff8285092900ae001802b010e000c45182f307920cc40c4803300a20f2c1e382c30096000c06484ad096a12dc25984a701ba049c4398091008620da0f0c2830ce9075e138815e810f0f2419881890e4a0ccc0eb402b80060f1c0158087024b07b439240878006114404340dd81b60372043c0030106021c0858788810f020c047842d084e012c1a380868057000c01581d708a20494064c10502120322092c58908a21f0416e82c5084e012c21786dd024a078411281dd0aba088c11a88bb0df508960258427085e076a0f0c79b085a0b14213804b068e1df40f082990ed107863be86dd0f8212dc1e383c9094e14143a0821d040e188c1f88620824b1b74216842700960d1c09281d105d20f2433141258f82012c3b48917030a078409286fa83c302ac1fc41c1878e0f240e041d985b6259a0ebc4510e4d070624585e6825f08d427f402b800600ac097872b00c60f1c1e582c3062a0c8c2a4868e825f00ac097800282671f141bd86fe825f10b4162842700960d341a383c7079602341618087809603241d5841f062a12b42138125024e145c15d80870ce90236086810b0f1d00ae216834d05b2018c0018421074e023401580c901e60414365808f057221f445180d9878e0f341e5802505ee0bd4007815f0e261c440408707016e060429c40c9885a0f1c21083cb072900ae38280c100c61a3c015831d007a11042a240c181fe1c7a047c3c707960b0a046c3c70796141c16c806306a216cc2a38312810f0eec3534083878e07b2028c7bf06661ed201cc70100720ddc1bc86f880731ec41be86fc806f023c4754033866a0cdc3d7402f885a10842538105020e0142001c03900061b64216842f005e022c0998139106e020c01b402f80061b641e483cb0dee00cc387802f0046032416884148067000c36c808d01b900be01780030db210b421084a70066042408281070f4e014619680508067000c36c80830e4600cc068869d0236019406c8087044603043bc82290bd61d4a060c0030db203043b281970495036606c869c805f000c36c80e1005e105a07dc08b106d03b624383fe80731ea401987a700721c3c1c5842d096a0e741e38421079a03b427287ed02c603ec39e40ed885a108401980ed065a1e9c25a839d10b103ee340862b02a21862076c0030db2020e08887868073000c36c803901f21a7201cc0030db210b425a8033073a1e9c21084a700720cb407d80518a022162026c0c9071100ce00186d9005f04543c34003800601343bc8093030605fc3b285050e79000e017804d0ef202d400186f70106014434e80ed0132075c01940ed809a1de41e383cd040a081c39e87870382058a028c0030dee020c01787a3009a1de405a8093078e0f34034803301320814103873d0a0a23ec0b187650f5624440ec40338f4601343bc80b507920f2c2aa85bd05aa0b641224003805e1e8c0268779016a01440768555000604bc35e853310ae00cc39e8207064e0264387808111d61a744ac84bd044a1e1a019c02f0f46000c028804d0ef202d409786bd0a66215c0768555012612dc1e683cb094e0784102821b01320204042800f0e1e00cc34e823712b1078602680930a0a1d943bc80b5078e0f3447d81630f5607660d98908825f00bc3d1800301da1554028804d0ef202d41e383cd03b21d94097873d07221c3c0428099040a) (ReplayFast.packedGroup 6 0x5402d84b7094e025c04386b5031604bc01386b9017e050c356408780020a941e780870591025e1ab805f002200b403786310d8d020e198805f0d7e1abc04182f9012d020e02f86af005a01bc3638083012f0dec36140878b5615e415a408380be1abc000802d0026016c04086b505920f7c2d6857d10a622e435c40818aba214c11c40318682024a008c0110062036c41b404180020abc27e83df08d500460188837005a074c03783cd078e06f425684b70792010402c81d5039e021c04980810272004410b87330e7e1cec33a83df016102060408001085a12d425b83c90dd2024437686ef0df214ac0898147054a09b432883a3010615ea049c3c907961562008c001010e0f3c018802d03a612b425a84b7078e0f2425380fb02720b3410b82670cea004437186d101261b6a008c4ad042e19d425b84a7096a0b3400083cf03a60f1c1e480110f221d3c3c48093876e0f7c341401180020f3c01888370102004400a805b037e012418a8897056e0002043c02d0062075402088370102074c03783cd078e06f400880130e061d6c3a3879f01f61b943e9848d010e02642a785550a7a15d44ab81530b1a06cc2744087879a0f1c0de88f700ee1e4a041c001078e0f240a383cf0a4a034c341406f85f60702020c02d006220dc25a84b7014602440ea8041010200b40e9801100b60294133806f045608a43cc877706f6065c06383050f3901be3a88755044e0dec3a68759032e2552020c02d03aa04440e983cd078e06f400985610afa01043a783cd078e06f4009805b045608a439d8777028e065c12980c702d2009c3cf82ed07be1e62020c57d0e9e255c39c402d80d6176c07f802d014600c441b84b5096e01043b18135012204443b04041853a010408886d28083028c25a84b701261612016c031106e12b425a84b7094e16e4378803702721c24166876f117a153c2b1802d0eda0e2c06b80a7026e18ec13e8762805b045c14e81370ec500ae1e383c901d9007e1e383cd02e605f40b08744802f121c1b24003810a025a000c003034e000c2c48003010e0f1c1e5890b003e01040bd802d000200ac00b802d003e01040c0800102e606140418013025e01ba041c42f078e10841e68735093e23c2037c4ff0446074c03786cf0d221bb4359894b0b3e249a037c3c7079a057c0dd81cd0c61005e00b801302e60f1c1e686d10d2621a4478815f040a06cc45f8568808300b43728001003e0104478820f0f25010600b8013005621a427f8223046a1164381402d803e000400183c7042a07b443484ff046a00b40378173030204ca016c7c903021d0a00fc0010006021c15f82e500560f1c1e5802d0f761f2403680831216085445182c30d4603f400f8025062a1c444a989250dfa151407d85af022a01041a9847f090207ac3b54083805a06343d8802b0006021c15f87bb00da1f2448f88c7010505064ad8532805b000c04382bf00560f1c1e5802d010e000c15f82e5005602ec29b80838ad60504015402d9216243a000c003010e0f1c1e5802d0002020c48586a881f3021429c40838006021c0168001078e0f2c16183230d46135c34b402d895a10bc25b83c708420f241e68173010606140c3818102f61d7c39b874d02c2057c0dd850503a600b43eb408382e60f1c1e483cd0f02060c0bc817f0ee21d6c3a3817103a605840dd8505047200b607e83e8800300ac07c8003010e0afc17280010f921f043c0802b00ca000c1e383cb11460b0c0f6801f004a0c543db81d910ce16d447a81b306a611fc0f540018006021c15f80010efa00ac03280f905ca020c3bd88c70b6a0f1c1e588a30586007c012831510ce0d4c0d981e308fe07ac3af40018056019407c8003078e0f2c00084d70dbe0b0c0f683150f62231c2a0802c800300ac07c8003010e0afc172808309ae1ec40c3802b00ca000c46385410a6615441e383cd0796228c1618025062a00f44338001036602640af8438831b020c001402d807a256401686c30a5a1c42099c3c9079a0854434873f02e20dec11a86ec810f000c1e383cb0582000c228808681ff01ac0328694811f04cc3d94087810e08fc04740ab827208f2047c3c707920274337866d09820f42043c0870056048407c82e5011e1b1c05586b8811f00ac04780f98176036605c877e811f023c015812105ca000c21683c708420f2c07f80d901f20e5207fc18d00550366389870b0157061c2b6408f805604841728003085a0f1c21083cd011e247c195887d0572228c012815f0246063410880ab01b21b2a055c4210006023c15c8837010210b4195802b024203fc05588790dad084641180ff12010636279893882471b1c36184d70d710486036892e815714cc43485bb03a224ca043c02b000610b41e383cd11460094043808f10fa057c055839102420f1c1e4816682430b943e487810e261f04372874711ee01b40bf80948157000c210808f057220dc25b84a7079a0f1c4518025085a21f40af821d074a020c25a809101fe208c055807300dd02ae01584270842124c0ea85ba810f000c041802b084e10b41e3842107960b0c195887d022202ac050806f0b760754249863080df1f2449a87b6806b1d342c787768057000c01a802b00de228c0438105074903262468522815712dc1e383cd094e0864451802502bd021e45180870749)))) (q (q (ReplayFast.packedGroup 6 0xe6c1d8411d884210b419240ff884210b41964091896e12d404840ef81de03fc3ed81810fcd044600086db0daa02e41c640b58faa1c7405a86cc820b0fd41f9865a81f723840a580fa81df03fc07740ed8892129430b4091812220da04dc2e3079e026c07640ff830a05f40c180f90fbd03be07c80ee81f70f3425d40f982e6052406a40ef82fe061c3ee409b8a82169415b405f8136017c2aa40ed836a00fa066c1b5019901862a8806081d3113c20940e1816603e206dc50d0a39035e210842d0651035606a80d7030a05dc3f240d781aa1f840bd87e681ab05e40c381830fc500363f883d7034600340ae40b5816a14e2002c2df0009013e0278528802f0bec00b40d3884213e2066c3cf0c2d032e2328434818b13042d485b707a613640a6823f0131030e0ca819b00ed029e0b7847512de0b2c02c829103ba06b40d481ff001e029c1ee40c188aa13ac2198815036208bc007403b80ce05dc333803a817f0ed418840b1886e055a055c42904b5018e23d8062814b0a3c07740a381ce234204cc0e70431025e073821e810f039c10d408388ae0aa2040c0e7101500f626183fc807313cc1844005863614dc2a0803d000a00e202ec31b00b9018e0fe8295035205b403181dc80ef039c10e40638932134c055405f85ba2282001c05f0005018616f806d017214ca02ec0651249016e23185c30b620d3c17f4041833e07c40a884c9088617fc2fe85f70b9215fc2c3880107aa06dc0dc886d041a09741718183016a03e201cc31b05be204a016c1ef005900d62308484805b0f0c42e401381d2080c21e4011800e004400986eb02161bd200ac33f0125004e008800700260414088871e8027004401680150022001c25a84b70122004c01a86b100c60184393871b05f2016c04080070d9a22ec429850a806b12d425b8091002a0044066810d084600d40318389008100d6009810b0d7500560088015006a042c35d8011002a00b401a810b021a108c031804100721e32020c4b5085a0e8c00082af08420c9442c87bc8073099c1bd8788806b001c39486b100c61c9c1338124805b001c07980c0802b004400384b5096e004c04880f30495004e1e683cb11210046008806700260054133802d0ece1bc41bd876a805b0054008805d000e00b401a82230aba00e437586b1046e1c6201ac01100ba001c01a81d30d621abc45d86ad020e1aea01ac02d002a004c133801100ba001c01a8039024a1ca201cc0cb0072094448d86c8807312b4213842f091a13a4272812d042e147a01ac0150026099c008805d000e1bac357812b007100b600a806f0026004402e8007006a00b403b871c805b08e42ae806f094e099c2108041005a1f2c06481070212140203bc1890e5101061f184e500de03243e540358472157403782670a1600d402086fd09ae1c0a020c077008100d611c855d0d7204a401a407784520dec3aa40418efe08a43ac402d896e129c10e83c7079218fc320861b008223da00ac0130022017403480070e4e1b043dd86fb02560de43df401390060054008805d00d2004c36080070e4e109c216812b06890056009801100d2019c3b4805d0d82074c003872700b612b425b8015004a0bf417782e9005a04a411e8946805b004403480670ed2017436081d30eae1bec1e4877d047208a4320401583a61d5c06686fb00020f1c1e483cb059e214c013877d047206440cc82290e821f0417483cf0c8d004e12b82f90022019c02e800700b61ac438d801306860d942468730802700c400387250dd60df4396401180221a7c003868f002604ac343806304ce1a82009c0110d3e10b41e483cb04ce0d2416940118d160df4003868f0d4e00440958686802300443448001054a1a2c00a82af085a108403180610d421a5403786a900260cb4352802d079e1a441f181bb09ca2164070811c805b000415a85990aae1602009c0070d1e043c34c40118d16001c34780c506fa0dec35386a300221a1c03183890d410046003812b0d1d001e032805f0022243c34380070d16004c018869f06f60134351401380220194003868b121e017c343802d03a61a4c03786a900621a7c1ef805b096e0f24253868906f61a8c17c88530a0a1a5c10e82390d22081c114861c800f0194008805f0d0e0e4400380fb0022019402f80530d0d001e03280110d1a00b402f868703a61a4c487806f0d5200c434f83df000212b4213842f096e0f1c1e4813f03761a441e7800703aa20dc34d82690ca204e4053851703c2191a003c01100ca00b402f868703a61a4c34881470002243c03786a90d120214018869f054a00a400385270b46159409c82c901aa0ed4353401180da0044016800102420abc116878a802300b402f806f0022099c0098077010604bc09140838d861afc1bd86ae80ef017c0088013005a01bc0918197079a0f1c0de8427085e12dc25386c9091a01dc27488ab09ca0774149851a8027017c00882670d7e0004016806f0d8e0f341e381bd0d660f3c02d83c905f2004c35780810d6a0f7c42982390d7208a4323401385f2020c000805f0022099c35f82a5005a01bc36383cd078e06f435983cf00b6030c42980270d72062c35a83df0026169c12c831511e5004e0a380130afa15dc0b5824302a9020e00883cd005a0f1c0de805f0d66099c04183310d7e000403786c7079e) (q (ReplayFast.packedGroup 6 0xe3ca80db032e12b425b84a71156025c1ec823d0242074c001404f878e0f242574023801e0004157842d0842045c109804f09ca13dc13a802310420004157862508e21952027c00f009e04540dd810300ae12dc03b8061036a079c2914061896e01dc213842102e9015e1e383c912420182027c103022e003c08a8183006609c40bf804f0372015a032c68f0d1a1a2400380e080af065c213842f0842123c143404f830606ec1e383c909b624840bb81408067060c25684b7096609341ec84a902350066272807d09f5003e00c803302260454084800f07ca1394032400f803204540198421094e13ec0848113075a0f1c1e483ff005605b41f283cd07962414027809f0782015c007404f87920f1c1ff8427085a031c0cd807f078100ce00c8109070a00cc1f280190066044c027842f08420724032c2150199013e21784210226072407e83c7079a0804027818f0075013e21083c707920ffc213849501b6062c38f4033822a006200dc4b7078e0f34019816280330e14042801907ca021c00c809b01aa005425b84e5030a025c1d7824d0036241c1b3836112ca0cc402781010199013e0b08177085e21241118233046200443a5804f00ca1ac206ac019010e139406a809b075e10842138493030a10bc0c988fd00e2076a04dc4e50321021e00c83e5010e00642178421026204040e4818501361c7a098c0870032035408c842708421474291849306420ef41d84087803212dc098808711f6069e41186248263035400c83c70792250c217851d0322229c27785d1076103562138421035a069c042c0f7021a015200cc1a9037e070400a8161022e043c0338177020613dc000842f096e0f1c06d852304d206c41d8831506b60d7401381b701a6035400c85330b32215c04287290b8e1a3a042c161090602142c1402780ce05dc00082af085e0f1c21080eb0262071c0768205007e05cc3a58027049213fa0dbc42f096e10840e381b6838313dc21384210926148a0dfc1a909ee00ac0dcc1b102e106de03b81b5885e12dc06d846e83630ef428e41a9884e10840d481ad892205120d4c10f034f0f241e384cf07fd01ce25b807700e5068e1e683cb00a7031c410809f001e014c42f4199842a0f920c9c421084e124c0824191896e0f1c1e68201031b025c4824187907e09e20bfc197095a12d425b84b3094e22a40ea887282eb123c039416b81d605aa019c185010d000e38f86d70e1a000c35d4023804600cc20040398e5e1f043e880390d8d041606b8001055e0f1c1e484b102f61e4c082865c828300043e186ab02ea0012095c4b7010e082406b8001055e1d8436b87390d3212c40a08774824f035c1d84055895a12cc0954051885a10bc02a883701220144093814a825704ac093811a82f7000439c83cf0f2505e60bc818702f61d320bcc78102f21d6a02ec0010f161a6402e870c817316ec38f40438086040404840b580020abc25684b509660f1c1e684a703ae03ea042c001055e021407080b4816702cc05c86d480c3000439887c30e921b9c38a878302fe0184193416b885e10840e38001055e0f1c0b540d98e621b9c0708714812b1ca436680950e0901f60cb848d00f900ee000878d0e1a036434c87390ec21d3c17081b5007503ae00082af095a12d425983c7094e064c10780fa819b1d8400083c70d321ce40668792813704043b0800701d60c5404d40eb879a0f2c07583b08137000434c873901361e4a0c5c29d0f090196003804f0d75017e00381610a66219c2a88689117a1a3201fc1610a66215c02f803f00ca072a02fc6910d121a7c02f86a880cf001c38d80670d1d0486090810101ad05c600082af085a10840b8404f8a52151c02788a4831313bc1d8418580020abc21083cd0326224a098c42f084223c4098416182c200020bac74902ea1d7206cc71f01761e3205ec0bd01b21ca20c1c4ad0966074c097811a82ef247c342417189ee049205ec0bd01761c720b6c44d11b101fe1f0807f101e0ce20b5c4dd081e185a057c427084205ac24840ad815a1c7405786ea815b02b405c86f282d7133424a41698cea09fc3274165864223ca0b0c2d705c21ec20aec817059d01ce12f840900e5024e04980d682b70dcc42d4155848e07c413f86051191054e25c8369058e16842e6815482a30b1c2d885cf067a0e1c0fb404b876a1384233804a817f09f425f815a80970b1c1e2836b0bca02fc0a985bf009606742e7815103b9056e0f982b30a760a8c1ba858b07cd055e26185e080b7016c2df415586fe07da0a9c303105a104202dc43b00b505460b281f68297109c133834a81af000415780d680430094010814a829b12dc1f18096829720444a0414986ae0d6440c414781ce233a023c04710b10516318825e8287000415787490eba102426e81548283081c0da860e8067109c2108033091d011e00082af008e03fa09fc27f03e20e4c3fa40cf819e208209cc00105c60b5c3db41358602038a099c8310cc104b626386248253113c26f40418bfe01040ad412584260ec2069c7d904e20882036c0d30f9e01a62028858800b01a4002403980da00e208fc129023d048e270841c814b0ef4052406580ca0502069c4a701a503e6044867481df03e40774035906a175c01a404980e20c3c024411b894e12dc25a8872808b01140a2811a8243) (ReplayFast.packedGroup 6 0x3fa002c3c900060f1c00281670f9900160038005020e006a002c3ef00061f1400083c708420f2437080b700221a94007802b12421ef43b6831b000a195c00f817d0fda0fec32c401b80061e3a008c08d000f0e141e483c702ce00440018001078e1f3439787c9000e0b8405d866d080a005402386150ada0f1c1e68173029e057c3a34015878e19b4001842109ca1fb430a836f0c4900460018001055e0f1c1e483cb07fe004408e835b01d200ac167866f0cc20b1c3dc401180060044015806c8023000c000865500220c6400a80688023000c32a83c900020f2c3de8317002a25340084015879219bc32a83c707fe000c21084a709ca14042ee861504de05a433a80e30c9d0046001867300020f1c33687c50f660ddc18d86a50982023c01b84170be619a2007c7cf000712b425a84b7078e10841e484a70006003c0088113022a03f407282cd002a139427d83af07c6248401184e5095a041429880198cea0f2400d4015896e129c25a8003095a003c07e82cd022a004400a804d019201bc25684270a1e05143e581970292022c3c84015801e044c00c4011801e04240078011002a13940078003095a0f1c1e483ff0a6219d41d783ad022a039400dc1690c9e19543348615026a19ba00ac00f021200540078011802204540cc842f084207240664015802200640158014803312dc25384b5000612b400780fd059a049a00ac011085e1084007811503920f341e3820107920ffc07e8427092a063c026803a8023044c007c00f002a004427283e3021a043c07b814d0036069a008c015001e007400c810f01ee006c28287950192004200dc07b0306229c08f891b1245006600e8015001e000c25684b5096e129c03780d701ee0b341d84015803210bc210801d0392006c00c842f084200740e4800f096e0f1c1e68201012e005401584970255005600c84b7085e108400e81c9079a0f1c100809707920ffc0578014803b04340074019821e003a008c0d700ad003e00c807d0006003c00c801d00020abc25b83c70376008403b801109ee1374204862c802310b400184b50ba6003c0dd84b7004201dc0088019003a09e42c881d1004a008c0b8402580021cc43e9875d0286001c05982e30ae203c2010c00f0376000c00c801d095a12dc081817f030621a40108275049a0f6411e4021895a109c28b80010a3a1cc43e9800705c6036200ec001055e109c21683c900de0a1406b82f10cde19541a2842b058e1982008c00f03760064008801d004610fc039401d89ca10b400184b50ba6000415784210249004627281b3001e06ec00c8003095a10b425a84b709660f24253801d0ba6040c1388183019e0f64483886902ee00441d88875062a04e4433805f0d1d007613889048033003c1e383cd037a045c03084b7094e12d400184ad02020b3408b800f003a0c8400c83b0803b000c0078117020200741e383cd037a013c25b809707920f644108043012202a4038802902ce00e200ec4b7094e12d400184ad02020b3400783c7079a06f408b842f09ca17541d8400f885e1084019801d001e072400dc01b0199003e00e83e5003a00cc00184ad096a10bc25b84a702020b34007805d0035003e2178421003a07142138033001e124c1908079096e025c00183c9120e01240b2400f801e007425b80970006148424c824c803b00941e68021078e058c102803301a61d2c05a801d022e019c081842d000612d42e9800f09ee148c1d8888b062a04a405e8093027202544868110804b003c27b851d0042007400184ad096e01dc0c34021803a045c081842d000612d42e984210066003c27b852300020abc256842f09660f1c25381b304e2071c07d80ef00ce0ec44458315025202f4049813910ce019200ec11700ce040c21084270066000c00784f70a46124c00082af095a10b421783c7079603ac0e380ed0a3a144c0298205004e04bc454874b004a007409b80210296222c1b08177062a00fa013c4ad000612d421084270066003c27b85230926040c08b84b3023600c403a842f01d6071c28e805304d610b42e983b1070a0c541ad802680a7109c13c8289049900ce0198055079a0f1c21784210392080402940558066000c25684b5085e12dc1e383cd094e0404166805504020176272818880ab00cc029c3e5096e0632019c00f0056000c21684b50ba605c2007c795001e045c0b587c6801f003c25b84cd061a030c0ca8117002b10bc21081c70812103c309400f884e108424a81448007003c00180150047123406484e5075e211200ac0150006003c1c2806f0f9500560078003002a008c00cc421094e0062011c00f000603243ca80158006003c08a81170206005413a8032802b060c0dd806f002a000415783c70792032426e84f50ced000e001810d021203dc02a4003801e000c27283e3096e008c029809907920f1c21084a709f6248400082af047601fc08980fd01421c7c11c855d02f20044056853310ae017203fc00f000613941f1802300a6018625b8099034d014e00783cd0796018408980fd00a5018601184a70006003c27283e3096e065c45583af029a0f64030807d81ba0462030c10100e20a4409d40038006008c3ca80db0171015e00082af096e0f1c04c817b0962187c3ba4003801e008c001811301fa068a001c3c7079a000c0de81210231))) (q (q (ReplayFast.packedGroup 5 0x19ba003c007001219d4005861506aa165c306859304fe07c427184c3027e142419d815a8017000400380090cea09fc0f883eb07de130c123839309b1001e3398205025a11fc0f8809d118a17f42fb86010b0e200429780070c7a09f412083a10ffa2094457820b00160a82003c801040a04b4000809d0b8219d413f8355107a1854203866e8003000433a81f104fe0052000c0090a46027428c8673098624ec00d86690002001c14b8059033e214430a400b82fa01ac0f285531179002600c86710a320024155866080131464236809d0a220a5c28a84a309a20ef42ee866f0cd20e9c02540078cc20ed425f85f70936198400f86750822199414b847b09ce17fc1818001033a10640cf86150616054431e866f000e0c1c1eb4001803a198418184ed04aa027427885ff0bee048c24d88010cde211c23b863d09aa1fc40b788c3003e19d427385c100c613141eb80ab0bda0dac208800900160ab432a8399074e000400380d10c4a185413c8041008a19b400b81c2803f0dc41dc8444803b027400e85f71002211c31e81e90cea09fc41e80a70cdd007604e84f080370ef427680bf08b618f200cc003001b07a423f80190036159c22984cb0cc2118c04e827504ee189430a84c3048e078c1cb800d12bd006e3368019003609d413b8625007a185200cc01903d2198423f801d0cd20c0c27084d3052a098c327849907660dac00f8473109a148c47183a7075e104402d8654803f11fc231809d0cde0f141f982a702ae172c312824f0106067c30a401d877a177c22d4019852a006c00c839f0cd1006e23f8566803319b41fa83c304c6193c27181e90cc202741b581570c4a09840fa8655018a176405840038c7a07cc271849d0c2a09dc00c85e90cd2139c23d81a1034a0dac001866c803318f4312824d05790056302859b083616dc2c3813f0986091c22f8155027a0e0c1c084a10542082c035818106da14e2008c241098e1fcc150840b11b61672000c001028d003e00080c0800f000422e40058002028a001c3c309820ea2000c385000e000c00082af085a10842538405002a0014272850104de108c2ee832d0031001600a8011001e00140018405000e0004157842d078e10841e483cb10b20c5407f80e901e605740b380010f921b9438987b7016e0ac200ac0110006001c00082af085a10842538631002a006c280842301ea0cb4028835e8037148c0a24015800a000c2028001055e047400a88588023000c2028005000e0004157802e801f0fbc00a8005000610140038001055e12dc1e383cd10b2011c08e80ff040213340858081034d00161c28007000600041578005011a) (ReplayFast.packedGroup 3 0xc05f867280030014338800d0cea000400286710a42002c1fa86730cda114c0034001800a19c4000862504aa0274006867502d214840ac80350ce6078c1398614800b005c33a8009097e027427885fd0b6e0004312801503ea00142698293093210941d9866f02a60efc33040178012002e25f850304aa03e404e816903f220f4234866f014e1982004c6730002189407380090cea09d40b64009889a0954044827f0002189413087ed0caa0e9c1d6866906020dac1b18661014e032c337400780021fa431240018002095400386710986091c00580090b8219cc00ac0bf0c79002e33a80f902d210341f783f31186)) (q (ReplayFast.packedGroup 2 0x193c0d5828b0fee09940fd86150ce618f40968281088e004423481df0265001600186250002193c0d5828d08f60294009866909c210c413280df03f60dac30a86730b8a06bc21e863d025a0ecc255887b0be617f432a802d1072003c3364003800211e432740018002000c12a80f88007000431e80050ce2) (ReplayFast.packedGroup 0 0xa19d400186250002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15472 : (runProg 6 (evenMask 217) (s15472,get4 s15472 0) p15472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h48 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4561 u42 42) u48 48) u106 106) u112 112)
  have u66 := (R (R (R (R Z4562 u42 42) u48 48) u106 106) u112 112)
  have u3 := (R (R (R (R Z4563 u42 42) u48 48) u106 106) u112 112)
  have u67 := (R (R (R (R Z4564 u42 42) u48 48) u106 106) u112 112)
  have u43 := (R (R (R (R (R Z5754 u42 42) u48 48) u106 106) u107 107) u112 112)
  have u60 := (R (R (R (R (R Z5771 u42 42) u48 48) u106 106) u112 112) u124 124)
  have u59 := (R u60 (R u57 (R u43 Z3002 43) 57) 60)
  have good : Claims4 f s15472 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z1279 121),(R Z2714 u124 124),Z3879⟩,⟨Z387,(R u32 Z1560 32),Z2878,(R (R Z5817 u48 48) u112 112)⟩,⟨(R u78 Z687 78),(R u53 Z1879 53),Z3209,Z6222⟩,⟨(R u4 Z986 4),(R u60 (R u43 Z2250 43) 60),Z3547,Z6526⟩⟩,⟨⟨(R u68 Z171 68),Z1340,(R u117 Z2738 117),Z5367⟩,⟨(R (R Z490 u66 66) u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u57 Z2929 57) u59 59),Z6006⟩,⟨(R u79 Z735 79),Z1965,(R (R (R Z3315 u96 96) u112 112) u124 124),Z6314⟩,⟨(R u117 (R u87 Z1053 87) 117),Z2345,Z3620,Z6602⟩⟩,⟨⟨(R u78 Z262 78),(R u32 Z1395 32),(R u53 Z2759 53),(R (R Z5468 u42 42) u106 106)⟩,⟨(R u68 Z580 68),(R (R Z1762 u66 66) u106 106),(R u60 (R u57 Z2948 57) 60),Z6078⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z2010,Z3375,Z6378⟩,⟨Z1119,(R (R Z2448 u107 107) u112 112),Z3739,Z6666⟩⟩,⟨⟨(R u4 Z340 4),Z1495,(R u53 Z2808 53),(R (R (R (R Z5710 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R u79 (R u78 Z629 78) 79),(R u4 Z1833 4),(R u57 (R u53 Z3122 53) 57),Z6154⟩,⟨(R Z914 u66 66),(R Z2078 u112 112),Z3428,(R Z6454 u30 30)⟩,⟨(R u32 Z1196 32),(R Z2634 u59 59),Z3835,Z7567⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1310 u30 30),(R Z2718 u124 124),Z3883⟩,⟨(R u1 Z405 1),Z1592,Z2903,Z5958⟩,⟨(R u78 Z691 78),(R u117 Z1905 117),(R (R Z3234 u59 59) u64 64),Z6246⟩,⟨(R u68 Z999 68),(R (R (R Z2294 u106 106) u112 112) u124 124),Z3568,(R Z6542 u30 30)⟩⟩,⟨⟨Z175,Z1349,(R u117 Z2744 117),(R (R Z5378 u42 42) u106 106)⟩,⟨Z546,(R u65 Z1692 65),(R u121 Z2933 121),Z6022⟩,⟨(R u79 Z739 79),Z1973,Z3327,Z6330⟩,⟨(R u117 (R u87 Z1062 87) 117),Z2356,Z3641,Z6618⟩⟩,⟨⟨(R Z277 u66 66),Z1423,(R u53 Z2763 53),Z5499⟩,⟨(R u68 Z587 68),(R Z1788 u3 3),(R u57 Z2955 57),(R Z6098 u64 64)⟩,⟨(R u65 Z840 65),Z2027,Z3384,(R Z6398 u64 64)⟩,⟨Z1126,(R u121 (R u117 Z2544 117) 121),Z3780,Z6682⟩⟩,⟨⟨(R u4 Z347 4),Z1499,(R u53 Z2820 53),(R (R (R (R Z5761 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R u79 Z637 79),(R u4 Z1838 4),(R u121 (R u117 Z3148 117) 121),Z6170⟩,⟨(R (R Z940 u3 3) u23 23),Z2083,Z3470,Z6470⟩,⟨Z1224,Z2661,Z3858,(R Z7688 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z1326,(R u53 Z2724 53),(R (R Z5078 u42 42) u106 106)⟩,⟨Z436,(R u87 (R u79 Z1596 79) 87),Z2907,Z5974⟩,⟨(R u78 Z695 78),(R u117 Z1914 117),Z3259,Z6274⟩,⟨(R u68 Z1008 68),Z2316,Z3591,(R Z6558 u30 30)⟩⟩,⟨⟨(R u65 Z202 65),Z1372,(R u117 Z2751 117),Z5404⟩,⟨(R u4 Z555 4),(R (R Z1734 u2 2) u42 42),(R u121 Z2938 121),Z6042⟩,⟨(R u79 Z743 79),Z1977,Z3341,(R Z6346 u64 64)⟩,⟨(R u117 Z1069 117),(R (R Z2395 u106 106) u112 112),Z3684,Z6634⟩⟩,⟨⟨(R (R (R Z306 u3 3) u15 15) u23 23),(R (R Z1445 u96 96) u124 124),(R u117 Z2783 117),(R (R Z5546 u42 42) u106 106)⟩,⟨Z599,(R (R Z1815 u67 67) u107 107),(R u121 Z3036 121),Z6118⟩,⟨Z882,(R Z2052 u48 48),Z3413,Z6414⟩,⟨(R u87 Z1160 87),Z2581,Z3803,Z6702⟩⟩,⟨⟨(R u68 Z361 68),(R u78 Z1543 78),(R u117 (R u87 Z2836 87) 117),(R (R (R (R Z5770 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R u78 Z679 78),(R u68 Z1854 68),(R (R Z3180 u30 30) u64 64),Z6186⟩,⟨(R Z967 u67 67),(R u121 Z2128 121),Z3489,Z6486⟩,⟨(R u57 Z1242 57),(R u60 Z2668 60),Z3862,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z1336,(R u53 Z2729 53),(R (R Z5165 u48 48) u112 112)⟩,⟨(R (R Z464 u2 2) u42 42),(R u32 Z1611 32),Z2911,(R Z5990 u30 30)⟩,⟨(R u78 Z699 78),Z1929,Z3292,Z6298⟩,⟨(R u68 Z1015 68),Z2321,Z3613,Z6574⟩⟩,⟨⟨Z228,Z1390,(R u53 Z2755 53),(R (R Z5454 u42 42) u106 106)⟩,⟨(R u4 Z563 4),Z1744,(R u121 Z2944 121),Z6058⟩,⟨(R u79 Z749 79),Z1998,Z3355,(R Z6362 u30 30)⟩,⟨(R Z1101 u30 30),Z2415,Z3719,(R Z6650 u64 64)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z1470 u30 30),(R u117 Z2787 117),(R (R Z5670 u42 42) u106 106)⟩,⟨(R (R Z623 u14 14) u15 15),(R u4 Z1825 4),(R (R u60 (R Z3074 u59 59) 60) u64 64),Z6138⟩,⟨Z903,Z2066,Z3422,Z6430⟩,⟨(R u87 Z1178 87),Z2607,Z3828,Z7472⟩⟩,⟨⟨(R u68 Z373 68),(R Z1548 u96 96),(R u117 Z2846 117),(R (R Z5777 u42 42) u106 106)⟩,⟨(R u78 Z683 78),(R u68 Z1862 68),Z3205,Z6206⟩,⟨(R u4 Z978 4),(R u43 Z2196 43),Z3498,Z6502⟩,⟨(R u121 Z1271 121),Z2693,Z3874,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z1280 121),Z2715,Z3880⟩,⟨(R u1 Z389 1),Z1566,(R Z2880 u64 64),Z5823⟩,⟨(R u78 Z688 78),(R u53 Z1885 53),Z3211,Z6226⟩,⟨(R u4 Z987 4),(R u60 (R u43 Z2252 43) 60),Z3550,(R Z6530 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z1341,(R u117 Z2740 117),Z5368⟩,⟨Z493,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R u121 Z2930 121),Z6010⟩,⟨(R u79 Z736 79),Z1968,(R (R (R Z3316 u96 96) u112 112) u124 124),Z6318⟩,⟨(R u117 Z1056 117),Z2346,Z3633,Z6606⟩⟩,⟨⟨(R u78 Z263 78),(R u60 Z1398 60),(R u53 Z2760 53),(R (R Z5469 u42 42) u106 106)⟩,⟨(R u68 Z581 68),(R (R Z1763 u66 66) u106 106),(R u60 (R u57 Z2950 57) 60),Z6082⟩,⟨(R u79 (R u78 Z785 78) 79),Z2012,Z3376,Z6382⟩,⟨Z1123,(R u57 (R u53 Z2512 53) 57),Z3756,(R Z6670 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z1496,(R u53 Z2809 53),(R (R Z5712 u42 42) u106 106)⟩,⟨(R u78 Z631 78),(R u4 Z1834 4),(R u57 (R u53 Z3123 53) 57),Z6158⟩,⟨(R Z915 u66 66),(R Z2080 u112 112),Z3441,Z6458⟩,⟨(R u32 Z1197 32),(R Z2635 u59 59),Z3837,Z7576⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1311 u30 30),(R u53 Z2721 53),Z3884⟩,⟨(R u65 Z415 65),(R u87 (R u79 Z1593 79) 87),Z2904,Z5962⟩,⟨(R u78 Z692 78),(R u117 Z1907 117),(R Z3235 u64 64),Z6250⟩,⟨(R u68 Z1002 68),Z2299,Z3574,(R Z6546 u30 30)⟩⟩,⟨⟨(R u1 Z176 1),Z1358,(R u117 Z2745 117),(R (R Z5390 u48 48) u112 112)⟩,⟨(R u4 Z548 4),(R u65 Z1698 65),(R u121 Z2934 121),(R Z6026 u64 64)⟩,⟨(R u79 Z740 79),Z1974,Z3331,Z6334⟩,⟨(R u117 (R u87 Z1064 87) 117),(R u78 Z2383 78),Z3644,Z6622⟩⟩,⟨⟨Z281,(R Z1441 u96 96),(R u117 Z2780 117),(R (R Z5522 u42 42) u106 106)⟩,⟨(R u68 Z589 68),Z1803,(R u121 Z2977 121),Z6106⟩,⟨(R u65 Z845 65),Z2029,Z3385,Z6402⟩,⟨Z1127,(R u121 (R u117 Z2550 117) 121),Z3786,(R Z6686 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R u78 Z1532 78),(R u117 Z2833 117),(R (R Z5766 u42 42) u106 106)⟩,⟨(R u79 Z638 79),(R u68 Z1848 68),(R u121 (R u117 Z3149 117) 121),Z6174⟩,⟨(R Z941 u3 3),(R u57 (R u43 Z2095 43) 57),Z3471,Z6474⟩,⟨(R Z1234 u96 96),Z2662,Z3859,Z7727⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z1327,(R u53 Z2725 53),(R (R Z5081 u48 48) u112 112)⟩,⟨Z440,(R u87 Z1597 87),Z2908,Z5978⟩,⟨(R u78 Z696 78),(R u117 Z1917 117),Z3260,Z6286⟩,⟨(R u68 Z1010 68),Z2318,Z3593,(R Z6562 u30 30)⟩⟩,⟨⟨(R u65 Z206 65),Z1373,(R u117 Z2752 117),Z5408⟩,⟨(R u4 Z557 4),(R Z1735 u2 2),(R u121 Z2939 121),Z6046⟩,⟨(R u79 Z744 79),Z1984,Z3351,Z6350⟩,⟨Z1076,Z2401,Z3689,Z6638⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R Z1446 u96 96) u124 124),(R u117 Z2784 117),(R (R Z5549 u42 42) u106 106)⟩,⟨Z619,(R (R Z1817 u67 67) u107 107),(R u121 Z3038 121),Z6122⟩,⟨(R Z885 u2 2),(R Z2056 u48 48),Z3415,Z6418⟩,⟨(R u87 Z1161 87),Z2582,Z3806,(R Z6710 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z1544,(R u117 Z2843 117),(R (R (R (R Z5772 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R u78 Z680 78),(R u68 Z1857 68),(R (R Z3181 u30 30) u64 64),Z6190⟩,⟨Z970,(R u43 Z2190 43),Z3491,(R Z6490 u64 64)⟩,⟨(R u57 Z1248 57),(R u60 Z2671 60),Z3866,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z1337,(R u53 Z2732 53),(R (R Z5317 u42 42) u106 106)⟩,⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R u32 Z1612 32),(R u57 Z2917 57),Z5994⟩,⟨(R u78 Z702 78),Z1937,(R (R Z3312 u96 96) u124 124),Z6302⟩,⟨(R u68 Z1016 68),Z2325,Z3614,Z6578⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),Z1391,(R u53 Z2756 53),(R (R Z5465 u42 42) u106 106)⟩,⟨(R u4 Z564 4),Z1750,(R u121 Z2945 121),(R Z6062 u30 30)⟩,⟨(R u79 Z752 79),Z2001,Z3357,Z6366⟩,⟨Z1113,(R u43 Z2418 43),Z3733,Z6654⟩⟩,⟨⟨Z334,(R Z1471 u30 30),(R u117 Z2788 117),Z5693⟩,⟨(R u79 (R u78 Z626 78) 79),(R u4 Z1827 4),(R (R u60 (R Z3075 u59 59) 60) u64 64),Z6142⟩,⟨Z908,Z2068,Z3424,Z6442⟩,⟨(R u87 Z1179 87),Z2608,Z3829,Z7501⟩⟩,⟨⟨(R u68 Z377 68),Z1553,(R u117 (R u87 Z2847 87) 117),(R (R Z5779 u42 42) u106 106)⟩,⟨(R u78 Z684 78),(R u68 Z1863 68),Z3206,Z6210⟩,⟨(R u4 Z980 4),(R u43 Z2198 43),Z3500,Z6506⟩,⟨(R u121 Z1274 121),Z2704,Z3875,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1288,(R Z2716 u124 124),Z3881⟩,⟨(R u1 Z392 1),(R u87 Z1590 87),(R Z2881 u64 64),(R (R Z5839 u48 48) u112 112)⟩,⟨(R u78 Z689 78),(R u117 Z1900 117),(R (R Z3232 u59 59) u64 64),Z6234⟩,⟨(R u4 Z989 4),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z3563,(R Z6534 u30 30)⟩⟩,⟨⟨(R u68 Z173 68),Z1346,(R u117 Z2741 117),(R (R (R (R Z5375 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R (R Z514 u3 3) u15 15),(R u1 Z1663 1),(R u121 Z2931 121),Z6014⟩,⟨(R u79 Z737 79),Z1971,Z3319,Z6322⟩,⟨(R u117 Z1058 117),Z2347,Z3635,Z6610⟩⟩,⟨⟨(R u78 Z269 78),(R u60 (R u32 Z1401 32) 60),(R u53 Z2761 53),(R (R Z5471 u42 42) u106 106)⟩,⟨(R u68 Z583 68),Z1765,(R u57 Z2951 57),Z6090⟩,⟨(R u79 (R u78 Z786 78) 79),Z2024,Z3380,Z6386⟩,⟨Z1124,(R u57 (R u53 Z2518 53) 57),Z3776,Z6674⟩⟩,⟨⟨(R u4 Z345 4),Z1497,(R u53 Z2817 53),(R (R Z5725 u48 48) u112 112)⟩,⟨(R u78 Z633 78),(R u4 Z1836 4),(R u121 (R u117 Z3136 117) 121),Z6162⟩,⟨Z917,(R Z2081 u112 112),Z3446,Z6462⟩,⟨(R Z1205 u23 23),(R Z2639 u59 59),Z3841,Z7586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1313 u30 30),(R u53 Z2722 53),Z3886⟩,⟨(R u65 Z418 65),(R u87 Z1594 87),Z2905,Z5966⟩,⟨(R u78 Z693 78),(R u117 Z1911 117),Z3247,(R Z6254 u30 30)⟩,⟨(R u68 Z1004 68),Z2302,Z3575,(R Z6550 u30 30)⟩⟩,⟨⟨(R u1 Z180 1),(R Z1363 u59 59),(R u117 Z2747 117),(R (R Z5397 u48 48) u112 112)⟩,⟨(R u4 Z551 4),(R u65 Z1700 65),(R u121 Z2936 121),Z6030⟩,⟨(R u79 Z741 79),Z1975,Z3337,Z6338⟩,⟨(R u117 (R u87 Z1065 87) 117),(R u78 Z2384 78),Z3649,(R Z6626 u64 64)⟩⟩,⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),(R (R Z1442 u96 96) u124 124),(R u117 Z2781 117),(R (R Z5543 u42 42) u106 106)⟩,⟨(R u68 Z590 68),(R (R Z1813 u67 67) u107 107),(R u121 Z2979 121),Z6110⟩,⟨Z864,Z2030,Z3386,Z6406⟩,⟨Z1128,(R u121 (R u117 Z2551 117) 121),Z3787,Z6694⟩⟩,⟨⟨(R u4 Z352 4),(R u78 Z1534 78),(R u117 Z2834 117),(R (R (R (R Z5768 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R u79 Z640 79),(R u68 Z1851 68),Z3158,Z6178⟩,⟨(R u87 Z954 87),(R u57 (R u43 Z2099 43) 57),Z3472,Z6478⟩,⟨Z1235,Z2665,Z3860,Z7791⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z1328,(R u53 Z2726 53),(R (R (R (R Z5150 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R (R Z461 u2 2) u14 14),(R u79 Z1598 79),Z2909,Z5982⟩,⟨(R u78 Z697 78),Z1924,Z3261,(R Z6290 u64 64)⟩,⟨(R u68 Z1012 68),Z2319,Z3595,(R (R Z6566 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z1375,Z2753,(R (R Z5421 u42 42) u106 106)⟩,⟨(R u4 Z560 4),(R (R Z1736 u2 2) u42 42),(R u121 Z2942 121),Z6050⟩,⟨(R u79 Z745 79),Z1986,Z3352,Z6354⟩,⟨Z1088,(R u43 Z2412 43),Z3691,Z6642⟩⟩,⟨⟨(R u79 Z322 79),Z1447,(R u117 Z2785 117),(R (R (R (R Z5665 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R (R Z621 u14 14) u15 15),Z1818,(R u121 Z3040 121),Z6126⟩,⟨(R Z888 u2 2),Z2059,Z3417,Z6422⟩,⟨(R u87 Z1163 87),Z2585,Z3823,Z7461⟩⟩,⟨⟨(R u68 Z367 68),(R u78 Z1545 78),(R u117 Z2844 117),(R (R (R (R Z5773 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R u78 Z681 78),(R u68 Z1859 68),(R Z3183 u30 30),(R Z6194 u30 30)⟩,⟨(R u4 Z973 4),(R u43 Z2193 43),Z3493,(R Z6494 u30 30)⟩,⟨(R u121 Z1265 121),(R u60 Z2677 60),Z3868,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z1338,(R u53 Z2736 53),Z5322⟩,⟨(R u78 Z467 78),(R u32 Z1614 32),(R u57 Z2927 57),Z5998⟩,⟨(R u78 Z703 78),Z1939,(R (R (R Z3313 u96 96) u112 112) u124 124),Z6306⟩,⟨Z1023,Z2342,Z3615,Z6582⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),Z1393,(R u53 Z2757 53),(R (R (R (R Z5466 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R u4 Z566 4),(R (R Z1760 u66 66) u106 106),Z2946,Z6070⟩,⟨(R u79 Z754 79),Z2003,Z3359,Z6370⟩,⟨Z1114,(R u79 Z2443 79),Z3735,Z6658⟩⟩,⟨⟨(R u4 Z335 4),(R Z1472 u30 30),(R u117 Z2789 117),Z5694⟩,⟨(R u79 (R u78 Z627 78) 79),(R u4 Z1828 4),(R u57 (R u53 Z3110 53) 57),Z6146⟩,⟨(R Z911 u66 66),Z2072,Z3425,(R Z6446 u64 64)⟩,⟨(R u87 Z1181 87),Z2611,Z3830,Z7510⟩⟩,⟨⟨(R u68 Z379 68),(R u32 Z1554 32),(R u117 (R u87 Z2848 87) 117),(R (R Z5781 u42 42) u106 106)⟩,⟨(R u78 Z685 78),(R u68 Z1864 68),Z3207,Z6214⟩,⟨(R u4 Z982 4),(R u43 Z2207 43),Z3505,Z6510⟩,⟨(R u121 Z1276 121),Z2705,Z3876,(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1302,(R Z2717 u124 124),Z3882⟩,⟨(R u1 Z398 1),(R u79 Z1591 79),Z2902,Z5954⟩,⟨(R u78 Z690 78),(R u117 Z1903 117),(R (R Z3233 u59 59) u64 64),Z6238⟩,⟨(R u4 Z990 4),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z3566,(R Z6538 u30 30)⟩⟩,⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z1347,(R u117 Z2742 117),(R (R Z5376 u42 42) u106 106)⟩,⟨(R u79 Z531 79),(R u65 Z1689 65),(R u121 Z2932 121),Z6018⟩,⟨(R u79 Z738 79),Z1972,Z3323,Z6326⟩,⟨(R u117 Z1059 117),Z2348,Z3639,Z6614⟩⟩,⟨⟨(R u78 Z274 78),(R u60 (R u32 Z1407 32) 60),(R u53 Z2762 53),Z5494⟩,⟨(R u68 Z586 68),(R u43 Z1782 43),(R u57 Z2953 57),Z6094⟩,⟨(R u1 Z814 1),Z2026,Z3382,Z6394⟩,⟨Z1125,(R u121 (R u117 Z2538 117) 121),Z3778,Z6678⟩⟩,⟨⟨(R u4 Z346 4),Z1498,(R u53 Z2818 53),(R (R Z5737 u48 48) u112 112)⟩,⟨(R u78 Z635 78),(R u4 Z1837 4),(R u121 (R u117 Z3142 117) 121),(R Z6166 u64 64)⟩,⟨(R (R Z938 u3 3) u23 23),(R Z2082 u112 112),Z3469,Z6466⟩,⟨(R u87 Z1212 87),Z2660,Z3854,Z7641⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z1325,(R u53 Z2723 53),Z5076⟩,⟨(R u65 Z424 65),(R u79 Z1595 79),Z2906,Z5970⟩,⟨(R u78 Z694 78),(R u117 Z1913 117),Z3258,Z6262⟩,⟨(R u68 Z1006 68),Z2308,Z3589,(R Z6554 u30 30)⟩⟩,⟨⟨(R u1 Z186 1),(R Z1364 u59 59),(R u117 Z2748 117),Z5403⟩,⟨(R u4 Z554 4),Z1712,(R u121 Z2937 121),Z6034⟩,⟨(R u79 Z742 79),Z1976,Z3339,Z6342⟩,⟨(R u117 Z1067 117),(R u78 Z2394 78),Z3651,Z6630⟩⟩,⟨⟨(R (R Z303 u3 3) u15 15),(R (R Z1443 u96 96) u124 124),(R u117 Z2782 117),(R (R (R (R Z5544 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R u68 Z592 68),(R Z1814 u67 67),(R u121 Z2981 121),Z6114⟩,⟨Z877,Z2033,Z3412,(R Z6410 u30 30)⟩,⟨(R u87 Z1158 87),Z2576,Z3789,(R Z6698 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R u78 Z1536 78),(R u117 Z2835 117),(R (R (R (R Z5769 u42 42) u48 48) u106 106) u112 112)⟩,⟨(R u79 Z641 79),(R u68 Z1853 68),(R Z3179 u64 64),Z6182⟩,⟨(R u87 Z961 87),(R u121 Z2126 121),Z3488,Z6482⟩,⟨(R u57 Z1239 57),Z2666,Z3861,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z1335,(R u53 Z2728 53),(R (R Z5151 u42 42) u106 106)⟩,⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R u87 (R u79 Z1599 79) 87),Z2910,Z5986⟩,⟨(R u78 Z698 78),Z1925,Z3263,Z6294⟩,⟨(R u68 Z1013 68),Z2320,Z3596,Z6570⟩⟩,⟨⟨Z225,Z1389,(R u53 Z2754 53),(R (R Z5444 u42 42) u106 106)⟩,⟨(R u4 Z561 4),(R (R Z1738 u2 2) u42 42),(R u121 Z2943 121),Z6054⟩,⟨(R u79 Z748 79),Z1995,Z3353,Z6358⟩,⟨(R Z1098 u30 30),(R u43 Z2413 43),Z3696,Z6646⟩⟩,⟨⟨(R u87 Z323 87),(R Z1469 u30 30),(R u117 Z2786 117),(R (R Z5666 u42 42) u106 106)⟩,⟨(R (R Z622 u14 14) u15 15),(R u4 Z1822 4),(R u60 Z3072 60),(R Z6130 u30 30)⟩,⟨Z897,Z2062,Z3420,Z6426⟩,⟨(R u87 Z1177 87),Z2602,Z3826,Z7466⟩⟩,⟨⟨(R u68 Z372 68),(R u78 Z1546 78),(R u117 (R u87 Z2845 87) 117),(R (R Z5774 u42 42) u106 106)⟩,⟨(R u78 Z682 78),(R u68 Z1860 68),Z3200,Z6202⟩,⟨(R u4 Z976 4),(R u43 Z2194 43),Z3495,Z6498⟩,⟨(R u121 Z1268 121),(R u60 Z2680 60),Z3873,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z1339,(R u117 Z2737 117),Z5357⟩,⟨(R u78 Z472 78),(R u32 Z1623 32),(R u57 Z2928 57),Z6002⟩,⟨(R u79 Z734 79),Z1961,(R (R Z3314 u96 96) u112 112),(R Z6310 u30 30)⟩,⟨(R u53 Z1032 53),Z2344,Z3619,Z6594⟩⟩,⟨⟨(R (R Z254 u2 2) u14 14),Z1394,(R u53 Z2758 53),(R (R Z5467 u42 42) u106 106)⟩,⟨(R u68 Z574 68),(R Z1761 u66 66),(R u60 (R u57 Z2947 57) 60),Z6074⟩,⟨Z758,Z2008,Z3373,Z6374⟩,⟨Z1116,(R u79 Z2447 79),Z3738,Z6662⟩⟩,⟨⟨(R u4 Z339 4),Z1473,Z2806,(R (R Z5709 u42 42) u106 106)⟩,⟨(R u79 (R u78 Z628 78) 79),(R u4 Z1831 4),(R u57 (R u53 Z3116 53) 57),Z6150⟩,⟨(R Z913 u66 66),(R Z2077 u112 112),Z3427,Z6450⟩,⟨Z1182,Z2623,Z3833,Z7520⟩⟩,⟨⟨Z384,(R u32 Z1557 32),Z2859,(R (R Z5784 u42 42) u106 106)⟩,⟨(R u78 Z686 78),(R u53 Z1874 53),Z3208,Z6218⟩,⟨(R u4 Z984 4),(R (R u43 Z2215 43) u59 59),Z3531,Z6514⟩,⟨(R u121 Z1277 121),(R Z2713 u124 124),Z3877,(R u121 Z1277 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15472 ok15472)
