import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32837 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3359055) (lf 8560280156475442823248) (lf 548875)) (node (lf 11342766245) (lf 16643981358) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 127558583386138) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899593) (lf 8117243013746342936596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3506547) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 1035940071326990412) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 1022424880303865918) (lf 48934106488855) (lf 48934106488855)) (node (lf 7583965233) (lf 999881586956779542) (lf 7583965233) (lf 7583965233))) (node (node (lf 819738705199775878) (lf 13691297868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 33539064487979) (lf 9371954913417183887446) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321755) (lf 936825693675929612) (lf 6510321755) (lf 6510321755)) (node (lf 17114783959) (lf 114354578489370) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375563287) (lf 16643981317) (lf 6375563287) (lf 6375563287)) (node (lf 98531217821735768226848774) (lf 124804099424270) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025113761) (lf 8559964868217642598414) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 792724797909237798) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 9371981916323250487348) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 1130525562998865952) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958125) (lf 7674566191972782178324) (lf 1958125) (lf 1958125))) (node (node (lf 79174434898054) (lf 3539327) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550824083) (lf 9150621000632472748108) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1022438074980466758) (lf 135804653068487) (lf 135804653068487)) (node (lf 974931) (lf 7010555464011580047382) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 125353386082388) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 7010510422517748121612) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712114393) (lf 999913472794427418) (lf 16712114393) (lf 16712114393))) (node (node (lf 6509830169) (lf 100067101294636) (lf 6509830169) (lf 6509830169)) (node (lf 5973352521) (lf 1044959917650018318) (lf 5973352521) (lf 5973352521)) (node (lf 1859779) (lf 7010483402019495477262) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 7674701315354766327856) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 123157516910646) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 1022413883576811558) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194661) (lf 8560081965106489327636) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715087) (lf 9060384814) (lf 10805715087) (lf 10805715087)) (node (lf 11437512784544503578662) (lf 1144037459110920270) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103971162662587912732344344) (lf 1044959923018727518) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056419) (lf 8117459187627968741398) (lf 2056419) (lf 2056419))) (node (node (lf 6241394715) (lf 14362402902) (lf 6241394715) (lf 6241394715)) (node (lf 1564849) (lf 131956697071716) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 7305793435686459179020) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678942) (lf 855771894291857440) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88255274378863047984037892) (lf 126455380754476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 124804636295190) (lf 5302231115) (lf 5302231115)) (node (lf 9003056068993060733092) (lf 7010555459613533536270) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522869) (lf 990900775847247932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646727) (lf 3506535) (lf 1646727) (lf 1646727)) (node (lf 91277957880799342247591950) (lf 12482936890) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698569923) (lf 1022438073504071728) (lf 14698569923) (lf 14698569923)) (node (lf 7584210991) (lf 7969930269934786052116) (lf 7584210991) (lf 7584210991))) (node (node (lf 945853788350218387) (lf 100064618512438) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 1117018059967332436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 7969660049559096819724) (lf 1794139) (lf 1794139)) (node (lf 136355885383860) (lf 936836688792256538) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 6241624077) (lf 15301640199) (lf 6241624077) (lf 6241624077)) (node (lf 97926090784102505085681668) (lf 124803965206540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338137) (lf 7674512145478718750734) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 7969930276531855818784) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 13690830894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 124805575901210) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 8191246159524894654478) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 8191345265104976052286) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 8855274923874838855732) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784583) (lf 1022413883174158368) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150666052579048063176) (lf 81367887200276) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5167751181) (lf 3424633) (lf 5167751181) (lf 5167751181)) (node (lf 3959857203) (lf 1035940071327039564) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215052822) (lf 990896378270679102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057660081) (lf 7010483406417541988374) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870385950048390) (lf 117656804573262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178115550791936065562) (lf 125358687682646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555767885) (lf 1044912086343434252) (lf 53332555767885) (lf 53332555767885)) (node (lf 16577650871) (lf 127550328635418) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228046863) (lf 1144050653854679160) (lf 4228046863) (lf 4228046863)) (node (lf 1035937878814244998) (lf 1022407284896333838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709622460577) (lf 78069352316942) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522845) (lf 7674701309857208188966) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106501) (lf 3473751) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 9372062981116543303732) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 1022413883442593828) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941675) (lf 8560009907512451268628) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 3277185) (lf 1187857) (lf 1187857)) (node (lf 11363716799950764785684) (lf 136353133035596) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8191327264458147414166) (lf 1022438075651555408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 855766396733718550) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 688133) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 8855464099248444571744) (lf 4228341807) (lf 4228341807)) (node (lf 6510338135) (lf 7674638245168773726220) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 999920069864292378) (lf 1040507) (lf 1040507))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1022408384810631188) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280644) (lf 7969714093854136991758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 8560280138883256778800) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 9150620988537844842550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898653840) (lf 1130507971215212582) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7315693613) (lf 972858889278554132) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 126452763508782) (lf 11879456909) (lf 11879456909)) (node (lf 12819292339) (lf 16107044942) (lf 12819292339) (lf 12819292339)) (node (lf 136904298930391) (lf 6124958620587021942796) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 8117504223624242528278) (lf 1728691) (lf 1728691))) (node (node (lf 4093861901) (lf 14630469637) (lf 4093861901) (lf 4093861901)) (node (lf 12752126112) (lf 139653278580836) (lf 12752126112) (lf 12752126112)) (node (lf 140202833862871) (lf 7969930265536739541004) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 999887084515196960) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 136350985551916) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107521035) (lf 124804636573718) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563847118798918) (lf 855761998687207438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506487) (lf 1044949469739221052) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1646725) (lf 3441003) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 8855419042361449857082) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 124807723647036) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735119) (lf 8191327227616722354196) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 12214255623) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499305) (lf 1117019159478976596) (lf 1499305) (lf 1499305)) (node (lf 104576584816600607743361050) (lf 675616911664529420) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147447) (lf 1044923081459761178) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214813719) (lf 1080990363466727526) (lf 2214813719) (lf 2214813719)) (node (lf 125907571876035) (lf 792710506875322380) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510321745) (lf 675618011176157198) (lf 6510321745) (lf 6510321745)) (node (lf 3211529) (lf 8117540257918819696672) (lf 3211529) (lf 3211529))) (node (node (lf 819747502366670982) (lf 639022) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724082829) (lf 104460248924186) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642341) (lf 8191327224318187470862) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162439) (lf 8117504248913009967172) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 1144013269855010868) (lf 15637815465) (lf 15637815465)) (node (lf 52232104501263) (lf 1130507970812559392) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579047833768) (lf 990873288056193044) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918813498284261508) (lf 3219847) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959840787) (lf 117661435084876) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 1022425980218163268) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 7969714098252183502870) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893719) (lf 131950321729614) (lf 5972893719) (lf 5972893719)) (node (lf 137451705688234) (lf 9150666042126304673878) (lf 137451705688234) (lf 137451705688234)) (node (lf 123709890977997) (lf 7674566187574735667212) (lf 123709890977997) (lf 123709890977997)) (node (lf 8121131097) (lf 990896377800671258) (lf 8121131097) (lf 8121131097))) (node (node (lf 10551960982613844508694) (lf 17046757502) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1646665) (lf 1022421578547707918) (lf 1646665) (lf 1646665)) (node (lf 1013431976714698912) (lf 936826793187557390) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490079) (lf 882802288551755824) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155205) (lf 3211609) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 918834384776822838) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 1022424878559035428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1958059) (lf 7010510426915794632724) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 139647037456389) (lf 5435957263) (lf 5435957263)) (node (lf 12148170901) (lf 1008923970718318670) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 990910671921840216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 990874387568099350) (lf 2056437) (lf 2056437))) (node (node (lf 483355) (lf 139647037456468) (lf 483355) (lf 483355)) (node (lf 69823216672815) (lf 126458870415456) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 855760899175579660) (lf 52232909938767) (lf 52232909938767)) (node (lf 2056411) (lf 747685503100567584) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 1116987273641623596) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 1022421578950361108) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076771388835266596) (lf 6125057700878335901710) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522863) (lf 936853181466918972) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335897) (lf 3424613) (lf 335897) (lf 335897)) (node (lf 1062944631225090188) (lf 136351656640566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 1022438072832983078) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 7231979442191768993812) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 1089582) (lf 14027202705) (lf 14027202705)) (node (lf 12819292311) (lf 1080981565829988436) (lf 12819292311) (lf 12819292311)) (node (lf 136904298930377) (lf 8117206980551277395980) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131093) (lf 8560289131788860375062) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093911061) (lf 15033475168) (lf 4093911061) (lf 4093911061)) (node (lf 14161584323) (lf 9372063008604333998182) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479638) (lf 8191345237617185357836) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8121098337) (lf 7969849211738563002400) (lf 8121098337) (lf 8121098337))) (node (node (lf 8412526037914533249156) (lf 1144013269854748718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504387) (lf 972859989528608790) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288167) (lf 1044913185855340558) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440955) (lf 1044957166320730172) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 9371954898024021098554) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995510293) (lf 138001997414460) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114734831) (lf 792716001010728982) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966248267908) (lf 981886982408585274) (lf 98966248267908) (lf 98966248267908)) (node (lf 1482905) (lf 16107044948) (lf 1482905) (lf 1482905)) (node (lf 9224371956933029675210) (lf 7010438364923710062604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798679) (lf 1044926379994693658) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214780943) (lf 15436144742) (lf 2214780943) (lf 2214780943)) (node (lf 1026932878448541828) (lf 1022431474018287628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510288929) (lf 675618013457858574) (lf 6510288929) (lf 6510288929)) (node (lf 3326217) (lf 8560289137286418513952) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981061849222) (lf 14630469678) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 124808529051674) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608659657) (lf 675621309711040532) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293511) (lf 8191345268403510935620) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 9371954894725486215220) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929432590) (lf 1022435873407041568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 811083) (lf 6493974571253223391252) (lf 811083) (lf 811083))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 12148170899) (lf 8855464088253328293964) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1022439174357893188) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 738672806287671318) (lf 974965) (lf 974965))) (node (node (lf 10268893333) (lf 638983) (lf 10268893333) (lf 10268893333)) (node (lf 4094124085) (lf 123159932829786) (lf 4094124085) (lf 4094124085)) (node (lf 14832845004) (lf 8560009903114404757516) (lf 14832845004) (lf 14832845004)) (node (lf 16712130793) (lf 990900775847247898) (lf 16712130793) (lf 16712130793))) (node (node (lf 1318945) (lf 1144008871808188460) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 1022435872199081998) (lf 7047028807) (lf 7047028807)) (node (lf 843875) (lf 1044913185855062030) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 990888681219260464) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 1008906378532257846) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353741) (lf 1022438072698765348) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056363) (lf 7674638249566820237332) (lf 2056363) (lf 2056363))) (node (node (lf 3288604689) (lf 1144008872278605868) (lf 3288604689) (lf 3288604689)) (node (lf 134702322458773) (lf 14630469710) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769431) (lf 1044959922616074328) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 8117423158830949711894) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 1035945571099918422) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 139653010145376) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 999876089398919180) (lf 6376087631) (lf 6376087631)) (node (lf 8523604031) (lf 7674638256163890004000) (lf 8523604031) (lf 8523604031))) (node (node (lf 55528357437477) (lf 123156845821996) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638077641) (lf 1022438071625023508) (lf 15638077641) (lf 15638077641)) (node (lf 134705543946405) (lf 7010510423617259749390) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309873) (lf 1044939574134423612) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (node (lf 34637904994319) (lf 1080966172667134010) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 1022421580829409328) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 8117450179329202356244) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 12080021509) (lf 12013707411) (lf 12013707411)) (node (lf 16577388695) (lf 15033172052) (lf 16577388695) (lf 16577388695)) (node (lf 1117015867454570648) (lf 6493920523659648335884) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7852433461) (lf 87964957016090) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241624097) (lf 1080989263955099748) (lf 6241624097) (lf 6241624097)) (node (lf 1613893) (lf 139654620758136) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 6124985643284297842702) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8117450185926272122912) (lf 3162371) (lf 3162371))) (node (node (lf 56628540153895) (lf 1080966172666970158) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140421) (lf 1022439171270885398) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394278) (lf 8191210130727875624974) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244349) (lf 7969930293024530235454) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1812062219) (lf 3359091) (lf 1812062219) (lf 1812062219)) (node (lf 11879686289) (lf 131953878499386) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400518164) (lf 138003473989692) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722499121) (lf 891795194289274902) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838921751) (lf 963882479503720524) (lf 5838921751) (lf 5838921751)) (node (lf 2039961) (lf 17046683732) (lf 2039961) (lf 2039961)) (node (lf 1126021967331868874) (lf 720652908340920332) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712130791) (lf 990888681219162138) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612431) (lf 16107217008) (lf 6375612431) (lf 6375612431)) (node (lf 56630687948871) (lf 1130525561656688652) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025212113) (lf 7674521152677973508110) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195157) (lf 792723698397610020) (lf 3195157) (lf 3195157))) (node (node (lf 7046766631) (lf 1144039658134208558) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 124809334456346) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915977) (lf 7231799298206673846292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391821) (lf 8191345269503022563398) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286739) (lf 3408207) (lf 8560289163674697580624) (lf 286739)) (node (lf 11879653543) (lf 17046683694) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 1022407286104293408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835899561) (lf 8191029990041315360788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3539315) (lf 13624270987) (lf 13624270987)) (node (lf 1080961228892078224) (lf 13690847308) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 1022431477373730878) (lf 52232641372183) (lf 52232641372183)) (node (lf 111225344864161882050265136) (lf 1044917583901573142) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 963853893275631750) (lf 13691314252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 8486529212276024311894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294605) (lf 972854491231764492) (lf 51133398294605) (lf 51133398294605)) (node (lf 17114783927) (lf 118753161871386) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228079631) (lf 16644087928) (lf 4228079631) (lf 4228079631)) (node (lf 127008023060679) (lf 137998238957582) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890961617) (lf 720654007852548110) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 8560081975002093977638) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 131953475846196) (lf 12550758563) (lf 12550758563)) (node (lf 44535523155985) (lf 1044959918857977888) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941731) (lf 7969714097152671875092) (lf 1941731) (lf 1941731))) (node (node (lf 79174434898054) (lf 3178881) (lf 79174434898054) (lf 79174434898054)) (node (lf 6863008549520194945170) (lf 126457528238156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976533143) (lf 1022439174492110918) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 7674638250666331865110) (lf 974899) (lf 974899))) (node (node (lf 1253525) (lf 126452897726548) (lf 1253525) (lf 1253525)) (node (lf 34638576148527) (lf 136354072559706) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338139) (lf 792710504258076684) (lf 6510338139) (lf 6510338139)) (node (lf 16712016089) (lf 1044949469739221018) (lf 16712016089) (lf 16712016089))) (node (node (lf 15100813465) (lf 9371765739143089799212) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 124804502077460) (lf 7047094345) (lf 7047094345)) (node (lf 1859747) (lf 7231844330904412749838) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 7969876242132420296752) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171591) (lf 3539291) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 9371954895824997842998) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898653896) (lf 124805710315558) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584194637) (lf 855765297222090772) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456911) (lf 117656670355502) (lf 11879456911) (lf 11879456911)) (node (lf 11437512784544503578646) (lf 15301640270) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103972048106303450790821912) (lf 5460875833932270125068) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056403) (lf 8191246163922941165590) (lf 2056403) (lf 2056403))) (node (node (lf 1812111373) (lf 1144031962157006934) (lf 1812111373) (lf 1812111373)) (node (lf 1564833) (lf 9372026978707803340900) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 7969876222341210996748) (lf 8523604047) (lf 8523604047)) (node (lf 1148555360443678910) (lf 936836688792485920) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414891845003001860) (lf 9371981911925203976236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107537483) (lf 1022405086409916438) (lf 6107537483) (lf 6107537483)) (node (lf 9003074083391570215076) (lf 7674638246268285353998) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408183) (lf 999907975236206652) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187973) (lf 3539303) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 8265105217603160948794) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 1130525564072607792) (lf 14698569875) (lf 14698569875)) (node (lf 8523735143) (lf 8117504222524730900500) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704458261) (lf 1080963975187660854) (lf 5704458261) (lf 5704458261)) (node (lf 1499317) (lf 15301640276) (lf 1499317) (lf 1499317)) (node (lf 104576584825608357357961290) (lf 8117234002149041668108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817079) (lf 972865486348091418) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164998020239933460) (lf 15301927012) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 97926681079912863791333380) (lf 1022405085738827788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338129) (lf 7969660050658608447502) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 8117504229121800667168) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 117653516173358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947084) (lf 124806381305882) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243941) (lf 8117504219226196017166) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260741) (lf 8560280146579838173246) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 1384613) (lf 102266661453876) (lf 1384613) (lf 1384613)) (node (lf 44535523106831) (lf 124805307662368) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063144) (lf 855765297221812244) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1117004865827668044) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1022438074443595838) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132506789224625) (lf 7231844335302459260950) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 119855827861582) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 8855473100950141190230) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321749) (lf 6493974566855176880140) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957162926262) (lf 882809985133166618) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6375530511) (lf 17046683653) (lf 6375530511) (lf 6375530511)) (node (lf 8486466154191170060422) (lf 1022408384407977998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 855761998686928910) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408159) (lf 7969849215037097885734) (lf 3408159) (lf 3408159)))) (node (node (node (lf 172037) (lf 3490135) (lf 172037) (lf 172037)) (node (lf 26941055131685) (lf 139650057355316) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 124805576097828) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958115) (lf 6125057704176870785044) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 3309953) (lf 1140973581) (lf 1140973581)) (node (lf 11363716796102272647188) (lf 139651667968076) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061571222) (lf 1022439175163199568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 891795194289553430) (lf 679987) (lf 679987))) (node (node (lf 1777817) (lf 1089620) (lf 1777817) (lf 1777817)) (node (lf 69823216705583) (lf 125359358771296) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 8117360102938608271372) (lf 69825498701903) (lf 69825498701903)) (node (lf 1007707) (lf 1044956066809085978) (lf 1007707) (lf 1007707))) (node (node (lf 2885984291) (lf 963864884029276204) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 792714904921833492) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076773038304280612) (lf 8117288046444081840142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 8560289146082511536176) (lf 3440943) (lf 3440943)))) (node (node (node (lf 204817) (lf 3514795) (lf 204817) (lf 204817)) (node (lf 1062946280693907620) (lf 126456051843126) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898621072) (lf 1022424878693253158) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7315497005) (lf 990873288056471572) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 126452897726510) (lf 14026940557) (lf 14026940557)) (node (lf 12282388647) (lf 16643981390) (lf 12282388647) (lf 12282388647)) (node (lf 123709622509721) (lf 639588116927201292) (lf 123709622509721) (lf 123709622509721)) (node (lf 9224480056518695862450) (lf 8191291199919214952470) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241345549) (lf 14630821978) (lf 6241345549) (lf 6241345549)) (node (lf 4765294659) (lf 131956831289446) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 8117504218126684389388) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523817073) (lf 1044923081459990560) (lf 8523817073) (lf 8523817073))) (node (node (lf 125906229502117) (lf 9372062976718496792620) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980291) (lf 1022424877619511318) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 936826793187835918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 999917870841004092) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253521) (lf 3457387) (lf 1253521) (lf 1253521)) (node (lf 26941189365777) (lf 119859250413626) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133264076869) (lf 107760394469436) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523735087) (lf 8191345242015231868948) (lf 8523735087) (lf 8523735087))) (node (node (lf 83572884127876) (lf 12214919222) (lf 83572884127876) (lf 83572884127876)) (node (lf 1499289) (lf 15435874388) (lf 1499289) (lf 1499289)) (node (lf 104576584825607806998102042) (lf 5903633720499123699724) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800679) (lf 792724797103849498) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214813711) (lf 1117019160485757030) (lf 2214813711) (lf 2214813711)) (node (lf 918844288368394372) (lf 1022413881831981068) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510321697) (lf 5903633721598635327502) (lf 6510321697) (lf 6510321697)) (node (lf 3227913) (lf 8191327234213792120864) (lf 3227913) (lf 3227913))) (node (node (lf 1035920284480454790) (lf 139646433083438) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 138001460477978) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738633) (lf 8191345238716696985614) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211591) (lf 8191291225207982391364) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 1908905) (lf 117659824472116) (lf 1908905) (lf 1908905)) (node (lf 100949364644900102929465414) (lf 1022424878290599968) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052578913616040) (lf 999880487445151764) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 119860458373196) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 1022431477776384068) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919390896) (lf 8117288050842128351254) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797333) (lf 131950455947342) (lf 2214797333) (lf 2214797333)) (node (lf 137451504287914) (lf 131955757547606) (lf 137451504287914) (lf 137451504287914)) (node (lf 123160135155916) (lf 7969714092754625363980) (lf 123160135155916) (lf 123160135155916)) (node (lf 8121032793) (lf 999903577189629978) (lf 8121032793) (lf 8121032793))) (node (node (lf 10551960982613844508686) (lf 94563234857004) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4899528773) (lf 1022424877082640398) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976446263456) (lf 972855590743392270) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522847) (lf 891809487940714544) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1220741) (lf 3227993) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 112162400469046) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553901350691461164236816) (lf 1022431475628900388) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859787) (lf 7969741118750436147220) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 11543085061) (lf 2214731789) (lf 2214731789)) (node (lf 12148056213) (lf 1080981565829988430) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 1022438076188426328) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 999881586957058070) (lf 2007267) (lf 2007267))) (node (node (lf 745499) (lf 981902375571374166) (lf 745499) (lf 745499)) (node (lf 8523341879) (lf 9371981940512506298464) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451415) (lf 936825693676208140) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056379) (lf 7010510433512864399392) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 11543412780) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1022424877485293588) (lf 14564270277) (lf 14564270277)) (node (lf 134705812644037) (lf 738668408241160206) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211569) (lf 972881979022753852) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598041) (lf 3457381) (lf 598041) (lf 598041)) (node (lf 1062946280693858444) (lf 139650191573046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1044959919260631078) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 7969849205141493235732) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 1105966) (lf 1204243) (lf 1204243)) (node (lf 16577454263) (lf 14362001492) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930329) (lf 8190993956846249820172) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131061) (lf 738678302235164698) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241394709) (lf 15033491552) (lf 6241394709) (lf 6241394709)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 139653010940122) (lf 5534689832924518449166) (lf 139653010940122) (lf 139653010940122)) (node (lf 1729451534196801632) (lf 8117423164328507850784) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 8412526040113556504708) (lf 981884780365135918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504331) (lf 1022435872735952918) (lf 14698504331) (lf 14698504331)) (node (lf 128108608413863) (lf 7674701296663068655630) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 7969876249829001691198) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646745) (lf 3457393) (lf 1646745) (lf 1646745)) (node (lf 11216124826914660876304) (lf 125356808634426) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726248130400632900) (lf 124808529051708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 82467398828054) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 12482723845) (lf 1237015) (lf 1237015)) (node (lf 2039989) (lf 1144046255204073556) (lf 2039989) (lf 2039989)) (node (lf 1126021967399051474) (lf 7674521151578461880332) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 7986798647) (lf 96761050169370) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128791) (lf 1144040758115811430) (lf 4228128791) (lf 4228128791)) (node (lf 1026932878649892996) (lf 1022435872064864268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510223393) (lf 7010438366023221690382) (lf 6510223393) (lf 6510223393)) (node (lf 3195149) (lf 747687702123823140) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 15033172014) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 118753900298266) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803303) (lf 5903633724897170210836) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 8117504250012521594950) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 125356405981236) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644899552838074382) (lf 1022438072430329888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811051) (lf 720657308266528788) (lf 811051) (lf 811051))) (node (node (lf 5301985295) (lf 3441023) (lf 5301985295) (lf 5301985295)) (node (lf 12550856883) (lf 9150611993433217990732) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 1044959921273897028) (lf 135804250415255) (lf 135804250415255)) (node (lf 958547) (lf 7010510428015306260502) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 1105998) (lf 10805780631) (lf 10805780631)) (node (lf 4094124077) (lf 9371954915616207143002) (lf 4094124077) (lf 4094124077)) (node (lf 15034196172) (lf 6493992581253686394892) (lf 15034196172) (lf 15034196172)) (node (lf 16712130777) (lf 999907975236206618) (lf 16712130777) (lf 16712130777))) (node (node (lf 270361) (lf 8855247897879028072492) (lf 270361) (lf 270361)) (node (lf 5436416069) (lf 1022438071222370318) (lf 5436416069) (lf 5436416069)) (node (lf 811075) (lf 6125039686479826386958) (lf 811075) (lf 811075)) (node (lf 3211559) (lf 999895880608219184) (lf 3211559) (lf 3211559)))) (node (node (node (lf 122887) (lf 3391835) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 12214501430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085556881) (lf 1022439172210409508) (lf 123709085556881) (lf 123709085556881)) (node (lf 1663147) (lf 7969786154746709934100) (lf 1663147) (lf 1663147))) (node (node (lf 5436088337) (lf 112159112134702) (lf 5436088337) (lf 5436088337)) (node (lf 1098977826827436180) (lf 1144034160575987790) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332425) (lf 1022439175968505948) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651))) (node (node (lf 2214813717) (lf 1080981567373705302) (lf 2214813717) (lf 2214813717)) (node (lf 17114325175) (lf 9150621013826612281444) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 1044912086343712780) (lf 8523604059) (lf 8523604059)) (node (lf 115457101795695841518534718) (lf 8117360113933724549152) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894308389) (lf 9371954890327439704108) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638143177) (lf 999880487781253140) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229124) (lf 7305658328797149446158) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 972885277557686332) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187975) (lf 3408231) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 12482887738) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 1022424879364341808) (lf 14698602707) (lf 14698602707)) (node (lf 7584211047) (lf 8191237155624174780436) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 12080685108) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1144037459110920276) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117012018962432152) (lf 666609714691473420) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114405) (lf 855771894291628058) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093812749) (lf 1117018060974129252) (lf 4093812749) (lf 4093812749)) (node (lf 55531042021443) (lf 1022395190134030348) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690051153) (lf 666610814203101198) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195139) (lf 8191237162221244547104) (lf 3195139) (lf 3195139))) (node (node (lf 30239724199971) (lf 1116994970222805038) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388872717) (lf 1044959918186889238) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 8560145012202737745934) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 8191291221909447508030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3391859) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 9372026955618059157562) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 124809468690492) (lf 1761367) (lf 1761367)) (node (lf 7584161873) (lf 936831191234068502) (lf 7584161873) (lf 7584161873))) (node (node (lf 84023517546404981246148614) (lf 1035940073541779532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1116992775226982552) (lf 119861129461846) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 1810525) (lf 792710503452590092) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 999895880608120858) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858209) (lf 16107044871) (lf 6375858209) (lf 6375858209)) (node (lf 98530627489893313900199942) (lf 1044959917515800588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212065) (lf 7969669057857863204878) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277077) (lf 8560081973902582349860) (lf 3277077) (lf 3277077))) (node (node (lf 3288670245) (lf 15435874350) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629901) (lf 138003473989658) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803301) (lf 7305586274501646270484) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440973) (lf 8117540284307098763344) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548899) (lf 3440975) (lf 8191345279398627213400) (lf 548899)) (node (lf 1384615) (lf 100067638165556) (lf 1384615) (lf 1384615)) (node (lf 8707854107422429315212) (lf 1130493677161185312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 720657306387431444) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 909820592747806859) (lf 3252619) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1466419) (lf 963882476215369804) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 972881979761164350) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074417) (lf 6493974572352735019030) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7896026202252887867526) (lf 1144026464464650316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 8855464093750886432854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 990868890009681932) (lf 6241869909) (lf 6241869909)) (node (lf 16577781975) (lf 120952453562394) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375563279) (lf 16643981319) (lf 6375563279) (lf 6375563279)) (node (lf 127008023044291) (lf 1022405085873045518) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961569) (lf 747675606019424270) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326231) (lf 855775192826740774) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 9372026952319524274228) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 1022408385884373028) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056429) (lf 8117288049742616723476) (lf 2056429) (lf 2056429))) (node (node (lf 9664848006) (lf 3211649) (lf 9664848006) (lf 9664848006)) (node (lf 1482805) (lf 9150666036628746534988) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 1044959921408114758) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007699) (lf 8191147084731138834454) (lf 1007699) (lf 1007699))) (node (node (lf 14563877013) (lf 131950455947348) (lf 14563877013) (lf 14563877013)) (node (lf 4228341815) (lf 139652607492186) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001999) (lf 7010555458514021908492) (lf 53332690001999) (lf 53332690001999)) (node (lf 1121531563521933528) (lf 990910671452045338) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813457) (lf 8855274919476792344620) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 1022405086275698708) (lf 7047159881) (lf 7047159881)) (node (lf 1876069) (lf 7305631307199385174030) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 8117504237917893689392) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 125356540198966) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229187940496) (lf 137999849848870) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584194605) (lf 882786895388966932) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940559) (lf 117656804573230) (lf 14026940559) (lf 14026940559)) (node (lf 11437512784544503480342) (lf 15435874382) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103972048137830297584074776) (lf 639588114645499916) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 8560181045397803286550) (lf 1859795) (lf 1859795))) (node (node (lf 4093861909) (lf 1035947770123173978) (lf 4093861909) (lf 4093861909)) (node (lf 12819243169) (lf 136354743648356) (lf 12819243169) (lf 12819243169)) (node (lf 123710025195735) (lf 8191237151226128269324) (lf 123710025195735) (lf 123710025195735)) (node (lf 1148555360443547838) (lf 972865486348320800) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229436579) (lf 131952938975276) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214723) (lf 1022407285433204758) (lf 5302214723) (lf 5302214723)) (node (lf 1892455) (lf 8191147080333092323342) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 972891874627551292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3359083) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 117660227125306) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 981902380672499858) (lf 1044959919931719728) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449927759) (lf 8191291198819703324692) (lf 7449927759) (lf 7449927759))) (node (node (lf 5704687637) (lf 12214255621) (lf 5704687637) (lf 5704687637)) (node (lf 12282405017) (lf 1144039658134208596) (lf 12282405017) (lf 12282405017)) (node (lf 104576584825608357357961242) (lf 8191020978444014092300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 990879885126008858) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478164998020239933452) (lf 1144039658604183652) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 97926681115941660810297348) (lf 1022407284762116108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338081) (lf 8117234003248553295886) (lf 6510338081) (lf 6510338081)) (node (lf 3383707) (lf 8191291205416773091360) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952419553286) (lf 123151745400878) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939107644646129676) (lf 15234203674) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500755045) (lf 8191291195521168441358) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293509) (lf 8117459212916736180292) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 12080234548) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784527) (lf 137999447195680) (lf 52232238784527) (lf 52232238784527)) (node (lf 8855486620552901755048) (lf 936830091722440724) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552835723) (lf 3473785) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691405347) (lf 13690896460) (lf 3691405347) (lf 3691405347)) (node (lf 122610110882003) (lf 1130525565012131902) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919587536) (lf 7305631311597431685142) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1677910037) (lf 123154362794062) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078634) (lf 9150621006130030886998) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321741) (lf 720652910220017676) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 936853181466918938) (lf 2039929) (lf 2039929))) (node (node (lf 6375858199) (lf 17046741118) (lf 6375858199) (lf 6375858199)) (node (lf 1035945575462789254) (lf 1022413881966198798) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8302034753247350751392) (lf 882783596853805070) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440927) (lf 8560145025396877279270) (lf 3440927) (lf 3440927)))) (node (node (node (lf 303109) (lf 3539287) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 8264979114614571089974) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 137999715631140) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056431) (lf 7010501419716539875348) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 1105925) (lf 2214731791) (lf 2214731791)) (node (lf 11363716799950764670996) (lf 119852807913550) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076770979996205891734) (lf 1130525566220091472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 936831191234347030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 221203) (lf 1106004) (lf 221203) (lf 221203)) (node (lf 8523341883) (lf 9371972933313251541088) (lf 8523341883) (lf 8523341883)) (node (lf 6510338127) (lf 8191147079233580695564) (lf 6510338127) (lf 6510338127)) (node (lf 1007675) (lf 1044957166320730138) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 1035922479140945964) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 1022413882368851988) (lf 14564270279) (lf 14564270279)) (node (lf 107598382910851810972958756) (lf 8191075022739054264334) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3457327) (lf 882809985133166652) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335889) (lf 3375461) (lf 335889) (lf 335889)) (node (lf 8707655931444491223180) (lf 131953610063926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8855446076609772716176) (lf 1022425978204897318) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177957) (lf 999880487445430292) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 131950455947310) (lf 11879587985) (lf 11879587985)) (node (lf 12282388631) (lf 17046683726) (lf 12282388631) (lf 12282388631)) (node (lf 136903762043081) (lf 7010402336126691033100) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 8560226081394077073430) (lf 2007157) (lf 2007157))) (node (node (lf 6241624091) (lf 14630838362) (lf 6241624091) (lf 6241624091)) (node (lf 13356277955) (lf 9372026979807314968678) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 8191291194421656813580) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8523817057) (lf 7231979448788838760480) (lf 8523817057) (lf 8523817057))) (node (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698520779) (lf 1022425977131155478) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563297027211302) (lf 990869989521588238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359035) (lf 999920069864292412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384593) (lf 3506539) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 9371927876426256826426) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076821) (lf 138001863180348) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449731119) (lf 8560280123490093989908) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 1144014369836744758) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2039991) (lf 1144040757645852756) (lf 2039991) (lf 2039991)) (node (lf 122610379350227) (lf 6493929530858903093260) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800663) (lf 91263491948570) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228128795) (lf 15435874309) (lf 4228128795) (lf 4228128795)) (node (lf 8412634141899923931268) (lf 124803965485068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288977) (lf 6124994650483552600078) (lf 6510288977) (lf 6510288977)) (node (lf 3260681) (lf 8191345248612301635616) (lf 3260681) (lf 3260681))) (node (node (lf 8486322021408760414342) (lf 688174) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121509793849485) (lf 124807723647002) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404901) (lf 8560280120191559106574) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227975) (lf 8560226106682844512324) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 119858847760436) (lf 1400875) (lf 1400875)) (node (lf 100949364581849158054887438) (lf 1022425977802244128) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 909411) (lf 1044916484389945364) (lf 909411) (lf 909411))) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840499) (lf 123158993305676) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1022435875822960708) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367650955440) (lf 8191075027137100775446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972893717) (lf 638981) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078634) (lf 136353804124246) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15034196186) (lf 8117288045344570212364) (lf 15034196186) (lf 15034196186)) (node (lf 13872496543863466164312) (lf 1044939574134423578) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613844475918) (lf 1080958476085477420) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 5436416071) (lf 1022425976594284558) (lf 5436416071) (lf 5436416071)) (node (lf 1013430876934635680) (lf 990869989521309710) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195173) (lf 936845484885508144) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3277145) (lf 1351813) (lf 1351813)) (node (lf 59927477755949) (lf 1008906378532208694) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085556937) (lf 1022435873675477028) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859755) (lf 792714902304587796) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 11543814188) (lf 3288473613) (lf 3288473613)) (node (lf 16443154597) (lf 14362001486) (lf 16443154597) (lf 16443154597)) (node (lf 53332287348821) (lf 1022439175700070488) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007251) (lf 7674701301061115166742) (lf 2007251) (lf 2007251))) (node (node (lf 3959644171) (lf 1008923973335646294) (lf 3959644171) (lf 3959644171)) (node (lf 8523341871) (lf 131956428636256) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 972854491232043020) (lf 6376087639) (lf 6376087639)) (node (lf 2089087) (lf 8191102054232423186464) (lf 2089087) (lf 2089087))) (node (node (lf 55528357404707) (lf 117659287601196) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638012101) (lf 972858890016981012) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644005) (lf 7674584203072756809742) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244337) (lf 990896377800671292) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598057) (lf 3506533) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 112162668904506) (lf 34637904994343) (lf 34637904994343)) (node (lf 5704933443) (lf 124806381404208) (lf 5704933443) (lf 5704933443)) (node (lf 15906676909) (lf 8117423157731438084116) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 139646903238702) (lf 1543675923) (lf 1543675923)) (node (lf 12282290327) (lf 14630469716) (lf 12282290327) (lf 12282290327)) (node (lf 1117015867454570696) (lf 666609712409772044) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564565) (lf 747685501624123418) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093911053) (lf 1035953267547095140) (lf 4093911053) (lf 4093911053)) (node (lf 14161600707) (lf 136355548954736) (lf 14161600707) (lf 14161600707)) (node (lf 139653010940118) (lf 666610811921399822) (lf 139653010940118) (lf 139653010940118)) (node (lf 211114689167456) (lf 8191210140623480274976) (lf 211114689167456) (lf 211114689167456))) (node (node (lf 8412526040113757855876) (lf 1008906378532012078) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679437) (lf 1022438071759241238) (lf 1679437) (lf 1679437)) (node (lf 135805189808295) (lf 7969849201842958352398) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506491) (lf 8117450202418946539582) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646761) (lf 3482023) (lf 1646761) (lf 1646761)) (node (lf 11879686313) (lf 9371972912422530613306) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 124809065988156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139654084813030) (lf 855766396733440022) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 3691192343) (lf 12483338298) (lf 3691192343) (lf 3691192343)) (node (lf 16711590057) (lf 16643981396) (lf 16711590057) (lf 16711590057)) (node (lf 1126021967399051466) (lf 8117243009348296425484) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 7986667575) (lf 855780690384781338) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612439) (lf 1144040758250029158) (lf 6375612439) (lf 6375612439)) (node (lf 1630279) (lf 1022438071088152588) (lf 1630279) (lf 1630279)) (node (lf 106389051217826615441096736) (lf 7231799294908138962958) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3162383) (lf 7231871364596804927524) (lf 3162383) (lf 3162383))) (node (node (lf 2751782949) (lf 1144037459110920238) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 124809065988122) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404873) (lf 675621311992741908) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375433) (lf 8117540278809540624454) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 9371972909123995729972) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 1130524463487221792) (lf 1712209) (lf 1712209)) (node (lf 614443) (lf 7010483405318030360596) (lf 614443) (lf 614443))) (node (node (lf 81605370723237347941498886) (lf 3473791) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282388627) (lf 125358016593996) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 1022431477910601798) (lf 122609976631495) (lf 122609976631495)) (node (lf 958515) (lf 8191102048734865047574) (lf 958515) (lf 958515))) (node (node (lf 1253527) (lf 139647037456462) (lf 1253527) (lf 1253527)) (node (lf 4094074925) (lf 125358956118106) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 738667308729532428) (lf 1826911) (lf 1826911)) (node (lf 136905641238745) (lf 972891874627551258) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270353) (lf 98967589650476) (lf 270353) (lf 270353)) (node (lf 5973286981) (lf 1022439170734014478) (lf 5973286981) (lf 5973286981)) (node (lf 1876195) (lf 6493974567954688507918) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 1044931877553012784) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 117659958689846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178579089) (lf 1130525563267301412) (lf 132505178579089) (lf 132505178579089)) (node (lf 9224444023323630321834) (lf 8117360107336654782484) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436219409) (lf 8926117934) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1035951066443415630) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 1130525567025397852) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 8560145016600784257046) (lf 2023635) (lf 2023635))) (node (node (lf 2214813709) (lf 14362001413) (lf 2214813709) (lf 2214813709)) (node (lf 140200551866551) (lf 126459138850916) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 8117423153333391573004) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310257855) (lf 8191147090228696973344) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769540) (lf 1022439171136667668) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041039229092) (lf 7969741115451901263886) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424565) (lf 999906875724562492) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253511) (lf 3424615) (lf 1253511) (lf 1253511)) (node (lf 91276186993368266130636814) (lf 1008908577555513402) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134467) (lf 1022431476434206768) (lf 14430134467) (lf 14430134467)) (node (lf 8523751535) (lf 8117459186528457113620) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 12080701492) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1035953265466703956) (lf 105015642742935) (lf 105015642742935)) (node (lf 9150593986187843141784) (lf 7010429357724455305228) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114357) (lf 882793492458504218) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241296397) (lf 15301640197) (lf 6241296397) (lf 6241296397)) (node (lf 55531042054213) (lf 1022398488668962828) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338141) (lf 7010429358823966933006) (lf 6510338141) (lf 6510338141)) (node (lf 3416479) (lf 7969885240535582031904) (lf 3416479) (lf 3416479))) (node (node (lf 56628540203047) (lf 12482723886) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140365) (lf 124805307432986) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076843046387410583718) (lf 8191237152325639897102) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 8117540274411494113342) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833297) (lf 136351925076026) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 127558583386172) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584161841) (lf 972859988789903382) (lf 7584161841) (lf 7584161841))) (node (node (lf 118207768879251) (lf 1117004866834595916) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 8486511197877514797142) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 76969840689164) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130743) (lf 1044931877552914458) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127759) (lf 16107233392) (lf 1812127759) (lf 1812127759)) (node (lf 98531217785703672605851654) (lf 666610816820346894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025179345) (lf 8117243010447808053262) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326229) (lf 855774093315112996) (lf 3326229) (lf 3326229))) (node (node (lf 7046766629) (lf 16107044910) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 124809468690458) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388489) (lf 7674521155976508391444) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457357) (lf 8191327260602071187536) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 9371765743541136310324) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 1022408385615937568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803241) (lf 792714901499101204) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1026932871938080844) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1022435875420307518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507191877809) (lf 720658407778156566) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870386017198214) (lf 9060384846) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178124558541550600218) (lf 9150611998930776129622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 999876089398640652) (lf 6241869901) (lf 6241869901)) (node (lf 16577781943) (lf 122052099407898) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858203) (lf 16644104312) (lf 6375858203) (lf 6375858203)) (node (lf 963880284776317062) (lf 1130491476929937422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709890896033) (lf 792711602964217870) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 1044926379994873894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 837764100167843978) (lf 136351522422836) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192783) (lf 747687706351681572) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941707) (lf 8191075026037589147668) (lf 1941707) (lf 1941707))) (node (node (lf 9597698182) (lf 3244417) (lf 9597698182) (lf 9597698182)) (node (lf 33538661720085) (lf 131955086458956) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 1022435876628267088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 8560081966206000955414) (lf 811091) (lf 811091))) (node (node (lf 1319065) (lf 136348502523988) (lf 1319065) (lf 1319065)) (node (lf 69823216705591) (lf 8486529217773582450784) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 7231916387398939181068) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056315) (lf 999917870841004058) (lf 2056315) (lf 2056315))) (node (node (lf 123156108083344) (lf 102266124582956) (lf 123156108083344) (lf 123156108083344)) (node (lf 99135754527527676485877828) (lf 747678908648046612) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731139018789) (lf 7674566188674247294990) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 8191291214212866113584) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 9371972910223507357750) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080978823225868432) (lf 1022421580158320678) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7315693645) (lf 936830091722719252) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 125353251864622) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 1144040757645852750) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 5903597691702104670220) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859763) (lf 7969930271034297679894) (lf 1859763) (lf 1859763))) (node (node (lf 6241345557) (lf 1080983766396960858) (lf 6241345557) (lf 6241345557)) (node (lf 1450145) (lf 9372063007504822370404) (lf 1450145) (lf 1450145)) (node (lf 140202833862875) (lf 8117459182130410602508) (lf 140202833862875) (lf 140202833862875)) (node (lf 1148555359906676926) (lf 990879885126238240) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99517413531813) (lf 9372026947921477763116) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107553867) (lf 1022408384944848918) (lf 6107553867) (lf 6107553867)) (node (lf 57731273252903) (lf 8560081961807954444302) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473719) (lf 990906273405468732) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384581) (lf 3391851) (lf 1384581) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 8265123232001670463546) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 138001460478012) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449927727) (lf 8560226080294565445652) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840614172431630340) (lf 12214902838) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711606453) (lf 1080990361923141716) (lf 16711606453) (lf 16711606453)) (node (lf 104576584825608357357895706) (lf 8559955859918876213260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 999887084514967578) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998019837231116) (lf 1144039658738401380) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 97926681115943860034904068) (lf 1022408384273760268) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510321753) (lf 8191020979543525720078) (lf 6510321753) (lf 6510321753)) (node (lf 3178761) (lf 8560226086891635212320) (lf 3178761) (lf 3178761))) (node (node (lf 127005875314855) (lf 131948912164910) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114897932) (lf 16844816410) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642343) (lf 8560226076996030562318) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 7969930296323065118788) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 1450153) (lf 12080283700) (lf 1450153) (lf 1450153)) (node (lf 43435743043599) (lf 1022421579755667488) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150634525732254580904) (lf 972858889278275604) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 774698310208405636) (lf 3187075) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691405331) (lf 8486466156383682871372) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748119) (lf 1044959920871243838) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587504) (lf 7674566193072293806102) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797335) (lf 126452897726542) (lf 2214797335) (lf 2214797335)) (node (lf 137451705688242) (lf 126458199326806) (lf 137451705688242) (lf 137451705688242)) (node (lf 6241820749) (lf 7010483400919983849484) (lf 6241820749) (lf 6241820749)) (node (lf 8121147481) (lf 972881979022753818) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375858191) (lf 17046683655) (lf 6375858191) (lf 6375858191)) (node (lf 1035945575395639430) (lf 124804099702798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764448) (lf 891790796242763790) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473695) (lf 855780690384879664) (lf 3473695) (lf 3473695)))) (node (node (node (lf 565253) (lf 3178841) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 102266795671606) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901283135817486237712) (lf 1022421580024102948) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1958091) (lf 747678906030800916) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 1089543) (lf 3288473615) (lf 3288473615)) (node (lf 12148170917) (lf 688206) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061472918) (lf 1044959922079203408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023669) (lf 972859988790181910) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 139646903238740) (lf 221195) (lf 221195)) (node (lf 4228309039) (lf 8855473106447699329120) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 8560081960708442816524) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 6125057710773940551712) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 11543363628) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 124804502355988) (lf 15638012103) (lf 15638012103)) (node (lf 107598678058756990325784612) (lf 8560009904213916385294) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506479) (lf 891817184522125372) (lf 3506479) (lf 3506479)))) (node (node (node (lf 598033) (lf 3391845) (lf 598033) (lf 598033)) (node (lf 1062946280693907596) (lf 9372026953419035902006) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 1022435873809694758) (lf 1728595) (lf 1728595)) (node (lf 16175177933) (lf 1044916484390223892) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027071633) (lf 376837) (lf 14027071633) (lf 14027071633)) (node (lf 12819292327) (lf 981902372551442516) (lf 12819292327) (lf 12819292327)) (node (lf 136903762043033) (lf 7674485122781442850828) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131109) (lf 8191345243114743496726) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214764557) (lf 1144034161180262490) (lf 2214764557) (lf 2214764557)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 123160269373654) (lf 8560226075896518934540) (lf 123160269373654) (lf 123160269373654)) (node (lf 8523751521) (lf 7674701306558673305632) (lf 8523751521) (lf 8523751521))) (node (node (lf 8412490009117514285188) (lf 12080021550) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 1022431474689376278) (lf 13758980235) (lf 13758980235)) (node (lf 131407277777095) (lf 999877188910546958) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 1044956066809086012) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646737) (lf 3539307) (lf 1646737) (lf 1646737)) (node (lf 11215841098488869093392) (lf 123157785346106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 124807857881148) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 720658405899059222) (lf 16175194343) (lf 16175194343))) (node (node (lf 98966046916740) (lf 1144014369970962486) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482921) (lf 1117024657037197396) (lf 1482921) (lf 1482921)) (node (lf 122610379350219) (lf 675616913946230796) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800631) (lf 855775192826560538) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375612443) (lf 15436128358) (lf 6375612443) (lf 6375612443)) (node (lf 1026930679425286276) (lf 1022424876948422668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332287299617) (lf 6493929531958414721038) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 8560280130087163756576) (lf 3293449) (lf 3293449))) (node (node (lf 1035927981128999046) (lf 14362001454) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510062301381) (lf 124807857881114) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835916005) (lf 8560289127390813863950) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260743) (lf 8117540277710028996676) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 123157382692916) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 1022431475360464928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909355) (lf 6125039689778361270292) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 8486529206778466173004) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1022438074846249028) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085497268139327664) (lf 8560009908611962896406) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972959257) (lf 1089614) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 139652339056726) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160135155916) (lf 8191075021639542636556) (lf 123160135155916) (lf 123160135155916)) (node (lf 136905775456473) (lf 990899676335603738) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960982613441822734) (lf 11543101484) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 5973286983) (lf 1022431474152505358) (lf 5973286983) (lf 5973286983)) (node (lf 827491) (lf 999877188910268430) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 972874282441343024) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3342681) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 12214452278) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579145) (lf 1130522264732368932) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056395) (lf 7010555462912068419604) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 11543830572) (lf 5435957261) (lf 5435957261)) (node (lf 16443154581) (lf 1080983764853276750) (lf 16443154581) (lf 16443154581)) (node (lf 66526426882133) (lf 1130525566756962392) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 7969849206241004863510) (lf 2007219) (lf 2007219))) (node (node (lf 6107389979) (lf 1026938371845161046) (lf 6107389979) (lf 6107389979)) (node (lf 12819325111) (lf 136354475212896) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451407) (lf 990868890009960460) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523800639) (lf 792721499374354464) (lf 8523800639) (lf 8523800639))) (node (node (lf 29140078370853) (lf 119858310889516) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564335817) (lf 972858891627593748) (lf 14564335817) (lf 14564335817)) (node (lf 128108474179749) (lf 747675607495917582) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 999903577189630012) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760605869320014184452) (lf 3539301) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 102260219166778) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933395) (lf 138000520937520) (lf 5704933395) (lf 5704933395)) (node (lf 15906480301) (lf 8191210134026410508308) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 139647037456430) (lf 10134659219) (lf 10134659219)) (node (lf 16577388711) (lf 1080987063388209236) (lf 16577388711) (lf 16577388711)) (node (lf 1008925627905540248) (lf 5903624713299868942348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852564533) (lf 792721498568917018) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241394701) (lf 1035953267681312868) (lf 6241394701) (lf 6241394701)) (node (lf 8338874188302428700867) (lf 139654083887216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139652943790294) (lf 5903624714399380570126) (lf 139652943790294) (lf 139652943790294)) (node (lf 211114286514272) (lf 7969876233336327274528) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 1368103) (lf 12214255662) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 999881587292880918) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394310) (lf 8117423154432903200782) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 8191246185913173721150) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7379454317793767374980) (lf 3539313) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030833321) (lf 126456320278586) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726246480931749908) (lf 124809334456380) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 882787994900316182) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 12483354682) (lf 5838675991) (lf 5838675991)) (node (lf 2039977) (lf 1144050653250650196) (lf 2039977) (lf 2039977)) (node (lf 1126020867820241098) (lf 8191029985643268849676) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114800375) (lf 936845484885409818) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228128783) (lf 16107044869) (lf 4228128783) (lf 4228128783)) (node (lf 56630151028807) (lf 1022439170599796748) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025212121) (lf 7305586271203111387150) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178773) (lf 7305658340891777351716) (lf 3178773) (lf 3178773))) (node (node (lf 3288670247) (lf 15301640238) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 120952923586586) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404841) (lf 7010438369321756573716) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375437) (lf 8191327255104513048646) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 126455917625396) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412365) (lf 1022439171941974048) (lf 53331750412365) (lf 53331750412365)) (node (lf 109412288176133264657432618) (lf 7231844334202947633172) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 79174434898054) (lf 3506559) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550824099) (lf 8855473095452583051340) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 1022435875957178438) (lf 122609976631447) (lf 122609976631447)) (node (lf 974947) (lf 792716001816215574) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 117656804573268) (lf 14563877015) (lf 14563877015)) (node (lf 1423171021246464044) (lf 126458467762266) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690034767) (lf 747674507984289804) (lf 53332690034767) (lf 53332690034767)) (node (lf 16712114409) (lf 990906273405468698) (lf 16712114409) (lf 16712114409))) (node (node (lf 794657) (lf 819749695416352812) (lf 794657) (lf 794657)) (node (lf 7047028805) (lf 1130525561790906382) (lf 7047028805) (lf 7047028805)) (node (lf 1892579) (lf 720654009731645454) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 7305766433879904206896) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 119858981978166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353737) (lf 1044959919126413348) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941613) (lf 8191147083631627206676) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 9060335662) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 15033172046) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1044959922884509788) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023603) (lf 7305793441184017317910) (lf 2023603) (lf 2023603))) (node (node (lf 4093911067) (lf 14362386518) (lf 4093911067) (lf 4093911067)) (node (lf 139650796044470) (lf 9371981942711529554020) (lf 139650796044470) (lf 139650796044470)) (node (lf 6376054863) (lf 8191210129628363997196) (lf 6376054863) (lf 6376054863)) (node (lf 140203773386943) (lf 8560081971703559094304) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88253503491431971867082756) (lf 9371972904725949218860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 8707908163813707907236) (lf 792711603769704462) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506485) (lf 972886377069330492) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384583) (lf 3457383) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 1080966172667183162) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1022435874480783408) (lf 14430134419) (lf 14430134419)) (node (lf 7584211023) (lf 8191246162823429537812) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 1144013270325116980) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 1080989262411497556) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454455960) (lf 7674512144379207122956) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16443547829) (lf 891800691847462938) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241624085) (lf 15301910628) (lf 6241624085) (lf 6241624085)) (node (lf 55531042086981) (lf 1022399588180606988) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 7231790287708884205582) (lf 53332690018385) (lf 53332690018385)) (node (lf 3449251) (lf 8191246169420499304480) (lf 3449251) (lf 3449251))) (node (node (lf 88858040197222780681601030) (lf 112155421147182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458639373) (lf 137999446966298) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870067985174806694) (lf 8117459183229922230286) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 8191327250706466537534) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 139650460008506) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 138004279394364) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 990874387567820822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 13690830853) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638710399003) (lf 123159664394326) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555817037) (lf 855760899175301132) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783975) (lf 104457765879834) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228079639) (lf 1144046255808168048) (lf 4228079639) (lf 4228079639)) (node (lf 98531217821732469624815622) (lf 1022399588314824718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179297) (lf 8191029986742780477454) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 7969876235535350530084) (lf 3162391) (lf 3162391))) (node (node (lf 7046832169) (lf 1144046255204073518) (lf 7046832169) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 138003608223770) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388457) (lf 7969669061156398088212) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490125) (lf 8191345275000580702288) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p32837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1126398872f0e4e28fc5298a411466198c39d84ff0786112265bc28905162812631c9a7138226844e686ef0516198c39d82c3187b226c3e2c88b0f891536398872f0d861ae488f84ad0a9a30f46318cb718422de411885711371447e36186b90a3a12ac88d511d8dae21f6445887d0d591dd64478774a2371cc439791198a662c945668531162d3126622911705f23122880c6eb0cc612b4255851d06ea1cec85985c8989317cc880873305da0d0487f904f11ee25c446988eb06563122888d0eb0fa54406397899105f243fa844c6f1090a42642e4477391221dca299d0890a664402844cafb0a7a2ae282fc12918ff033403b4c6d8656275a622cc71222e1b0435c862d0e661a3c3469111041e0344636807720be012447b85d912e20bcc13d88dd188a0c5c45b4c6d8e6623d4179827b11b631b418b88b498db00d401b8c7f185a169c6364c4983ba3122638d1170d8218b435882f9211217ec347868d0b7616f410780d1006e01dc00a820f05e609ec0e64c4598fe31142e38c70a113445c3169089041e181c34751178d7218b435886050d1a444e1db8724a1130be488982f90c5a1a4c34785f3083a1cc439787270c721ccc5a48b1d14e6257c4b18b3d00ee0bcc33180cb088210f450d824f16562b0c54e89bd03aa14841e384ff0c96086418b8c2d211208c462b5115819e01da889c95f12c643fa888c6b90d6204ac392510f903211d2886c7950ed1442e80f87c28edb015c3b68834a21344243b54833886620cc884c8851021441e13e80768f2f22143cb496792ca259c03b51058a062b8a881c12b00ed440629b8ab4a1ff0a0413f8076a1fb0c1c3c684eaa1f707ec0df50e98e6213d4279862f21d1209e87384f70c7a118c2308221043a00921e7c2a1053e0f3a3c7c72b051604e481284e50f1b1f5c3ee884289131e3c20c856d0ae612240ca882711161e323c7c805100e222c43a88270f1e12242b88194a1f31cbc37f86730e85439637a90e4a1ef222c41350d3a1a61d0a224c44910cd43d64258808a1e704ac10790f181a201da877c7dd0fad43b63e390eb90ea217a849c61f21261f4a874c6bd0e91200644b8800a137166484d50e78c661b1427b50e581f20b1a871c3790b9143860a081531c15437e044835f07c90c56399829b066e0c5285ec3b500ed219e41d8867217942e639990090626403414f82a1217143763b68056a0131ccc31d8223044a402286dc8671126200a86cc459090d435e2e9860e8ecb1d943cf50d58c9e1a32869c6bf06194346435861ea19f19c43a050b78e661b2414f82a1216e13e2866c73309e61b2418a50c7a18e209a41cc8971071432e399822506254326037884980e6069a3b0c6710e8d13663b0884889ab12d424344af89aa01cc26c44a9895e1af425450c79116226a862c5990b99430e3808740a183081c10085bca17f167c2d181eaa17b138c353861ea1130f8c84487f70d4e21963b288650c3d1e963ff884b0f4921063b08840a177224c41d50b987a642de1e88024879f0f3c1e58024a16b112441d50b3a14a226a858c5a10b4600923fec8750ff942be3228421078202241f150ad8cae4182855c4530a06138a3d8c59d0caa41823aec5990c3e219c3ae87a910b6226413385cd08221cea3b1c7630f6142a62e590a78f564296445885ca147086c12f50a1842e09b412f509f8c621884125509d8c6218b41865015a02a187a84dc3790b99426642f88751051425e39d907d04bd425630f883f212721d4435509184f6092a847c21b05160c2a846c11f0201422e2288484a113138c843c3e3210b421441c4895912a421644b87f69f571a0433d8faaa1071ca439d907d04c9420643a87aca0ff1ca410d832b04ce1cec83ec7ad10ea227283dc0a7014a00640358102a0f3011c0f440e9806241c4074476d90e21db283bc34d071141d601a8201035a0742839c45b09e541c606d80d90d9541be14a830ca0db00cc36e80f0a0d716043495069891a124c36550678066048c03b5065835a073a831c3a907560ff2830c733043e18f2797c1f703f63cba82fc047040a01da250c3cd0c791276250849d0d9541761d5844aa0b701241d78076a0b30bec2f781d09ecf19f43408f66a0af023c04886570495023e018808e8f2b22443ca5051808e4142829c20120a541561a183471f1d414e02381ad03d941460f6800d00ed413e023820303dd1fa644787e8a09b10d403b504b8616065c824c7cf11261e2a823c3290136064a822c1bd063a1d7a821c2f705f201da820c7290dde0ccc39d503f877201da81ec87d11161f4281dc0d701dd40a6394832d2052408439d475f8a1e0d7c36a80890b2e16c4428875f0f421fec11f861d07c940e603584d6a06f1ffc30f876110d940d622d873109f20f441c45033912e1f32224c75d1131110e221806f0891401e80384f8a0631ccc10f8310847f192c11f501b8b2e1b5c324901aa05f0a5415d502d8b3a16ea815c731079a13da814c729065a04c418d8219060d409e1d98724a04b04e4185502381f20642810c899203f224c3e7423f811208fa80ec2890605406e0de85b0a0330ed430850178c3e226480ac89310cd404e3958139060d404644b8894a01f1d8444f500d89ee1b24189500b81120592804c4f7200f118423180248c1714941e083790825182630480750c15) (ReplayFast.packedGroup 6 0xdc1b8436f806e0dba1b9c03706e50c36399830c861f1ccc18743118e660c42189c733062516fe2ce85be8b8716742e1515180864542896c03522591c9e3268726a1cf1cc487350bf808e42fa86dd0db0c3d1d663ac8006a2ab02f48aa47ad8f5a099a8aac39522110d561c585a106aa1b2a8a9cceb1be6050c737500f8c6a089411186cb08bb117422f80249f8b3f147a1856d1e893f162b985711f89021631a8633010a42c2404c7290cd2105c39d900f10114546062914ca29f1acc35d8724a29b020c050514b8e561cb453551498cd6150c04d904120fa099a8a3c5430a822ad28a2c6db0bf61c9211dc649037a08ea8a1c52f228314ec58c513f8e561ca4592513d809212a289dc6670dd61cea89cc5a30c6a074412650278b2e166459e452b8782107c20b4527a04e14ac2938ab4a04f2afc29e8afe8b771b6c81385baa26f19ac33189faa26b165463fc4d118fd44968928a8d0a0a2a4a899c13b029e3412898c4cf095944be897815302ae3392897ce6b029e3542896c05f002a0742895ce651ace102c72f4e8b9b463a2c0be8edca253365c6b3814319a5449e7728e9302fa36aa892c50f0a0e2b523e6c5990cce1bcc0ee85ca8ecb1d943e65123a14e097a890c1bd03ba3dca7bbc59f1eed447e37b80a2a23721ec70447a390ea1e8a854c031006e10e4203505182862f7281eced71c32050c685501d843640727bbc5f30df236c27bacf7503ae09a412f4f758be619bc3474e2b867a028a613cc271f71201e43a8806984f169c7d6487b88d234340a18ed888d304ec0a78cfc881f03e449f409f813e17cc4b785e1006e1c9c4af859700660164006803500ce23440f58667081e0bb447386f303ba309c7ba8e2b0b96216c449887b05e617cc4b788e70de600dc393895f0b2e236c36b82870d5a11a44954ebf85461b2a638c72d04360c8c181486b8b12069a207c40f006e1c9c4af8031006a06f445a886784f6094a42fc6310d251eb684087d28ebb40f435645cd8cce1bcc0ee90a904c9027e01a809f0b9a167c4b78059001a019c46881eb184a077443545cd813e18ac34780370e4e257c2e6827b116917360de840f85e6236a0f4c1f518a5028e3388742813f21ac3ae86af00b2003403382bd013e2544051896f03d236c2051c2bd12561abc01b872712be01940058059001e01a422485c50146263486786710a921a340808917071224fc21c80f906f224041af8ebe81471b7446d80370e4e257c031806700ca0af403485c520a2002402c800f006a23442e6868f04f622d448b83890146103a2e6c8d100c6019c03282bd00d2171482880310012016400780350c62245c1c480a3081e22d413d824c881f085c32481bd081d027e15e875d0dba236c35780370e4e257c2cb806300120164006803500ce112446881e91b6225bc0ee86f30cce027c1978f77131a1ca4297873b113a21d43d6885f18e217344338375116a085c32481bd081e245a7bbc0350ce21a3c3a1827b067222d447a8317037a3dca6d8c66f0bb11d76224875d131a1bdc338868f06821d0a3aec75d122d31c6331826904f6234445a833103ba085c12f475d8eba14ac29e8951127e311637d84c90e491d763ae827b10cd1d7601b872712be01640068067116a1d744b786f90cde176417681e88ebb1924004805900c6028c468800d00ce17140f5875d10d70bb4473475d80d2003c02c85c507121bac10b86690e5200c401a833103ba103c84b822f0462347a207c6eb0cd21ca419881dd1b623ddc207875c8e4f16743934867806200d4129485d90ba222c40247278db617ec2dd4449889200c401a8037188a17cc2f08c710e621cbc39386390c6e1ccc88d841d0d1609344358439080a13ec2cb894b131a23d44b788b512a2245c10c86eb0cc6192429083c710ce224c401885b1132105c2e5873b04b62342435c5f30b2e1cc439787270e662404323894b131a23d44b788b507860864331861f10d621d441f8917125614dc855485390ea214a88dc449006200dc62285f318e21cc439787270c6e18b439986930802165c4a5898d11ea25bc48086eb0cc609ec32383c3116a234410c832b0c3e21ac43a889d0e7614dc48b476b910a1dac02b51098862442402b510d80ae44340df5117823a01da3bfc88f0efd31fe269807698db049c63f4c63912621ec3564c49890224223bcc8910ef130de2418411121130b66168c37152a140c56c4c3789fa13fc5464c2d96322a4c2848ad48f9f026c566454d888201da224c44905da1cbc399854d0f9e29fc602c33113b91f3e19386b98646280a2a6c72f0e6628bc6368a5288933114391862d18921a4c2f986070bc231c42d291170c720bcc17c82ed08921534821801503a2092a2a6c62d0d2618e4065824e889316940ea854d00ee033c224454d8e6623dc45b8c0511b911262d281d50b2e1cbc39386c30d7201dc0658441087a15341c68c2d089203cc61b87cf1456440450f4c37938244044e64c2d8e621cbc61687cf136e273429b89ae8f9f30143e74c2d8e621cbc5158a150a6e28322a6c6c30d72153407984490a3a129c88d44498e5e1c9c3998c630c921f3c6028a2b143e1bac2244c05862e06f461647cf8e66282c53781bd186e15c46024449996e0864397872708920b0c3e187cb11261f743e788a106060c5c51586630e75)) (q (ReplayFast.packedGroup 6 0x41028f4c51509f629342a48b2116262b2407c86f508b20f1c271883d0f8a43dc245837506f22d2c37f90f90ce6177c190833903ae29e414582c6a3cf03e4243c4b7090d479625b8472a3c71bd43748b10a3c318c483751df81f20de424551dd823204028edc295062547663a68b54a3af072c2de51d58de607743e690eda1da0b028e9c5990de621f28e8c295061d473e1928a7aa11319b484451cd844a0c428e5c2692393026c3368262a38f05a40b68eb6a38b0a2c87251c3813619b429551c1a2ee121a26ac45109a946fe31d824ea37b0f1c04d866d082d46ee1458304a373047c08349d9865e0c944ec51b7818e10028daca23063229e28d9c45904361e3a8d8c20503dd46be0368071034d46b635786b7213a1d0a8d5ca23063a27128d4c127034e01b417d51a782620c128d2c11b0201468e0e591a18caa170a8cfc33923254676329836ea33708641835199843e0c328cbc2950d95465604080a6a327087c837519180fa023a8c7c12700ed44e61e69138a31b141c27345ef8df217ba8c5c78702c9462637f86730e81431e8638486a30f1f74408518590a616a2409c35f0c8e1b542288473103e206442988130b5212142f0918386ea175a2f7c5ef22f9460642084e4a2fb175c2ee8621218245f28bfc1af039945f683c81ad0b7945ee1a68386a2f3191c25a86d508a214241af847307c21ff440f5177905621b28bac20720f10ac683882b101d91f6e1b087db00ad45ce1d683af0e4916ee30085baa1fb0d7c87e5167a176459a8b8c11d020145be0108388a2db084c306516b878e116442d8861217643d441584eb083605f42455169890a1ee687b883c8ed31ee43b451678266139a8b2c32d0fae45728b1d07101d945863b487b904e1457e2f290d18c8e434287ec50321fa213a8aac6f70e81402e0cf900a8c17107c3055149818a029289dc807107d44e628884f0a2670844306513188a644061e384e284eb09e413a8076a1fb11cc87dc81d1079438e3b487b904e5434e2a2845b09e143461af85a8a15703340d350a184360c2a84bc2110c21423e06180a4a113085c43943c9879202643ac875a909f0f0c42744898a5a1222841c729220141fe0209154904f1cc4413507b8e5a43f282cc729212d415e1059058a0971cb482550358b3a44e2812c59921111e3e192878e81d30484074501d8cd6420a803c731200d403601890569c570cbc8a445bb8b3a16ea2e6c5990b9922ae37890e2912f1cbc86948938cd641fa448c0492069223e399900c8ebf192c3af488b8e5a4092305c6650c152226394913a910b1cbc715488382a644ca234c15108d12206396901c90cf1944433487f8df644c243cc02d21f521d633090a090e3011483d48598646423a427c72b215503c601880f0860f1cb418345a98b2e16a22e4c5990b91070601681c0838700b40e141bf805a06fa1b1c02f06c50d86017836086cb00bc1b2408b8052022a07dc03d01f5039e01580e6813b00ec04e41e1807e07820f1c03f03c5077e01f81de86cf00bc1b341e5807e07921bec04106f90dfe020837e86f701041bd438180820e022e5c5990b951fe644987f89037224c40d484b9126213a3fac8970fe9208e44b88589027225c41147e390e21f8a3dbc8710f6d1fbe43888128fdb21c43f74783910a1e0a3eec8850fd91f2e3ee87ca8f831f743e047a78fba1e9a3c9c7dd0f251e263ee87889057212c4154821909620823ffc84b0ffd1e4642587908f0f212c3c3487390ea4342428c87510e5211644588888f7b222c3de481d911620723f3c88b10a11f6e3ed87e6906f1f6c41b48178fb6205a3f9c7db0fe51ee642287b88f3b21143ce4799908a1e62437c8451155001e44880068fc322443f04759911e1d62356c8830d5921b644086ac90d321fc35647f590f21ab230fc86f0c3d1dc6436861e8edf21a430f43a78fea0e9a02bc77100ad1da63b780568ecf1da402b475b8ece015a003c75b000d1f5e3eb87dd11421cea8aec53b065a04e418286ab0e520c1c30e86a30c2e1cec8adc8991077224c41d84ea86071cb4181430b8e5a0c2a182c72d06090c2639683088e771ca439d44e78e56139a275c72b09d5138e39584e289cb1cac27244e98e5613a22d5c5970b5516be2cb85ae8b5b165c2d645b18b2e16c2822c64b20894536021914ca11b0114846511f8e5e447a051c72f014536c62cf8db0a153193c85447618e5e1d82867c72f219d430e39790c2a2b3080483c50c18b3a430283bc04920ed41ce3989072a0df1ccc8375065840241920f5c04703d507b602381ec83e3011c0f8438b80920e2a1c7c049071d0e260248388870f01241c3438d80920e323a2c72f0e891d0e39787428e8f1cbc3a347418e5e1d023a4c72f0e9107be02381ee839f00d40e744f58e6213d2279c73109e513e639884f889e31cc427844f78e6213da049c03101250246018809086af16841ab40ef806603ba075c03301d5029e02180a68bbf167c2ef503b806640ea081c045020504160228104821301140844107808a041a052c0430149028602180a0812b00c404a40ed806603b2080c0450201455e01980f08b7b16742de45c18b3a17022eec59f0bb9176e2cf85da8bb3167c2ec45d78b3e175a0e6c0350399075601a81d483a300d40e841d3806a074a1b6c03706d90dae01b836a86e3) (ReplayFast.packedGroup 6 0x2f62988c20303d541fe205907ea61f210c8778304a61b0f1c27351d78dbe475a86bc3af21ad1db63b684c0a617461c21647ed8fda20d2984c6552059435e10390d6a60f0d341b7530589820d94981c7e3106917562ea81eca603174c2ea8724a5ff06b40e652fd8192023a68fc25b1f0133be68f82bf19dd45f635f86b7205a0d348be52fb853e088c18652f98bbe45d42eb52f78b86083481652a58cae094274ccf7d1ee60afc74c46cf8d9e4a9297ac6f725ad4bce06780d1069146de06791b68d13193c21e80c708051a1e34486870c794bc61e6851109e942de36490b6a5df18ec1118225200d4bb622c84eaa5d7164c0d290430c0a4ba61a38694a5cf040425452e58cde17cc34652e3a40221ca970c67125ad4b7e19c90f88d2f43fc34ac6970c421a5296ec64f08721a32455c59911554b6e08d8102a5b31b24276900906194b5e19c8742a5ab1c043a252d3803e41e2968c11d020d4b3e2a391eea59b0ce43a250b789f20f4c85b52cb88b6129a964c655049d4b1e2a29072a58b151489c52c38e0a175a960c5ed0cde1a3295fc67121854af63898472a57721943cf52b98a92462295bc853107d4ad63ff8854a567151c3a052b1876a0dca957c2870fe94ab634e86990f8a0b0a955c37920494aa614986caa0470ccc81152a78396195412552a58bd216a28ebc65523ad481e3999206a5471f340ee88630f960b1a94fd29f023e040c846848f05b64a72950c607013e01da94fc0dd01be4a72435c0cf10d54a7638e87170d9503f600f801901fa117294dc25b03bd4a66082929781be0374365529581820282949c46f01aa039a948c6210c5e1002203c4070c4e0ffa947c3fb07da18f2946c29f04460c4a945c12101d507862e381e0a513047410282d505f54a1e314863b080506ee0dd8364a50b193430752838b061a4a3f9c6df0b851e163f98784a50311bc1a5836093c714b44f1527f8196112a4f1c52913c50e361d7838ca4fb18843178402a4f704a426e52798bc62c3293bc7230c2149d63818744a4e7189c31d824aa4e30fa41fa863ca4df045406a848101f549b61f880cb003a0242935d0eb10d149a606280a0a4cf06bc0e842b9841a007c83882b924cb16d40e852639c3a056c7a042cd85b20b3436552618b6e0dba92fc4a3070d49762d9836ea4b701ec05f80a0a4b301f40658090a4af08240e850bd806e42f292ac5b706e5494e22d84aaa4a311642288ad4a49f02bc0568f38a49b02ec0588d9ca4970e846575249993e313c2e38cb8a48f0b44083445d88ba12aa422c845113549160d481bea487090c0e75241977e0a9c61f523f8652086c8239049060d478e37d91e2a47b0774715523586ea122a8f1c733052a1b7418986350d954766092915694b3226c91849e78252135c03781a689ab296491484d50a8a279a6d9c40b0915279e5ab8ac916262bc49138a4d13fa0ccc8f580f90136226c44f87bd21ee1e448f18195032e04fc09d82f314461b6414382a889b30a8418944d5a476136459a8b130dda489c52689fd2462226c87b80f909aa2bc226cc4d9033e2cd226ccb352476476491d8a5909da13bc91486fb244e29344f3889f0f222274403833309f6146c56489fd15e219a404d819501e636cc91e84d89b6725f44bc86fb0e660c4c86591f9043e088c05386dd0db627148d58a231682074c6d944d992fa25e4363829505420a7c51186d901ca48d48d5865720c2136433a523d896615b425683750831136632b889f09b2226c40e857508f210741ac8401011a00941c28356a47748a45ab5239818e025291bc11b020d36ce0de8db2a46b03940778d5b1c3648ce06080a494b329645905231866a48be335873aa45b05f46d0522b81ca0aa28f8c4b508a2135436c80e523e148a619c9222a44f0a6c19b830ea3c7478c5788b1316aa489622891e6a4470c3c18886bf0c621d0a19ec29b067a0c3a910c647241111de072847695a3488456884bd1621488625c84b515dd487e14382c2a43b085c8e450138436404a90dc1b30559486603580eaa4270c648ae50598cd64162900c215062547de0de86d70b55297e143887c94b3296452f51678c3a0c2a52fc4fb0266480252cca5909c247dc52f8b57066a27f252fc841113e2d5c56486690e761b8c1768b5494b3296415e84e122cd2966526870306761d0c32c90f9242613ec52c883f10861e4c8778a5f14f1485e372887c94bf201c840872b12f625dc4fe8b4b15920ca410d8599078e026c52f901310e608d413152158652086c4454a5f8652086c09c83c70cda026c8de9047083647240cb826701760e540fb8273021e1da252cd2010272297c8988a58a427293419e87030e8618c4526921185360c32907c4e10a294836099920b88a61392904c35f0b61481e14a900f20dd48161ba84aca4070f1c336841aa3ef47dc5268b2114f204e439584fb13fa21643ea88412403139c1e38ac8a3ef29348b3909d16ae2c8409984fb23ee2bc284ec339213947fe0ee90e48d5b1f2c35651fd81360f04133861f8ec6187a8fdc81b113147e68078312a3ef114c2728841113e279a84ec7450e8e1afc84e51f58dbe40b28f9c6db0bdd47c623a881b104947be37b8744a3db01ec01251e9867247843a35167964247a427d8a4d16ae2b248f583c722ce22624f3d04123d619ac4f351eb8cd2))) (q (q (ReplayFast.packedGroup 6 0x435e010847b070d175686b85d51c6a4f0c79b93a520a9175614e81f3003e315462b812320e20bec9ca85d51f014f0e16593a31d3d435e14e82cb03e61ad435b90d705f6048c07053bda0f23e029d1c14f2746348a86bc6b50d5e315462b82af0dbe3de40fa81fd1f02435c7ce53b9875e0e22167c05503e60d2c1bd837f06c2171420f860f07723e5214ec29d1ef207d416741bb80aa0144949846f03754ede7c882d7876a0dba14ec2bd05963a7c02880d300420a7438382d70e123e040fc8f9d05ca3e5c9db8f93090203ec3c087790fc24ee415282b31c6a4a4c9308f90a77301540f9801f03a216942db8f9106960d94237931d1c694ede1d7838a853b0a747ce81f9059f3e041678f8f274b0b2c74f801902e6062479b92951b7d4c260e6930903a14a0633d84329063050c69180c705730fdc048429d85963a7c15c829d0b7305fc77942e582561c8c41842b998aa315c15c8e35057a008415282af05ce0b9422f92611f2216e47cb88318776136a2dcc2cb1d3e014401092930eee1dfc9378f9305b30ebc1c3429d98aa315c14e81f3003e07442da86cb08be3bcc1759055274a3cda165c1f318aa315c16582d505b23e040fc81f51f3a4edc7bc42cb81ae38d477980df03e6047494082fb10623e449e29055059603049de42cb83e6004c00f8c5518ae4e4c85e83a91f3a07f40fc8f791f0207440f685b9059520c662b8c5503e6047494093b91f2e0bec38680d71c6a0154028846f10624f1c261483190623e4c940811d03e64f0c79b80d71c6a315c62a93b91f2e3bcc02a804d0032004c00588350fde050c69180c726ee024482d83ab07aa3e747ca867b0ada10ca418c11d250207cc9e18f3701ae38d462b8c5527723e5c23782fb0e1a3bcc02a805100320d2c9e384c310621f840a183611a464f361ea93cb818e02429e4c37f278f11ec08353c582763cda9e1c0d71c6a4efe09d8ef2a7730bec38d92d38e424a5a940d3bf1f3a4a040f98c5518ae4b4c16a87071f024edc0fa8f78a5a7047494080df18aa315c9698f8103ea4ee47bc52d383e64b4a9e0c0c7011d4efe94080df18aa315c0fe81f91ef23e0416a811d27730abc3828106a50307cc00f92811f3a07e49af8f80a5030a9406b8e3500aa01440f980d30032315462b93b9252e1b7c36e92810c1d4eee0508dbea7730a9406b8e351de607cc009800b023a4ee403b93bb1e6e030482a93bd830636fa9ddc11d02de4e942528f9aa773015402880d300324a0603783af07720eec1da8f931f2a3e5c7c8846f01ce1dec3f1928107aa0f6c0488d22a76f037c00f9297055e49929dac1ed1f014ece0b58ef2869b0d341d4836aa7630ecc26b53af872a0dea9d6c21300ed4eae3818742a75317ec326868ea74f4a5c08153a582d205b474f92471f1d4e8e0b893a1a4b636fa9cfc07b017e02429cec3f101214e6e06b8102a7330b4c16486caa72f0edc2c484dca72b07d41598f78a727002c0098076a72306bc151538f8012004403b5383a70603aa9c6d07101d50abe15a82af0d954e2e1ca840908594e26035806f09bd4e1e1db80cf08894e160769383a0da41c23edc04106961f6a9c0c2af03a14dfe109860ea6fb01f403f863ca4c30ed493052ff84024bfa9bdc34b0b8e0df2993c651264d4de605f808ea6ef00c40638076a6eb1f843f545dd86a20dc2165c5ef0df21b2c16585dca6e70e4403787df25020f54048537180d601cc225864f08894dbe2bd81a6a6db16d483a479d823e125408141e38f3a078a24fc49f01be040a9b5c12501d540e60379038838707d40d481c2a6d3084c10585bca2f70ea48bd503f81a240fa9b3c2b7263911a62348cd5027e336a9add35b02aa04fc5b05365849609440648090a6c712045ed53618b56212e425885aa6a731f409f8c0095d30b9c5944add815a2e5a552c5e715b92a7e2cf8a9f15d20d7c5528aa18bc62a8254fc5e90bca2a7c1af8ae6a69f4d3c64d839b195d07a69a981e9187d49161539244a6bf0b540f6535d80f602829adcbe5027a2db29acc12509bd49e605e80af172d2c461d9836e960f16742cf8b1124f22c1a9abc11901ae03aa9aac3f301214d4e0fe81f918494d46017802d18614d3e1d1839f192544360d4910ca69b4d340a8813f17454d365d7813b17c94d2e05980bb16e14d261fb8370a67f4cfc5b6814f175d4cfe0a8933ea68f004402d8090a68b092c9a1c2b316514d0699a80eaa67f05545ae4c41988231940fb8c52988307fc0fc8c40a67b1a2c8b6533b8cee45b2586c8730fa60c22585c59d0b3e2c0c58685e916152ef62378bbc97632ec42378c80a67304848ab4b2f8f0e1f52574c59d0b3e2bbc544cae10bc62ba2543ca8b151217945434b298b3a168c9894b2796522c9c2f48b2e965317942f38b28a66f40cc3dd533580320242999c5a718254cc605c90e2a65f010401e8bcca65b15c461153238d761b142cf85a1071212b2990d32126454cae30e84e8a65316742d1820d03a14c9e13e8692a64b16742d0836ea06b018c03680cb01a240d2991cc170ada3062990c5710ae6329a1f7c3ef07620db298fc27704261a3a98ec12322ad4c6e44c901f06094c6698c8b75029e2ee298cc15302ae2d7298bccaf0d02319298ac0cb0889444e35d86b30772444a8b9c6bb0d6645ca989c20b03a12f666518cb50902) (ReplayFast.packedGroup 6 0x13ec09383fe8fb748c44f9477fa0461e4c450904087eb1cc41fa90e726f90ad615a83fc87ff254c1be83fe8ef70ce48d645ef85360cdc8cc43ffa19246bc0d39377019e0ffc8ce84028b73034c2878b19079a2a52167c50b059d118623081928987127c27b44618f22227a06dc12101d6036c27b42cf86860b3a217c09b13d90df623084f6860b0c6418242cf89f6034c56a850d151a0f3427b80d315aa143454683cd125a24ac27d86bd08b6279c1678af901462abc578842709ea4b64530813106fa3c3419489ec86fb033c424844a859f143454683cd125a24ac27d82cf25b213d2167ca6102620cb42b38f0e81a7140406942cb8c9e084434590bd07f90ade6f48ffd08163fda15ac657011e101a129c1bd1ef1039e1bc85e52049034e2828ad880f30474168810080a7437441a84c4800f001c23d805300ea01c403c8f9709b6094c74f8c5518ae0df49694079800e01e47c9847d1f36094c74f80d71c6a3bcc029813b028e3cdc7cc857b235d01e6003847b0ef5014632685bc800f001c7c982531d3e3bcc02884a31f360ad43bf40518042014c03a84c3000f094c74f80dd01be014c03880750042315462b8007072e0e4c1cc8f971f223e7494e925d0bdd001e3ed82531d3e035c71a8ef300a601b400c80071f02080409d814702863cdc7cc8d2310620b3c7c88f95056e11bc2178f96800f014c03680192776014c0368019000e0b2c2088f951f3616e49d98f36800f094c74f80410fb6035c71a802b00a2001c002837b0fd21d6c05680b11e6e3e541298e9f01ae38d4779805300e201b40a380e6800f014c00383810b8e084c7ce400784a63a7c779807900821f6c06b8e350056014c036805101a600643f587e9000e1d6c1a580b101563e447ca939d1a451f6e1298e9f01ae38d4779805300e201b403a801918aa315c08a8f9706fa4a5c39084db092a3e6c050877f830a36fa3bdc053004201d41c344c3870e3e4a129c25309863cda2dcc05300e201b43ef41e584b60792261c5b920a90d9e32985bc86cb10249d742b580a601b43bb425382d23bca0ddd2710121014e02980d71de63a7c0dd81691e6d06ee029812104a64e4c77980d71d3e03040dd425380a6035c74f806f1de600640be93ba81cf3e642c381a680a7006471a8ef30f0a130c7cb805308de3e4423688311f31014e3c2877f056a3bcc1298f9d09863e5c1d280531c6a00ac02880d30032007c1b28143028e01bc6918f992796496c15c83d51b7e3e4401d90dd0ece1dec3f0836701cd1e1677993c51c691dfe15a8e3506ca1e143bf8f948f0b01cc3c28f93056a3bcc1298f9d09863e5c1d28e350032007c1d88f910696050c69193730fd21f8c1bf85c70fb60b547c047e39c6a130c7cb8ef30f0a3e4c0a18d23015211f47cd925b1b7e02b479b87df8b02069a3c2c2b51de638d40a183651a46496c1d587848fb717142e393b486cf0d9c15285a50b4e07447bc477f816e1dfa15ace9f1c6a3bcc0a1817d05691e167ca80b11b7d1df6065935483cb171c0f244c39c6a1df4261477f81620ad2248c3ad025212442bf84d68efb38d4217cef3085e3bcc09480c7028e3e642e8c585034d014e71a8ef300a610be0a18d2286fb1c6c2e840539c6a043474f81151f2e044c79b804b00a6042c1298f9d0032004c00f80c726ee0eb41d983b71f263e447ca82cb279a0df43f4880d0cf610ba1bec34b26f60df47c085c526bd1dde00c80a08bdf4a5c2e8c49b09b5094e71a8253098617442e9cd2302863bca2e8c0190026031c04880551f2e11bc2368f9107ee3e6202ac3bb00a9130e9df8f36859f032c1f992592019094e71a82cf06ca3a7c8b78e35059e130c7794249849218a412944c38026050c691812726ed0d960098ef30276050c79b8d2302364dda167c06f07220ebc1dc83bb076a3e4c7ca8f971f22045415b42cb88164eea15bc02b00a2006477981431a46496c0488dbf07aa02c43ed42b5a742348a14ec0fb0f0a0dfa0ddc17d1b7d0156094937680a30b2c74f81f30042315462b85d31f2606ec15282990bde0adc71a829d057649847c880511f2e04ac39182e5077641a426f93931f3606940ba8f3680a30d2c02a8051059e4a4c23785a50ef61f8c1b2429d83760a740f9801f056a3de40fa93bc856f17bc0dd8299053a07cc00f8c5518ae036c15b93950d963e042e881ec859f120402a8051252611bc3bb877b0efa1fa43f188370982130c38682ce8bdf0a7400f90d68bab006404741bb853a07cc00f85d5274a174c7c9829d05963a7c02a81f3003e008462a8c570ef23e5c24081bb0b4a17bc0f68f8103ea3de49308f9106964e8c71a846f06ca1f7c3f4877f06fe076493753a3824641c438c82faa60b01540289304a6074c0c26045ef85963a7c0f9829d0bde4e8a0ddc2cb1d3e07cc00f802118aa315c0e88f7903ea3e040f685c50ba241c471a81bb276d1de6095872305f506ee1a5805509020dfc3f587790fc206ea9d2c29d05963a7c0f9801f21ae1c7c9d1c2fb0246049c71a916fa7463cda86bc1f30ba9174e0f9829d003e174c2eacf9d03f24ef22e9d3a50baa1c3414e82cb1d3e015402881f30016007c0108c5518ae1c641d7871f0e46174c8388f971f0238d40fa8f7924c23e44237916f20ae0a94949877d106e435c26145d38ba607b29d2c2f90ba9)) (q (ReplayFast.packedGroup 6 0x51c60698b18a8df0ecc26f546d8e0251ae2a58744a8d3285c52f8a40a66f4cdc9c0523f826248faa33c54b218537a604d853f1bd151960ad8cf8a55f1ba4957513189fa44c2a31c6730bad40de81b8848a8c300dc01a85c2838b07143f9545f8e02129a898c51f226143f622990fca8371144a0d448788a2121aa2ec4390c9e1444a2dc3cd0805485e2cc9216a8b31c248075457a6fa024aa2ac6330d95014e1d28052a4a7132437d92529b6703e437a8db3032d514e0a18d149d8b178c762545186be212246fc0e511bd2ec65d88c86a89f1be42eb544d82fa37aaa25c66d10e53a5e09b8e96a89304ec23a5447808e01242ef54458c760932a21c13327e5510629c91309d2f114c74b487583ba21d2a1fc65b0bce1b942e5543d82724fcaa0fc599283d50ee03593349d7f41c407748218042008c75f47bf90421efaa1cc421109150de2378f68a86b19242d446918cde1a42436c473104221b2a19c5990cca21caa18c45b0d9550be2a292caa3cb11448f246cf86be1b3aa16c13d08d150ae00c80eaa85301cc0388612907320e427454278fa213a4a12c61910f9508e0e5940d003a4d92a10c4b71625507e378887ca83b19cc37f85d8a83712dc23a54198e5a20f4421887d21de505e30d830aa82b0ecc1b553e78a064f9aa09c13920f545ae37885e31ee30de48b588aa9d2f0f1c2744daf9ee236bc0c58e96a823189c31d8250a81f00d40188248a817151c97847f38fe6502c2de44878dce121aa06d1a323ae502e1da836a8943193c2504a5f8dd2297a71bc7051b6108f6044864b0479349671b8ef502863492a04ce4b1a6e053c7a35407896e2c5aa02d1c927e642ec3d454038c9621caa00cd9f1d0e062c7a453ff82b605747a353fd9b563a4c0c58f6ca04b4fec8128eb2a7f705d40b88dcea7f337cc713818b1aad4fde68b8cc7031633aa9fac21f23b54fce2298539078e13aa9f8c539109d4fbe0bc8d6ea16f4bbc85b8312a7db2d549f5cb410bca2d2a9f4c5e9169d0fe62388e5287d70fac1fc863ca7cf114c1e184e8a7cb4df404853e38fea21329f0c0c901294f7e3108f3b8c5e0ff21a7c34f06e138f671e8f3b02a64f7a79bc0e51c8507160e280249a47348c79b4d0b9dae05246854d239a4604f477953df9e76051c76b4f3b9c0e050470c4e3d9e7638f409d8ef8a7bb08140f553db8bc62d4a8bec11f020516de2f38b3e86a71b2435f917d0b6e4f6c2e783530f614f6e97c862f06ad4336866863b09e94f660728a24a7af18442de52f7a5ee184481653cda79a01d41da81cd0b794f56322823ca7a719941bc916b21894f46395845318c54f3e97790b706194f362e192f703994f1e87590c4a78b09ec9e1c6510d254efe10d828b277b077412fc2c104be4eee84087c6a76f04740814081814e02041894a8b851604e422c875d237526c6545808913614ed61348694a7670f3485650b18b3e248c858504d887641329d2d01f0615187e1e3861f23914e8e328821f0495448e0ee9123270d2c3610d86670e5a2c3211dc21704754e8637b8742a1db0774876939d8bca1f327bacf751eed118633585430136118439d52c588b64b1292bc657254a495c127539b8e5219ac10d832b10e61f4c41f830b0d5613a295dc26d042e4aec11e5397803608749b24d1d81120c7468e5395812601f418853618c82178c9b093868a9b10fc2a653878bc61f329c0c2890632469a552c5e9154947f633691fca543181495051f98e6647e2841c59921050d861ce8360a3e3142c8f8516b8a7245aa8f3c6f523cd403e399900ea0171434805435580920d5282bc03520ad07960fc81e48eff15043bf40fd80ca03f2951c6f32545489637a9224a2cb14ec8b250fd8daa43f2969c28b25a50a6633982989fef0ec47fb4f79808a3de21fac3f307e90df61e8837ca48b07d4922531f8ca24c7a0f0c1f903c149de109927689ab147426a51c38a5a470a9bdc3b309b549961069264a6f304a49cb537384164e029afc11927351de61098778a6ab16249c350358c4640d2367c6410d9d22ae33288aaa5831934960525f8756497a921c2092485493e058924ea49b02f49265247823a491a8f5c54323d52166396885881e3048407848858e062212983c07b26f10ea61d49306a6070ecc99251a38dbe468a224c625089145660d69158a0ef0ea483b5065806a4192969c219064e0c0a14cc6ff25f10a5e14c8296a37b14e48de529d8dee433a949c53709cd225e19c8896a4bb026c6c452558e0e177a8fac3bb09bd440e10791028fdb048c3f6436786d60d9c1b751ad819602528cbc3b709b51fb69b3938c8abf11f42af91970fda13028cbc47d08120dea8b7c03d02221daa88ac1cd23ea073a0e0c1a90381442e36d85bca1bb132425450d7876a4952348c6510d21430606781a6a0d304a40d3486b825221aa81fc01706dd40960bc8d70a0470d3c1b54ff7806e032c1f88077002e0db27cdc6fb09613e5e108903e9f27032c9ce4f91a18207aa14bc29700493e0699b82a89ef3046c88a42c785160b1c885830286c34c0c1b04e9f8e02028a62bc733232d21261e083e0906f16842cf86c50d76129c41ac3ab07110ffe3308262859f0b3c1ff8ad8906313d427b845b0aa91f8e6f484811bc11f8609381a68fbf026c6ae45b98e962cd21ffc2cf01a62c642878a950b72) (q (ReplayFast.packedGroup 6 0x3e044404b1b94e22c6c396828b08a604dc961c50528324caa906d48728cd2fce1118bf314b30ce452c4bf384460c843868a5914de1cb490684af17e627ca906c54b19092fce57f8131096e2fcc8874e2b8f960b0a52ccb390fb71cd42dc87350e52088c19082730da21f6c54a89f30cd6296455f948123d6026c1e0889d1136214c40390eb0f8a106c1ba8e2b165648345988599296651a43e6520d8cde1c142f685d69c571b449ce90d11662178433792c28fb71ba471584e10fb538ae39a87290dd2088c19082730da252ac399920d163227cc5958a591c56520459892310b32227444d90eb0f8a52cc3e68abf28d31aac2f0923d28d2475c4dc4e2b8b3a19bc38285ed09422afc6d8821503ae38aa906c22329561cd43748273163227cc52c948124622274875939d166227cc33587330c9e1cd4190859f0cde1c142508abf29024a3410a91eb01364be4906889d06ea1a4c89bc807083a106252cc6e915fe44dc2a090f714b152ae39a822304e60cfa154c0e506320aa2887c21b05161ba4368845110fa1f4442c8303029a051488754a5838e183a425d39d1096457a3dac6d10f69485e14584530e561ba436889f3242a52943e8851d242e4624598542785161cac09c94a12657509c995549b84d24872a3cc6510d1d506e28e92248c2b226c30a8c62a76719bca4d53a38a6a529289bd4b515fd088e139822314812bf6368941a84472bf49118222a1db083c8334e2d865e27d261ec06b050513a685d845309d218649e842239672088c2708afd13e60cc4069851523a2285c0728e2c86a71c1497c4223967209cc57e822321da285c07289f30662285c143895112a616e432692fb239a52ac01280ef1c860c744dc919904f64e8c1a99481187916e62dc8b38a1db2ce457e906f0c6218a410a86e90e960ccc59a920d0d260d2497987e084472c6489b8b390dd22bf43a58b2b142e2cd414380e513e60cc48768b310b3e19bc11194790a3638b698e8e548447285c5958733276612844dc8223037a074c98e8e2ca26f474457e4c3d8dd227cc89b8b310662077439d8c3d0581177613d93a286d3475ca11940d2346072c11083692032425c03685dca7c74f8c36754bda34650348eb81cb2032007403682110bb94b4e18d92d2a63f082c84f931ea97707743e887c5058152e613d907ca1b30eac22247f581ca1fd486c54b7866628b2a5ac54124492bf657e8a6f296e09cca5a54b795fa0c9453754b586522752a57c32313e94f1e94b8108a31f4f1c4144c8588b613e4a57907295fb09cc6428a6f231e2904a3690f915fa1cb436886e905162bfc598845118c61f0ca5b518f84e6290453786e9231e52d2a5bc9f329671ba4a5954b596722cc43318131296a43bc45094810e7552d642c89f2a31f29bc59c874b166a0a2c374918f16724af455f518f8cde25444a9831b1372194413d93c50d1e0d2406785f50bee463aa59c1dd058152c642c91110f9952be1e6851aa47b085c91e549b8c9a526a644c21b293132168a594af14de51c428a8c8904e61b445208b190dd2114c09b887d28321f4499546158c2a1cea57ec70d095e166464284b715f952be1398a41051629ba995d32b061552b607794ab85420c3a86cc7bb05511ee607c8535026643643dc84e4a8070f04a01515f8da2457aa54d0a704cd07be10381eea94f0774a1f54a5864a0a2c39684530272528427594a38c3a18643ae888aa2ef0a2c25b84510dd21b4419291e7190a45daa50c325051604e4a0c549f8bce1722a4ec2a9055a1aa411cc22d047221caa35c53b09c950963248770a7af186427453b58242069a100c1ad04014c6e384833b28d54af63348131065a150c98d873a87cf02241af864910a61ff43d190d107ce08f4904c5e1083a4ed28a1c6e7221f1b4422884b70fea443a271c47521f6138a83ec647241243440d985e1213e1a3a3dac35f257a43423c1c1390e5a4854a0c87d1284a13aa148c8070d2610748de4273857a4f5c59c86e30e96450c190833714de27cc1398aff0a8248c444c901f27020b8c50b4273826227cc10d8b390cd611ec55f948120fa026c23092312052224c0cd819d1132227c0fb8273203e1e443da830b032e1e0c14880faa41b27cc134907d96722afca4091c920fa48c28a1d3d71672450c53782e3142e03944f983350bde26e41718a17063a0b8c98e8e42a2874f5c3688b39065a0b8c50b828901ca0c647c093808fb7450c9068841113e1f6a9ebc7030676522c3a1874521f22cd432c851d1662179c55f93d728da2bfc22884b725554f5e9eb833d14dd4f5e19d90f905c60bf49eb549b8bda1a3aa4cc66d07822192a25c3c72895525e381854f0e89525613d8348a41b2c648a194712419524e318824ea9231934816548f8ca2093a8fbc5e523ed5236144821b06114f5e8a586d1163229bc50b8abf1662114c144943d242e20f29e6c1cd279a4f5a84ad0952879522e381833b0145404e1949012a9132a5455f8421166917760488248869f0d3c2ee84f8a90f18bca3d5485a35a4f8434954838a964afaa40cb390a862afaa3fc45123a61f420e2d461038951f6037836aa8f7116c2a584f8a8f3143c54a547782763922a3ac03500660aea8fcc70523f143160ee90c4a8930504a2454738e0e36c2100c20103d542d685a9100a283450458d85391581) (ReplayFast.packedGroup 6 0x430ea7694ef2186505c227845129d22beaa0bd4ed29de430c36886e905161cb4a6e851d0a8e2bec1928131282d5376a7694ef21864624a6e940b0e5a2c7c4f894f1864a53aaa6ed4dd13dd430e96294cd0a92430c8c48659064a533aa77c6d10dd2114c2829426a9db1b4418586e905161cb41928131216a2c949628b1708a253b428e9416a9db0c2c192828b0dd242d49788b24a4d711449354309907a210c43e90ef0c360c22165c64f0d1a0b2c34954eb8b32443aa74c5472271539e18b89cca9cb143c5555417a44a209480f9416a9c7141459254d780e6535aa70c6712789537e3968325221e27daa6ec6e905160c8c85a940b15f504d618481350eb1536e9be827b25f9479e29491e6a847026c2968daca81b3cdc4e752a79e6e287a7c9d01f10b1072e13d91a303964a9c84f886704423e4c9e2539786be5362805c5ed0b7d2cbe09891a7165e402a1c2c06b08890d4ea11940d039652f49cb8631070a0d4a81bc3c1206d536620f8848a9af01ac22351a785160c948d354a983ba52a49ce54d58782436aa69c6730bb2518c0eb837504ce1064a68d0f50f5d533e5908b1f157227c404d94a704360774a545427864a509a638c28b18e153362a492bea82f505c6315167a03e42ec8b344b989722b4aa01c6692805532e2138aa6a98b05447004305826e0c128b3d16709d55206575939d13d94f5e3178404a5871cb4335821b10e542d609b872d0da2114c9614537a2ee14dc85a533781f226d274bc0f915f50c2e3a6830b04462b62185c74b064e3a5c1858b21026e4cdc42c89fca66f1d2c37490ef114245dc564430b8e963a5c3a682fd09c20c2c57852598a321642814c2f10a993a5e81494cb026e0c9c374828b27ae21644f689e90da2114c28294191d2d40a6814831906361d3417e84e10616283c4d9827b0ca22abc3349337113249641e6851108720df41fe93c50d2a498484f52598ca21cb454692590782072c57185970c8e405410d89eca66f47ac5575029a66e40a49ebd0ef11421f5442087d1064e1ba4a6594810a0a04dca62845327ad40a61939028a9971d3417e830b15a953163a686e905161cb417e86d10616114c43e53378e9a0bf4270830b0dd20a2c99b54c38ca24962a40cad522ee2aba4cdc31b0632266a92cc27b0492427c125925927894cde95e8aaea30b179c455486990d21c4c8c251bb8e962c828bbc6690a6e1cea814c131237514f6334853d0e753cde99b8e2b8da20a2c15445bd8cd65302185c30b0b7a0c9c39a82bd1c560cfc98e8f369c5738ac5094f3786323cda717d4c30256163a2dec30b0b7a09cc8bb82bd1c5e09fc386902905f538be2a2845b057a1c3498e820f05f6132c08e84ab0e0a38ba8bbc30b0b7a0af4139870d22ee068ca4082fb04261a542c390d30c4e18bc347518ba3161f52a40d33903460c9c15e870d06860beca62820b0426081471787050bb2427c4ce94811e6d531e18c89ce9c5f0af48d8874b1696288c4fe91b501ca077471754c585161b4496987d10f7a1d2c5118317245545de1a48735057a0cfa814c11d0a8a116c03984cb112312a4255870511211856036806b05f50c2e139830b0c2a45da5ebc63125f118565eb874b0c2a09ec71589b497af0af439a833f04d20a2c39486e9298a48dc5eb8219064e27bc969831b0cd61f4c75490292102062c13154c5864e0af439a833f0dd238ac17889ef020e0c6c3358f411d5205d4814517784e60af439a82f1064e0a2c39486e9067e041c1a48199298a2f5e2a091770afe2f5aa62c9ef0262118455a4bd78e521ba43688451296a150407c882517ae318a30ac32705161ca437486d11626150422894b5104a43dc30a54c38b1e465c2c8430b8b7a09cc3a594c3298a09a4193828b298e09ec4cb821b02620c2c3e99081239226baa63c269051627f410d813106161f4c84091c9159153163748347057a1cd419f8545064e0a2c969831b0fa23edc7a087c502ea0b0aa61c2730e960c9c37482bd05e20bbca6194c50e6a151419f834903320694a63940f014a532c46994691235532e2a2845b0a9a4f14a64c62f09f1531e4cb813108c226baa62c2bd064e1ba439a89fd067e0d24098819908c22b22a61c273043208a415e8735258a0c9c19f834924724b4c18d87d321de3e3c69887a3114208c47be92c5036608fc8f58a82a98319a44f447db867e0d222deca6b0b7a1f6a7c0c4390d29176e33785da8fb72854193828b0da23e044f845bd8e960c9c3948b2129822bec15e89f1221e165c2cc8b1d163e193436f85ed0b7a19bc81691590fb549ae2cc926b0f9938ae193828b0dd203e4a5a8e2b1059530619386e92982066409889f108c22ae2446c88d21d61f32a60c6e905e20af439a894d12960c9c4f8833f0cd60d2413490ff277e2c7ca5fc5f50e0a19bca55c3830bad521e21c859090db165c1af886ca9030c644ce521d84da4872964c21f2591046638284aa820b046408254698136150c6ec53e7863a4f8e10b826d047909ce139822314814f5604d9202a657054457e521782664f9a5f9c6d10b2e4f8a3dcc50508a61ba425b87b8838b193436f81c486d3508c8d18369043a0d3414c4b1b84360c6c044826d06061d949ea4a598d7a1d023edd17b0bb5088e1118a5904461b4419086e90fb62fcc58d8a6f242e2c627c0c0e50632))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c57785e515cd2a265528a88a1a3179c2f18b44a0fb0d2481bc2ed067d40ce13d90278bf61a52116c22d07c93fd620f83c122f116ee33886f70b753fbe1d6838a9e6f09eca474e2b8676525a2ddc64d0bf64ea48a285bb21e61a32658c3b927592fde3278a5497e7080c5f4c1b120f12cbe403841a963707d48864b0d820e040437d9296914b0a8418648a3a196024a434c01900d603b22afc3970abd1fee22c853122011406280851f26191efe32794168f6f09dc98f47878c9247da3afc14f27fd128639884a081fb017407e453d8dda14f23aec6d524411ae62a292528c371b548684455877649da1f3c1af26e50f8e2f085e50bae2d4a1b4c06d0c250d4e327868e844717945a141c3a18605941a983e30386088c9d985ed25820a0486c9462844705941b483532186070c28d837d0446142c25e870d0ce2519c257838f1fea08fc191816506d20d4c338946721860f8c0e182230a16146c38684af097a0df41c78ff5047e32c4396910f08a908fe4f789fb06f227a20e1c3e30b4a05941b483530cee0c2c374872d0ab2151c3aa91890ec2229419087950c36143c1f3821b0d721efc8878599254e04c407c81cb10b227043e9831b0f460b1c0e1823e8d730f9c0b283530ec20c848c483e306d219c4a3384558eba2c3c0e586b9063626d21f3c16506a61d84190918906d20f8c33894670da21e1ca06831b0396265a1f1c16506d20d4c338946721861c343af85470446146c25784bd0a160df465883711fde115487c832107ce0d7c1f14455a1860da40b283530ebe151c28d870d0ce2519c2578223097a142c65883250262067c1f394ed08aa2c223afc16506d20d4c338946723121d84813832107ce143c22a83e3a9be2c221a9c16506d2430c38683e306a6151c111851b095e110c3a884bd0a163fec553841f15910d4e1f1835302ca430c368870d0516462430d875f0f0e0c8c35c92a7169652f458d89c08f0f0a2c39689ef13f651fc8d3475f82ca46241f1835321861c34396831b06321d7c1918787297a1d74a7592a68f0f0f8c36886e905161cb44e289c1136a179c935475f932e52f44e7461b82ca46241f190c30e5a2a8c4f094f11521115e210903686a7430c374828b0e5a0f8c22b82230ea2142c5538b4106a62c4a1f1c16506d2152c1f1445786d2059439685472312409c1f1832507ce143c22a89f7221e2c2222ac6e905161cb44348451161e212c4f743e7a1861cb44f0910f15210f8e0b2836928ce116ca64435388a221a20dac647272d0596861830b026a088c5558165036a04d4111875106162d5c1a98b4903963cdc515435385161ba418581350446430c55581650a161d445ab872d10d2114458b8acd0ff619440dacb2f13990596285875116ae1b4418c831b145627340e583e3169221541af86470ffe53645664135a1861b4418586e9051615644c7898b1556143c1a986770eaa228c45487b7064a04c479b8a2b036a469c3e987d510a61e8c3c383e3139a08640448135047e08f40b28b4903f609a40ce93b304e21ae45a943e38ca209ec0e5907d169106d61858f37145604c41a990c315561b4418d89cd0ca209ec0e58b49161a41f209ac31b0432143c368872d10d21d7c1f3845708aa06d43e9813486a70c2c8618aab0a1e1b44374828b0e5a2d5c5f48353162e114425b8bf316921efc51591a70fa2207443e84730c360d641f191a313991efe0728e2b0f7e2bf21f1c0890c861f4c3e887fd0f4621f411e86190d020f8a1a9cbe90616430c5558b570a1e1c3415e91a71e6e1f4c51588530ffa1b3c5a48353139a42bc5664be986161cb417e82bd064a04c45fb8b1714060cfc5f4910e97ef0c2c18d89cd063228ac861870d057a0d4c185813121862aac5ab8b490d9e2c36426903310b2280a1a9c65506a521b68978f6d1c4e057468b46b98dd21ae23aecf3714251ae614594bb18e10da635c94ef06d221b48618519224a1ae41b494ef057a533457d84b71d2e04c473f91b91e490da6a7786b921860a2c1b48b2115261d4432182730eba1a9c2288afb0a922ae44f89189078204c45868b1e8ebb430c28c912506d21b44374828b0e5a04c48d38bf70eb9424e10d909318e10da6a7786b921861ba4145872d057a0c6418d836908a22c8457d875104e62ae42a4865f064a4624a6750b58ffe50e21b4c70d224a26dc50a8a9310d22c7432a83688d730c2c592830b0dd20a2c35c90b4a053519c31790d29d3f1a4c177902890db1c3437490c3044612f443684af0da20a2c3968afb185a144c2288cb118c620948f3486d8ce20a2c74f92bf28ce2ae4190851d152630b44f8841f2386201440188070f8a407c42388590aea05a416147fb955614243688647272e1fec3f390d122be17844368b52a967470c87a87d490db1c1443648698da221a2436c66f0d1e1a342eb828107061112434c59710da0d7c3238868a8c71bfca314f37864a3cdaa3dc4390806101c93e83cb05ae4b72861c28b2186088ca6e94f328f60c940cf813129da27bc42c87d10faa1f143c894b3161e462428e9047156951eea7a83cd28f553d655c89f12093067c098852d10b2412482354f3a186088c36886e908a613f4a1354dda1865372a76c45123ce03e4294882d0f260642a6ec223061604c40cf8a0310b21f543c88acd0a5a411aa0bc4390d25) (ReplayFast.packedGroup 6 0x26a687588070b7a0b8c0968985136609cc39480f70b2e1abc19a809b1b9e106c1ba89a92443192484449a98dc626844d4939d138219bc2ef87bf03ae09a480e4dcf825a1b8c918889b21ee026c19a908105c626144d982730c3a0f1c8e48dcf134226dc4d494b52441373e35b808105c604b44c289b304e649dc5198a93296a2a44451854519a608cc6e7527784d21adc0968985136609cc3df8631062549ce1718a36a4d71ad409a5253896e11440735221a58a26d28fec66f25b90c1e183812d06160b8c4eb4307a3fa04b4371866b04360cac39d8899203e04c418351fd825a26cc8fe898504e60c2c15782e324130c6c4d05201813627c28fec12d06161d2c8e5c2e31499224e0eb88932307026c5645179833204c40c8510f8cde460a83dd2730cae0ff2808c2e3147526ce4c2812d15b226cc3a582af15e126ce09689b31c6f1d2c57849b381ee26cc324898515b204b437187290b2e27b4171866b24620cd410b8a3b113a21cc84090eb290219bc71b87bf23962aba71bca8d07822aba4c2c74d025922262a98fe08eb719bc4fe4759a56a4e5a358c329060d12ee27c857b09ed0abe36f86dd0d6a1acc35886af0ca209eca0782af05de0bc486c909f0a9a10fc34794470c1d08b63fe83c1045a500a1e2c65129710e9e2378e4286e7086ca2541db8a9e433a096c1db06e61b740968b590ce22bd407b85970d9a1abca4592e12566433ca338a5114fa2cdc28e90951629076e36e8a01025a2d6457a83731646076c53e81392916294456588590f1a50f2135c8072379076e36e8373025a2d6435792e0825f1bd49d1412d8dba28040968331221d04b636e812f025a2722097c6dd22f24fd453e412d8dba2b2c0968b23140241ec39480f70b2e1924a25889d23d6443a096c0f70dba04b483d8373025e2c54554864714021ca42cb81db109a526456541db9552191c500866b0e522bd42cb861b0bc22b2c1e091fd0a8621cc0eb889d1c6e22245a7412f8dba03dc0968aa90c8e2804335907b0e52165c37685412462227443983c1159504b636e8acb140219ac83d86b50a86480458a812d2392420444e9041221d04b636e92c5166e04b4377910e825b067c2a186dd1402026c8bc8a7d0cd641ec3948af5130a26041b980f70b2e1adc357923108c2227444f9011025e04b4840879127ea099c0ca89c903ae07dc324826b10e60f141718a5106264a3491e81db01ea18c45a7875925f238dc3ad83750bc212ec1ae8425074d48061e6873508f613e427b85110aa945e636e8a010e522bd407b85970d9a45e458a86ed08a21504918889b10fa0a2c88751798dba41ec8bc8a0115ea04c49008b23258a2cdc565852f033e118482386a3274a1e2a900c1310a7614149058843108243bc44f888b0d4648c28bcc6dd140241ec57a837301ee2aa48bc8acaa3ef183c34a51798c8e19ac394859701360f04a4c85430ee2405442690f50f52186c20b920923914366328909f0d25309e6138f7ca0f71b7483d8a7d0d6e480283dc6dd20f50dce17186dd06e62d543a78b3721b22c8c8bc8b15258a2aa45288acb06661bbc21083c10a864706404918f813628028bcc3730dba29443778b5515ea1ca407b85970d9a1144565833323d6227444d908110fa0a2c53e8a01243a4fd44e4516ba31e122a897c4b5162943ce282920aa1b31b7457a837301ee165c36e86b716aa2b2c32090d914fa280432f8729066a4fd418989c9042a09b430f50d9878e03dc32085970dba50f441f92c31401425622884b5225d1fe62f188aa86e70dcc87986dd16aa1fe459190d9212944be396828b01f21bd48e050958dba1adc5009095061e29f284ac6dd15961ad484a910f85c6294286cc6dd0d6a1fe45918339067629f45008a5115964256a749049166d3fb607c904a8ff303dc32086dd15ea165c357872b1596197c1e38a010ff20ce453e821b21291fe632f86410b2e1fe459b874521f215245a7916b16293dc63788f708ff3197c86c43738dba280436e80f721e61b7c35a8acb16aa198457a8aa906be190421083c10136258459187f92386105c20a8b370a3a14fc1ba8b1528be462481484c70b0618245a783730bc63fb23fcc8030ff2143ca1c496192c24fc2886c0d1088d43ce36e8b58a1b31cac1e39131107e21cc10a906f14fa41ee10d8a0096130f3427c4ae7907e201c9014ae3a17215ec85b4adf883a4f1233cc671256504d6288902a81ef1b7c36e86af15c62d1407b8273026a2d2433c80a30ea22d024b0d13b237919e619c833b15bd04d636f86dd168a2b8c07b874d04e503de36f86dd168a03dc4b08a7315c604d433c49618dbe1b745a280f71692258c4af8ae312c22b9c85b8b1c95df1d2c5a04ae78dc6141429d81332416210444f923113ed258628e86df0dba2d1407b8b490dc62b8c1718a4513ee48c444d889921ee42ec9128b090a8a2c74a218ac281ef1b7c36e8b4515c603dc53991e90a92151c5848b1d0f7219e61718a4481ef1b7c57186dd168a070c52289f70d5e2b0c36680f7046b0cec3a240f784360ca4336809b12ba258428e85490a8e2c2458e84510dce1cac1e38139287a501483d883f107a210ca0c9081100e43dc3c986a904ce46f420d8487208e512c0fb839501ee08d433c933095bf29140e18a7294eb291c0e18a7493d7197c33089ea954b)) (q (ReplayFast.packedGroup 6 0x4b40dc8b250a72098c55583c7227e06ac5ab86df0dba10e428f883f00f203fc4e693c504f619bc34a94a5213d03fe2cb922080f3038c50181b901ee04b40d58b570a3e20fc87580790cde2d4c9ce81b280f3038c501809b03722c9429c80f7025a098c55581ab16ae147c41f880724060dd487584390cda0f1c89f85970d6a1abc96e85f507761a945a985eb21120dcc9ce84ad139a29fc529919301fe01e20dcc0e31406038c1c1812d037204d436681bf16a61b941718715111a294a0dfc0e3013619b40d58b5701ee0e0c09681b904e6081c555852d026a1b7c35986af0cde12840df85df06ea0ea4115841d0832201c423850b033e15d2115c3cd0c9e4f14349840100fa4bf2103c6470c3614243ac41bf81c606ac5ab866d013619bc0df862903621a3c2fb82e320f106fe0eb80e3070603dc359826904f6273410b82610f561f9c30d8aab082a12820dcc0e303562d5c4c68991025a03dc36f86b50d661abc0dc864f0bae14449629139075251ec28e8a030cda17ac33785df09424b743df8bf3040e0ed406482eb00ed06e6071838301ee165c55586470c3621340dc8a7f14061cb464441b9870603dc0718aab0c3621543ff83c10c8e143c86f93f5139906ae0dc81ab105204b43a8827301c603dc32083830d6a0b8c52981bf1556539430d835f216a21520dfd2c52272506c58b41b9835620fc071851e835706e489f81aa837303dc42980e3025a1b3c555875124d609ca0d5c0e30eba06ac07186cd070604b438a86e903670b8c52941ab81c6197c07b85970c822c941e38873042a147c4218789107a14e422986cd0706214c2d581b30b520d7409686cf1556214440390811316263c15284bf0e1e11ac237887d04561a0c21481ab03ea06e44e692a5010e04cc0b38a030602026c53f834f04c906ae0d5898b131e0a943b38795037e4224501422b8cbe1a040fd822b082e1e5405787668ebb221c85d851e845707ec11581ab037d1a9632493c5139917ae5668b5324a62c5a2ebc64f087211e228fcb2529c6510223cc3cd0a220ff21f2c24125f90f8e31d83fc87c3420485143c9838629ea1c1c12d01c62be41f082730a160e0a0b2ca7f02ca294a1c1c12d01c62be41f0813504e61abc07b83e306ea17a45ab85e516a619bc2f08383164a2b3428f9131078e43f441f83c9100e193c346841d082619b4501438381c62b3409680e315f20f8409a82730dbe1abc07b83e307520dd42f48b570bc217945a98db10cde26344c886dd07ca0e0c23c868d0d2a193c555835f083e3f9c9c4910288f304b40718af9026a09cc07b86df0dba1acc2eb852d08f1175e57c868f0ca2193c9b889cd20ca2aac98a84df06be350c7d182311efd11e620e81d704d2034422284a1042a280c336809b0832534413043e58d5e36c433780e315f204b407b86b3162e14941f283c90c9e1284347841585c62fca1f2c4b70dce204a1f0c6af025a03dc2f480e316ae17842f28b5315f210543378479139a4b7436f83e30752280ca7285e916ae17945a9866f0bc24b74555864707c221543ff87b521bd0f862f48b570bca2d4c33785e125ba2aac1af86470ab217ac3ae85d7103e1ff43da83e107ca02dc11b8c6b0d4a1d5421887ef11511ed61e08acc8baf175c56686a5842e191c2cb83c129321fdc86f45d78d4a1ed220ac0e3025a03dc2f48b5708722aac5668af90c8e107420a850f28a110560718a030cda0f04357812d01ee0f8c1ba87f71002026c20a44798ca21a321f1c5e50bd22d5c5a9866f07c5108e2968aba87930d6c0718aaa86b704b4546835b14aa070c51983c5867643e21adc0e325be2aaa1a7c32120dd038e0718543025a0d3c52d830b24e50d3e071851d069e150c48b891b216d0d3e071853b01c6150c55c430794d60c2c51f42af94ba0c2c51c422d8a7615045674135897a09ca071c12d0dc61ca407b8597054a1b344c289b304e60c1c3a5813512f625dc53c82e313fa293433583352462227444d88530ffa201c875881d0f8a43dc9ce94b516962c4c1168aa70c8e0d7c30d875d0bd61c4c287847908e62b2407186ab0782422442482c108462c6a116c9fd0d6e1abc9628b2115920f1c04d841b06ea0c4c9468bd6826b04b418389b30dc608b452d813514d6114c4ee83350a0a14da09ac9b3025a261413986b5026a0c1c11689b3025a26141398a5b0cd21b8c07b86df0d6a29541af82af14ca151427c834f07a62774053809b1bb90abe52a812d01ee1abc25b845101ce29dc337850f1025098e42790fd107e1c4c429861a845b04b44c289b304e61b8c39480f70b2e1b7c36686b70d5e0b8c2de828f113a226c44c885304c643dc85d83d50c8e0d7c427915f0c361d741e285e1045a0abc51b8ab9158a26bca5a866f0bae2ad445183a90a8a02246a242af900e0f0404d90890836443c4e0422d8e5227a44cb850f04590a3e820923113ad098e2de812d130a26cc13986e30e5203dc2cb86cd10a6420487582af24e6246448d8915122e2a0c4f4833320824e7421c8899158a19bc8fe87bf24d64f142f085f504d22ae44d7943521fe4f44324821706ba0d6c085828d051e16ac80a905904c607d41e442af825a26144d98273055e16f4171812d130a26cc139872901ee165c35b89a9132e27844eb86492082226c87b94b513de4b144f883c725c5) (ReplayFast.packedGroup 6 0x3cec53f50118c56188c3494ff987721a3a7f6c31714fd16a61e385a8838f00d431a8623049e071c065807686db0fc41b64fe78b3a168c01a8209220e073a1c5c59f0b4212641c549cb939617944e14af78ae2302a4c4c9750bca2622576caed0bca2bda7d1d33318053dfe9ed8b489e773a7c4e683171855323e1718a2b0b3e1674176860916ae16dc1718b29187e18d418a8c8f1d3f2d240de89cc991f31f431a8623049629fc1a08c8f05fe300272cc3470b124c5a722c14518f92b1e32d865f158d38de200851896a3167c2d093b88b6f167c2db85e90bc62d422dbc59d0b3e16dc5a349c7837a271a70bcc390b4e325a6eec6330b3a188c2d083b11b9f100c1b84db198262dbc09e8bec9a870eec3064c899742323c12d8c528e1f1c3c1b14c6b876e112a4bdc97b166d2fce9ec8af297af17d4a554b1b877214aa514ca2901ca2bda573cae716aa43445a74ae78ea24faa56fca29143a17945104acf9456039457c4abb8c5218c43474a5d80f251d49034a399c6e2bd22dcc9b30b722cdc3a78b548b731d342dc49b396b225ec3a88b5693531d344c2c27315b125ee1398ada92330edc2a684de81a7034c2858ad492230c7446d48e981fe20fa454c6f72565225e302860700ed22367ff8deb08163fe2442c70108b6206a42ac06100ba135a428c6730dfe511a425c40b1af921261a08742908f17cca27482d96ae150c564482581e61ae45aa481b808a01242584813922624440124801865a48c481090a088c30cd423047ff81220254328937c8fef035c8ee47b59f6a34f40ad8e548a130c6c044918b0f6906d628481b48feb43949dd82668fdf0a2c7f647d78cda077484d430585120c123dac31b233509961e1918c84bb099430b825c8ef71cac22986d90fe91dc60728e588ebb15243a24759864a4712387d37506fd1b760a78d308d9f473405046cd82d63762358c0e506be3912352c3ab071517ae07c82c6846b1bc411a45cd8e62515427c45ab8dd61cea2d4c53909cd15d610d86b08a57167c2ce860e8a4b43e40f5451f8b2e1cb410c9424890b1bb42a0873a88af0f1c3b8442584260bea1adc20520f10c0610681ce846b199484d422b878e4a4a0edce171c32095c6ab41bf89b203ba0cac671112d04b60728e1a81ef1cc4a1840e78d561a8419587d72141038e19d927480f304b418080e70a3e09cc3a884e108ae11ec03c80e301ee38ac21440f780f21abc07384570a3e138423d81da81cf039c55c86af00f2039c180812d01c6296c0e18a370676522c3a28ac90a8e1d4413940e7825a0c0422b84b708a201e407b86af037e065411a82730a4a1d440738a79067214aa0cac1bf060204b403c86af045609cc0ca8679110a29aa115c0790d5e028c19d80790d5e4b8409684250cda1abc03c830108ae11ec86785590a9e03dc25b84510a3a039c05183210dce29dc517809b01f2479c244882906ea201c8e1835a837f04b41808457096e114423d86e700f203dc35986af0e5a070c11a82730a4a1d44073852b0aea433c338854f0b521094525809b0cda086c0df8a3306b612841ba917b090a08ac89b88288b53115c03c86af060204b407b84b704e61d44228852501ce0cec295457586762932295d0f901462d2a11ac12d0602115c25b845100f203dc35781950a56039c28e82348a5714ac2a382348a570f1458f451f85c60652073c66501cd11ce2a38744832b01e4357830108ae114409684b701ee165c0718425032a28dc4738a2f11d614fc336821b0652039c5258673256628fc09c8383280a18fc32082691d3e147a0cac0e30602115c228812d096e1b340e18a5b065e03e404d853f090e2094416881b0f26065ca24819486b701e433886b30d5e06cc2ef835b0362128222bc2e3060201e409684570ef6105a22bc07908e60b8c180812d01ee1abc295851f0ea209cc2a491e90d5e01e4096830105c603dc239852b0a3e1d4413985490e8a0c8435a875104e615248c485e908ae070c52d8a770136529c42585cd10c2295434090f529d246f453544578cc219042cb8a2f146e1cb410d8383147e53a48148a3309f60d7c22b452b8ce25334a33827325c214ac0e188e911ca28fc0d08a368a57452c52d8a6b22620f1c41f880701fe46f456f89a68a3f0c0403c812d0ef610a2239c2e30849105e20b8a3c885329340e18a78884b0c0403c812d13ae070c3bd89dc882f070c5324415807e2c6a1c1c72d069d0dce33890d486bb116409c84ea837306e4275434f8a7204e41e383730fa620fc130c26124290c0680880e314c20a2c4f68323025a1ba410d830100f203dc36686af155e19b404d94a915d619cc8c492b30a3a152456a8ad324a21e0a0d0c52d03410c0656c80e314c201e40968aaf0ea22bc4a458a3b209227b20dfc5970c8e535429541a1865204e41e3820703421f4c41f81be84c31aac27541a18342026c33683c70652086c39685972102201c1b980ff2392099c8de864103ee1094998420782720f1c823878b2176407c0dfc4eb0d5642820dcc8430f26065a071c77b00f3038c03c8af8836719bc97c41ab8136510429c8ae680f3038c56680e3025a03dc36681ab16ae06e489f8b2508a614e41e382631556193c501807904e604d427e9131107e20f440380ff103a46f44e68473083a4f141ac85151e7501e60718a0301ee))) (q (q (ReplayFast.packedGroup 6 0x30c462d8c9b1fce45b24b9c0a900de0b4464082bd007e1e6c2ce859f0ece0e2c64d937f15d21c8c6188c9503520e8494d8c93018a2e4a4b3c6bb0d8e2f2c1708343182624be0b48bec91df11ec2cf85a108fe120c64a8fef192123b60ad8c6891bf0d1c60948d7816e02ac6498b9300863e5a46ac07b015202821c5c39112e60e641c58c90916301ec97e4415864210523a4c355192116de64c84158e921ce40e343c9815a02e45c642a595de2d1212fc5e50bc62d52101c25f02d205ac5bf41ed8b3e168c10181ec84bf2f0c0be8b84844728ac10cc31914fd076653f94e71455071e0ec82230b6e071a0b2c16515f1071e0ec822318fa188c10c862b0d1e319412f82f305de26cc1528b570c4618d412582f302561aec36293171cb20edc2c1857d038e206c71742a58b3a168c0e78c3f045e273212fc1d90446319463e8c8f1286314c31186350b3e2ca461f824b045e270c4d181dd1331088e647894303b218ac31a859d0c46167c476825f054a1a3c1118b4d149e0bcc0ee8b29184a092c46a42a584be23b464786350d8e167c1348341061a0a941e48b4d149e29ec379866706464efa1e4c20f043204ac64782fb0c460764315868d013e0edc4c890fe854b083c10c812b03b218ac363859d0c46167c35982f328ea088c3468281076e43fc4c4896684bf23b410c812b03b218ac36386230d66097c10782a505e651d4111868d05020edc46b8076854b083c10c812b191e0bec4ff862304320764315868d0502027c1db88d72085097e476862303b218ac34789fe8433086431a86c7062508660ec86b30d761c9410c82231972323c4a18c5304be326c992807300ea0e441d882fb195e0a944588c3f005a31f41e49317068e308c08b80bb188610521e4ca4f16aa0f2457948b1844607649a18bbf1c8a300212fc1d90d661aec3928219044632e412f9343177e11bc57c425f83b21acc35d87250432088c31a862304be092c2dbc34726a6308a12fc6b30d76076439282190446428c63e42198d661aec0ec8725191e18ac31a86c70b3a188c2cf85a30b421a34347826904fe0d0413d80d1061a073c46f821925ba10fc1b885b70576097c64d88b11971097e2ce859f137e23bc56f8fed04bd237e2d1859d03b2188c315868f04fe09ec0e786c70c6a0d0418683470d661a3435d8725191e274446f89bf11de271c11b8975125e3a7c1788ff713a2237c2d38fa30ae232524e3caf718e925d65b1857116e5237e9968cb88b6f323c4a190670092237a1d2c9751829088e2db859d0b3e2d541118b4c8747271c1d283a3194d271e9258cb887df16742d083ee92eb301c2e38c2292e70e7c1d28c949287167c2d181f0925f29d45a348ef8b3a167c5768ae491db16742cf8f7e916331f436386b3057649045df846f14210c067d18c2284bf31d4634846f175d0766180825f05e64ca42ce859f03b245b41dc86350c46092c45848d59686271c51248b18b3a3a7c6198c290d022d5a180c2130b3e323c2d181ed0c6a1b1c1a0830d0602311c3a9ca5314060c8c53f4301991e294c180859f16a50c060ee8a0283b30c042ac825f0e461c342cf8c8f0b46084c0f686230cee235434581d905f20a0495041d9991e1aec362859f008a010c02488b111de25d4256891d12860de464e8c4d172a327c5e683a103b202c48b788a70ea5235612f86050e46167c64785a3042607b45a888d511bf323c2cf804511de25d446b932303ba250c6278bc70902313246ac25f05e61814180862b0c461a4c220859f191e168c10981ed20ce410c476897311aa24bc0ee88df17511a2e2ce859f07724cf2180c25f0e46167c64785a3042607b42ce8623140e0bcc17c932914322f041dc916d0d16291c1808a21190e31642b88257181e2cb45c843018b3a27e446a88d7060201dc06789d0944316742cf83b922da1a2c17c87230c46096c12a8a21171a2cb606780432541291e5e0859d0b3e0ee48b6868b04be0bcc9948c8f0b46084c0f686350c4630941258e9e9433323c363859d0b3e2ccc59689f5148628640ee8c47184a0c8c0de8a71233226ea510cc090ae2317a503c25f0e4618d431182f306820d0c994824b14422ce412f82f326520d0c391859f191e168c10981ed0b3a281c990903513a20ee40ee89f911aa0c02503cc8f0b3a291c12f87230c6a188c179834106864ca4503824b13a206f44d14a218b3a167c59f8b331442270c0de89d098db084c2ce859f22da31b48085035989e15c46034bc184be0bcc99487230c6a16743119321068e092c74f8c330ada30d24e8cc350ae2300a180c9d111ae06f482190351331097e2cf859d0c12084c58d8c8f0c1e0eec1d783910cee2f042d181ed0c5618d43638623278a1a4c180834706824c84186825f21472734621c31b14fd097e9a88c0b18ea31cc6158c4318de045c05d803f03ea015c8848817081610cc5c7930720b1086659b89bb166629c44fa8a430dca0a2c10c866703ba0c8c12f509b819242469c7808ea0cb0eec4e54ba3a0a2053c09e8ba29e77084c58d49cb842214aa4dfc59d0b3e272c4df4c8f85c628ac5948c8f0c6a167483283151e753a7e74f8a2aa0cb18d43119090978316742cf8213178141665b68c6907b631ca5e0c3b50c1d2e065e08b8102e22f72828d0511749411e10190bea05301bc036852a9e77) (ReplayFast.packedGroup 6 0x4f46004381870200121b6c0050e920db24e3c2132179270e9a18b6486db00142ce85a10c460db43198dce937f2fe409d8bb8892316742cf85e90bce255a20ac9bf028204fc63b436d812e00141b684911386050420a49c3812e26fe5fc815917c912462488004934702e40598b6a933312043b64989808200fc626455b8ab632824bac0bb15b925ce600816917b5235e65c9363194920365838b0b0bce179458245b7a35e0742138c3d506e1025e04b80050b6e09c23bac21320cd16de00285b7000a235c3ba93030d7618ac362859d0c4616842bd8741038e12448a7868d06e20ea489c84a711611dd6981859d0b421dd416b880c8eeb03049ae877492cf19ec98b47758c4618cc3ba44158c4618ac346914f195232fc20a8cb2925f0d0c3a141df83be2cda46fc11b034d235e3a48004916316742cf82a50a6632d4660871304be2d3a406cba10c4618ac346914f173210545cb47eb8e262d520f2c58103c91e6e2ce859f087245b23c0c2d512851dd6201879a8ab732cc2408bd4812f001404b8271813a0db49818270813b2f745b181491815025e00280970f024c0c1f783810ab602749929357219215ec3b38085156902760028381085a02722adc38126061aec36284a70af616da216c42d028a050c5b6442d96ba05245d743818b3a0ea204ec0050f020fbc5f88bef08164c945f7800526062fd435d86c500de01cc9b784a717fa11f455a4097800a167c83b80050fd6156c002859d0b424d2498186c50c6613dc458879b11ae0e5405883d50c56025c35d859f0b461244992807521921564216914f1022203456587dd0eea0d0c3a1855703d611ec1c093af249200043898c890139156e002836d116216742d088df26064d240c286c50d76129c5fa8bef17e22fe423e855b0b162ac2477c00511db16742d0934891bf2ff463d859d0b4205349a48cba916316742d088b106e2235e1b68bf107ee32a40a68c729163167c83b840b0fd72fbc3cd83f71942053463747b38c561674311859f0c12272c349479b8b3a16841b8436d8b3a16841d8836c8f2b062c5ea47819bba4c92042c0851956102c651476797b21d9c23e847f17991d9e64f848317a51d261d893248d832e9460d815d16c51a9606790688b6f432499244918b3a168416b4271a64a0ed46118c19182e1aec31586230d661242042c40d08223272002c005192e2fb40a68c68800b00145d9935717da02141388c130af632640c08bca89231c9434684158e2619ec5aa43998d761b141c8c045009212b21c5c04323d902160028bb304e2304c0908bed034e031c0608085172605f45e54355818e069a138c00517664d5c13842bf87e6146a138c92f1795079609090c083c30edc9ac41df8b3a167c59341a9a856023a07dc3f323590356063808f00324a2a04cc59f0b421a92042c1210066011406b80850182069a002c1df000a033c1a18c810fc21aec3158581082a3262002c0050f2a00ac04c8c4b007e03ec0f28c5b03ee06a4609811301aa095c5c9925b035236c206acc930d0203548b041a983ca316c04c8c4b0686320412a862b1926188c349868113f903ee649859d0b4602f405880b718b62e4c5b79243116231a46188229248903561c88270800b001404cc205217d00160028c4b03522f2c08688ed005600fc1cc87670152026446b4005989606a45e5810d11da00ac01f83990ece03540028c9281ab02f405d88df18b500160d483991796312c3cd87eb01aa0edc1d583b9192a324464d848103c2171c002837e81ab312c0d48bcb021a23b4015803f0f020e643b386bb0d8e1b042cf86b301aa3254991835519220afc93740d5989606a45e5810d11da00ac01f878107321d9c09580d508f623bc64c857d09ad035606a810d01f60afe15f8c8106820e2c62d43998b3e16841c88271092216dc64d8399071232422dbc2130e462c6a248c3910d761b1c360859f0d6632541cb93230e9109c62ce859f12ce324a0d4c271190206a41a08c5a835309c464081a9071702e424841a9989607dc0d48271190200fc3d9802b071625cc3b3438b8b3a167c1c8838b0b6e326a4b9c11309230d0c60941a9823a06a4625803f005616742cf849118b607dc12b8b9302020064050806f015203040628c131926044c3b3896787424d3c64a872326fd12461388341190109c6190827109220cd40e344918d7618ac3a1427198961ecc0f28c5b03ee124464980bd0d0209c2248cc4b03ca316c0fb862b064204740d487b30d7616742cf8743038e1ce464c914909222e4c64d80af077216de99d827089230e2c3cd87eb0b42497c64885c703c200149e441e5868e077e609815118d106a662586bb0c56259c1688c810b6e0b4464082bd0f3616742cf81a9022604546098c9509221e74648801903be326c39183bb26fd077e0f29295172506a61688c81057a1e6c015859d0b4625cc47681df193625d40d48c311652082c0e7919318d2167c2d08bed05fe29dc2e38c9109460e3a4bad29b11af02945c941df92e60b44640811d008a0af401f879b042625d461881a92536077c5c982550142316c004807b271e2dbc1c888d70ecd25d6109859d0b4600d4574807716360e446498767016e02f45b7924318b523b62ce85a303ea07dc6188c5b248623b45b74973823a01142ce859f00de25cc0fa81f703f2)) (q (ReplayFast.packedGroup 6 0x1d2c4c180630cee019c129828305aa257c2cb864107ae24044aa88db006600dc18c86b112550f5e031806705061fc40188035006e250c32b88f52822101427d85111296245c09b83c72735094e3a5898307ae240440b895f006200d412488b504da1a0c47788db1222094a341c033006223d418d85d38ba638d21ebc95507ae1706a0788b487af236c321874b130619743948031006a00dc136891127ce02243d38d1b16d2349c95d8877037a0f5c341895f0bc217024aac74b05e6260a4a1c031006a087c95241c581ca2bf202cc0590016002400781c4908f19bc42348d58c9a2352477c033006a23b603c902e91ab00d401b900a8b7f0a1c2df48358c5210022e0c6db0b81205e36d8653806a00dc32985c285ab00d401b82d4885b00cc018842d10f6386c019803128591fc64a8874f12f11e6e01b895f0e4e25e23c0c6f90be61c923b8c35f0ee11d264c1874d12a116fe2cb911c8a0f06f468e44c19c46344c0a18ee2885b00cc018911a87eb06140be8e9487df36b40c08d6a879315dc3a043a59db648b474443a382720e2e98784e4870338941bdd4531dc90db67ac94371c490b5636d91a08573336c70d813d1c110a761bc908a8527239c0e188f484e3141c4a5426f806a00dc32994610b7e1b6c30840f78e1201e414980f6845b01e4149947483f315042a1890883db14ec2a1890a83d3020c05341e584ae09ba0f1d1d900f24e320efc2412321034e19d875c8133146c5848514809b2b9c0ef402981a651c2001c0990052049c0268003006202a431a862303c607949a180eb0496004c00c820f209a02420f2c6bb005201340f185810d8a16241388767095a16042c48343016a2b4a0f1c0a90fc10266001804d235a0fcc983802901320d1c1678c61015e2e6a04cc003009a46b4054808f0c560fd401486bb0d8a1acc13885810b1210e421a84ad0e821e6c0e38725116101360148003009a026436286c701c2012a05ac6bb0c561d040e3800506b22ec439c8bbd196901360148003009a012c04cc34724f22e340588c5c809b4d0c0148003015218d400c8347201900a60018029009a00a4001809900321df4027cc1b009e2f7204cc02917ba000c0258202809f0534605404d982e02c446a8b84809700c42d185a10715000e0f2822d000602d40148c0901524ed405a8bad02862f8a001c2b903d207e404c81e5005200141ac859d0b3e1a2c00182bd03da0d1c5e18c1918460e9460a848116063e8c9a18ba28007411c15c868b03d207e404c80290096013c026800505aa0d1c60c8c07074a30541a5848106fe0a743f8800303c50b560148347178507e635d86c503f212b215cc1e5016a02dc01482b883d3079405a80b7005207a415ccc17068e31720f4c22d015241a41db81e5016a02ac01480a9000a0d642ce859f170a302402181e90d16411c1d29103006a0c044aa422d83ca02d405b8029000a0d6431986230b3e08b415c82d50b1202642c1857d1786302460a8c1b183e1a2c823848307be0e942028a8e85ab02d405b80290d7618ac60b8c5d0afe32ac3a081c70e720d1464142b9800a0d64319862305aa100415c42d58d761b142be81e909610ae626384c9000a1aec315859d0c46305c62e857f13961d043468caf0572071a116c1e5016e00141ac86bb0c5618cc362859d0c46167c2d0822d095a12ac2a481c703d20e245a88401195e45cc16a422d83ca02d4014800506da0dec1d183c9045a2f0c2c085870ece0e045ea43c9800a167c60c8c5f0b02161c34590470ece32cc92483df151d0e8e00283590d7618ac3198623080a10e42c385790a2230243a0868b038e453c458422d8ab202d4014804b009e00142ce859f045a302460a868b208e0d2c24083a506fe2a3c58187e906be20bc260422d800a1aec31586330d8a16042c387670e8213c40e38381197600140c0822d08d62fe21bdc36d03ca02dc014800506b218cc3118401182e2f3c64e8ca709020e8c2bd837b19550e8e653800519520e061ef846b15090dee0c08bf086db167c2d0838e84e3162413842d58d1a0ae654f82a484e302640fcc3ab264507960f2842d16c107960f28b71017a2dac014834716c507960148b6316be2d840c081e516ed00a60598029015a2d6c8a4934a805300a446a89748053168c014859f262202b446a81f9173207a45ca800500521a2c5d085a30b3a490c5c485a70d76167c3598b8b0b8e09c43928b3a84e31a2c3898ba083f302b446a81e9172a0014014868b1742168c2ce92431712169c01880a90b3e0edc0fc8b8b0b8e255c88141f9808e440a0f4c59f0b4220d204bc34b06f500a61e4925b134500160029303000a16742d082d7000a0db42ce85a1269200a203dc59d0b46310492181e8805300a43a481f900f6025c138802903e642fa138cba9029e2d9a03dc029012e4d0c0f4894305aa25cc9a181e912860b540fe8bc502d22f82014c00506da025c2ce85a100524d2402bcb73027a2fd2014c00506da0fbc04b8199264200142ce85a104e200141b683ef012e01ec1b6800507de0e8c3a483810572025c08b88ef00521e0402b8817027a0fbc9408bf08f030ae404b81170052015c40b800507de4a045b84029805600b401489c316b90ae64c48781265d01ee0548975269601ec15c474991da1d245bd48ed800a23b41b64749812e) (q (ReplayFast.packedGroup 6 0x252411a834f13161bac28e9231113a245442989490e5600b401783c701fe0bcc45988d904f61b5c34a85e10b5d0d3e2a48915127a1bc43d193d30bc607744bb948b11c908d6467894b12921cac2cc8235131647bc94e8915067225dc4798641069d08d646788ad005a08d449e84c905e6236436b82ed11ca4d844bb843911b508d611a88ce9297252c4c592c5127a08d619a8915046a07744a8c2ed11c9252e016854723de4a7419d892912ee239436a93608b5b00b401785e30b59072613d800f0bf6072434a82f90a99250e7f983db1a8d00260048c6c9233002448c48978012225a49fc009279d16ee00485ba8d2f002434b492b80122b8a48bc009216d244600491f8920b0024a2c49018012413247ac00921611536004854c91df00247bc429780120a5a473c00925dd236e00492ea91ab002496c445d80121172468c009201d09d600482749193002489a48c7801231fa461c00920bd0f3e00483ce917b002480448278012209a45dc00921fd22e600490b8916b002480348af8012416a012c009004901de0048076910b04444cc453d81f20f1c22c809b037108d611a90b30a7921de36286bd0d861ad49e3485d80120edc87847ef864a1fba427c5292129205e19791fe80b304a402c47f3852a2972103c329040d0abe13982ae8fe31b0c01840278842009a069c70101a51f9e20e896681cf19ac07347a78da247923d1c6651ee10aa636c82a8812f0e4c04b475d8e021d723cdc66f17ad1e0e32e89ea8edf01e462b42bb80f20aea370c0790dc11da62a588848ecb01e493246df8dfe534a358c53f1b65194e3968a8a8c3f1cac30f464d86521e0a309c64f28f5183619a946885530a2415445c18db248aa2bac72b2895141e36992ae89bb1b4c52f44a58dbe1fca24fca9f000910b63219438883700241dd821120bd0c8e03c936c859b261459b42a788b2122c901880710510a6617080df276d0a4e098857484e305ac6be426f8e962cda0f2c1f70ed20792129c6af0d6a12b2116c049008a116c37d84ac83c70124022845b1f3506f6761840b1d95068602480431eca36b42058f5e823b213c95b861a813f12548dc4069823a127c1668101020e129494b40678136198420d84190c3a1a048e440658012410a031c0091961016686484dc806f01bc0368610806b172442e8412806304940f140278782197c209400f8c9a17ec885400d8012011488b400ba37a44ec9f94009801223bc005800d1202234447a821b001e239c0138c710fa61e8ca0788b5047a002ca0788b511a223d400788e7004e31c43e990eb001a094c4c6800904da25e402c895f00621bfc37b896f273a260a018c00b281e22d44688253131a09b44bc8031014500ce6748171198900c601383430859009e47a800b006200d4124831b1169003e11680088017002401b800b04d2003448088d104a62634004806300ce0a0c45a88ef291623d44738217063608f43b28c708017468c005827b12f1003600480790ca6002c4bc864f04a62634477948b11ea027c4738983218624aa005c8d1001609a42e0400b92be19dc03380690016184c468866104a62634004800d00ce23bc11688f520f2239c10d8323283a448c4b7400b85e6002646880690d62002c87c80670f3600cc00480630142236c2838917120225bc137895f0c1a178c0de88b5128623d404d83291bb5002e358833b0672002c4c182931255002e46880331202002c03180690a0e09c422586b1067200c40138037102e4a44a3388af122e254447a894b0342257a005c0690d620a9c19d806500160404006800f070e0a643d34271854e1ac419d8065001604043cd82710ede1e9c034800f071200cc2838067117a22ec46488c3102e0de407c88c70c1a3b123d3c069001e0e244b7800900c6028448b893f01360de407c8d76854f1ac419d88e68067245c468806300d2141c1ea84470012028446d8033006a1e9c04d8db51ac20a9c6e547a788421e6e28389788ee318ec200423b84da08ea2e0c26d0b811dbe37b8069001e09c41c480650016034c2a484c925cd09c6006800f00d20f1413882988a0f1dbc46d809f0c9e188401b8727006200d443382530a0e1dc44c688b525ea0c5c47a4507806200d44338253291622e44b2850712091dc64738067001a41e47bb80370e4e00c401a886711a222d44af912112dd1dbe03380650d621d26a4582fa8d63094c4c646838d0615b42b88e208d0739842b98e228c971c0c19d87428baf053c09d8cfa837b018c01a8067045209b40de82831ef5103e0da908522610f5e0ee823485ab10844b04271a31215241c3425384e2240449582530782245a129c25312f200c401a82d510ce22d216ac27112020f5c1af864704a625e416a88d10cd61ca410b88730ede1f4c3f3901b11b608b447788e725a623d21ebc2711202234420788b5042e192c1eb440f806a094c4bc803110cd0f5e12989790f360b54468866b0e5221cc44e89830dc623449188543122d0b562cb859912be23544b7427184a625e446880370c9e027c48b8749130642a42eb86e309f624ac4a58453066a14da129c8d10cee094c3a5898300c6019c14182d512be165c32083d71202255446d87f100ca00cc00580370d0623d42f788e7125609c41af80e5020237e435c840e84e324041388033006e24ac28c87708d07) (ReplayFast.packedGroup 6 0x2b1e32e8ac681673bdc0598dc296b729042138a3692bb25749c88520969b189ca224b47a1a24fa459e4b45808200fc01d8dba96872d0c0b4816f1da12d0e74181751e5925ce33f8972967f00141248b6b18aa31944a58c2894234fec75643a594220e9257bcaf71b4d0f8e31483e2904316844104b3b82fe3b624b9c97302d205bc7654b399b1a05c473b4ae982f235a24b9cf2102ea39ea05cc0b915d10e961d289731b06062473740bd817a2ba2599ce7102de3a92547c16902e605d478940bd817a2a3a4aec95d03a6168c3654b2f845e26f2596c459284d2c9e79c8ef702d23a8a585cb0b1dea06247384b0b830605f475049558aca2552583ca010ea227ca54fcb07153d2c2673e81731e1d254e3a78952960f2c1c0b581691aa52c1e6f9817d1aad28464b98a1102ee05cc6b44b058cf63a9a059c17d1d4502b6697867b1a5102ae05680ab016e02c466340ab9a2202ac6d340ad816602ec0568cce96070fd454f4af79d1e062c7b24af382e205d46e24aef9c4219ec7144aed808602fc03b4ae9a49e49346e14ae79e7219ec79f4ae59c8219ec71c4ae39b3a3a140c58f3c8ca71bd43294adf930e1d2c4c846258c4a18dc2014add9c4238340b58d60821b044c0864a9f9aaa38140b88df0951f02bc6d34a8b9b222a160b88e7a94eb08c44de494984622522442c03d110929c60bc81711da1299e0b88cf6821b04540868e90821f043c08b8dfe9443095412c8d5893671a046a7426f8cee26cc510826e94bf1a047334a5d8caa1b6c816452382524ec2211c5230845293e31186330801291e68981491dc5289668b8ee702923d22510c5590e9e26ca482c29b12091f0637687c083cf114c0f344698572055423442c183ba0b0250ec3c3282528666cf8ed902fa3a1a43dc1450292335a15cc87b0571284673a8edb02e2362a4b9c973030605b40bf8d6a92e70e940b581691ae50fd61f783f502d205bc6bf496f92de25ca1f7ca1107ea0fba508cd831cde062c7734943883a28444a18fe494230f741ec8d40940f211c53b461d83ba14fc1bc861c93f303e474d49eb8c120ebc83b92f68ff711648b487fa88ef1b6423b49d1824e033c03144e588b214d4272461d813619b487287f50f8e187459749c38222120426249a3a52e4b6a4ccc12909ad0fd60b583f4931b01c461e4989a10248724c2cd871dae05c473849839bfa38840b88d6093034e04810848492f3114437a91de92ef3d4c72a813b1e210a8e00d82a292eb03cc893816902e236524b9cee70ae63c824b7c5630aca3b824b6c141027639aa4b5cf1d0ae63b8a4b3c17f1d292596098813314cd25864b08d5119ca051c683496192c23ca40ae8e1292c3050c0a58e6a8a131434098819f0a110a8e00c82a292bf067c91f41d585ee07524aec1af03a5255e0ad81551c4d202636a86d914391e6e04d88088dbb1b749318d0e8dbb1b740a8879a92ab15cc2b88ffc92a33ef4726846f1f95252e11b89498b4e26f249ec06f00ea0a0a494c18d1ce5245648a86810cfa3c8a48acef70cf63bf247fc67d1f4d0c9e1938a71295e290a193d4b706560c9c4ea42c18dde0b02479c8f30ae215cc7ec48f39ea215b47a748e99f1615c479948e59d0205c46cb48db9eaa3aec0b48f128dbb1b7472148b3834a068c0328897087e4ba2445c441087e01923acc28b0eb204e445947ad83ba199c197821b05161eb444548d980da41e2459d1670f85222619c875c8f5f199c862479b9c3a055466e4663a88e25aa31fc3b506a30d441b745f7841e082c12443f187e20daa0ddd37d037515a6313862f07da4df49e545218b3a1b6c36541e783ce14848c043cb865648ba0f3c521113e1d3c0f383cb0e7619ac4fe43cb8dde1d343a781e716aa0bb452641e783ce227c29083cb0b7a1cec377845785da275a1e5c45703ce0f2c290889f0b5619ac39d86ef0ad20bb452545698a421cd42b4855909c228dc52d8aaf066e13f444445699eee1ca417683c7145e456451d800f0bba44c452288e91341115e0f38521113e16ac3d787290ad217dc335821b0e761a7c3778a4b1eea18fc22b8a368bef15a444f852129821cec37789d68ad30bb40f344ff89fe29f20f3c521113e1d340f38a7d0bee1cec35187d509ff485450041e78ab21cd4290889f0e9a16ac5a788b30cc629440f38b150e0a1e6c4c383cb09c20cdc2a98fe109fe159c2b4856b15523f7c7ed8f55025210f403b48cf8e9a2b2a331c521113e1d3437786629167148444f874d0dda198e39d85f78cd628022d5c6630b550f2e2ac920e83cf079c2fb947286af0f2c1ab48578126025400c9218909b0ce488f48298672478497a48238df613248a247d78196111a33cc6f70cf11b5e36d8724846b25b411a898112ba1b6c36b898b0dee245446787d705e61c9446c85e105da239419785ae8faf12cc2648929127a1bc41bc853f211620a417690eb0fae23923e0c54101f2431c2d646d793020bcc46c82ed11ca1b5c44d91eb12291b5e143802d00561ef415586d9125116c61bc853f1bc116be14391d4846b08d44c0434f8df650ba11ac34f046916b62a09040869f0bb4472834f0daa24a21a7c647005e00b42d888570f820d3c17988d8846b25b44c0823511fd0d3e016802b0dae0a1c1554235919e08d44bb86410b5a2134411938712a108d621c88cf1296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2944418105070212bc33b918917224de42c280ad14be057459c488390f619f4291ca711b5d144e1db910c8167245428980b317c50e0617983808a43114c1c54381820a0e041a091ee88cb2b141e38b1e8067053c01943818cee04148aa8381017a0ecc291812b09ae1c8c3188621049e47bc19c85210dee1cbc232843b11062b9a232c3b30256135c9788464817b18bc31080bd0802160c600487b92ea2b8a290c6f70e5e047c081802101be037429045238c5e188457990390a4621ea579c5850b1249f24ccc583088525d657993ef1d4921b6436897527fa05d45bb497592ea05e40ba81531aa525d69fb815d27f1144e33d86811f563a9c0c58dc6870304148aa862f0cee25d435a84f913322dfc1c084d1221a49621c0c999020a455431789750d6a13e4289838096ff26644ba810522aa18bc35a84f90e3a47bc5bf833b237214648928591229209c25bfc67708862f324ccc10522aa18bc4ba86b509f21c748f78345133110462088de293334d544cc858513cf449459c497593ce25d42c282b896870fbc542867b1685175e5ae86810bad25d64f384d309a204148aa862b0c5e47bc37b872f0cee13d48928b7f020a455431784f5224a47bc9aa834512ea2f025bfc591088e031419d929904e1279e08291550c5e146c27a89e696bb2d747068baf1dc12d765ae8baf027a337a5aecb5d1c41279e4f38b7e96c3260c57b814f16c12ef61db840696c333cc0b88cce92bb2f4c75148558cf61a047ce45218a422c4230ec32f0c3911365198a37147629147fa8a3c820b113442a857d0aee04144ae873d0e5e2ef4018495d90aa041409285770afa15fc226895d16c2496c5f0d37b080d2d869af83a492bb1cbc37b93a10c5600c2082c855180e496c2bb857f020a0cec8dc8271153e1e760af8bbf028e3b62082c105089a21542bf857d0aee301c5c98b3324b60e943ce811f23724e4c38183b317c11196172872105ee0bb40329393002e11944ae8366820b21542bb857d0afe041433d872316c1301e42a857f0571215642a8677180340e46354bfd805209c25f0d3df0e852156257885524b62f844f38bc392e62e061a083a490ab12bc5f086f72072215422689e705ca01941d992910e860d0433f45d78bae40f2234cae7122a2f0c09d84688407080c5c04bf582ba057c67e4bf18286051c0a28d36979736645e58f1497db195c1274bcb84b63bc205ec62127ad02e605c80bc950b2f2c5f6816b15092fb66c881691af12f162618e7b1b22062478644c389862f146bc44c3830605f475a40b3898602ca5f0c2ed237126664cc83bb179b144c5e64bc79ac237f40be8e0c95cb2b9452044c38cfa05f4766444d889a15dc2a38be1224a2c9c9cf84c31726024400c917d04e1130e5f0844d0aee151c8928b270afa13442698b9705ca2ce2226c51b095e1bdc397854f21ce00c433b9039089a2f841bd8105273e024404a8bc70986088403f82450e7e18f25f0c57f13cd193622c864c846f3b4c11b8ed8972f4d1c13a93e092eb1a045cb4105820a25d25bfcc2d164f2e145bf8f468cff2b9c48a81690cfe2c163408b048cff2b9c593867d0cfd2f6609f813b1c9d26ce84783a4815b02b433e89b297a719f47664ae58ea229421c0cc2d0701297e572867d14bd2f366168b3997c22f62545ce8b167205ac0b48d7492e726145f68bcd17a62a2a082c973020a38825f0c68117c111361db844c8cff19fc48a4bef8cee167c2ce8d430fcd130e3a183a50c5e047c261497392e625d25f6c68113092f8e6e1867d1bcd2f8633d8fa897b33e9433e900097af08348bf4bd382d605a43408d78979b1a045e54985930a2f340b581691add2f366ce817d1d092f2e7478da702fa3b8233fc1691d9911a6572867f14bd0e8e22c83a2870311a41c049759e3e398c09d8f6292e7054c0a08e0c84e325cc4ba8271224d2f1e3408e3c978724545738bc3027619f47334bc582fe374a3f3d3170fce19f462e4bc39dee38e409d8f389783398c6a581431e3d2b9e7b38ae6977f054c0ac81411c112dae5b58f1502d23af25cbcd2b1f32052477c4a7194e22e5c6c047718c521dc25ded30317592e267e88f09030a3742451c29511452e165c28b891a6e04f47824bb3829a058467c4b85827e05645c24b8da29a13e25c5cb8b176638522ebcb8d0bae04f466c4bb3829e34225d8cf091c9e050c69d4baf8276053c6804bad8c4618cc1fe48358c4618cc20243cf861e0f3c41a8310975305147724105828e3b8206bc0d702092e8e874912497330ecc8114b9782ea37ba599c07516652e56020803d1d192e4e037806b09b52e461dd8611166701c426d497392ea39fa441cb4312e62ccc0ba81691df521ee635840088d3220c708813d19c50ae623482b910f651947024b8d8bae381a5c5c13b027a339a5c4c157028233f25c2c1551a092dfe68a81491dc92dde67a814f1c012dbe9ad804e96d705b40b98e8284a3188c31a825084830904122863c96d3188c31a824e96cf0ad40484b659c8e04ec7804b6196c22d940a881591cd92d967e781531c9d2d867a58e2902be3dba54bc627237d1d7e310949286f72a5c3af837b19ae05847124a97952e05540a8815919c52a5ea04815302ae336a1bdc15f06f51d7e686875f1c3517a62f485e7152d2d7e7148d1902863ba25aec1431a21) (ReplayFast.packedGroup 6 0x46d43a782229337266c4d2831d141130f661e8c3e98870f342214c418632296a1b4c06f06d130fe8e78a4c987b0ccc5264a7ba66e26824ffca7b13fd30ce03c92a898630cb41998a2e82cb05945ac4c2985d60ba403b4c2594aa2aa41858a32983f15542ae4c17865a305619a89dc8acb531c4ee455d8aba159244bc8970e49304e21e843700ed0e1603983848acb304c2b085651ed1303e10e80248abb15746074c13a00a15c47b64c11878e456c8bb4c0f8ace15ac7b54c09908213aa5bfc60516fd301e7898e57028634fa600ca4d14f22fd64fe904915912f8e938869283671c140d94bd397a6389c68b81431dcd28866a68e6502863c824ccca211332095412c8cc8933326646664a219442050c5f0cbe104aa09646c24be19b16095c7774a21944238c412b8d5c97a72f34709813d19c92f360a7813b1a0d2f063378bbf974647da5b8caf50e9a2be21efc00507be0f645b847b38c56188c3d9868c977b19c49e14baf9d9e51347944adb8306062473f49a993522b6a183cb23060e2c925d4c12528dd2e8e1dd83b70d292e7e1d98bbc873f00141cf839319492e263278b8889c7114c271427d9bd605ac794427784ee09f403b4b978c4e18bc3494b918c9e1a4a5c4d2910d251eb604d87ac879740841e54509864214225c3c2870b812dfe2fd903f112d29ee53c832b13f927fe53d832913fd2c2e00e8b1127bd28469fe8a111d9e05c46f54af7830a3682574cb0b15ed23961fa8da51d1a05f476f43f587ea363c0b88e7887eb05ac0b48d7687df0fd41f788e502ea2ba2019c13b00652dde5bb8c2117be06145c34b7796ee2ffc0bc8b8296ef05ac0b78b9e8a4304e42904b61990a1452582c14312292576582895c95e72bcc6108bdf030e30425a1c0c720d12c0e22d902a85331b2414c44fda04a50020f3c4fd03cd270e1cb89c28c6f14e49ea45918de24f4a103c539040d15a6063859086ab04841aa410f8226043a1f8c3b107e107d631b8568838307d40e0434f89920d3a3f8c6bd0fe11b7e33686de83cb00fc0f247f5865e1fd230fc66d0c3d00d6332803495ef37046b7817f1b0d2bce579816f02f62faa579cc8d02da2ffa571ccbd183a05bc5fd4aa194a61d3c5204a9b81ee0cfa508c17502f235f2297c16f02f23652211d1410a5e108a4f3c9e713e500ee020803b1bbd279e3a78a029377033c22542af966e0abc4bd499984ae34824a9c3bb0e2e136a47fc9bb04da27d2441c953132117a67d588ff20050f761ee8fff1aa20f6c7f840bd8bd202f21eec3dd1a8a0f646a643dd87ba0f7c7f54157910626640a081571a0d2666773814b1a2d260e4c189991dce05647944999827e05347b649839e923c1c0a08fcc8f3b260c3ce89991c4a04fc7084999977e0534702479d93061e740a88ba89307260c70d8bbf1c95260e3ce8f4702763c124b6c97512da3b9c0a38e2692db25b40a98e1292eb3ca4735813b1ed9220e6a88f29027a3db238ec71d027e05645fd471d98f205045f346039aca33440a18d948a47051c5fa41b1803606c480644c3a0624644188421199f233ac0c08d16820b04c40998a6a817b2a8454d40b3820a02f49af8125231219dc10880b313ce465c261908f1685130e10880bd024a136c1d99197172612bc05981050b0a130c2c883450a45130e08280b30cee084484780bd095e161409291972312279c9af8975068a43a489284c28a474f7c3a344c38a4619ec26145239bda3f8c0c18f2a8167084405e8125232e19dc08291891722148c9ab80b28a47148c10880bd024a136c1d984af232e19dc08291891722101c2c293570cfd164699a928a8a47084405e8125232e19dc08291891722148c9af867e8a47084405e81250cee04148c48b91232e1f9c257858516721cbc01886bd09e64492289d2f70c11106e59c80ad02962452208c4111fe5084605e810522aa18ac37b872f006102f605e8105110502f605e8105231219dc20d85130c060fcc92d821117222d0a108c105231202f4289860307e616441fd925b07ee106c33b82110a4619ec57b898302a22842108c0c907761c7410891330506090c2e14603817a144c2c8841b020a462433b908f0c0626645a189e78776425a4ccc591017a266426984d1172d266628d85128b2302f433b85130b22180e1f989988b2302f492d841b12e5144e082841b017a496c1388b0302a60fba20dc591020a0d143a3862f0c4247bc9bc80bd025201642c2841b26f60ff220dc3450b0a496c9a3841b1746144c261c4c31e3d164633b8591020a46245c89379016602f22c8c9e7020a455431786310c4219dc05e8591018e04a40d3858509a20ff45718af3213e4034848801d0c062c42579d261041a005c02a4ae3817a041433b85910167496c05949e7820a455433b80bd0b2218bc0638129268e48e40d388c7213e161410684f513cd29c65378319142d21b65578505157116461db858924fd144e33d8b891cda0514795438194be2ce40a38914817b041433b83810a26164408f91b90e061d0426d83b3017916461c08b93014a16441c084af0b061614082867714e1164608283810a2612bc4ba859110d925d6094937917c116468a485908a270414289888381c646e2289c381110625d433b8513020a423c538d1891722148c33d8b6092eb0d1c441c10523120e0433b8b931722)) (q (ReplayFast.packedGroup 6 0x4fc68149d9868a0ae23a4c9d91499153e3a4931d1a120ae43f08343019e18542a787090b7243e43a180370ebe02b45aa899b17621c4c9c48d248e934c7468482b9235e049c3a485529a770ba42a787090a4a0b823baca4f278a0ee43ba4d3995d21a045e24d37a0c60e2269ac06907491cfe39783490f3a0cec39f861523220254947899d079534be0a28ee294d304cc0988a689a133424696c0c70fc1342698e8c578a2a1e7253ac9ff133629d2419cc571b550e8642a8fc90cfa3e5212ac2551a1107961d0883303c9096612c8d219a4227ca5afc71316bd28a60d881ea884b40ec8ec915700e6109209ac13514510ebe34a8693075e19bc1c44d2b9c863bfc0a38fb49a53087c8c84883910625f2670c4271881130667084c098a715cc2b88d49027a314a5c5c74b02c92d7e5c58b5e984f10a45aa49b9984e26e242fc62910bd3486500874d140507be34986950cde07ba68ccdfb027639e267dc5730ae204ec78e4c9981923262675cceb02aa04fc6744ceb99d605247374c9983be4f922ead15701de01ac2ea4691a2ea1a440f84c73940632644ee41bb819606ea524c161029a3352448c6e30dde2922212c45b1121095612a8d18829f048c212410f9a8a053c72d410d821e0432625c63318e531066208a0c88bb12a4024845c97671abc35a84aa970b34dc67d8f04964f3fec731846f1fd129263758a4895af2c9c5c28bb3189509ce1398ad68c4b3b6c0a38e1c88231894892440d881a1042635cc6b02b2054c6fa4c6ba98a3ac2206c409081a377a088c40b10d904360868c6b022237ca670cd2119c204f47074d21829e04ec6814d159a2a3b5a5b2cc1b16c934766908f44899f3d1468e8f02899b133c26680769a4f3d0477f813b1c8534967818d3502863922089c1131c3604547a2439b87420e6c7dd4113822e044c7244b6596ca3d0a690d4771e05347e9ad8c0a9a3b04f469a4d1b9a663c0409e8f428adf3b642b78f029a3309646db4d179e02391c0a18d329a2b051470c4d1182923442680c13f02aa34021f3c3e7062506c60d681b08b9f173c33a4c1b983604fc0a88e0c98373b840a28e2097b3306c5ec4d1393da275c0e189dc885310a45784d0d9ab604ec6c440fda2ae03bc8ec80fc83cb0e8426240af815e0792685cfcb09023aca684cd1f1b7d33f67838e4d028634e20efc0c903be4a3a67dc1431c9533e6090916299eb04849c24b5b96b6293214ec6f1053933ce7f984811d91118e07784632055281e1ba8379140d33be20f94ca99cf28ac3a68a2699bf27c464b8a6a99b3177494681d0933b33644ce8a0a99b30c7418c89a699af1b241894cd188fa120c7574ccf812621a404a4cc99a1604fc0aa8cfa998f2a9c3a58aa88d3f085c1e3872b0d3e1a84353901722ed1a7e1e3872b220214dc41f869f211133163a58a50880710e43278402997b33bc698424d810e053c90d824c996b28ac18e89cc9963284c18e89b48f4303943d0881d15f91e9607284e2847b143c3d2823c86130c6414486d9061132ae9f387a58f4a42ba651c14b1dfd105e58a841715a52d1e5a393ec993f280c4fe874b1401267618c831b1339326e8dd8b2286172bd41858a3a9933275c1858a0099230a24648447f9f863efc23f8eaa992f0c641954c959592324e3a58aca992303948a147fb88b21b9c298837922021fec41f90eb0e2622aa41cc6191071323e636800e99130d6423b4c87a7ba0b8201ac37900690c2639683089907026427943eb812a023c504928f07d6193c03f83fc97832f043494c1b983604fc0a28e28983738540a88ee897b33c245ec8f4a937f1bd4145887c910326fc60d43cba69a302a195c32b07962202121c0c904864242640c2f323b131fe77d8d2d028638fa63dc6270c5e1a3253aca751f1d2c1677f8e43028634c2056ca5f160a02b263cc9991a4931ce39886270c5e0f349f249679db2060474348db92ce236a637cc5f1db606347374c6b821e04347114a4f84f651e246acc6b1c3913de0028359149d12f646a84f6897312e425e912e897312e457a4c6d8416073256dcadb1bae3ae40be8f1095b72b6c6ca817f1af931ae6ab81831c092c265848ee31ea205fc748456398da158c75b817d1ba9158e0bf81831af515862b0856298b331ac634817f1afd25562b88c588ac325542b0456392aa3dac2b18f60984f27343a689c894eb309c7be8a751a6117fe2ff85fd00ed313e6278f51189e3b8c0c18da898db364c78781891cf9316e2b88c5a98d7060c6344c5782ee060c772496798ae259a634cdd91e2605f475d421d8ebe4ea410e46fd8dfa30ca470c8e101f2247a366cc6902da1b32634cf1302ee365a62bcc57151e3a040bd8e7498cb1c7c38c86ca8ac315b42b08f6498bf06040c38e8898bb15b47474c5b8ac23b9a62cc56d1dc10b6e06e82db0211315e0b681691d7531560b581691ae12c268e38b08989f313c787816b1ba9314e2b98f1c989f05b40bb8d92983f313c60f8526989f15544c14b01843e3cda533cd1714ce334a560d037292926a659b82731351149e2938b010a7e2b02626c9b9063629ba625cd0d02963b62623c9b9063a285a54aca950a1e2b6261fca1713720c5c53743f987f23f4a504c0cb235a4644938496792ce3b9a433c2f100ed093e19590a0843b09ec3288867049e17dc10e81d0934b) (ReplayFast.packedGroup 6 0x13e20a804e880b0f2c17991d900110fee6018c0b16c6252c611405780ae3062004c3e907960fec037805b019e00248a743fb8fc204de00283590d7618cc36286c70c461acc09b83fb086213c49ab85cd0e3a1614202912519762f540c08bf88e3b1b1c35986c5026e1aec27885cd07f600141ac86330c462dbc2c18e3689e313c421886bb0b3a167c35987252226084c091916d08824e4c17980ec89e304dc2c588810e3910c61fd8795086200141ac86330c461014362813709e218ac8aa9125038e32ec1a1873919151e563ca8881800a0d641fd86330c46161c20086c5097614623cac54f07f70fec64089390f2a22024aacc3b0e7230ba3cac6330d8a04dc49c84f107f613240028359018e16245d68b67273e449400c8b9b197645f43ca4881826e22044b686330d8a04dc278862b22aa071c2a1886c92730fec413c58507951ec692d83ee810b02142a18b9c8e3b04dc2c943fb826e1aec36286350c461acc392821307f6031c09388af094e0bb41a382f3246e4ca43b3824b24b632c45f28bc902fa2e3a1fdc6b30d761b1c36281370b9a164c1fd83f30a3104de1f4813707970f2c9a68bdd028a2e921fdd0e70d7618ac2ce859f0d661c942ca83b904261a2c065916d0f7e4d1c8929067110102769ad809c87d30bcc98e4137800a0d6431986c50af615fc2c0914f175a084c09383fb07d2031c2b4939f115e12ec8928bf9195232cc5dc8ca1173611bc2058aad026e295a1f4c57b000a0d642c08bad07d20bcc99c43fb8c6a1b1c1a1830c87d318cc36284bb224a2fe45ba8143177109e638e8279008201e4034427984f20fec338872f07d203243ff864f29b50fa61fd82790ce20fa45c8872f0a361e74113885687d30fec397827924b619c406587b114121ffc3ce865107d21a444138bfc8d23004c34843fb84f2010438e83fb052a4fd4189863100fa282497e885e8e3b1cc428a871c83bf03240ef87fe87f709e492d83a507f601023d8c0cb07e61ffa38ec71d183a2f7c0a68c0c8b8f171c49c42798f6209e44d947b1869209e656b82b90a36145432783cd0e621ec44aa8401175209e24aac2b915ae010428d843d086e048c177939301d51ec639e87ec8e7f4304349460f8c56188c307868e8a57018402f852a8d230174075460f9e761a4a2fec6711a9d07a6338864f232a07a22e1c2810c6218a445d85ff0d1a0ec4a4844d994a61d34528430b861629821fdc553153615521faca8b073a0e4c1fa8f5c814b13b428a404180821b1c31a8313014907be340878480831364052922700820ce430a84c28083029426c80410baa076e10f81be808316e426c80a5008203241a084c28083010439f84d90f620fec1f983f7014a489c399925b10be07bc5f18695062619bc5eb86b71352170c0ed90c9235e183a020c5b9014a489c3d8873f043e13644d483f3251a09ec34885dd0626496c34a820d24ce17f40ed8d1500822dc46a58ce701ca15b45e347eb8c2a02523edcf611e3a04ec73041db9a422dc4673819f01ca076a3d8c51b0e7f029491486c10e7d1d9681893948e7f029491484d9014a4d1c45c85528d83154c58185548d0f332469146838ebe092454b87b103a107a60f4863c89b30294572922723510106477811b10be1364080403d808200f468c8b948a9f4cfc8288b6288634c6436042eb819e4172139d187086105ce139817316763a1a164c95512d509665b28fc519f61a0c2b68d2e844f194433893e501964c9a096c67d0fd5029609680a504b234242a7812d014a175412c8281276a2b5c27791d90e62267468f80ef0a36007c00c864f044e18f4343867104f30abc4d440a584b209e405242af899e3f1462989550ada3442052c12d276a40ec12c80a5170104b6096834704b104b612c854f057204b492d854b095e0d04175412d8a9e096415c85b90f3a1cc413d93e101f6193c5b2899d0796326433889a916e2339c2b9812c84b30964696931d04b20b2430a8765260e023c00c9171133a1cfc69d82ae8ecb0b243b282590c221e746a48bbd15a11d9616487da8c2301cc03a82fa85d7313c25c82cc85a734346cf42c986920bac12c833b059216e43ce80fb0d2a26748fa8fc5059905c673981711b110b262a7879d09da0b4412c82c905a60cec39885b905d21944308869521b24f0c594866f0d9615543b285b500462efc1d782528c230bac17480cb0efa0fcc00d8011271e530c03183b707560ec498482530aa905ce0b9816d1ce509ce7a08ea902d23bfa12cd31d1996153c12c854b057246bc86487e1068649ec4dd861521f21c0c3088743015a1d7c4cd82731a49332e98e8259291618543f082b884b309642dc4c01982e088a12ccae50fc20d0c06780c110be523c98e899d160a174c12c8cca95cb4c7415c4ad1859a30043a88b0715ca29f48248aca88870fcc221427396aa2b441394869814e21a40524d4f8d2a4a143494d4d9b923aa40be8efe9a9734844d48ce716e2039471d8d6304ae38ca6a4c3f32629351e0be8ccc9997356c66581431b11336e2918cdb02963822612cc25155534569c4906899f733ec34147858f0a345409f81511c0d34ce699813d1e0134ee0cf8a188a9f153c1a38341041e154c62b903b01de048c00f80d91a760bea6a2c5630ada2f126a0c0cd276934264c69156899f133c523ca4702aa))) (q (q (ReplayFast.packedGroup 6 0x145dc846f01a232fc004809d0e2626c205ec0d1009e48e404ec62b149d01be0258057009e08bc03793b5177101be025806f16ea056c63b406f8012167c2ce8609009e48e413d860e80af015c027804b000a0d6435d862b175a16242c084390e8202f40e340578096074c027804b000a0d6431986230b3e168403d806f00ae2eb42c084391a6e0352037c04f0c56188c2c4806e80f7012c002835900f62eb402bc04b00ae02165ba8bf9029231da03dc9d1009d015e025804f0ad22ee45fc8145009631da017c04900861b1435d881b001214ac0228bdb1742329461b8cc0800700242958049008a1564002859d0732000c21c80e1080a235c017835f12c500be00980110012167447a89270bca2482001c203009600242958049008e011400283590d7618ac04e8057106a01ec0018085092211ac924866280070e7c0018005005e32e45ed871d1949080e1cc80090a56012402380450096167c65f8c511942156c2e341e1809600141ac8bad001214ac024839f008a000c023802f073210142ad80e107be0f6403d8ca7193a1c745e740e180920114004852b0732101446b80470b3e23f447d80e1096e4922037c68d00dd0386004859d0b3e2a1a06ac04b197600242cf859d0c1232fc65986bb0d8a129c650847d10190346004859f0b3a18240258005196632fc5dc846f010902f6004859f0b3a1824002806f017a11ac5a38cb8817b002451c406f8012167c2ce860900962d1c65f404f809e012e025805b00ba01bc2e880bc813b011402480090a560e6420288d70b3a027402b40bd817a01bc39c804a817b01bc025806100121aec31585870af61d043d98adf00ad0276248849f12b501be0258043008a080a02bc399001214ac02480450b3a167c49d895912d2097c46b404b80ae02f40258d4100de094402b80bd013a012c0f080e103c203449a190ed01aa0eac35d86c5094e4d7c3b38afe84a302f404e804b00121aec36284af26b20eb49ab84b0849746bc58d41e18c56188c34681e0845f002481441e1801218ac35d87410b710356002859d04a20fec20a857119722dcc4a58c34813b015c1a381e101aa03ec04e40d581aa4d0c0f0804b00ae094413d844283c3012c037805700121aec31586230d1a21242dc40d58096035402b40e180960afa06ac0090d8e16742d180410a9e490c15d406f80ae012c00489cb2192167c2ce80570012272c039806f0c120f2c13d81a90139015e06a80570096188c315868f00121aec49785b881ab02f402b804b001216742cf8609024218ac311873e80af02f402580090c56188c02b81e1095e145434994670b71015e31586350b3a188c06a868f2686092c07080fb07f62cfc02b843081c3188c315868f0fce4c8459a40d5801216742cf860f0c1102f6311804b000a0d64319851b079646dc3f0404b809602f406880e101aa10fc87640d5809602f4345862b0d7615e43a081c70b06002406a40e18096161c1e540bd8096038431585790f7e02f2070c5830c561aec2bc87410012167c2ce8609038e035606a8511106e22c206ac579017b18cc36284f90a31012e00486bb0c561674311859f00960f240e380bd01c21aec31583c9038e00242ce86230b3e4a0c30480d481c3419434680d5968e18ac311868d09ee00240028caf16f60f6c66340bd8096161405e935723b203541a0925b0749035631a86c70626188c31580090b3a167c941860901c102f6413804a816b0a9451c835f198d0216004859d0b3e2a243ca404b860215ec0258085016a0d1c31586bb0e82071c004859d0c46167c349860926860d0c59f87e7017a255411789c4816b4d0c1284085860215ec1a3862b0d761d040e380090c461a4c1a180b480970c0402580d5068e0212025c6350d8e012c18986c50602046c31586bb0af61d040e3800506b2188c2cf85a30b420e3c9e080190206129c1c48b5100ea1a3488a82bb133a00242ce85a705490e3e31a86c7062618ac35d8741038e00241c793c5068a02d605a8a38871f002431586350b3a188c2cf86930496182459480e18fce0b8c613404b860215ec36286bb0956012c06a8121001200141ac862b0b3a167c2d093c50c12021413a838f0779021631a86232689012e36286bb095618ac3a081c70d8e167c2d080e100960e3c3b38085156902f627b8009000a0d642ce859f20b2169c63e80bd1531015e004859f0b3a182402b8155025a2dea180c09d07964d5c1e588810c56188c3ba868d0b3a168c9218009000a0d6435d862b0b3e0d043a181c7054a2d1c5b583008eeb0f2c44080c902461674004862b0b3e18243ba81a8910318d4311934304964c1c1014795801216742cf8aa48e73017402d81a68e3b11ac44246b38b0a41a22d3c0051856169c63e45cd8c6a188c125800506b2167463b8c61197e30e470b8b2e89e30bcc61f43fb84a200142ce83fa886300142ce8b6d1856252463e44158ae231d2202c0050b3a23e448f835f126d0bd6288934083a7439c892413795aa2abc57587a315a5002609b8009080a04a48608405026e0bd46a082f305ea101409b835503a50bd60048405025204dc85586c7026e00242028b43000a0d6431185a316d2074c15d872305ea44520e9cb690c56188c3498405001204dc00283590c6a1b1c2ce859f0b46074c8d78d4317de0d0c18693a114e9) (ReplayFast.packedGroup 6 0x29f458a842d065a225424241c796ae29fc5558245159a04c42108f1c822714642a2851d013a0bb40e3811314f22c4c52681310dda0a2c40089fc8227146427683e90225071e176851909da151404e8b5714fe2aac58b8a53159a044c09880f908424d5c73d409d8b2614642a284d5038e02740f08cc7192a10845b241e195562b3412284210fb5071e26a82ed07d2071c0f7903103c107de143881680e701cc1b54113807a0bb428c873105460ed495882f306d616cc38c8820807b00f4068c5930a8e146205ec6ab009502e633483350d3d00f601e81fb0b2502be25b8de8807b146401e80d10b2613b43988677071e08a49e2827b0c6219bc34a838d015e530c11a8349017a080405c924727ea06fc5a2810d153e0fd44c2802b02a2051487181f71da902be13d8695278a19bc1c68631015e02f6001827b29860d2419f93990b6a1b82057c27b04524fd42ee8b010bde06fc8ac939f0f0a02f408982d307ea2a7c01580af1e623154776438f8e620e7c1c7899d00f20ef41ec83fa877b26745238245080a0ef21cfc3df263a347415c939f01260254169801900d6040c1cf842f155d0f7e03c838f0e620f7c20a83e707f6130436e832d066a276c202c2e3080910561c783d8880b105c25b830a87f7000c9cf8d3487cf4d5c0b943df87be091468e43df90ae29fc55589cd048a04c40448d0287b30b8c19f438f876e0e3c19b931d07971fac15c43b7a3a20a541db8312877b29f418d89c8876f0d0442f403d8b2600f40fdc5450a3100f6068803d158207ea1c4c0bd074908d69cf9195211e523a0fdc72705e602a4176899d18620cfc1db40a981522aaa01ec0d10e4e0e6c06882f30b261c342ac8389046a00f2054cb49139a28ac8228af8807b0bb48d8872703aa11243868677077a0e3c1c68605263a021403283410572043401e80a90f0a1d5c9cf88a707ea2a7c3b58f2f03ee07ec0a88f72877b1a5498e83bc87930fa434a83bda7c20ae21dbc17326ae349a1cfca9f08de2a2a1cdc5dd0733087c1f3438fa95a1d9415c43898be61e041f486950d6e4f844ec830e85630ccc4e942a58dca0a9212fd4a71405094653e8b1514a246cc500422f8006048c1588c6483df0d040f78b6481a308bc12880d104be14642c9854716ad097e12f8592854f4d5c8ab80ef00d6006405083ee84bf2d5428c854509aa097c171842884bf4d5c8ab80ef00d6006405082a681a3094411780d104be164a152c65b293d097e9ab85190a8e0e2433f825f05490e269ab8cc7192a19fc21082a5a11e2a12128c3e9045f0a941c4822f0b260b8c26a8c26845f0a941c480d10a3209445aa85930a8a0e3c26a8399045e309a1ccc38f273e313c3898bd8871f2d7c260422f866e08ba1c4c0d105450da6199833513ad0c063149114854b034415242f5835e2f4a152c5190b26151c2a282ed25a20a941518c3d067e1b749cf83a4854b1354151cbd90cf62d92068c0d105460a9216dc96702de05d473942a5854a14642c985450a8e4c7416d82f5048a133a17aca39198e325426782f50e96108453e8d1b1a0204c477042f5a8422d5216dc85723460da4a1482f4854f331c64a8a850cd2108410142a58a32164c2a28547013b4d5c04e829527ea215c18984cf232a09146638c9509aa108454242a387d20342037c8db00de31bc5478e7485333a0467b813d1d29097e5668421155502769ab915701de01ac00c80a1013a06fc10f898c81a3146406885450b2509462a38592849705ec63740d581aa092c0c3817b031e360a125c0d50d9a3b9c0c18dac81ab03541258af71db5092e0b781791b1503563668f5481a3034428c85930a8e035415c939f04a20b8c61380bd1702092a128d3f51145035628c84ef0e620ae49cf80d504a202f419f83a484a3000c9cf822f06920e9410993e101920904034800d0cea17c4370422fa73e0d045b2878505a21a0454f8bf30b7a08ba06ac765244e0d0406a424ba73e02f44b9424596b2501c57c422f998e327c64a809b04061d2c2108a7d02623642101cb1314f2001451141e1931a423c0e9c1070749071e26a85d701ab4e7c06a41afa73e02f41f740d1857203442c981c70a32188445486290a8a06bc83e41c7848a4f820d7d39f038d03469cf85190e62164c27685470a8a13bc06881d30006164c318939f0e1a0bb41798c65010a0be4151810d0122024c9b280c9045206bc8ac9057046a2d943c28681236a0b4c1cd80af1dda05ac79841d38c62071e188831305b60d0404e40e18d0246aa06ac0bd013903460018c9928ae418483e40bd820e50ec084409d92e61352042c0030e3e01a203dc4bd2199013e143804e80df05bc62f40578d7a0a62027c3310581013629882a680971bc48b5402f864a194a004c53f12f10016196898080070024002806100ba000c26f80050406012c001c009000a14ac027862b0b3a188c2cf80030afe1624017868d168d000e2ac800500060782002c00500ae012e167804e800b012c03d8cbf000a015c027862b0c460134346868f076e09fc461404d801216742cf804c800b012c02b804f00de0214002834726861732002c04b196600145dc846f01a232fc1ac8835001218ac2ce85a306a6490c3898e1715c10216002835900962eb40278009049501be025804f00de02742b48084813b012c05e8b751966)) (q (ReplayFast.packedGroup 6 0xc94f41df800641c2074c00301d106e600190ac836f000c83041ab800618f20b3c0030d95044e32e874b20822942085c1330b5103fe2708518809f0bbc178854c809716643568816807b012c07f804f007a164c2a4851115aa29ac57d810502162c8c0e184b7147e0cec089410b8a922bec55c8a6b0a3a0bb44f8810b147d044e62788711611042e04d821b0fdd012e07f804f007a14442c9854915f649442c9854915f62ae428e8339067a43e451f8b1f1d2e19941bc804b03ba27c2004c009213222aa07fc133009e00f428884fb0b2614742a481ef107e20f4421880721d6207487780ff0216044ca4583c502ce06ac31b809d036e2b4c5878a6508a61b9418482e3142506de1bc8a7715d60a4c9958206835728044fe89fb047e0a920b3c2e302cd044e28e813303de210c8778793107a43dc40e883f100e15240d584170266094468991bd036e21641498207265628ea085c00309f6147409981ef107a43dc41f88070a921cbc39a83d50ab20ce487c833d0356042c8de8637072a044c33b867103d21efc0ef80ab086620544378754822713ec28e813303de20fc41e90f70216210c3c9908109aa044c51e8a510ff6292a0d5cacb156a2abc3dc8a3681ff13ec2c9851d026607bc42190ef0f2620f487b883f100e152417980ff02ce0bb409981ab237a06dc65b9214836f29945179251065e1ac20d5c9dd0aca469c4eb416794b627a4620829281ff0bcc27d851d026607bc4218793107a43dc41f880721020ce442690f909aa0cf407f810b0c6e044c51e83791495044e04d832f243a065c8188a7a821727bc4f689fb0012275a07fc1ef107a1f1455a81b7141a27a40fb8ac481730de431b404f821603fc01e851101722c8c371874b0b262c8428e8ab913e20cd4918889d113642043e281130c6219bc58f804f060e337c1718a14809f27c455c804f062a28fa089c9f1278a1efca4d89b6809f48f402781b9136d02e608580ff017214ec09984fb03de210c42090ef113e14ec2de8c170e761a8c37184fe8173042c29d813301fe044c23d803d0a2244fc27d859303de210444f81e109f604cc29d81ef10861e2441e87bd107e156405c85bd03560c8419a9495140227a44f689cf132e1b441e380e5063a52740b341ab8b7a04cc29d81ef1082227c41e881d0b561cec35086990dc62bd45658a2714020f1c0d540b989f604cc29d81ef1082227c26a8c950e9647ac52885ef1392191405c8a0083c30b8c2de828f046a22420dcd3f5142903fe085803d0a2244fc179859301fe2b5450a81b914d60cb49c081c18fa21ef415441b9942a2b5407282ed13e22ae4334851d147e410444d87c5113a201c8408a15050e0ccc3778ad501360b0458f81fb09aa487403389b706ea087c8f9928d24ae06fc58e83f724b616fc6af84671ac503fe089810b007a144489f85930a2213ec07f851d05e61c3423d8559020a07bc41e884310822074877889f0372070435086990d461bac39b83c703c20c1453089dd0357039423b81ab09c507864e7824f1415070660b9176837328349098a5a81ff164c28e82f30ab213ec09981ef107e210444f81b90c9e208c97281e10b7a41040db83c703821bac4fd89c101fe2cf20f7c5a924162aba0dcc4d50cba04cc28e847b09f641040db822b107a20740f786a10d321bac39b82ed078e04cc28e870d14762814072847709c6275c0d5c39d078e06ac04d834b06fe06e43f4882f138507be32e851d038341049188456836f0bb451b4163826651aa085c03d15f2042c2888b250226156427d8593159a51040b1816514fe0b8c41e87bd15f20aa4515416395f22c9427d8acd2882210c3c4883d0f7a207441f83c7026614745ac86d108a6263c4c5913f03820b8c2f78a2b159e273465a847709c6058c0b3839d097e06742e082ad0d5206dc11c876b0cbe229c3aa41c180061ccc57c8b2509f62b34a20883f21d620f41e3851d16b20f5452981c100f20a54501928d093a020404d835b04be06cc5a981dd03de1f3212fca5316b22d5c11a825f16a5070652986e90f7a207457c86d1164a114c89f8a2b159e137423b82870b7e138c2cd839d170e0aac1b1831d196a1f94946821f0f320d6c0df81c1174d08d603c82951221042e01e8511164a044c89f84fb0df62be4229847b0ab20bcc2c98a2b159e147456686d9078e5104271883f107a210c403881d21de11dc08582ed14a5042e57c8a2b0db2114c14391d316a607ec5ab810b14fe088c8d341fb8c9e4b92085c733073a2b3c386810b098a20bc3f481fb0c6e280a0fdc34b06fd042e001810b03364e0c086808515dd07be3898dbc83c30bdc66c4113807a14442ab859281a318a4318868c807b034401e409d969e0de458a4093a73e0e2201ec03d0b2501ce00e802307a222d201ec09d007a044c28c807304f61a5486b94c280e7151403982b90126025400e947c80e7215c1f483bd07ce0f6403941c7800634d2089c09d007a044c0e3827b0bba435c34a41c7a44e071a0e4c3351401071e1db8073076e0f2a039c0ef22ae00840394113807a027408981c90735044e1f4811325620f22089c2f3204e323c9f089d925f502762c9803d0a32151404e851d06b213ec08981c703c22d545788a7916262b24371832d0f4e19a48fd873a83c314642a2835909f619743a58cc7192a) (q (ReplayFast.packedGroup 6 0x43401e827705da003c2fd843903f6164c1c480450022012402d8253011e0e6c19f81c683f70434055800f087207ec22480c7048615ec1b393df07c61efc13d830486cf17ec83b8b7f0c7e046c43f4243821a00f4120c39d1165043601e84390482144413b85570b2602ac1f6800f0346031c22486050c0e17ec9bb938f21220434179885f225a4032120c64f087209dc01e858b0aae11e40558595018e003c0d18b7e821b1a1412040c98dee0d0405140ab801e17ec38686130a22090c13b80ab1166003c2fd86130e1a10e4288824304ee02ac2bd80170d220e7416b877125222e2488c93c5068a0bcc188899d19f902ae21c83890b261a4421c80430156011408683d50cee15642ab847b019109de37b867101460d043df4243801e17ec30985110892132438b8585006215dc86783fe83cb251448788cb040e29da064c4c103ca2d7201ec00f09920b92007c00f11663e0421c8c7b007a100c32783fd00c2005c064910b06dd032602e805f00c2090a007cf81087231ec01e84030c9e0ff42ca84d309a2032402f80171622090c00740c99f0210e401e859509a6134413b8c7b0806193c1fe80c9118e0824885836f003a4bf201ec3671f0210e413d82f900790d9e21c8f8104f60d9a1ffd11917a50d9e26884d31f02193c346820f0e42426c948869705e6005c00a8c6d06cd00f67c0864f0d1a0d1c01e820f00c2005c00a909b05e64a44647836e87f70d1c2ca43f58ae63a421f9c4c90a92163a1f5c13121410f9e20b8d13155e187457543df8dea2cb21edc5350c990f660f4908c879704e422c83c9a3920f1c41d87a884c304e429c83c704c10ef626480b2876f009c2c74395804e163204bc39507b64c2c04b42458af609121cfc079120a0c521cec04522790e3e19789f8871b1cb48494389804e1652053c04101c5020e8ca8083014d0dfe43192a30ec605f4133436383ba50fc853887486b3179c3d1434f84361bc40ee85ea869b095c7c242f594fa1d3453f42b1856603ac01084a48533197c43242218442303a0bcc1791c4e355c0c28e0482f305e46b3816b1c2505e60bc816f1aa9093626384cb1175092e098813314d909162bb8026844f0b6c7838eb302d23d22101cba30bf906ee92d82b880df236c125806e836f009c26984d10b061c8c34b41af8ca206da089c335056103fe04d9081100e46f434083fe818b1ba490f404b8dea012a041c083035502d63388227290902a623f8cd11a15009e0548511007a15e401380e3241a02d486786bd0ec2483492381ae816b4524a6b810707dd02a601e857922920fbc9ab851907e60ae2013c0ff007a02a40dd8203007a15e405481bb0226009c05a84410a32116c02782a706b102d628c841d29ae02d438480f72596455c1ba83ab088e031408786e3192a1d2c6638a390cd20f042098a23100e039444e8e271ace05dc39d410f8a86325205ac519122e0912013c03d0af210745548acb004e110421f8c290531009e5548acb0782150c3348af50a321ca420e94d716aa190c14c870901ee4b2c8ab8a2706ea0eac1a686d901ca009c88687d7021e02d46728e2717762014401808912ae40543de89c9042a195412642998782150c52886ef06664702122c74b0851044e0dd80a901fe00f408982038a2210e464d4113822606ec054803d0af2080c220843f1851080e28c82e3048a07bc64a874b0cd2080a122cb55162a289c32e800503de29f2089c0a901fe00f408985110a660912089c03d0af202a40dd8113009e0a9c17a4113a28e14640898917082e309c07c8cc4837702a401e857905320d8c28882ed069e0eac44586b908b61cc417994d7088e44343eb824f020201b436d84f9003e07445a681bb155e2a0c5068ac3208a26ba1b1c03d0a3210ec21a806485330bb401e888b007a03fc05482990a2215e417994d722ae0bd68a382f485334464176824595f615e451f80f902260fcc5e99357053102a607f8b25048a00f42bc80a90e124b2c1d58363088230a21b1c3ab01ee2b3c5158579084a144455584fb16ae190c56684470782197c062836314fe0dfc50183290fbd0dfe39683212702280c3e9821b01362df44394363945617bc4e68cab140502a601e857901fe2c940548362848b03fc5928b17015209145ac803d0af213ec1b182e315f228ac1538acf1c4639a45da8bb702f63244729833714fd0d8e48b8164815300f444580a8806b1bc401a40a981fe2c94288803d0af20d8c176834f07560bcc35c845b0e62535c22387d7221a093c080806d0db613e400f81d1169a02a21b1c2ed162e03fc5928511007a15e452980f9159a14fc089435989f2312c15c431d866a1e6a0f7c8e7062906ee153854317a506be27c915107dd043e0878f5a822706bc17a935f053103fe01e80ff087210d421d841d09f630a403281bb026614ec0f78841192a227c08991eb149906ee57c8acd0266002c5014003800606ea113c003044d09e600182788613000c67a4307800633e2182c00307d50b060018c64855b000c37e424180060902155c00314110aa60018c32854b000c9d3429380064a62147c003134507d600181f480d3000c034425f80061fc207bc00301ed00c6001803084a3000c3ff424f80062c3211fc0031d7d08e600184a0846b000c3f6422b80061dba0fbc003270907a6001929683c3) (ReplayFast.packedGroup 6 0x24b432e80f908a21f042368c6b1be500ce17680110086011401982708027011c0088043008a004c138824300920bb40194049808e010c0088045002a004c13882430aee0e9419080390092250437d84ad089e02a44bf8913085e14dc4a340a9808600440228015002609c42bc8bc28027004402e801301d613ec3ce405f8d221e72023c851002a1524008843b0809005e01c893b082a244a008c0150af60044021804506862b6c49685051299004600a85810af615fc0cc85470a8a2504348805b0092004400b806104860bb402381cd125a23ac287890300be0f348f9836f0569017e07c89910092011456384130efe051c6fd40478486016c0248011002e01840238c4b16ce0dbc8f98049008a104c1ce88ea808f005c0308047080e4674a2d4047802e01841b5890300be011c210891a80bf01240228cf31ff5011e34880390092010c02289251226238c59380f91096250a00ac049008a0444254803900ba016c0308015034e112c023805f0ac224d202fc53f0a522432023c05b00c200e400a844b00ba069c0248045022212a40ca819f126a0434486401580ba016c009801100be024407080f500be018401c805b088e03840d5810d0222011c0218045002a10cc0548d7f1d3a096c45f40a98222012402181890fc5005602d81ab01c2004402f8091022201240218045015200540a48cf702fa334a00ac1ab01c2016c1a28017002a0044009803900c2017c223810d10263c843408efa821b04440248043008a0adc08684811bc205f478d41ab81c2018401c805b00be111c0248045022212a402188f9121224ec21081ab1bc903860248045022212a44a0853f1235017e0248045022212a4978805f01c214d429f890a81c3242429c893280bf011402192f100920444254805f01c23c9c7408f1b1b2e120448481ab81362312070c133026223c202fc05f213a090c37c81b280bf0174022804307de00e4009801500be4b3412182f301da07944b081ab0b0e0d145108c7f19fa1a0c07041e580b6017402f80612122078e1a1903083671a440248045022212a40d98e5f1c0639a42408940836706cc07282f311b906ce0248045022212a448f89071246105c04d88c0822304440d9805d00c2137c0f184d6836706cc9788110839b00e44be4111808601141f78199039a016c02e804500860fbc0d385850b1204440f6891d0a72253a088c691008a010c0248baf03ca3c6c79081111b2d079602480430266051c895890a8367017402d80110122240c0fc81a70b1216140d981e500860124348896103da24c448e894f0a06100a0f2c1b303f206640e6c851213a07940e6834325a9073601c80b3039906ce02e81b300c20cac3b484da865706cc121c03915be25f20fcc04500860fba0d9c903008a010c0d983ee839b24ec4668425122506ce008805b012200e402e8049002e011403081a70b12161486e836b07ba07e44c883bd12f906ae021804518d2316489481a183123a020cac049008a3d7c74a8f6b0342312207ac0eb17a500ce022804307de151402d8011002e01842bb85110d220dac0488a9f15161304019846f11c2454a028c671035500e612180510bde23ac02188d3043e06544c883310dde2c0448d934704f6177411488ad0cee017402d80470072011404d854323d6227487581b312e210a43d787cd203a35b41bb85e103fe03d49988f81034e366a0d9c43127ea44b2028c24311a6011c022805110a2522c9708339085223ac380838f1281014622b898713221b8c12188d30cd622dc0238015008a017c19a81b3066e103414d82e112e21abc38482e3128223740e68485113a214c875878712c601442f084130b9106ce4c888d3066a115c4c3866b00920054475832b03662504242889b21ee52d4496432b91d622dc469832b12e1115e45b824311a60124423884d05da25c44c888eb065748f448d42438486115c45b424391ee04c413d847d11a6012442389710cce23dc23389910dd6264446988f704860cfc17388dd06320cac00291650a3a25040f1894c88fb23dc4698457116e09ec098824308ce0cfc23e82e311b911f64c389910dc60c6414492bd1235119e4288671291625c452788eb0bc252c2121c04700860114121445791a623dc18d80430262497448d443b88262502219c049008a3f5c75d84811fbd104e209891a8863012402385ed0bb510be37782ed11c510a621488d2885b262444e442992e2077447544258136105e02480430b6110561bc896888270de44b8440d8092011c3379254880b0124021804511c9100e206888c87ff32545664297985a28420b3c079052e059a1fdd1d723460bbc80c43ed8a8e13d4279862f0d7a4aca1f1c66b09090f6610d832901fd0e7607c8ec08723061c0c08ea886cf30c43a9417987de4d5c0bc42779dce3c1c0a881551c26341c9ab87b084872f84574424187b2126c8dc422d8c324bb2107d2f310cd07ee03c820b26261b6c17d41c78e4647d20ded1051639064610988ae823b03e4055410d837a35fa055c287254500f626486fb007a311435a83910156222c34a40ab8156132401e820f0df6311435a839105f2009c2a683fa81570d1c264803d0d2a1604120408f8a76064201ec4c9007a22cc4458388807b178441184c9001e0e74116851d12c624b44a6811d1205003e055844924b6))))) (q (q (q (ReplayFast.packedGroup 6 0x384c0bf8e0280df055c166813f019a01bc37d82f3061101be0ab82cd027e03340378555024241b417986f7060d033609f8d2d019a0a667058cff02b63bfa09fc0cd027e4d5c0a8413f9db60e9492d8cff02aa3bfa066c0cd05321b743fb8173029204fc6874299819a0d749ab9237023646940d3845f01820b3c14c830501323f821aec35d01824ed41af8cdd028a2c121afc14916090d761ae81491a990d766a38cf0819b04c492d835d06be46bc86480c700ee046c0bb80cd098635345318a2d028a03e46fb435fa4b60d740a8c1511a4d0d763fb835507490c160c28d5d028633320abc7330e62055a037c7f700de4ed4060817798d205b60b68185030235ca0b6cd8b031639d2066c0cd074a12546278299060a0d740b681771aaa054c6ca8ad90a3611bc1fb8d8c86bb0e9424a8c4f11aa2b64237846d1066146c1fb8edd0306368a182c0cd05320e9424a8c4f080a0c1446a8ad90a3611bc1fb8f4c860b0c1409d816b1ab90c16066840505320e9424a8c4f1c162b6428d846f07ee3c2a0a8c3f5027e05447054299819a0ae20fcc1f9066638b20fcc9d5066a290a066c2cd03f234b4066420d874e3eb2066c7e1059e2b6c28a845b0df646bc00580cd041a0a641798a70853308ac8188c46841b2c14176832706222fa412a89f5066627520fcc2cf219246bc00588df11de031c06682d70a2a146c14c84ef041a07e420080790c9e195c5388b050ba627fc60b88fe85af1ed43018b85030634140ad8e10853343241668515041a1b6c1b7802105da4692106c73100d1055e4b28bea80170b34906800b0e0227cc01492e1253a147456c948b14de2c6410d84530f1e2902005c00b02662c62005c9f316322cd456c80290a2a114c55f85a9001620fc41e841d291220740ab83d914dd055e41492f5142e32249ef40bd8c3a03e429f83790179016e024802700b504d607a8245008500562c38026801f13842d2835d04762be42828133001e0054020897b08a62024211920b1e5220f440e813512de316c77384371a922f3423a4135a672345470981351e4d00561ae823b08720dcc00a822302662b3c704400f801e14542a984231e51005657c850504760d742d284e106be00542ee827b251a07441068f810a2a01042118298802b0d7c11d8af906ba1694270815708720dcc1c181a50346103400a8245060a0b5c318885f0ee24b741da804485af0d1c21c8373034a103400a8245060a32d434a8b8907520b5c0108315234a12a41a2d11919f90c1665a864f27820fdc694801d00320c548d28345075e12a488c8950802b069421c87330c2600549e08305003a4f7c16b8695068b0d14188440d88721ccc2c28613002a4f045858304870708ec1ae835f02ae10e42d28af90a0a114c4048597071212cc4e68a03159e192410b8475159a15d440f4373a3b24ce41c4415789c21454020842302ad0d7e57c850504760d742d284e1001e154c28a84230532055e1af93390baa055a1afcaf90a0a2b3c7354299843e17740df928d0b6e25d211dcaf90b4a0d74270835f0476538c53f8a03159e087c0df928d24ae496c5668539013635946b382450a2908ee4e68a2b0c92165c65a8b57140608ec10b879f159a1cac1e3829886bf2d5c2cb864114060e0c566435d95f22aac1af8a2b06ba20f440e829c86bb485c555429d88a6141423b42918a6a0d7211cca5b14f219c44ee840d14aa003c537829114d6519c11c8a65042a2984336929d0a3a1bdc0518321096a114414e85e10be64aac53b429d813619c41a9837304d210748e486df0f560a7453b440d93ba29e4206840f291628ba206ca79253a06242a4854b0819103e52d809b14f20624539867114ca1bd407c840f115229ac503804c881f299452d8a6f1fea2982148ca7903121bdc05186710682296c4ee84e10ab22984206913117ee0a4441f440d94b629ac5378a73081e29821cac4c90729101e0a28f48880b25dc870862487eb3b6c0a28e1c87bb482c27383c315190ee652783b927890aa638482a8853b43dc14e43cf83da1a542ca828104fe01221dec85f06622aea1dbc09b0aae02046bf439f88b6151483984f90b062e5a1cec6e32462211438a41678b06009a008c01102cd0e560088394871f00441db438980220e22107c011041d0dde008839e848b0044122422180220882027c011009d0936008824c836f00440db41ef802207ba013c011004d01ce008807286d700442e1433180222742195c01109990b2e00885fe80f7004403d42b7802243b215ac011112d09d60088c128487004461441f980220f3a0f6c0111165079600889c6839b004442e40638022018a0d9c011123106ae008893e832b004434b4189802216ea088c0111255043600882ca81eb004448b40eb80222442070c011120102a6008854c80ef00449bb405580220152032c0110fe5018600890bc80bf0044468405d802209d202dc0111191012600888c6808f004445e4045802222ea021c011117100e600888b4804b00440124033802201da00bc01100c9005669492868027004c2b88c5c80270fd47634011802200e444188510086017402d8011034e011400983a5080a00e4030851506821da400b844b12e5004e02e805b0022069c02f4011802611ec02380150aae011c12182ed00260044022803309f61a440e6899111d6) (ReplayFast.packedGroup 6 0x40ec94489990ba50cae185948b24660d0c913931d084a2c1412284128617489c1a3830b133a0c9e3af947906624f12185c2ed244e0d1c185875f0c96105a185d22713390bae98e8424856f10942e986b31a4a04b45d842818ba62c141d38d1684ff0d0c97d907884f7289c3a58a2a83f709249648398839b41d40d681fb20a64c048f9410d86160592028d3df021901163978050805b00b4175827b04fe0d1c3ce8125008a07341d983bb18f60a0424093e085030d1c1758ad6805b0bac140802d068e0c9c13c8595087e0adc1a3879c864f0bac01683470b1e15741664317833e508c23f42ff84ee05e409d840685d70d041a3802d05ca423c06a42e5848a09e216cc10f07fe14fc58b42c7998e2aaa15ac417020a3c1a149c2ef006508e627d81ed007a0be417b823901520b941c4423985f202a41e7421d84560b8c385420d88b21d620fec6f70dad075628287a4837b068c0d2834705961a520dac5df05b217620c4c4ed0071055e84783ee8193160402040b59df21a0478f403f864e01ba01ac8e9246636e2017c28b0436199c0ee87cd06fe52c2011c0230686447a011c0c9006a278405a80c9291621340179483006a2a4401181b502ae0bcc01f8467051618745514157836a0324a45802f290600d454880231466055c55140b58192522c0179483006a2a4401181b513be28c40c48157150100d601181b5291600bca4186f7219e151c01a8189016a2ac44f28abd02ae28d205ac0350312008c0da948b005e520c37b90cf0a8e0324016844903fa06f43288bbd05e602d40ea41bd932626ac4cf8157135906260da82f3007e283418b89ae806b06d437b90cf005e151c42681bd0b2e191c01a82f3007e13c41068997062e273a01ac023036a522c01794830dee433c2a380c9031200d457f844d13e6055c59841d5870a07dc15c4023a91600bca4186f7219e151c0648671005a17cca278f770d2a0eac1c384450046236201ac1b5037a191c2cb820d083e0f0401794830dee433c28e8671005a27bc4fd80350cca182c2f090f528f2147c4cb41bd836a522c01786f7219e151c0c481bd03a908361e0872d0436470c33690da83fb06d4284911e83ab291459589f7296631c20dec1b503120bcc01f89bd062e286a0dac84d0cee08e2017c84d0cee08e4426802f05e6267401fc2f90ce200b401f402f836a13ec06486f7219e147488f8321291606240ea8c2d07e607f492881bd153a28cc54685970daa00ba0dec1bd0a060f0c50e85970c8e28ec4f68617071907f6548850315a507560da80c9291606244f88b1d147e31c43e8859709f630b456a83f30daa2bec92881d4836b0324a4586f7219e06240fe820d152627c457d8b1d147e31c42a487d315722c6456a87fd0369083606486f7219e147409c820d20261f5442083dc841b1bdc867851d223e0c84a4589d7051614844f641fd81921bdc867851d291607f437b90cf0a3a447c190948b041a494450e83a304360a2c4eb420da91627c451f80f9223e0c8410d8c7102ae0b1c3e881d7255a3ddc1ef8b1e83fb28cc4f091b3152500fe5de9479007e032c03140c9805a19c43278693087a0d4c3028016805b032401641d982d215b46d441d58e5a26fa04bc0b7012d02d639780b482af0cbc1a741179a0234ca01fc2f3007d035e24b8156814b091405240d1808e223a05dc671149d02562c082ea80b7160c00a40538e1a2e2a01fc27b043900b613f8281068e014c02d8281002e181402980d106820c44029828105f20bcc1a0802d05da09ec1a3803f01760254224925b01ae1c6c39082930749035e60f899d07ee3f1456c8327041a3eca01fc2f905e603b400c80a1007d02ee1a3879d0502005c302805318f60bcc1a082ed04f60d1c28d864f08020ecc4ce8fc5064e1b72029c2f9005a09fc1a380a9039a09d428d8c1e807f035c1d2402d84fe0a041a3803d05e61bec195801705f20ad401682750756094c81d8484805b1bec140827f06560be415a86b705da005ca5f904f0c0a0d048a2827b05e6075401e847b068e0344186802d059223cc7e281d908ce0bfc602402d8e1a0c9c2788fb11e823ecc7be8f851f72045c05d802d03fa00fc02944858a361e72007cb49001e2c92240c64f07f911fe4678acc840f2c8453c8207159111362268a4088fb2a84526447789b22902233c9a1145e0c5c502445f945e0ca44eb4457a41228ba225cb310e9e2d4a223c9a514e110ee58389fc886f0c9419789dc87b30f647db4433820a2d1c7848bcb0ac910c618782a1234910be6958eff048a10a60c28fb68847108c64f442599b62e12211c329066a29fa20bd1b504461d2c513831914f9105616b824501c6104c5828c07021e088a16bc2d70a46292466d4413980233f40c781871b11103e8928ada881b0d9c6a643f586ba3c140c18dcc87e328e457c43d99f663ec47218faf1f5a0454106834b0abd0e461c88eb31e0e05fc7db4391872224a477f43af94f20c6c4e243ad922a053459c42c78dea0b1a1d4cbfb0e661cc4082435da4b60d721d3c68118790d761ae8ad6870704949bd435d86ba0dbe060877725150d7e69e81491f690d761ae8b8517e20524671435d9c2234140ad8b8482af0eb40ab8fee81af035c173903a860f4d7c3fb82a920750c1693683f082af1be438284da827f161c86040cd9cae)) (q (ReplayFast.packedGroup 6 0xa2c192845929460a4422c94a0834331640bb81a11b2d06ce0c081851af906c617192d0835b016c2214191891e0aa209dc19100f204ea0c8ccad048104ee7b2903b1cca04ec790418b84be02620c4c50d0a162a320bac17519d105b699c82a6827f0d1c49e898d09b6009a096cbe11dd6096c6c340ed81da0d7c78840ed81da34c40a68cfe81db058465140e981660e3a054c4c9071d01de2a3804080c700b414a805f10be0c4a02fc079025a017c1798077052a018c86580a905760bc4177804f01d2307c9fa8313251a18ec0e78189043a0dac9d940e9868e0d0c1de906e81530bbc0548121069d02a60279149052a432c02f82e325a204b417980770aaa307c3be8b01005a03a42aa8527062e278a031c05f025a155c17192d100ee4524076906f05de4bcc178806304ea2aec1a380a881db013c02f812d00ee0bbc178834304ea03b2096c33923a102a61c78517052d017e14a831300be0d048e8405f81520d0c318829505e218a403c805f1ff21c14096806d022104b63188733043e0aac14a86291ff20bcc13a8abb26fe04b415882ba825b0acc15c411185e20a4a054c2f105de02a4860834881e3089401240ed8a2e307a03bc2f3052a01dc09582bb041606ca074c4fd10f6299c11989b880ef049417982ef036501d60938006802301cc00840578f9e280a02ad0d3224901460b6818d031e061c6b440499b2a062c73f401b8b024302003c04924b60124063805703ca0144003833100ee0d0c2618d2d068e006c02a875d039a18c484f900d2472267400c93df020615ec1c84055868e0d0c02a8049018e015c0c8833100a2130c03a91b51802159462080e91f423e7c2058dc081d31a046e982571f1101d6198834300ea0bb438f836718ce41547d8824f0d020e1203ac34301d9015602480c700ae014400380770686130c1a381b101d2149402a807481d30bb42fc81f080eb031c1a184c32512108c6a6405586b60bb420b401b8092015c028800700ee006c97f9075035a0c8c12385f11f21006e02480c700ae06440f28051000e015419880770686130c696834700ea006c07480ed993e108c6e4834d20a903a6176931d06ce0f641228d2a803726746008565048e105c30081d10036024423c810501932f8477a4075868e0d0c02480c700ae07941988051000e01dc2618d2d0e5e43e406482fb0c1201d407185b5236a01a469c40c9a3de4e8430082450c5e074400d8b6680eb0d0c0248d2d21f21cbc063805703ca0144003833105f61824071864b0e0616d4122854701d234ac9ef912507e9015e0248051000e031c1a184c31a5a0d1c03a80c9025a03b487c875d027e024403f8111040212ec967805705f503b692d80c70686130c696812d074227fc6e480f1085d03261a180491a5a01440038075018e130c1a380ed025a0e8409f89ff1dfe04142888463019104fe0638343098634b4a058110825b4c7409f411186860e8415b8a6905da038c7798f09025a15fc78140ed8092031c696834300a2001c03a807709860d1c91c939f0122427c00c80ed0222073632593a10c21044609f80c90af6044209fd1b514be051448a4111874227fc77f84291b9103261c091b513fe34aa03ac077018e130c1a3886b027e03841d88581075648e4048801b00fe13d48928075213e1d1c0828f0518023c4203ac1d12612297435786b50e8a129c88c82b480a30124696834700a21a547c080a92472082ca614051809234b40f68347018e0d0c26182130662015416581e503220bec03b8b97291617d4028857b24b601d41118c410c1a1592028c0c716ce014400d923903a2530a03ad31d048a0f6492d8a2904aa27740988f07031e3622024c343068e0c2c98e8049064e0ef4188899d084a04fc34a8d1704261de417d8d2503da447c01fc56d007d012602480cf0182001c18582fb06860d1c03a8d170ba60444340928d206210c413f8a4d18da266465e8e990462265203ac075206210c469c91aa80eb26742b282490ebe45649d08c0118f10126003830b05f60d0c1a381a7009208140e6931d019201d43af903127421594600923318f10326003830b05f64c740d3804906860d1c0648425027e0442102c00706160bec0d38049068e092403a80c905d60d0c98e81118ba62c1468b86810e9103260d3830b06864a3421894ad06220c3c9118111084a089435f824508ba0d1203ac30b06860d1c1a9899d027e0812003c34300da0ba403a8007027e03242fb899d040b52b436782d681930bdc174806d0416001c064807506860d1c261899d213e1d1c20b407585d2001c17b806d068604fc06480750986496c98e8d2b05ee084c1028343084643e43a390e90e8a188421986af26d101d617b821300da01d498e832a800f0bdc10991af041601b41a18347000e130c1bf899d236a427c1d68417048a1d1a1bfd25b06fe312c25d86bd08b621dc239840c86ff0adc0828914856f1d245348efe800f0bec109861506860d1c2fb8353056e03bc81d94ad0032001c050837f070b1d246a6437f90aa19f47e44353933a46ac21886cf1a710cae1a38425056e04fc0ca430b86160bb41a1832b0e0643e40718041048a1094077903b01b2007c643432b865648cc91382ed068616e498e841485d704fc175434f81524302195c34729160c2c91982ed06860cac69080410722) (q (ReplayFast.packedGroup 6 0x4702021c0070cee0b1c0218b2304de151408c80f70e12289c07e83f10a1e0394008826f0cee0ffc087842101d1010e0088677026614ec132883f100e0ffc210804280a70cdc53e4043800e46f4500401196b2001e3a58007008628ac03682bd030201745928011162e03e433b82d9193e0cbc06287c9105648941f8404380da001c15e80530e96001c33b8c9f00da060415e805d164a004458b80f903624fd44e6826d01020b1c451808919da04fc0214081879a1444068405d80ba1d2c003808114fe4fd4036874b000e19dc0408a7f00ba327c197829500f227341b18b5301d61d2c0038677010229fc02e8c9f052a13840369119162e06c407c83b715990176270806d0dd2001c3a5867714560a1c09983f108a6538c02e8157170d017633b874b000e01b4374808114fe28ac143813300ea0fc436984e129c613a44438453159e070409b872b030232d410f810b037e12cc26384cb0e2a11d402e867d10322eac283410b82660e3c1c4851d083a327c02b83ff237a200c40590bb0f26042c0ac81928383001c3a5806d03570cbc50141578ef620e43dd413789c2446458b82870da61cac37480f908b203143e190bb045a318a040c06d057a001c17e805280db001c3a5806d14a604dc33b83ff08f60fc40408b2505c604cc515823b193e4fcc16a883f107a201c40e863702ae0a7209bc677000e1d2c1f88081164a294c58b82e3026604da040c0070e96294c171874b000e19dc1f88a2b010229fc1118131193e0704a4640818e96001c515867707e2294c0c083370bde273465a8c9f042e09b40408b1703562aac1e6851100f506ae28787a127c5020600381810cee4b141ff823d058d01b6003874b14a606040408a7f066e01b459281c30a8a06aa0e1c0070e962c5c171867707e228ac19b81c3103e43ac8c28acc8387071427d850f15560f3403d406d85c60cdc03681b580ea0d22036c1330bce1714036413789c22b3ca718afd21f61392036c0070cee17bc19b8c9f127a425c121806d018604dc97d81ea826f0cdc5e54081800e1d2c0408a5281d3399402d8e6a81031cb417e800703021d2c33b8c9f0846086c040813714560a241ff80e9258a0b1c32183c128661f4c10c8302826f001c33b8c9f05fa108c04080f701d31d2c0038b170bce19dc1ff82d911560de4057c86121ea0592040c74b05fa001c33b8423193e2c9407f8acc800f0604003808101a64ae43ae8119064207442f380af005e073a057c0d305fa344a040c181000e02bc2a38081026e074409882bd0dfe19cc03880e901f2070c0e64071820e04240388021003e41e40da41cd816639f20e1c0f9064a0a2c374872d0e220b0c0e687c31f2627c209bc0af0302001c04081c30a8e17142f381368103151c07481e5010207420f2c54721f20f1419089d7039f28dc07f8a3e8103171404040e993de2ad40e78afa8103151c04082e301d1074658f89fb158a073e19480fe81d303a44f88ab9142a0ca48c29111270103a6373835913d22834369828907b502065258081146d02be059818101c603a451e80e313ae0e3c9198a37015e28ea074c0e32312001c17e81c305160f9a004c0110a8e03a2003c00903a243e40c0800903a21d740038a3d067a2992003c181001207443ae80b3039e151c071838f145e068c8f4800683a30cec19c8a2e839f00240e881cf146e0cf452d41d1947e0cf453541cf8a7e04cc1e392ed107e43ac8c28a77067a292a040c359147d00260c0808113ba222419c89ef21f227a44fd85e7001227b2040c181065e02048c486ff0ce64ae428e854725ae299453581050a7a296a040c32f057a06040e78a7711120ce458780f9158a026c0408a1f018a1f1c840921d20622702040c29525a202046b941cf865e0af40c086770bce0774a53836310b6218c85d87cb039e269c2d78a0b2362074434e828d07f629cc30493611f1a3e1c1a0831f1f061f643cb887883a30af440b8a650232296c5308a6b020a4fca0e7d4a710c243d4197836311120ce40e7909d048a01d4a568404839f467c8f489af136a14741bc816483031d4416640ff81fe1f4c41f826081ff086c07f41658136198420c80670cf61eac85288aa82af0e4c1a5870e82770db423584711c45046609d81190022151422d907309f2016c01381f50c4e18bc90683470d262a5c1d78c270df60bcc07e833f068e0a0208cc1190277151407a4119823209341cf41198992004461340dd84e64eba056c0c11719004600886b90a8a4b1422d873120e613e402d8627015a009c2638b9901ba055c33f40dd8cee03743d881570bad03768ec803100f21c1428940ad8a8a116c27c86270cee41cc00886b90b0a04645d984a913d6016c1a385e912ba060448a40118a8a4b1422d87f7258e016c27c920d07a604ec00891a527960d1c06e80ad039e03d40b241cf88b61cc41604011a58a19dc963845b0a8a483427c83d300b61fdc3988027072a126c00882c70cee073c21083fe839f19dc5ae925b07e209ec0728adc82774b1c2a2805b039e074401383951926150c210813a83a315143fb92c700b6116c96281cf09f20f4c9e591a501ba0d1c05681d10cee483422d873105820ffa0e8c543084228820e7d2c514664b149638545241a016c0798a830666150c8f5889f0f2203d42a292c5184a29548bc8394839b) (ReplayFast.packedGroup 6 0x2e5c334873b113a214c0158245152601842bf805500cf0d741384061871206f458e861b15a9015e20e8439063a0f0454940538a9209140298af900ae04cc282835d1b29014e0998043007a091428e85bd00c21414879835d10862104877889f20821cec35186e315962804528809b242a014c6eb4061955e010c01e80610dc62bd2030c3c700c204cc28e808713d901860998043007a147425984cb098e15f45578af513da065437185e118221a6c1ce40438a92151428e806109661234264849307e200141ff8b550da22c841e3813303aa288c115804280c315242a2808f00ce01b4058803b164a29ac50a828906324af43778060816315142a4808f00ce01b4082851d0162088c53f82ed14a6469c3ea884121e62be2058c5490a3a023c0338545020a02c43c180b51882296c506832d22ca0a24350886d071502d62a4851d011e019c2a2810500da02c43c180b5018a0cb48b28c110632114c50740c58a3a151408283c7010e277205ac3c70d421bbc39b84eb108643bc05a82ed145d02d690980ff139d02c68da8ac916ae29e48ae83c70cd245943ea86a1181101b600283ff16aa105c5908b5714f219a4371916480cf15140368067000a04cc590406780da00ac2a485450a3a1bec176813313e200ec5928b21022628fc8f5889d2102201c90e8067136e0dd410f8cd7095901b6047802b0a92151489f851d016200ec5928b21142a001437d82ed00da2b5451f89f10db21bbc14391eb010e227444d86192102201c43e8067089e4812058c08f016201d401582450a8a0e248a482f905ee038489282708163152428e800507fe2d545ab83c70dc6021c4fe408f8a92151428e82f3000a0ffc5aa8b2116ae0f1c09986e3193e021e230831d033210741c4404396ae1b8c53c832d1822039c4fe402ba6ae00ac021803b0a8a4802036c33300c30bb451f404380c200ac24a82450a8a01b42c0837b24b62b54182808702a6010a043cd5702823552036c06100561254122859500da021c6aa925b19aa058470440878a8a1254036808708da2b52043ce0f02ba364c92d8d0280db051c0a5806d2466330a036c147029a496c6ad4061848a01841ae806d1aca05146e6406d80c200ac01d84a3092a09142a2806d0b020dec56a830502d60db2036c06d1cba05147e0406d8816021a030c24500c23c7c2a28495005609142c0837b1e4a384456a830508de3c5a030c495048a10742ca8347016a091424a8595005600ec2a4854500c2066459286e308c227c2030c02b0a8a2c8401e8b228077151455c402b894612541228559018a496c047803b0b02046c063834700da04cc7928d951e32384478f8ef9016a00ac08a907f03e607fc0308f2a810f398c0a28fc680db00ec1a38581011e031492d84a3092a091423d855902663c946ca8f191e3e02d478b83970162102c036403b848a031492d84a3011e00ec04384950a3a11ec2ac8389083a04cc7728f251e3238440cd819d072e00ac1828f1708de0d2c3b68361260a0f0c1328647210d023e2a280f30a92147428280c9033204cc4368af9011e0cd44f6408f878e023c3c587932176228427586a122ed03262828545018a12542a483890196449421a8439002e0fc2062c24506f609142a2858100ea01e40348411075102be1b9928b00f2077a04ec56f1e01022697d80f10619020609680c880ef22ac3fc85e103fa2912038c0e515b100563499283002901b61a580dc808704ec1b68f5708da387a017c01f003200e2008c21304061152003c8590f1a4bb2002c005000e004453e8339005e2c54444870125aa0194020402f800e2b2c003801114fa0014021804b0a7e00bc528404b81c60b8c03b402f800e2804197802e8087280419c90f9169e2c8c19e859103ba2942017c007000a004453e833921f211ec04e8b4f140202bc1eb4011800e2804003804b162a01b45a7807100860b8c0088a51051600ba025c007000a2b2c008804a80db01c40028007231219cc87c864b06422804528806d162a152c56580ff164501b6145821b21f20c848c4851d0ce61bfc37a80f900da2c8c90a820d08b21f440eb90f7246a177a036c0f90dea43e419086730dfe46240368acb06ea026c2ef81d70fe901c600386611401010e0038a2700862bd2036c54715962cdc04d8488805f205c01781dd00da1f1a021c007000a0a2436c804308a61144591920d1629010e00380050022010c58a8acb1402012e07f920d1645010e003800500221cb423d80b3008629440978b2301f211ec3968a0100962d3c8c486ff0ce6151c0388b3709722f44427404388f6001400380e30c9614743398a0115962d3c04e941f100a0592008c329140100160038acb0102001c021801104de001458a92c5164602242f78a7d065a03fc5004089800e0044021826f000a2c549628b230266150c4e4864514020cd413682170c3e1a9c1e440058022001c040800514fa17bc4e48a01066a10b41f140058022001c040865d000a0b8c5134081800e010c1378089026604c4591808114f9022633b8007002219740448a51162a16b444f8791066603e42a08197231e0ffa044c011000e19dc52883330dde010c32e826f258a2c8c099853b0e76226485d90f3147101b633e83e080bb03dc08c4043800e19dc163801100862c541ff8421078207242a086ed000e)))) (q (q (ReplayFast.packedGroup 6 0x2d540798088800f2c4c15e806d16ae001c59a852900f60ce404340959d26159c7484087a1f202ba03dc07b14f101b658986f5057a150419989fd2462226480f808714f201b41f540879626150437a89fd2462226c87b80f915e21144043848a81172c8401e8162810f022c39a8b131592021c1bc8b4a81172c4c5aa89fd0a821bd4918889b01f243dc044c48715e1021e5648b5723d6226c87b8af10df22c4c07c8ac90a7e1bd415e84510112122c1ba91f30bbe2d042cb86d5010d02265898ac9149a03e437a81d701162d5c199808881170ce497d835a811347ac44d87c50589021e29f8451149a1bd431886730eb62d5c91887291132318c142831280f72934589813113fa086c8c187ee800f2b245898a4d000e2c842a39189015d001e29f8011078e0ce44fe800714f101de264802680af2bfc3a78b16806b015c37b87430cb247bc28e911f21f2004401a82ed149a28f451b8b5b1496275c059809b06f2106440290a500ed00d602b90f9002200d403d89f2806b015c8f782f30a3a00d44f789cf0dea03e48f889ec806b0af487c805723de447c05780b323620bcc28e832f010e2c3c55a81dd013600d2043c32f01f2021c5068ac5015617842f181fd1585021e07c86f5010e287c8f88aea80f72bfc55f80871661015e87c922300f629dc37b89dd28da1d0c32c911f002229e45378a5b14d6109c04d82ed00ae46f451788051016077437990a50ec6097433e85ca80f7447ca36807b164243e41768a4d13fa2d2c3d68ac880f71bdc8f78089223e022c9198347006634e403d809504a5022e044802b80560d2202bd22305da015a044d46d0022145405e82f300e701d43ce4057886e117a017c73505da11f2010c2cf005e046c0d380c1068600840588fe11bd6060c794402f86860084167802e809334ac72a81451e2100be1ae804880432d8428a80f501321ad436186bd051e00cc28d83cd005e01cc1a392330fc2033c063802107223514626402184422fb2000d25b044e0ae41b7925b15ae0dbc9ab925b000202841b7816724b6062c04c84cf0d6a1af462d823f05e60b32000c36f24b603ac4b7805702aa3b8492d836f02aa28940448001004e026435e8234800302dc0aa925b024a4dac018802101ae3b7c2418409012e3b74a0a83d52716204440787dd0ee60d94000808b045208cc11b86870412030c05a4057a6ae015a075c36f26ae496c050c14900ad02261b7935724b633aa03ecc2117fe04f45bc401d8182028400e801901120a6c8d240658856109c5414025853e009202cd1471556143c57c403d96421414578403380b20d1c0d2834300ea0bcc17182ef022200cc26383b3174601f401e81e320de4bec18088ec80b31a9403a806505e60162032c0eb025242ac34a8343033201d417980050b7210eca36870100ca081a075c129038d03a617a904908fd02e605c8a1681c30d0c8e840dd85e601d2068c0df25b5032650c8c5502e102f681d82e70fed02e6511874f145502d60168282816302c46ca81871bad02c60c781851e2101265d781b30091023e0478ee51b5606147b6408f8a5e09f2026c333214500ae1a389b2802343e43ae80b100221c0c93a80a30a8e2b2458989fd16962c841e3809b0de20de42c880b9009a075c40180f305c242ec14d829114f1004605890f90eba02bc05a8761048a1d7487c808f223e4b441d2802b2292004434a40b58ec2151c122808f0ce21efc3ae9233246e103a047c347017a1d842a386712756488c87c875d011e275c91184370eba02f43b082450169023e8278269011e29dc5178a5b010e2992047c51d04360ca40478a3d146e0f2c51f408f811e2bec58787ad1569023e194851d01f2023c0ee8465163e001e09c8006817b02c484780bd149a0e943ae935f24ea0316122879c817b02c487c875d057a02ba05ac9b326be1012058c0050eba02cc05a80b105f20bb40e940b5800a1d7405980b123de16041a382ed246e34e2058c02b2466009a012c6c905420d5c01240af962629344fe8ac9010e2d2a047d2d11d35021e0ee8667017900262a380e3001101f603e81a5207101f69da8121068e01f42c4858500ea0acc08883b320f606a45cf407d8ad241a4359857f26be21ac12f8121251613cc010912507520d74057895301ae1a5420d8403156e2acc29a8bae80670eec095803280f70cc4392406d94f20a2c52640618cce1bcc9de40578422015c0b7817480af33dc0b48d0680ab015402b8fd508da394202bc46f08d6395202ac3f91fb9011e02392fb00f60c341e883d305420092029c05302f6061c76c40539e8205bc77f404380324a5201ec005184d00ee42f807d07c900ae8a492330b29003e2a285490076014c1908043005a00f4015851d001e280c5008333182e275c14d92fb0e12321c33793b30f7e27dc4f0826313d9003e01d8321008600b401585490a8a0cd4197832914a629fc38482e305364bec64393b3001d014e592833513e100ee021802d007a00ac2a482450a8a1474029803b164a2c8c4f886690dc61cec44e90eb00ae1a545cb85e100aa193c3df83fd0cde0ed458f87cd147e1c240308389210606f41a84061808600b428e854500761524592803d16461b8c02b86950bc212cc56a86d107390156021802d0a3a1514029803b0a922c944f8803d16461b8c02b86950bc2) (ReplayFast.packedGroup 6 0x20c1f7405380a6037c6414053a6ae0f3402c8071001203dc08192db00d6312c029407183de0166642810880a7146c1bd405180460bcc0178008809f395c70981831acd00fe02881a0806703040358107019e2f140198563007e01ac08380c10066158c0678bc5245215b40fc806e8073013c01c851d068207ec92d81e30bde087c1f78313054245c2027c1e3000a03fa01ec8a5234900e603680390bde48a401e804103c607ec92d800501ce45640278dad1e7a3cd412b8d20809f067c166403d807a078c0fd925b05fd00f69148135012100e60028062806f27cc04d8abe806b01e40c88240804f028401680bd016a013c08a83888013002403a803d006e145401c4009807a016403a8039004e016c0958009006a03e404382130ef22bb41f782d101a900d6004803900ea009c8ec805b00e211a2004c07500120d04029803480e300e403a80270e46001201ec51d0069000e01180af0006154c317803d1061016603a82b900ea40ec00482db006b01d40048039006a3b647a48131048a29bc02c82b92076476406491491f89016603a8009006a3b6409880391e920914537804124b60324176809f007a3f1201ac03900ea00240cf80350572496c17f82d3048a05ac50b80711c1100d60cf803900ea002481d91d9044e03240b98027014a01045378341026203bc5f38ef30032496c01a9269022e1a04043403980ea002456b879d2076496c064400d821e02c2004c07500122674620800d0446150c01c8037020a09da01cc99d0012003401c813f00b1003606b80a7004602cc05d914902721854109814f001a1e7409f83ee801301d4004810500ee31040718a7119c2140441f826b0ac9038e03a8009020a01dc620853904ee02443978011048a1cf43ce812303ee0012048c553001e155a03bca15063229aa004c731006e01dc0048c41008229c421386f705f207dc15c879d024a306a03bc14b006e091402cd31d0f3900e681b80fe806f05b401b8c8503760fbc92380d4806f05b40dd80d506820fbc978816d071e00e401b83ed258e0164047403782da0fbc06a8341071e00e40bc80372372451c0718ace806f160c03b845b0932046409b84f905ba0a8c2eb862f1896495401b4039a5e2260c5e98583007202a409b40398e6245f400f8019007202440878b9303c20a8a054c0a9000901de03b92c6829719dc2234007836e001a016c02d000d05262408006807700ec0034015802a001a0a3c3bd000d050611c800680bf017c0034045808a001a025c04b000d018e0318006827f0b9400340238046001a09ec1bd000d04eea2e8006817319dc05c41398772001a05dc0bb000d04de1cf8006826706bc003404f809e001a097c39b000d04b62fe80068253353c00341258cee06b208dc279000d04565e080068227217c00341118cee173a087cb97000d042e79b800681ff525400340fd8cee522207ccba3000d03d633b898c81e7409c00340f18cf2001a075d033000d039e2ee8006806f19dc01b40e5a90e001a06bd4e1000d034e128800681871efc00340bd8396001a05bd4cd000d02d63db80068167522c00340b18d12001a051c0a3000d02be2248006815741ac00340a78ce2001a050c651000d02663278006812f1814003408b8872001a044c441000d021e34a800680db00b4036402f805e001203dc189152901b60028006806b1c7c01a404b83da0e2201ec05b057d00d638c822e805f0ce401a4007800e2cd4025819f007a48ec003804b166a2c84099802f066601b2017c735000e00ba036c1e715e100f610389fc800f001c03d803d06ee01ec0448b5500da012c590800714f2034c5ab86e3065a04e44fe80e718222b2201ec08916aa288c369807b00962c8400380d316ae021c2598af108a600f4072847521f6022a043c087000d0226003807b09920b9c043c00f010d01ee003800f000e01ec26482f3010f01d41c7407b959201ec5ab8a4d23d6226485d804b16422bc4229808a80f7001c4448c2680db012c59085391591012e003804b00da2cd408c80d3105901b6025852d1591012e003806d1592151459a804b16ae01ec26a804710622c0c1df8cef066e2934377831d13f901ee4fe800700f603dc0368ac90a8a2cd453c91b512bd01ee53c800700da2b242a28b35149a41244fe406d80962d5c003845b159219a40368a4d0232410459a889d100e13e41e68aa7238627f2036c06d03de29e2036cac913fa026c00380f71446012c5ab828900da04c410d83351002412c371882480db001c56489fd0136116c59a84f90e62189c31783cd1886020c6778de4805f00bc2dc404b80f629e40368a4d000e012c5fa8b3480f7001c19c946c80db4c6c003404b81a60462003c9fd00962d5c3358b130a821bb419a873b113a420403681d7000e293403d8a790bde271410b918304cd01ee4fe804b16ae2c4c2a086ed112601b2025c007149a0cec0088e2b000e293419d8035009501b60038a4d00da2d5c19d801105c600d4053406d9626150458986ed13fa001c526807b0b8a021c5118c97246229e444e85ef05da01b442989c516aa1abc3c38b41000e293417685ef066e4bec18a862905d24f32043c007239501ee0038a4d05c6001c5268b4b0e0e01b453c89fd16261bb464b8a2280db27f458986ed2462226c87b8007149a0cdc14d82ed05c2)) (q (ReplayFast.packedGroup 6 0x4020802b0225005600a8005005a18c431480ab00010056002802d0c6218a4005801f002a1e72007c2ab0075002e005805d001d005e179813e801f002c000802f000a0fa409f400d81ba0082005c00b001a0d5400280110016048400083470036003c08780db0aad002e0068005004a002c00087f700ce003c0a08017004e00a4002802d021e0e2403183830292333a014c0250fee00340058067004e4c1c1d2800500220cfa013c005028200e40138008802f000400780050022009404591ad012600e419f400b8016005c2aa8000803f001408d8000802f00943fb806700522c0c03d400b801a0094397801700161c043fb925b0062007a00bc005006a000400b811a801b001401b802500021fdc01f803d02420d1c9da90c1001900f601e8066807f0014008813b012100f600080050d8200d40144037806e01ec01b80250fee019c017c06b005e002201bc001000a004456b804b012100be17980208057017c01040139a5601240a6815f1c150016009802b000a00bc1798372805f001406e8013018a0002015c01300561604000402b8026016c3ce8055001200ac0658d29037d00ae009805b15ad004e0098004802f01442a84013809e014c017873300260094179812301de07dc06c86fb0df2279c05c8aa100ae0c4c22582870cfa085403040138026037462b401381ba1e7415c812516ca004c00b402585c6489c0044021859a007402c806c803b0014000811b001246bc8648005005a00741a186ff041e04b200bc06501f9004e1798013004200cc20e800923b2011c9138341013e005c4b9925b0bad005e3918086802700840198731083a009408d802d010e03cc089809705e600240978013037e005c0428c47007e0ae2012c025004200cc01e8731083a00ac009855509da1cc416691e3188e00dc15c830710d2032201bcc4724b6175401b82d2805700940198071083a109c015809d0262296a015c06f135d009601084ed006600f403482cd00560ae41fb808d009e0f3410f81b906261adc35f802502221c92034c02100661cc420e801280571cc4183806900120ab419f802a80d34fd40ed4013855e09649b3806924b6004a037c31b14b500ce1a1803300d60162019c06f007a00cc3f0406f80de01ac038c04f059901be035800905e600f422d873100d60024154806b00db11dc0748d20807b014401e406b8686011a02bc44b154202e402b811d13cd01561798004808f0154023805d848a0002023c05d008e014c92d80ec80bb015402e92270fee014c91b8404808f011c0299229012205da02ad1d1244e014c9148733000201bc0cf8055008e154403580291ea501ae00080410df60c24167835d15b61ed406388de80ab474403a91d100d600b4029922700de40c402a88f30ef2021a035d1d12062014c035834702a203d48ab406ba3a240c4029806b00ea0152035c053244e01bc0cf91d100ea23cc3bc8ae680ab03ec36e935700d5014e02a82ed00da0c84029834880ab48a402a405380a60c840168349036a051c837406ba2920e9202ec00f000101561b481ab14a5012e09a80010b0204f402a80010afe1604025854700120b8c0864055800215ec2c0805501b60d1c0874055800215ec004837d06e200042bd857f0a8e0b8c1a1836700a9014e06e8004809f0bcc004403d800a00d2008c011014e1cbc00082450e7a0d0c01e80310f3900f62ca80890116034c56b4035806a00441a180350a8e00b48c480f1016e029c1c780f9166604a42c183ec806b00f42a580350166008c968804f02360b3409383430ac615b48608bc4809f48cc01e80230235010e1a38146807f02fc064401380262a14164817d03b1007e138856b003d00f60538a59190500d60539467004612ba00fc2710ace02546d4817d1dc500761a180a28003000400e806b068600fa00ec0210002007400f803500a6004401e91d1009e0174125853300e20aa402140718346037c171810080bb000401080ad00ba0342027c05326ae007c00e8187030a35740a28dc8807b01d4000401d80020d0c038801f00420074004810500ba06c200ec07126ae007c000801d007a013c112821f02864f0466981831a7d00f6908803c80e3007c029803f24b601c4000814306de0332038ccf702fe34fa035d233000101661718008803f0164029801f007e0dbc000405980a6007c01f925b0532014c00f803f24b601640c68ce91be2056c1c8405980a6007c01f925b1a0e03340ad8f06803f000403a82e3000200d4070807900b2008402981a3246e469412781e90e0a469400f8011068e07c40408c7280b3014c000801d00120b8c021c00100864692029c343000100d600083430e661cc43978035191a2ffc1258131182900d63998731020a00045f5818f24662e0a000c02100022ddc3168af3068200d4398872f018602a488c925b00f900d639891250a322b8a000c021071e00041f7802100a6023c01a91b909920464892800501c900d600080d507de00d419b800880a7008402d800101aa0fbc01a8053001100d608f8079006a01641204053800203541a083ef0042014c19b91b9062602a4089405985be0a92000c1bb26ae0002029c6b705360902010c02100a61454014835d011d014e02c805309f2116c43b81ef0362002202cc02107de1cc40004053804218bc313873100a6) (q (ReplayFast.packedGroup 3 0x8c00e400d80020054122800c802b0054007800723b6002c01284250026013422b400d8016005415c800f000e476c00640158002003c00391db00160014012801524724f0404c807f008a005c22b90a30666006400982450066145200cc025067d005e002800f002a48e404c93c100fe01140128019234a4c1c00391db067e009420640158002001c0058005002e1e72003c00f00160014012800900020c4c1508015260e01ac3ce813f000e03ec0169171010e03243bc8259188d0056004800b00d60ae2007c00b000a18e4318801b002a003c15c4015802a18ec31880050266013a00dc00500850056002802d002a) (ReplayFast.packedGroup 2 0x1000e00249fa8005000600440058025048a0cfc1b380128013000c0058001048a01ca001c02f0002001408d80070142003c1798009021604bc00180ea800f003c00391db004a003419f800500290036007800723b6001400680158022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32837 : (runProg 6 (evenMask 217) (s32837,get4 s32837 0) p32837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h77 h78 h79 h87 h92 h94 h96 h103 h106 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32837 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3680,Z7838,(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5310 u62 62) u87 87) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,(R Z6286 u77 77),Z1973,Z1973⟩,⟨Z2706,Z7049,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z213 65),Z3840,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R Z5658 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,⟨(R u64 Z2879 64),(R Z7185 u77 77),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4506 u62 62) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1452,Z5801,Z1452,Z1452⟩,⟨(R u14 Z2352 14),(R Z6773 u77 77),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u121 Z3037 121),(R (R Z7356 u77 77) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4721 u62 62) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1790,(R Z6038 u77 77),Z1790,Z1790⟩,⟨Z2489,Z6915,Z2489,Z2489⟩,⟨Z3424,(R Z7568 u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),Z5411,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2033,Z6340,Z2033,Z2033⟩,⟨(R u117 Z2737 117),Z7076,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3886,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1280 121),Z5699,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z6638,Z2232,Z2232⟩,⟨(R u57 Z2921 57),Z7229,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4568 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,(R (R Z5833 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2404,Z6809,Z2404,Z2404⟩,⟨(R u92 Z3094 92),(R Z7385 u77 77),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5100 u62 62) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1836 4),Z6094,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6937,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,Z7654,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R (R Z5492 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2076,Z6402,Z2076,Z2076⟩,⟨(R u53 Z2754 53),Z7116,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4216 u87 87) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1363 u28 28),(R Z5737 u103 103),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2264,Z6702,Z2264,Z2264⟩,⟨(R u121 Z2939 121),Z7274,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4616 u62 62) u126 126),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R (R Z5858 u62 62) u126 126),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R u15 Z2420 15),Z6856,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3258 u128 128),(R Z7444 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z887,(R (R Z5185 u62 62) u126 126),Z887,Z887⟩,⟨(R u53 Z1874 53),(R Z6170 u77 77),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2610,Z6973,Z2610,Z2610⟩,⟨Z3570,(R Z7750 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3791,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1152,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1152,Z1152⟩,⟨(R u121 Z2126 121),Z6478,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2810 53),Z7158,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4332 u106 106),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1393,(R Z5776 u106 106),Z1393,Z1393⟩,⟨Z2295,Z6743,Z2295,Z2295⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7301 u77 77),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4687 u62 62) u126 126),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1734,(R Z5966 u77 77),Z1734,Z1734⟩,⟨(R u64 Z2460 64),Z6895,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3337,Z7474,Z3337,Z3337⟩⟩,⟨⟨Z940,(R (R (R Z5256 u62 62) u87 87) u126 126),Z940,Z940⟩,⟨Z1945,(R Z6238 u77 77),Z1945,Z1945⟩,⟨Z2666,Z7019,Z2666,Z2666⟩,⟨Z3633,Z7791,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z5336,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1982,Z6302,Z1982,Z1982⟩,⟨Z2713,(R (R Z7058 u77 77) u94 94),Z2713,Z2713⟩⟩,⟨⟨(R u14 Z248 14),Z3860,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u57 Z1242 57),(R Z5667 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2214,Z6585,Z2214,Z2214⟩,⟨Z2901,Z7193,Z2901,Z2901⟩⟩,⟨⟨(R Z545 u79 79),(R Z4520 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1472,(R (R Z5805 u62 62) u126 126),Z1472,Z1472⟩,⟨Z2359,(R Z6777 u77 77),Z2359,Z2359⟩,⟨(R u121 Z3041 121),(R (R Z7360 u77 77) u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4728,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1814 u103 103),Z6046,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2498,(R (R Z6922 u77 77) u94 94),Z2498,Z2498⟩,⟨Z3458,Z7599,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3721,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z5416,Z1076,Z1076⟩,⟨Z2040,Z6354,Z2040,Z2040⟩,⟨(R u117 Z2741 117),Z7080,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3890,Z334,Z334⟩,⟨(R Z1311 u28 28),(R (R Z5705 u62 62) u126 126),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2237,Z6658,Z2237,Z2237⟩,⟨(R u57 Z2927 57),(R Z7248 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1567 15),Z5839,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2408 15),Z6823,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7392 u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5136 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),Z6118,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2581,Z6941,Z2581,Z2581⟩,⟨Z3538,Z7683,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1123 u94 94),Z5500,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2080 u103 103),Z6416,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2760 53),(R Z7132 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4234 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u92 Z1368 92),(R (R (R Z5748 u62 62) u103 103) u126 126),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2274,Z6718,Z2274,Z2274⟩,⟨(R u121 Z2944 121),Z7279,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4641 u62 62) u126 126),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5862 u62 62) u126 126),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2433,Z6869,Z2433,Z2433⟩,⟨Z3263,(R Z7450 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z903,(R (R Z5190 u62 62) u126 126),Z903,Z903⟩,⟨(R u53 Z1891 53),(R Z6194 u94 94),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2634,(R Z6992 u94 94),Z2634,Z2634⟩,⟨Z3578,(R Z7757 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3805,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5562,Z1182,Z1182⟩,⟨Z2145,(R Z6538 u94 94),Z2145,Z2145⟩,⟨(R u53 Z2820 53),Z7164,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4363 u62 62) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R Z5780 u106 106),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2320,(R Z6748 u77 77),Z2320,Z2320⟩,⟨(R u57 Z3003 57),(R Z7305 u77 77),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4696,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1741,Z5981,Z1741,Z1741⟩,⟨(R u64 Z2468 64),(R Z6901 u77 77),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3352,Z7479,Z3352,Z3352⟩⟩,⟨⟨(R Z964 u87 87),(R (R (R (R Z5266 u62 62) u87 87) u103 103) u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1954,(R Z6257 u77 77),Z1954,Z1954⟩,⟨Z2677,Z7028,Z2677,Z2677⟩,⟨Z3642,Z7804,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z5381 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1995,Z6316,Z1995,Z1995⟩,⟨Z2717,(R Z7064 u77 77),Z2717,Z2717⟩⟩,⟨⟨(R Z276 u78 78),Z3868,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1254 57),(R (R Z5678 u62 62) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,Z6602,Z2220,Z2220⟩,⟨Z2908,Z7197,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z555 4),(R Z4538 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1497 u77 77) u94 94),Z5811,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2376,Z6787,Z2376,Z2376⟩,⟨(R u64 Z3064 64),(R Z7366 u77 77),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4732 u62 62) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1818,Z6066,Z1818,Z1818⟩,⟨(R Z2504 u128 128),(R Z6926 u77 77),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3465,(R Z7644 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z5443 u103 103),Z1088,Z1088⟩,⟨Z2055,Z6370,Z2055,Z2055⟩,⟨(R u117 Z2745 117),Z7098,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3970,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u92 Z1317 92),(R Z5718 u103 103),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2241,Z6673,Z2241,Z2241⟩,⟨(R u121 Z2931 121),(R Z7253 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4588 u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1571,(R (R Z5845 u62 62) u126 126),Z1571,Z1571⟩,⟨Z2412,(R Z6839 u94 94),Z2412,Z2412⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7413 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5154 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),Z6134,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2585,Z6946,Z2585,Z2585⟩,⟨Z3543,(R Z7735 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3778,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1127 u94 94),(R (R Z5506 u62 62) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z6434,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2783 117),Z7137,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4246 u62 62) u87 87) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u92 Z1373 92),(R Z5757 u106 106),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2285,Z6727,Z2285,Z2285⟩,⟨(R u57 Z2949 57),Z7290,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4666 u62 62) u126 126),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1694 65),Z5867,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u79 79),Z6878,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u64 Z3281 64),Z7456,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z914,(R Z5207 u87 87),Z914,Z914⟩,⟨(R u117 Z1914 117),Z6213,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2648,(R Z6999 u94 94),Z2648,Z2648⟩,⟨Z3593,(R Z7766 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),Z5571,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2154,(R Z6544 u94 94),Z2154,Z2154⟩,⟨(R u117 Z2834 117),(R Z7176 u77 77),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4392,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2342,Z6755,Z2342,Z2342⟩,⟨(R u57 Z3013 57),(R Z7330 u77 77),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4704 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1763 u106 106),Z6006,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2473 64),(R Z6907 u94 94),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3359,Z7486,Z3359,Z3359⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5290 u62 62) u87 87) u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1963,(R Z6270 u77 77),Z1963,Z1963⟩,⟨Z2695,(R Z7037 u77 77),Z2695,Z2695⟩,⟨Z3649,Z7812,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z5402,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2002,Z6330,Z2002,Z2002⟩,⟨(R u53 Z2731 53),Z7070,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3882,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1271 121),Z5694,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6618,Z2224,Z2224⟩,⟨(R u57 Z2914 57),(R Z7205 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4547 u62 62) u103 103) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1506 14),(R (R Z5821 u62 62) u126 126),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6791,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u92 Z3087 92),(R Z7379 u77 77),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z758,(R Z5072 u87 87),Z758,Z758⟩,⟨(R u4 Z1828 4),Z6082,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6930 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R Z7648 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1095,(R Z5466 u106 106),Z1095,Z1095⟩,⟨Z2070,Z6386,Z2070,Z2070⟩,⟨(R u117 Z2750 117),Z7112,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4186,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1334,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1334,Z1334⟩,⟨Z2248,Z6682,Z2248,Z2248⟩,⟨(R u121 Z2935 121),Z7261,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4604,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1583 96),(R (R Z5852 u62 62) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2416 15),(R Z6845 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3221 64),Z7428,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z877,(R (R Z5176 u62 62) u126 126),Z877,Z877⟩,⟨(R u68 Z1863 68),Z6154,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2606,Z6962,Z2606,Z2606⟩,⟨Z3550,(R Z7739 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3784,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1137,(R Z5538 u103 103),Z1137,Z1137⟩,⟨(R u57 Z2095 57),Z6458,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z7148,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4305 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1377 92),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2291 u106 106),Z6736,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2956 57),(R (R Z7297 u77 77) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4680,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1712,(R (R Z5872 u62 62) u126 126),Z1712,Z1712⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,⟨Z3317,Z7464,Z3317,Z3317⟩⟩,⟨⟨Z926,(R Z5231 u87 87),Z926,Z926⟩,⟨Z1935,Z6222,Z1935,Z1935⟩,⟨Z2661,Z7006,Z2661,Z2661⟩,⟨Z3601,Z7782,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3833,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1222 96),(R (R Z5582 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2162,(R Z6556 u94 94),Z2162,Z2162⟩,⟨Z2875,(R Z7181 u77 77),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z512 15),Z4480,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R Z2347 u77 77),(R Z6764 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u121 Z3027 121),(R Z7339 u77 77),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4714 u62 62) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1782,Z6020,Z1782,Z1782⟩,⟨Z2482,Z6911,Z2482,Z2482⟩,⟨Z3413,(R Z7502 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z980 4),(R Z5302 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1969,(R Z6278 u77 77),Z1969,Z1969⟩,⟨Z2700,Z7045,Z2700,Z2700⟩,⟨Z3672,Z7827,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3682,Z7840,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z5312 u62 62) u87 87) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,Z6294,Z1974,Z1974⟩,⟨Z2707,Z7050,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z214 65),Z3841,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1231 u87 87),(R (R (R Z5661 u62 62) u103 103) u126 126),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2207,Z6578,Z2207,Z2207⟩,⟨Z2882,(R Z7186 u77 77),Z2882,Z2882⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4508 u62 62) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1469,Z5802,Z1469,Z1469⟩,⟨Z2353,(R Z6774 u77 77),Z2353,Z2353⟩,⟨(R u121 Z3038 121),(R (R Z7357 u77 77) u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4722 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1799,(R Z6040 u77 77),Z1799,Z1799⟩,⟨Z2491,(R Z6917 u77 77),Z2491,Z2491⟩,⟨Z3425,Z7576,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R Z5413 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2034,Z6342,Z2034,Z2034⟩,⟨(R u117 Z2738 117),Z7077,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3887,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1282,(R (R Z5700 u62 62) u126 126),Z1282,Z1282⟩,⟨Z2233,Z6642,Z2233,Z2233⟩,⟨(R u57 Z2922 57),Z7232,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4572 u106 106),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1564,(R (R Z5835 u62 62) u126 126),Z1564,Z1564⟩,⟨(R u15 Z2405 15),(R Z6819 u94 94),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u92 Z3098 92),(R Z7386 u77 77),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u96 Z803 96),Z5101,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1837 4),(R Z6106 u77 77),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6938,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,Z7662,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,Z5493,Z1114,Z1114⟩,⟨(R Z2077 u103 103),(R Z6410 u94 94),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2756 53),(R Z7128 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4218 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1364 u28 28),(R (R (R Z5741 u62 62) u103 103) u126 126),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2266,Z6713,Z2266,Z2266⟩,⟨(R u121 Z2940 121),Z7275,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4620,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5859,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u15 Z2421 15),Z6858,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3259 u128 128),(R Z7447 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z888,Z5186,Z888,Z888⟩,⟨(R u53 Z1879 53),Z6174,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2611,Z6976,Z2611,Z2611⟩,⟨Z3574,(R Z7751 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3792,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1153,Z5552,Z1153,Z1153⟩,⟨(R u121 Z2128 121),Z6484,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2817 53),Z7159,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z453 14),Z4356,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2316,Z6744,Z2316,Z2316⟩,⟨(R u57 Z3000 57),(R Z7302 u77 77),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4688 u62 62) u126 126),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1735,Z5970,Z1735,Z1735⟩,⟨(R u64 Z2462 64),Z6896,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3339,Z7475,Z3339,Z3339⟩⟩,⟨⟨Z941,(R (R Z5259 u87 87) u103 103),Z941,Z941⟩,⟨Z1948,(R Z6246 u77 77),Z1948,Z1948⟩,⟨Z2667,Z7023,Z2667,Z2667⟩,⟨Z3637,Z7792,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R (R Z5338 u62 62) u126 126),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1984,(R Z6310 u94 94),Z1984,Z1984⟩,⟨Z2714,(R Z7059 u77 77),Z2714,Z2714⟩⟩,⟨⟨Z251,Z3861,Z251,Z251⟩,⟨(R u57 Z1248 57),(R Z5669 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z6586,Z2215,Z2215⟩,⟨Z2904,Z7194,Z2904,Z2904⟩⟩,⟨⟨Z546,(R Z4524 u103 103),Z546,Z546⟩,⟨Z1473,Z5807,Z1473,Z1473⟩,⟨(R u14 Z2361 14),Z6781,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3050,(R Z7362 u77 77),Z3050,Z3050⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4729 u62 62) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1815,Z6050,Z1815,Z1815⟩,⟨(R Z2501 u128 128),(R Z6923 u77 77),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3462,Z7600,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3722,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1077,(R (R Z5417 u62 62) u126 126),Z1077,Z1077⟩,⟨Z2044,(R Z6362 u94 94),Z2044,Z2044⟩,⟨(R u117 Z2742 117),Z7082,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3891,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1312 u28 28),(R (R Z5707 u62 62) u126 126),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2238,Z6662,Z2238,Z2238⟩,⟨(R u57 Z2928 57),(R Z7250 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨Z1568,(R (R Z5841 u62 62) u126 126),Z1568,Z1568⟩,⟨Z2409,Z6825,Z2409,Z2409⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7393 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5139 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1851 68),Z6121,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2582,Z6942,Z2582,Z2582⟩,⟨Z3539,Z7685,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1124 u94 94),(R (R Z5501 u62 62) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2081 u103 103),Z6418,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2763 53),(R Z7133 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4236 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u92 Z1369 92),(R (R (R Z5750 u62 62) u103 103) u126 126),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2275,(R Z6721 u94 94),Z2275,Z2275⟩,⟨(R u121 Z2945 121),Z7280,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4642 u62 62) u126 126),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u1 Z1663 1),(R (R Z5864 u62 62) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z6870,Z2439,Z2439⟩,⟨(R u64 Z3269 64),(R Z7451 u94 94),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z908,Z5191,Z908,Z908⟩,⟨(R u117 Z1903 117),Z6202,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,(R Z6995 u94 94),Z2635,Z2635⟩,⟨Z3579,(R Z7760 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1185,(R (R Z5564 u62 62) u126 126),Z1185,Z1185⟩,⟨Z2147,(R Z6539 u94 94),Z2147,Z2147⟩,⟨(R u53 Z2821 53),Z7167,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4364 u62 62) u126 126),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z2321,Z6749,Z2321,Z2321⟩,⟨(R u57 Z3010 57),(R Z7320 u77 77),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4700,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1760 u106 106),Z5982,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2470 64),Z6902,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3353,Z7480,Z3353,Z3353⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5267 u87 87) u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1957,(R Z6260 u77 77),Z1957,Z1957⟩,⟨Z2680,Z7031,Z2680,Z2680⟩,⟨Z3644,Z7805,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R Z5388 u62 62) u126 126),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1998,Z6318,Z1998,Z1998⟩,⟨Z2718,(R Z7065 u77 77),Z2718,Z2718⟩⟩,⟨⟨(R Z279 u78 78),Z3875,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1265 121),(R (R Z5685 u62 62) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,Z6606,Z2221,Z2221⟩,⟨(R Z2909 u128 128),Z7198,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4540 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z5812 u62 62) u126 126),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6788,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u64 Z3069 64),(R Z7367 u77 77),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5062 u87 87) u103 103),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1822 4),Z6070,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2505 u128 128),(R Z6927 u77 77),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3467,(R Z7645 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R (R Z5452 u62 62) u126 126),Z1090,Z1090⟩,⟨Z2056,Z6378,Z2056,Z2056⟩,⟨(R u117 Z2747 117),Z7102,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4181 u62 62) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u92 Z1328 92),(R Z5721 u103 103),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2242,Z6674,Z2242,Z2242⟩,⟨(R u121 Z2932 121),(R Z7254 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4592,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u15 Z1572 15),Z5846,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2413,(R Z6842 u94 94),Z2413,Z2413⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7414,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,(R (R (R Z5155 u62 62) u106 106) u126 126),Z864,Z864⟩,⟨(R u68 Z1859 68),Z6138,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2600,(R Z6949 u94 94),Z2600,Z2600⟩,⟨Z3546,(R Z7736 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1128 u94 94),(R (R Z5508 u62 62) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z6442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2785 117),Z7140,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,(R (R (R Z4248 u62 62) u87 87) u126 126),Z387,Z387⟩,⟨(R u92 Z1374 92),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2287,Z6728,Z2287,Z2287⟩,⟨(R u57 Z2950 57),(R Z7293 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4668 u62 62) u126 126),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u65 Z1698 65),(R (R Z5868 u62 62) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6884,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u64 (R Z3285 u62 62) 64),Z7457,(R u64 (R Z3285 u62 62) 64),(R u64 (R Z3285 u62 62) 64)⟩⟩,⟨⟨Z915,(R Z5214 u87 87),Z915,Z915⟩,⟨(R u117 Z1917 117),Z6214,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2649,Z7003,Z2649,Z2649⟩,⟨Z3594,Z7771,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3829,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1208 u32 32),(R (R Z5575 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2157,(R Z6546 u94 94),Z2157,Z2157⟩,⟨(R u117 Z2843 117),(R (R Z7178 u77 77) u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,(R (R Z4413 u62 62) u126 126),Z493,Z493⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z5785 u106 106),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R Z2344 u77 77),Z6758,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u57 Z3014 57),(R (R Z7333 u77 77) u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4706,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1764 u106 106),Z6010,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u64 Z2474 64),Z6908,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3373,(R Z7491 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z970,(R (R (R Z5296 u62 62) u87 87) u126 126),Z970,Z970⟩,⟨Z1965,(R Z6273 u77 77),Z1965,Z1965⟩,⟨Z2697,Z7038,Z2697,Z2697⟩,⟨Z3651,Z7819,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R Z5406 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2003,Z6334,Z2003,Z2003⟩,⟨(R u53 Z2732 53),(R Z7072 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3883,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1274 121),Z5695,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,Z6622,Z2225,Z2225⟩,⟨(R u57 Z2917 57),Z7218,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u14 Z1508 14),Z5822,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6794,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u92 Z3088 92),(R Z7380 u77 77),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5084,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1831 4),Z6086,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6933,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3500,(R Z7649 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R (R Z5471 u62 62) u106 106) u126 126),Z1098,Z1098⟩,⟨Z2071,Z6390,Z2071,Z2071⟩,⟨(R u117 Z2751 117),Z7113,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4206 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1339 u94 94),(R Z5731 u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2253,Z6690,Z2253,Z2253⟩,⟨(R u121 Z2936 121),Z7262,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4608,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1586 96),Z5854,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u15 Z2417 15),(R Z6846 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3237,Z7430,Z3237,Z3237⟩⟩,⟨⟨Z879,Z5177,Z879,Z879⟩,⟨(R u68 Z1864 68),Z6157,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2607,Z6964,Z2607,Z2607⟩,⟨Z3563,(R Z7743 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3786,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,(R (R (R Z5540 u62 62) u103 103) u126 126),Z1146,Z1146⟩,⟨(R u121 Z2121 121),Z6462,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2807 53),Z7149,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4306 u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5773 u106 106),Z1379,Z1379⟩,⟨(R Z2292 u106 106),(R Z6738 u94 94),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2974 121),(R Z7298 u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4684,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1720,Z5954,Z1720,Z1720⟩,⟨Z2456,(R Z6891 u94 94),Z2456,Z2456⟩,⟨Z3319,Z7465,Z3319,Z3319⟩⟩,⟨⟨Z928,(R Z5232 u87 87),Z928,Z928⟩,⟨Z1937,Z6226,Z1937,Z1937⟩,⟨Z2662,Z7007,Z2662,Z2662⟩,⟨Z3613,Z7784,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3835,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1223 96),Z5583,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2189,(R Z6558 u94 94),Z2189,Z2189⟩,⟨(R u64 Z2876 64),(R Z7182 u77 77),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z517,Z4496,Z517,Z517⟩,⟨(R u92 Z1444 92),(R (R Z5794 u62 62) u126 126),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2348,(R Z6767 u77 77),Z2348,Z2348⟩,⟨(R u121 Z3028 121),(R Z7340 u77 77),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4715 u62 62) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1787,Z6022,Z1787,Z1787⟩,⟨Z2484,Z6912,Z2484,Z2484⟩,⟨Z3417,Z7510,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5305 u62 62) u87 87) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1970,(R Z6280 u77 77),Z1970,Z1970⟩,⟨Z2703,Z7046,Z2703,Z2703⟩,⟨Z3674,Z7833,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3683,Z7843,(R u1 Z17 1)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R (R Z5325 u62 62) u126 126),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1975,Z6296,Z1975,Z1975⟩,⟨Z2709,(R Z7053 u77 77),Z2709,Z2709⟩⟩,⟨⟨(R Z225 u77 77),Z3854,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1235,(R Z5663 u106 106),Z1235,Z1235⟩,⟨Z2210,Z6581,Z2210,Z2210⟩,⟨Z2892,Z7190,Z2892,Z2892⟩⟩,⟨⟨Z543,Z4510,Z543,Z543⟩,⟨Z1470,Z5803,Z1470,Z1470⟩,⟨(R u14 Z2355 14),(R Z6775 u77 77),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u121 Z3039 121),(R (R Z7358 u77 77) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4723 u62 62) u126 126),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1805,Z6042,Z1805,Z1805⟩,⟨Z2493,(R Z6919 u77 77),Z2493,Z2493⟩,⟨Z3430,(R Z7588 u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z5414,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2035,Z6350,Z2035,Z2035⟩,⟨(R u117 Z2739 117),Z7078,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3888,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1288,Z5702,Z1288,Z1288⟩,⟨Z2234,Z6646,Z2234,Z2234⟩,⟨(R u57 Z2924 57),Z7235,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4576 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1565 15),(R (R Z5837 u62 62) u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2406,Z6820,Z2406,Z2406⟩,⟨(R Z3099 u128 128),(R Z7388 u77 77),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z5111,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1838 4),Z6110,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2560,Z6939,Z2560,Z2560⟩,⟨Z3533,Z7674,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,(R (R Z5497 u62 62) u126 126),Z1118,Z1118⟩,⟨(R Z2078 u103 103),(R Z6412 u94 94),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2757 53),(R Z7129 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4220 u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1366 u28 28),(R (R (R Z5745 u62 62) u103 103) u126 126),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2267,(R Z6715 u77 77),Z2267,Z2267⟩,⟨(R u121 Z2942 121),Z7276,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4632,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1640 96),(R (R Z5860 u62 62) u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2428,Z6860,Z2428,Z2428⟩,⟨(R Z3260 u128 128),(R Z7448 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z899,(R (R Z5188 u62 62) u126 126),Z899,Z899⟩,⟨(R u53 Z1883 53),Z6178,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2613,Z6979,Z2613,Z2613⟩,⟨Z3575,(R Z7754 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1154,(R (R Z5557 u62 62) u126 126),Z1154,Z1154⟩,⟨(R Z2131 u106 106),Z6486,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2818 53),Z7160,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4361 u62 62) u126 126),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u92 Z1423 92),(R Z5778 u106 106),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2318,Z6745,Z2318,Z2318⟩,⟨(R u57 Z3001 57),(R Z7303 u77 77),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z676 14),Z4690,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1736,Z5974,Z1736,Z1736⟩,⟨(R u64 Z2464 64),Z6897,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3341,Z7476,Z3341,Z3341⟩⟩,⟨⟨Z942,(R (R Z5261 u87 87) u103 103),Z942,Z942⟩,⟨Z1949,(R (R Z6254 u77 77) u94 94),Z1949,Z1949⟩,⟨Z2668,Z7024,Z2668,Z2668⟩,⟨Z3639,Z7799,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1986,(R Z6312 u94 94),Z1986,Z1986⟩,⟨Z2715,(R Z7062 u77 77),Z2715,Z2715⟩⟩,⟨⟨Z264,Z3862,Z264,Z264⟩,⟨(R u57 Z1250 57),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2216,Z6592,Z2216,Z2216⟩,⟨(R Z2906 u128 128),Z7195,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4528 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1495 u94 94),Z5808,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u14 Z2363 14),(R Z6783 u94 94),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3052,(R Z7364 u77 77),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4730 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1816 u103 103),Z6054,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2502,(R Z6924 u77 77),Z2502,Z2502⟩,⟨Z3463,Z7603,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3724,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,Z5424,Z1082,Z1082⟩,⟨Z2052,(R Z6364 u94 94),Z2052,Z2052⟩,⟨(R u117 Z2743 117),Z7086,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3966 u62 62) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1314 u28 28),(R (R Z5709 u103 103) u106 106),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2239,Z6664,Z2239,Z2239⟩,⟨(R u57 Z2929 57),(R Z7251 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨(R u15 Z1569 15),Z5842,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2410 15),Z6826,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7395 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5143 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),Z6122,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2583,Z6943,Z2583,Z2583⟩,⟨Z3540,(R Z7733 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1125,(R (R Z5504 u62 62) u126 126),Z1125,Z1125⟩,⟨Z2082,Z6422,Z2082,Z2082⟩,⟨(R u117 Z2780 117),(R Z7134 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4240 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u92 Z1370 92),(R (R (R Z5752 u62 62) u103 103) u126 126),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2276,Z6722,Z2276,Z2276⟩,⟨Z2946,Z7281,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z4644 u62 62) u126 126),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u65 Z1689 65),Z5865,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u103 103),Z6871,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u64 Z3270 64),Z7453,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z911,(R (R Z5192 u62 62) u126 126),Z911,Z911⟩,⟨(R u117 Z1905 117),Z6206,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2639,(R Z6997 u94 94),Z2639,Z2639⟩,⟨Z3589,(R Z7763 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3808,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,Z5565,Z1186,Z1186⟩,⟨Z2149,(R Z6540 u94 94),Z2149,Z2149⟩,⟨(R u53 Z2822 53),Z7168,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4366,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z5782 u106 106),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2322,Z6752,Z2322,Z2322⟩,⟨(R u57 Z3011 57),(R (R Z7322 u77 77) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4701 u62 62) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1761,(R Z5990 u94 94),Z1761,Z1761⟩,⟨(R u64 Z2471 64),Z6904,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3355,Z7483,Z3355,Z3355⟩⟩,⟨⟨Z967,(R (R (R (R Z5275 u62 62) u87 87) u106 106) u126 126),Z967,Z967⟩,⟨Z1959,(R Z6262 u77 77),Z1959,Z1959⟩,⟨Z2693,Z7032,Z2693,Z2693⟩,⟨Z3645,Z7806,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5395 u62 62) u126 126),Z1023,Z1023⟩,⟨Z2000,Z6322,Z2000,Z2000⟩,⟨(R u53 Z2726 53),(R Z7066 u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3880,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),(R (R Z5691 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z6610,Z2222,Z2222⟩,⟨(R Z2910 u128 128),Z7199,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4545 u62 62) u103 103) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1499 u77 77),(R (R Z5814 u62 62) u126 126),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6789,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R Z3076 u28 28),(R Z7368 u77 77),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5069 u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1825 4),Z6074,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2506 u128 128),(R Z6928 u77 77),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3489,(R Z7646 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1091,(R Z5457 u103 103),Z1091,Z1091⟩,⟨Z2067,Z6382,Z2067,Z2067⟩,⟨(R u117 Z2748 117),(R Z7108 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4182 u62 62) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u92 Z1329 92),(R (R (R Z5723 u62 62) u103 103) u126 126),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2243,Z6678,Z2243,Z2243⟩,⟨(R u121 Z2933 121),Z7259,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z607 14),Z4596,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u15 Z1573 15),(R (R Z5848 u62 62) u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2414 15),(R Z6843 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3211,Z7420,Z3211,Z3211⟩⟩,⟨⟨Z871,(R (R Z5163 u62 62) u126 126),Z871,Z871⟩,⟨(R u68 Z1860 68),Z6149,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2601,Z6953,Z2601,Z2601⟩,⟨Z3547,(R Z7737 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3782,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,(R (R Z5530 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u57 Z2091 57),(R Z6454 u94 94),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2786 117),Z7141,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4250 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1375 92),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2289 u106 106),(R Z6732 u77 77),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2954 57),(R Z7294 u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4674,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u65 Z1700 65),(R (R Z5869 u62 62) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6885 u77 77),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u64 (R (R Z3288 u32 32) u62 62) 64),Z7458,(R u64 (R (R Z3288 u32 32) u62 62) 64),(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩⟩,⟨⟨Z916,(R Z5215 u87 87),Z916,Z916⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨Z2659,Z7004,Z2659,Z2659⟩,⟨Z3595,Z7772,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3830,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1219 96),Z5576,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2159,(R Z6550 u94 94),Z2159,Z2159⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z7179 u77 77),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4414 u62 62) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u92 Z1435 92),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R Z2345 u77 77),Z6760,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u57 Z3015 57),(R Z7334 u77 77),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4708,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨Z2476,Z6909,Z2476,Z2476⟩,⟨Z3382,Z7493,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z973 4),(R Z5297 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,(R Z6274 u77 77),Z1966,Z1966⟩,⟨Z2698,(R Z7043 u94 94),Z2698,Z2698⟩,⟨Z3652,Z7823,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z5407,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,Z6336,Z2030,Z2030⟩,⟨(R u53 Z2735 53),Z7073,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z304,Z3884,Z304,Z304⟩,⟨(R u121 Z1277 121),(R (R Z5696 u62 62) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z6630,Z2226,Z2226⟩,⟨(R u57 Z2918 57),Z7224,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),(R Z4552 u103 103),(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u14 Z1517 14),(R (R Z5826 u62 62) u126 126),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2401,(R Z6796 u94 94),Z2401,Z2401⟩,⟨Z3092,(R Z7383 u77 77),Z3092,Z3092⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z5086 u62 62) u126 126),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1833 4),Z6090,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6934,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,(R Z7650 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R (R Z5479 u62 62) u126 126),Z1100,Z1100⟩,⟨Z2072,Z6392,Z2072,Z2072⟩,⟨(R u117 Z2752 117),Z7114,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4210 u87 87) u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1341,(R Z5733 u103 103),Z1341,Z1341⟩,⟨Z2254,Z6692,Z2254,Z2254⟩,⟨(R u121 Z2937 121),Z7263,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4613 u62 62) u126 126),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1592,(R (R Z5855 u62 62) u126 126),Z1592,Z1592⟩,⟨Z2418,Z6852,Z2418,Z2418⟩,⟨Z3256,Z7431,Z3256,Z3256⟩⟩,⟨⟨Z882,(R (R Z5181 u62 62) u126 126),Z882,Z882⟩,⟨Z1865,Z6158,Z1865,Z1865⟩,⟨Z2608,Z6966,Z2608,Z2608⟩,⟨Z3566,(R Z7745 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3787,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1150,(R Z5544 u106 106),Z1150,Z1150⟩,⟨(R u121 Z2123 121),Z6470,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2808 53),Z7154,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4308 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5774 u106 106),Z1384,Z1384⟩,⟨Z2293,Z6739,Z2293,Z2293⟩,⟨(R u121 Z2976 121),(R Z7299 u77 77),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4685 u62 62) u126 126),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1726,Z5958,Z1726,Z1726⟩,⟨(R u64 Z2457 64),Z6892,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3331,Z7469,Z3331,Z3331⟩⟩,⟨⟨Z935,(R (R (R Z5233 u62 62) u87 87) u126 126),Z935,Z935⟩,⟨Z1939,(R Z6234 u77 77),Z1939,Z1939⟩,⟨Z2663,Z7013,Z2663,Z2663⟩,⟨Z3620,Z7787,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1224,(R (R Z5584 u62 62) u126 126),Z1224,Z1224⟩,⟨Z2194,(R Z6562 u94 94),Z2194,Z2194⟩,⟨(R u64 Z2877 64),(R Z7183 u77 77),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z523,Z4504,Z523,Z523⟩,⟨Z1447,Z5797,Z1447,Z1447⟩,⟨Z2349,(R (R Z6769 u77 77) u94 94),Z2349,Z2349⟩,⟨(R u121 Z3029 121),(R Z7341 u77 77),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4716 u62 62) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1788,Z6029,Z1788,Z1788⟩,⟨Z2485,Z6913,Z2485,Z2485⟩,⟨Z3420,(R Z7522 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5308 u62 62) u87 87) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,(R Z6282 u77 77),Z1971,Z1971⟩,⟨Z2704,Z7047,Z2704,Z2704⟩,⟨Z3675,Z7834,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z5326,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,Z6298,Z1976,Z1976⟩,⟨Z2710,(R Z7056 u77 77),Z2710,Z2710⟩⟩,⟨⟨Z228,Z3859,Z228,Z228⟩,⟨(R u57 Z1239 57),(R Z5666 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6582,Z2212,Z2212⟩,⟨Z2895,(R Z7192 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4516 u103 103) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1471,Z5804,Z1471,Z1471⟩,⟨(R u14 Z2357 14),(R Z6776 u77 77),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u121 Z3040 121),(R (R Z7359 u77 77) u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4724 u62 62) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1813 u103 103),Z6044,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2495,(R Z6920 u77 77),Z2495,Z2495⟩,⟨Z3456,(R Z7595 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R Z1070 u87 87),(R (R Z5415 u62 62) u126 126),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2038,Z6351,Z2038,Z2038⟩,⟨(R u117 Z2740 117),Z7079,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3889,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1305,(R (R Z5703 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2236,Z6654,Z2236,Z2236⟩,⟨(R u57 Z2926 57),Z7236,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R Z4580 u106 106),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨Z1566,Z5838,Z1566,Z1566⟩,⟨Z2407,Z6821,Z2407,Z2407⟩,⟨Z3105,(R Z7389 u77 77),Z3105,Z3105⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5113 u62 62) u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1839,Z6117,Z1839,Z1839⟩,⟨Z2576,Z6940,Z2576,Z2576⟩,⟨Z3534,Z7675,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,Z5498,Z1121,Z1121⟩,⟨(R Z2079 u103 103),Z6414,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2759 53),(R Z7131 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4230 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1367,(R Z5746 u103 103),Z1367,Z1367⟩,⟨Z2273,Z6716,Z2273,Z2273⟩,⟨(R u121 Z2943 121),Z7278,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4636,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5861,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2430,Z6865,Z2430,Z2430⟩,⟨(R Z3261 u128 128),(R Z7449 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z901,Z5189,Z901,Z901⟩,⟨(R u53 Z1885 53),Z6182,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2623,Z6980,Z2623,Z2623⟩,⟨Z3577,(R Z7755 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1155,Z5559,Z1155,Z1155⟩,⟨Z2138,(R Z6536 u94 94),Z2138,Z2138⟩,⟨(R u53 Z2819 53),Z7161,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z464,(R (R Z4362 u62 62) u126 126),Z464,Z464⟩,⟨(R u92 Z1424 92),(R Z5779 u106 106),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2319,Z6746,Z2319,Z2319⟩,⟨(R u57 Z3002 57),(R Z7304 u77 77),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z677 14),Z4692,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1738,Z5978,Z1738,Z1738⟩,⟨(R u64 Z2466 64),Z6898,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3351,Z7477,Z3351,Z3351⟩⟩,⟨⟨Z952,(R (R Z5264 u87 87) u103 103),Z952,Z952⟩,⟨Z1950,(R (R Z6256 u77 77) u94 94),Z1950,Z1950⟩,⟨Z2671,Z7025,Z2671,Z2671⟩,⟨Z3641,Z7803,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1990,Z6314,Z1990,Z1990⟩,⟨Z2716,(R Z7063 u77 77),Z2716,Z2716⟩⟩,⟨⟨(R Z275 u78 78),Z3866,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1251 57),Z5675,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2219,Z6594,Z2219,Z2219⟩,⟨(R Z2907 u128 128),Z7196,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4536 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z5809 u62 62) u126 126),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u14 Z2366 14),Z6784,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 Z3058 64),(R Z7365 u77 77),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4731 u62 62) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1817 u103 103),(R Z6062 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2503 u128 128),(R Z6925 u77 77),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3464,(R Z7643 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R Z5429 u62 62) u126 126),Z1087,Z1087⟩,⟨Z2053,Z6366,Z2053,Z2053⟩,⟨(R u117 Z2744 117),(R Z7097 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3967 u62 62) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u92 Z1316 92),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2240,Z6666,Z2240,Z2240⟩,⟨(R u121 Z2930 121),(R Z7252 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),(R Z4586 u106 106),(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨(R u15 Z1570 15),Z5843,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2411 15),Z6827,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7398,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z6130 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2584,Z6944,Z2584,Z2584⟩,⟨Z3542,(R Z7734 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1126 u94 94),Z5505,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z6430,Z2083,Z2083⟩,⟨(R u117 Z2782 117),(R Z7135 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4245 u62 62) u87 87) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u92 Z1372 92),(R Z5753 u106 106),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2278,Z6725,Z2278,Z2278⟩,⟨(R u57 Z2948 57),Z7287,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4648,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1692 65),(R (R Z5866 u62 62) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6872,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u64 Z3272 64),Z7455,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z913,(R (R (R Z5206 u62 62) u87 87) u126 126),Z913,Z913⟩,⟨(R u117 Z1907 117),Z6210,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2645,(R Z6998 u94 94),Z2645,Z2645⟩,⟨Z3591,(R Z7764 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3809,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1203 u32 32),(R (R Z5570 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2151,(R Z6542 u94 94),Z2151,Z2151⟩,⟨(R u117 Z2833 117),(R Z7173 u77 77),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4368,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z5783 u106 106),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2323,(R Z6754 u94 94),Z2323,Z2323⟩,⟨(R u57 Z3012 57),(R Z7323 u77 77),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4702 u62 62) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1762 u106 106),Z5998,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2472,Z6905,Z2472,Z2472⟩,⟨Z3357,Z7484,Z3357,Z3357⟩⟩,⟨⟨(R Z968 u87 87),(R (R (R Z5283 u62 62) u87 87) u126 126),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1961,(R Z6266 u77 77),Z1961,Z1961⟩,⟨Z2694,Z7034,Z2694,Z2694⟩,⟨Z3647,Z7808,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R (R Z5401 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2001,Z6326,Z2001,Z2001⟩,⟨(R u53 Z2729 53),Z7069,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨(R u121 Z1270 121),Z5693,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6614,Z2223,Z2223⟩,⟨(R Z2911 u128 128),Z7200,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,(R (R Z5816 u62 62) u126 126),Z1505,Z1505⟩,⟨(R (R Z2398 u78 78) u126 126),Z6790,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3086,(R Z7373 u77 77),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5071 u62 62) u87 87) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1827 4),Z6078,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6929 u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,(R Z7647 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R (R (R Z5462 u62 62) u103 103) u126 126),Z1093,Z1093⟩,⟨Z2068,Z6384,Z2068,Z2068⟩,⟨(R u117 Z2749 117),Z7109,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4184 u62 62) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u92 Z1330 92),(R Z5728 u103 103),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2245,Z6680,Z2245,Z2245⟩,⟨(R u121 Z2934 121),Z7260,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4600,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1580 96),(R (R Z5850 u62 62) u126 126),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2415,(R Z6844 u94 94),Z2415,Z2415⟩,⟨(R u64 Z3218 64),(R Z7424 u94 94),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z875,(R (R Z5170 u62 62) u126 126),Z875,Z875⟩,⟨(R u68 Z1862 68),Z6151,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2602,(R Z6961 u94 94),Z2602,Z2602⟩,⟨Z3548,(R Z7738 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3783,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R Z5532 u103 103) u106 106),Z1135,Z1135⟩,⟨(R u57 Z2093 57),(R Z6456 u94 94),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2789 117),Z7142,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4252 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1376 92),(R Z5770 u106 106),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2290 u106 106),Z6733,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2955 57),(R Z7295 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4676,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1706,(R (R Z5871 u62 62) u126 126),Z1706,Z1706⟩,⟨(R (R Z2453 u79 79) u103 103),Z6886,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u64 (R (R Z3290 u32 32) u62 62) 64),Z7463,(R u64 (R (R Z3290 u32 32) u62 62) 64),(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩⟩,⟨⟨Z917,(R (R (R Z5220 u62 62) u87 87) u126 126),Z917,Z917⟩,⟨Z1925,Z6221,Z1925,Z1925⟩,⟨Z2660,Z7005,Z2660,Z2660⟩,⟨Z3596,Z7779,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3832,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1221,(R (R Z5579 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2161,(R Z6554 u94 94),Z2161,Z2161⟩,⟨Z2859,(R Z7180 u77 77),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4416 u62 62) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5787 u106 106),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R Z2346 u77 77),Z6761,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u121 Z3026 121),(R Z7337 u77 77),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4713 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1771,Z6018,Z1771,Z1771⟩,⟨Z2481,Z6910,Z2481,Z2481⟩,⟨Z3412,Z7494,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5301 u62 62) u87 87) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R Z6277 u77 77),Z1968,Z1968⟩,⟨Z2699,Z7044,Z2699,Z2699⟩,⟨Z3671,Z7824,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R (R Z5410 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2032,Z6338,Z2032,Z2032⟩,⟨(R u53 Z2736 53),Z7074,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3885,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1279 121),Z5698,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z6634,Z2228,Z2228⟩,⟨(R u57 Z2920 57),(R Z7228 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4556 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1522 u32 32) u62 62),(R (R Z5830 u62 62) u126 126),(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨Z2403,(R Z6808 u94 94),Z2403,Z2403⟩,⟨(R u92 Z3093 92),(R Z7384 u77 77),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5091 u103 103),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1834 4),Z6092,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6936 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,Z7653,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R (R Z5486 u62 62) u126 126),Z1101,Z1101⟩,⟨Z2073,Z6394,Z2073,Z2073⟩,⟨Z2753,Z7115,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4212 u87 87) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,(R (R (R Z5736 u62 62) u103 103) u126 126),Z1358,Z1358⟩,⟨Z2258,Z6694,Z2258,Z2258⟩,⟨(R u121 Z2938 121),Z7265,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4614 u62 62) u126 126),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5856,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u15 Z2419 15),Z6853,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3257,Z7432,Z3257,Z3257⟩⟩,⟨⟨Z885,Z5182,Z885,Z885⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨Z2609,(R Z6972 u94 94),Z2609,Z2609⟩,⟨Z3569,(R Z7749 u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R Z5547 u106 106),Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6474,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2809 53),Z7155,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4310,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R Z5775 u106 106),Z1386,Z1386⟩,⟨(R Z2294 u106 106),Z6742,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2981 121),(R Z7300 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4686 u62 62) u126 126),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1729,Z5962,Z1729,Z1729⟩,⟨Z2459,Z6893,Z2459,Z2459⟩,⟨Z3333,Z7471,Z3333,Z3333⟩⟩,⟨⟨Z938,(R (R Z5247 u87 87) u103 103),Z938,Z938⟩,⟨Z1942,(R Z6236 u77 77),Z1942,Z1942⟩,⟨Z2665,Z7018,Z2665,Z2665⟩,⟨Z3632,Z7788,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3839,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1226 96),(R (R Z5586 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2196,(R Z6564 u94 94),Z2196,Z2196⟩,⟨Z2878,(R Z7184 u77 77),Z2878,Z2878⟩⟩,⟨⟨Z535,(R (R Z4505 u62 62) u126 126),Z535,Z535⟩,⟨Z1450,(R (R Z5800 u62 62) u126 126),Z1450,Z1450⟩,⟨Z2350,(R Z6770 u77 77),Z2350,Z2350⟩,⟨(R u121 Z3036 121),(R (R Z7353 u77 77) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4720,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1789,Z6034,Z1789,Z1789⟩,⟨Z2487,Z6914,Z2487,Z2487⟩,⟨Z3422,Z7541,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z989 4),(R Z5309 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1972,(R Z6284 u77 77),Z1972,Z1972⟩,⟨Z2705,Z7048,Z2705,Z2705⟩,⟨Z3677,Z7837,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32837 ok32837)
