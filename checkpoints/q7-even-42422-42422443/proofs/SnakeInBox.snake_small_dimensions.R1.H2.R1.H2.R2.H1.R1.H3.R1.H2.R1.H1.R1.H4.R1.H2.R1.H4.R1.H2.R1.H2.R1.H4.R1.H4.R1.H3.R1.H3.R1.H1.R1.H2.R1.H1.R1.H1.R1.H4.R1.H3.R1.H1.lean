import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s36080 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 7674539170375017906196) (lf 90117)) (node (lf 88858040197222780681601030) (lf 13825515598) (lf 120960775290942) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 8265060178308352278580) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1022405085873045518) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1253509) (lf 3277145) (lf 990895282181341206) (lf 1253509)) (node (lf 1062952877562298508) (lf 1144039658604183652) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912858300559) (lf 1144031961552699446) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056363) (lf 1022408385884373028) (lf 2056363) (lf 2056363))) (node (node (lf 11879587985) (lf 136348368306183) (lf 107762877497376) (lf 11879587985)) (node (lf 99517816152213) (lf 1035941170838618140) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449493) (lf 8412643151291691417676) (lf 16443449493) (lf 16443449493)) (node (lf 1859763) (lf 15235317828) (lf 1859763) (lf 1859763))) (node (node (lf 102264984453258) (lf 1026919677798285319) (lf 8560118009296671146032) (lf 102264984453258)) (node (lf 12685107381) (lf 837765195719196718) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 9298194958719975735382) (lf 16711884953) (lf 16711884953)) (node (lf 1711436586065756268) (lf 990906276626694156) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335429) (lf 3309873) (lf 91269397528596) (lf 1335429)) (node (lf 3288670245) (lf 14362001413) (lf 114362497499206) (lf 3288670245)) (node (lf 15638012101) (lf 12080513076) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 1022401787740766228) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476770955) (lf 3408231) (lf 14765178902) (lf 11476770955)) (node (lf 131403519221927) (lf 1144052852273938437) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 1144039658134208566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1022420480646676518) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 229383) (lf 8560081973902582349860) (lf 12013756563)) (node (lf 65424767508503) (lf 917532) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 1035940071998275660) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549813) (lf 15235481688) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966595735) (lf 113258757996598) (lf 14765391920) (lf 14966595735)) (node (lf 12617908384) (lf 8412679163596036030510) (lf 12617908384) (lf 12617908384)) (node (lf 1843297) (lf 139653412798566) (lf 1843297) (lf 1843297)) (node (lf 140204310388959) (lf 82472901722126) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 303109) (lf 3522875) (lf 999906879348441108) (lf 303109)) (node (lf 8560118009301034123428) (lf 15033491552) (lf 127557845188696) (lf 8560118009301034123428)) (node (lf 12249124497688531386436) (lf 1116991671688364084) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807751488355205353373736) (lf 1022418280549646358) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 918813498284261508) (lf 3482023) (lf 120956614328346) (lf 918813498284261508)) (node (lf 1450159) (lf 1144013269854748700) (lf 1450159) (lf 1450159)) (node (lf 101553901350691461164236816) (lf 113262180548666) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040714415) (lf 124809469362224) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777044238889312262) (lf 810743599364210734) (lf 7969786164642314584102) (lf 10256777044238889312262)) (node (lf 11511308765289750265880) (lf 1117019159478976540) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122609976533143) (lf 126457662455886) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 5903624713299868942348) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756950164750401552) (lf 138546787041287) (lf 114361557975096) (lf 10625756950164750401552)) (node (lf 13490495683) (lf 8486529190285791756334) (lf 13490495683) (lf 13490495683)) (node (lf 123709622460577) (lf 9372081019704308629600) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227913) (lf 91268994875406) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598023) (lf 3375437) (lf 7969714098252183502870) (lf 598023)) (node (lf 11879669901) (lf 17046683653) (lf 11879669901) (lf 11879669901)) (node (lf 8707854109071898132676) (lf 1008918473160097846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909355) (lf 124809469181978) (lf 909355) (lf 909355))) (node (node (lf 2214731791) (lf 3375485) (lf 7231871362397781671968) (lf 2214731791)) (node (lf 31339638579221) (lf 102262098051100) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151123) (lf 136351925076026) (lf 5839151123) (lf 5839151123)) (node (lf 811059) (lf 1022435875286089788) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 1116988374160179246) (lf 122056931262502) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 810743597954924590) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769369) (lf 1144027563506401358) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641238745) (lf 7231862344203410636812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1351717) (lf 1135009369605242938) (lf 990910677894496316) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 963869282075590708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 1022401787203895308) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 1044913185855356942) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 720657308400746516) (lf 155655)) (node (lf 127005338443943) (lf 1026933973664432206) (lf 1802302) (lf 127005338443943)) (node (lf 5436416069) (lf 8265069185507607035956) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 1022418280012775438) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1384593) (lf 3408225) (lf 122055857520662) (lf 1384593)) (node (lf 34637904994347) (lf 1117019159478976517) (lf 34637904994347) (lf 34637904994347)) (node (lf 131406606508239) (lf 917558) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194661) (lf 1022424878559035428) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 98965106622492) (lf 114359947362336) (lf 1204243)) (node (lf 134702591025317) (lf 1144027563506122780) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443285653) (lf 9371873843126332932172) (lf 16443285653) (lf 16443285653)) (node (lf 8389599349) (lf 1044959921408114758) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 1116991671687872517) (lf 936845484885524528) (lf 15944730714125)) (node (lf 34638576148527) (lf 7600977388355065577518) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 15033303136) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 14765096972) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335431) (lf 3522869) (lf 96766955749396) (lf 1335431)) (node (lf 7046832169) (lf 1035945571099918422) (lf 127556637229126) (lf 7046832169)) (node (lf 1663051) (lf 8412724202890844700724) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 1022418280415428628) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3228009) (lf 8560009910810986151962) (lf 11476885643)) (node (lf 1071953480082866342) (lf 927837185984806940) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53331750412361) (lf 1144040757645852726) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 936839988602601510) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004497941) (lf 125353251864604) (lf 103365099356196) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 1026943867054456860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110882003) (lf 9298276018015710412876) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 127558584352872) (lf 2023543) (lf 2023543))) (node (node (lf 14966546575) (lf 1089590) (lf 7969840217733447778360) (lf 14966546575)) (node (lf 4765294659) (lf 9298122879135705120814) (lf 4765294659) (lf 4765294659)) (node (lf 193520556703776) (lf 138555109113976) (lf 193520556703776) (lf 193520556703776)) (node (lf 1148555360443678942) (lf 84671925010446) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1351813) (lf 3178821) (lf 990906277163565076) (lf 1351813)) (node (lf 3959775243) (lf 15435874309) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531337228) (lf 918836583665713206) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136904835899593) (lf 124809334931478) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370723237347941498886) (lf 3424627) (lf 990906277566218266) (lf 81605370723237347941498886)) (node (lf 1450129) (lf 117653515976732) (lf 1450129) (lf 1450129)) (node (lf 123709085573321) (lf 9150512904345811009594) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 1022420481854636088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 927837189676056622) (lf 96768163708966) (lf 1253401)) (node (lf 16711622837) (lf 138546787516444) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 139651802185806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 990873291277369356) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319065) (lf 927843786745823290) (lf 14899675192) (lf 1319065)) (node (lf 13758963909) (lf 9371972905825460846638) (lf 13758963909) (lf 13758963909)) (node (lf 1013430876934635680) (lf 1144039658134306916) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195149) (lf 8560081961807954444302) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598021) (lf 3408207) (lf 6936723451720333836310) (lf 598021)) (node (lf 11879620749) (lf 1026943869403299936) (lf 11879620749) (lf 11879620749)) (node (lf 8707854107422429315212) (lf 1008919572671742006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 1022408385615937568) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 3473789) (lf 7674638256163890004000) (lf 3288473613)) (node (lf 64325255864341) (lf 927853678659469340) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 1008908578629353530) (lf 1728659) (lf 1728659)) (node (lf 2056437) (lf 12617474108) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 1144009971924451374) (lf 108862791794726) (lf 12416393365)) (node (lf 1126003273486450858) (lf 963865983540707374) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12691900407449987383320) (lf 123159664394326) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1121531563521933528) (lf 96766418878476) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10773348921001831055364) (lf 927853682484691020) (lf 1044957171957956668) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 98963563135028) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 1022418279878557708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 990906276760911886) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 87970862596116) (lf 286731)) (node (lf 1035920284480454790) (lf 113258624057422) (lf 7969930296323065118788) (lf 1035920284480454790)) (node (lf 7047094345) (lf 117659824472116) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 1022435872199081998) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646761) (lf 3514795) (lf 107762206408726) (lf 1646761)) (node (lf 34637904994319) (lf 1144040758250029158) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491847) (lf 1026943867054456886) (lf 131406606491847) (lf 131406606491847)) (node (lf 7315693645) (lf 936838890701586468) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570256915) (lf 102263641554972) (lf 14899478560) (lf 5570256915)) (node (lf 9002857885867424759956) (lf 1035945568885194780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070428668052) (lf 13691125836) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566517) (lf 124809335406672) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 1135006071070359604) (lf 107763951239216) (lf 33537319477269)) (node (lf 1432179320012849198) (lf 8265069182209072152622) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101321431) (lf 126459138850916) (lf 15101321431) (lf 15101321431)) (node (lf 1139548160517701820) (lf 666610814337318926) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597579) (lf 3178809) (lf 7674692292762348781588) (lf 1597579)) (node (lf 12416524455) (lf 1117010364258517078) (lf 118761215164496) (lf 12416524455)) (node (lf 13758980291) (lf 9371954894725486215220) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 1022435872601735188) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42333143932939) (lf 3359083) (lf 990888685379911706) (lf 42333143932939)) (node (lf 1071952929991475342) (lf 1144009971319816220) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434513) (lf 1144050653250650166) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 124809469280294) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182836931263069331460) (lf 136348368306204) (lf 8560181053094384680996) (lf 10182836931263069331460)) (node (lf 1515577) (lf 1135030259721961500) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 8412679181188222074958) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 16846225512) (lf 8121147447) (lf 8121147447))) (node (node (lf 122056529363094) (lf 126452763508790) (lf 122058139222072) (lf 122056529363094)) (node (lf 13624729795) (lf 11677859886) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 1026943867859796064) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293443) (lf 7674584203072756809742) (lf 3293443) (lf 3293443)))) (node (node (node (lf 319495) (lf 3293509) (lf 118757188632596) (lf 319495)) (node (lf 1400971) (lf 16643981317) (lf 1400971) (lf 1400971)) (node (lf 121510062301381) (lf 1008908577555300406) (lf 121510062301381) (lf 121510062301381)) (node (lf 1049465172316979368) (lf 16845553686) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13892722831) (lf 3375481) (lf 14765211674) (lf 13892722831)) (node (lf 3959873587) (lf 136347495350300) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322191048) (lf 963872582355566650) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312604388730732592) (lf 1022431476971077688) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893719) (lf 11678031918) (lf 999900283486535718) (lf 5972893719)) (node (lf 16711622809) (lf 1144052852273938460) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 9298167932724164952142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 990876589812301836) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1335331) (lf 12483354682) (lf 12616974396) (lf 1335331)) (node (lf 8412634141899923931268) (lf 9371981913024715604014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 1144040757645934694) (lf 811043) (lf 811043)) (node (lf 3211535) (lf 8560117990604973473806) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335897) (lf 3244369) (lf 91269531746326) (lf 335897)) (node (lf 15906250893) (lf 1035953267547095140) (lf 15906250893) (lf 15906250893)) (node (lf 43435743043599) (lf 1135020364117164086) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941675) (lf 124805307678752) (lf 1941675) (lf 1941675))) (node (node (lf 5436219409) (lf 3383707) (lf 101165807632416) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 1035940071326973980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352197) (lf 9298185936127558189114) (lf 14564352197) (lf 14564352197)) (node (lf 2056439) (lf 15235514430) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 918833285130780677) (lf 114360350015526) (lf 14564139161)) (node (lf 1548349) (lf 1116988373153005614) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 136353804124246) (lf 14564384921) (lf 14564384921)) (node (lf 1121531562716496056) (lf 990895281510252556) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15369281699) (lf 1026932871938015237) (lf 122058944577598) (lf 15369281699)) (node (lf 127008023044291) (lf 8264979113515059462196) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 1022435872064864268) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 14765113358) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3457327) (lf 8560027921910960783380) (lf 548899)) (node (lf 2751782949) (lf 1135020364855738446) (lf 14765555780) (lf 2751782949)) (node (lf 14564270279) (lf 9298122882434240004148) (lf 14564270279) (lf 14564270279)) (node (lf 8781695141208057757862) (lf 15234875406) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 3424613) (lf 990906277297782806) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 139646433361927) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191291231262545068174) (lf 1144037459110920246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941733) (lf 1044959919126413348) (lf 1941733) (lf 1941733))) (node (node (lf 14161191059) (lf 117653515763719) (lf 91270471270436) (lf 14161191059)) (node (lf 31339772796967) (lf 1144031961552699420) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 8412724216084984234060) (lf 48934106587207) (lf 48934106587207)) (node (lf 2040053) (lf 15235416144) (lf 2040053) (lf 2040053))) (node (node (lf 10805797015) (lf 102258474139655) (lf 8560226095687728234544) (lf 10805797015)) (node (lf 12416589985) (lf 9298086850338686091310) (lf 12416589985) (lf 12416589985)) (node (lf 14967038159) (lf 139653278580836) (lf 14967038159) (lf 14967038159)) (node (lf 14093884496544902529086) (lf 6124994650483552600078) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 120956211675156) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1135024762902249558) (lf 14899871824) (lf 15637749925)) (node (lf 1679437) (lf 9371972909123995729972) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 1022401787874983958) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 101165404979226) (lf 9887797105876965343236)) (node (lf 1369121227842846736) (lf 1008905279020367900) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 62128917192777) (lf 8265060181606887161914) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 1022418282294476848) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 138547391594524) (lf 14899511332) (lf 1237015)) (node (lf 66524279119913) (lf 1117018059967332380) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976631495) (lf 9298122896727891165262) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 639588117061419020) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 9060614198) (lf 107764488110136) (lf 1318945)) (node (lf 11953832472922519257092) (lf 8412724199592309817390) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025113761) (lf 9298194964217533874272) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 7674593210272011567118) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3227975) (lf 14899380244) (lf 1368199)) (node (lf 12550758563) (lf 16912449541) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 1135009369000722486) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 1022425977399590938) (lf 909421) (lf 909421))) (node (node (lf 13892968591) (lf 3473785) (lf 6493992592248802672672) (lf 13892968591)) (node (lf 12550824099) (lf 927843783054671900) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322158224) (lf 123157785346106) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958515) (lf 124807186726972) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 1035923580733145134) (lf 990895283255083046) (lf 3825475609)) (node (lf 33539064422427) (lf 98967723868206) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348761) (lf 9298185947122674466894) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643491687329514818043960) (lf 7674566187574735667212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013838499) (lf 102263641997370) (lf 7969930291925018607676) (lf 12013838499)) (node (lf 56630687948871) (lf 9372062977818008420398) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 1144052852273938544) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 8560136005003482988558) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253511) (lf 3490135) (lf 7674674279463350894614) (lf 1253511)) (node (lf 846773498378748044) (lf 1117018059967332357) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12322920481182758518798) (lf 1035945568885194806) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958059) (lf 124809335013408) (lf 1958059) (lf 1958059))) (node (node (lf 14026940559) (lf 3506559) (lf 103364830920736) (lf 14026940559)) (node (lf 101716973740197) (lf 1144026463994478620) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482329) (lf 9298276008120105762874) (lf 16443482329) (lf 16443482329)) (node (lf 2056419) (lf 127558583386174) (lf 2056419) (lf 2056419))) (node (node (lf 32437539397643) (lf 963869285229969460) (lf 14899527718) (lf 32437539397643)) (node (lf 68723570810909) (lf 7896044228741662457902) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272265) (lf 9298167937122211463254) (lf 15101272265) (lf 15101272265)) (node (lf 1007675) (lf 122055186432012) (lf 1007675) (lf 1007675))) (node (node (lf 8412526037914533249156) (lf 1117004866700378188) (lf 120960238354494) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 9297996781644673400884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 15234859020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522845) (lf 6789077440436839301140) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 990876590349172756) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1008919575154917454) (lf 14496235582) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 918833287546896436) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 1022407284896333838) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384581) (lf 3342681) (lf 103364159832086) (lf 1384581)) (node (lf 1062952877964951692) (lf 1144039658738401380) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 122609573945543) (lf 15033172022) (lf 122609573945543) (lf 122609573945543)) (node (lf 1663147) (lf 1022413883442593828) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 95666437472284) (lf 108862389141536) (lf 14027071633)) (node (lf 103916265447589) (lf 113257214492700) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482309) (lf 8486430127586663841868) (lf 16443482309) (lf 16443482309)) (node (lf 1728691) (lf 1022431477910601798) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 1035926879268028468) (lf 101166881374256) (lf 18143888236565)) (node (lf 1548469) (lf 9150422825756193669166) (lf 1548469) (lf 1548469)) (node (lf 9150593986187843141784) (lf 9298276023513268551766) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050675347516) (lf 114358605185036) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597573) (lf 3375413) (lf 7674638249566820237332) (lf 1597573)) (node (lf 3825541157) (lf 14362386518) (lf 999917877820325958) (lf 3825541157)) (node (lf 14564335817) (lf 136351522422836) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 1022405086275698708) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624254603) (lf 3424615) (lf 14899396630) (lf 13624254603)) (node (lf 131403519221903) (lf 1144052852743716988) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 126451354222646) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 124805710331942) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 1105948) (lf 96768029491236) (lf 14161240211)) (node (lf 34638307680295) (lf 16643981340) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426780905495) (lf 9150621000632472748108) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007269) (lf 15235530972) (lf 2007269) (lf 2007269))) (node (node (lf 14966595727) (lf 117653515976709) (lf 14899609648) (lf 14966595727)) (node (lf 12349472928) (lf 8486466139891008454702) (lf 12349472928) (lf 12349472928)) (node (lf 53332287299617) (lf 16643981424) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204511772910) (lf 6125012664882062114830) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 565253) (lf 3244351) (lf 107762072190996) (lf 565253)) (node (lf 1400875) (lf 15301640197) (lf 1818844) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 1135006070466281524) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835916005) (lf 1022425977131155478) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1171471) (lf 3506545) (lf 122056125956122) (lf 1171471)) (node (lf 11879702697) (lf 102258474139676) (lf 11879702697) (lf 11879702697)) (node (lf 114912858317001) (lf 8265069188806141919290) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144045712428351662) (lf 1044959919931719728) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14429659287) (lf 95666571755566) (lf 990888686185218086) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 1135033558256893980) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068439) (lf 13825343566) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 6051198665889813790732) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297089471455658008) (lf 138547525812278) (lf 118759604551736) (lf 1297089471455658008)) (node (lf 13758931139) (lf 1026916380069101614) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976714764448) (lf 9150621013826612281444) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260681) (lf 7674638246268285353998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139269) (lf 3391821) (lf 87970996813846) (lf 139269)) (node (lf 11476967565) (lf 17046741118) (lf 11476967565) (lf 11476967565)) (node (lf 8117504253868195217548) (lf 1135019264605519926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811051) (lf 1044959918455324698) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 3391869) (lf 7674593220167616217120) (lf 3288473615)) (node (lf 33538930286629) (lf 1116994970222805020) (lf 33538930286629) (lf 33538930286629)) (node (lf 1522263958621798418) (lf 138550948364346) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 679987) (lf 124809469460540) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 1135002771930857477) (lf 11140579366) (lf 12416393367)) (node (lf 103916399648939) (lf 9371756733043346669614) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691792317210438467608) (lf 9298276019115222040654) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905641238713) (lf 747674508118507532) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894275619) (lf 1135009369000722439) (lf 118759872987196) (lf 55528894275619)) (node (lf 113812943986883) (lf 12080037940) (lf 113812943986883) (lf 113812943986883)) (node (lf 107598678076773038304280612) (lf 1022405085738827788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 9529966606) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 7969714097152671875092) (lf 286727)) (node (lf 127005338427555) (lf 1026933973798649934) (lf 1818686) (lf 127005338427555)) (node (lf 5973286981) (lf 927840486801653812) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288199) (lf 1022425976594284558) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646737) (lf 3440993) (lf 10066837526) (lf 1646737)) (node (lf 26941189349391) (lf 1117019160351539302) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609573945487) (lf 16643981366) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389533805) (lf 1022425978070679588) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 3624108037) (lf 118757993938976) (lf 1543675923)) (node (lf 103915996881045) (lf 14362001436) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854691524) (lf 117661435084876) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121131109) (lf 15235334214) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025429) (lf 1116991672560844852) (lf 120958090723376) (lf 33537051025429)) (node (lf 69823216705591) (lf 112161863598126) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553499295948) (lf 136354475212896) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104127525053) (lf 14899314700) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597575) (lf 3424567) (lf 8560117993903508357140) (lf 1597575)) (node (lf 7046897705) (lf 117655261069317) (lf 990910679236673616) (lf 7046897705)) (node (lf 5302231115) (lf 8486511179185817124916) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243881) (lf 1022420479438716948) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624369291) (lf 3260777) (lf 87971265249306) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 11677319196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434569) (lf 138546787516470) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735143) (lf 1022431475763118118) (lf 8523735143) (lf 8523735143))) (node (node (lf 83417800140907063963435012) (lf 125353386082332) (lf 936838887815757860) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 1035951066443415580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9372081008709192351820) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 1859806) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966513807) (lf 1105974) (lf 103366441533496) (lf 14966513807)) (node (lf 5570601027) (lf 9371909855430677545006) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401054597152) (lf 139654620758136) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162371) (lf 6493974567954688507918) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3195205) (lf 999913476418306068) (lf 1613957)) (node (lf 1433771) (lf 917509) (lf 1433771) (lf 1433771)) (node (lf 121510062301387) (lf 927843783054671926) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835899561) (lf 124809469149206) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593105863934074886) (lf 3506547) (lf 8560226083593100328986) (lf 9961593105863934074886)) (node (lf 1466419) (lf 442396) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 9298086856935755857978) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992432) (lf 124806918291512) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 963865983540641797) (lf 6936804525309719674918) (lf 1677910037)) (node (lf 136901614280873) (lf 139646433361948) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061571222) (lf 8412724217184495861838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050661371723990) (lf 8559955859918876213260) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1319057) (lf 927843786880041018) (lf 127555697705016) (lf 1319057)) (node (lf 125907840344261) (lf 1035923579323858990) (lf 125907840344261) (lf 125907840344261)) (node (lf 827491) (lf 9298276031209849946212) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 96766553096206) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204817) (lf 3440975) (lf 7305658333195195957270) (lf 204817)) (node (lf 15906250917) (lf 1035951068658057312) (lf 15906250917) (lf 15906250917)) (node (lf 8707854109071898083468) (lf 1026933971449659446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941731) (lf 1022413883174158368) (lf 1941731) (lf 1941731))) (node (node (lf 5435957261) (lf 3506557) (lf 7969786161343779700768) (lf 5435957261)) (node (lf 33538661720085) (lf 13690830876) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 9298167921729048674362) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 16845865020) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 98959670804485) (lf 990906278371524646) (lf 14563877013)) (node (lf 1126003273486385306) (lf 11677384750) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101272279) (lf 125358687682646) (lf 15101272279) (lf 15101272279)) (node (lf 1121531563521933496) (lf 101164465455116) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414891845003001860) (lf 963882479369502796) (lf 14899707964) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 1144013269854765108) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132933) (lf 1022420478901846028) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277079) (lf 114358739402766) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 6789140490831622602772) (lf 548875)) (node (lf 1035923583082487942) (lf 113258758275150) (lf 8560226106682844512324) (lf 1035923583082487942)) (node (lf 7047159881) (lf 8486466143189543338036) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 124809334865934) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379454317793767374980) (lf 3539297) (lf 7674737329858134196246) (lf 7379454317793767374980)) (node (lf 34637770743823) (lf 138546787516421) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439662223) (lf 1035951066443415606) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501005) (lf 1022435873675477028) (lf 8389501005) (lf 8389501005))) (node (node (lf 10134659219) (lf 112159246352412) (lf 127554087092256) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 117655261069340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269451923604) (lf 136353133035596) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7852564533) (lf 124809469624400) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 1144013270325116980) (lf 108863462883376) (lf 33537319477261)) (node (lf 12685090993) (lf 8412643134799017001006) (lf 12685090993) (lf 12685090993)) (node (lf 140202833862863) (lf 15301738596) (lf 140202833862863) (lf 140202833862863)) (node (lf 9335178535360133824700) (lf 999880490666328078) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3211577) (lf 990895282047123476) (lf 1335443)) (node (lf 15637749927) (lf 1117010364392734806) (lf 122060556337232) (lf 15637749927)) (node (lf 13758980235) (lf 8486529193584326639668) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227497) (lf 124809469132820) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 42333143965709) (lf 3391851) (lf 999895884634652698) (lf 42333143965709)) (node (lf 1450033) (lf 98959670804508) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1144052852273938486) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735087) (lf 1044959919260631078) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147925139) (lf 136347495137287) (lf 990906278237306916) (lf 12147925139)) (node (lf 66524279136309) (lf 1144037459110920220) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415303) (lf 8486466157483194499150) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 5903597691702104670220) (lf 8523800679) (lf 8523800679))) (node (node (lf 122056529363086) (lf 126452897726518) (lf 1044936275599540280) (lf 122056529363086)) (node (lf 14161600707) (lf 136351119769646) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 9298185957018279116896) (lf 123710025212065) (lf 123710025212065)) (node (lf 3416479) (lf 999889286759481358) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3342661) (lf 1044956069761974292) (lf 581639)) (node (lf 11745452195) (lf 16644087928) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 1026922976333217846) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 1022405086678351898) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11745222795) (lf 3408249) (lf 14899429402) (lf 11745222795)) (node (lf 12550840499) (lf 138546787041308) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 9150548933142830039098) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974965) (lf 1022435875017654328) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 11678048302) (lf 8560118003799113007142) (lf 2214797333)) (node (lf 1116994424494424216) (lf 810743594062610478) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777753) (lf 9371954909019137376334) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 84671790792716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2617548835) (lf 1026922978548154426) (lf 7674728343549600366652) (lf 2617548835)) (node (lf 1630279) (lf 1135002771931398190) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 9298276032309361573990) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 101164599672846) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598057) (lf 3342673) (lf 7674638250666331865110) (lf 598057)) (node (lf 12684927117) (lf 1035953267681312868) (lf 12684927117) (lf 12684927117)) (node (lf 12322920481182758551622) (lf 1144027563506122806) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958115) (lf 1022425977802244128) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 3408255) (lf 846764695037116448) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 112157702848540) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564352149) (lf 9371972912422530613306) (lf 14564352149) (lf 14564352149)) (node (lf 2023651) (lf 16846127166) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 918833288956182580) (lf 8560262118987189125158) (lf 7969822190145161576596)) (node (lf 33539064504349) (lf 1135002771930923054) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904298930391) (lf 138552827412566) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121530463204868280) (lf 8560136003903971360780) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12148088997) (lf 1026932874152804428) (lf 120959567183934) (lf 12148088997)) (node (lf 127008023109831) (lf 8412553066105004310580) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 124809334849548) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277083) (lf 14899331086) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 90169885884436) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1144027563506122757) (lf 14899773508) (lf 3288670247)) (node (lf 15638012103) (lf 123157382692916) (lf 15638012103) (lf 15638012103)) (node (lf 9076843046387410583718) (lf 9530466318) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812062219) (lf 3457381) (lf 999913476552523798) (lf 1812062219)) (node (lf 97318524510375) (lf 1135043453861691397) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781587041621250719886) (lf 1035953265466703926) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 15235055652) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 117656804573212) (lf 6789194542823244169252) (lf 10403111059)) (node (lf 34638441930791) (lf 15033171996) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587159) (lf 1008918474234003532) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114357) (lf 124809335472216) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805797007) (lf 102263641554998) (lf 114361021104176) (lf 10805797007)) (node (lf 103366442483872) (lf 9371873826633658515502) (lf 103366442483872) (lf 103366442483872)) (node (lf 17114587351) (lf 15435956326) (lf 17114587351) (lf 17114587351)) (node (lf 1720444884832141374) (lf 7305586271203111387150) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1089541) (lf 3391803) (lf 122055723302932) (lf 1089541)) (node (lf 12416589993) (lf 15033171973) (lf 127557308317776) (lf 12416589993)) (node (lf 44535388921925) (lf 1035926877858742324) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807456308923179341512744) (lf 1022405086409916438) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797112474236461060) (lf 3408241) (lf 846761396502233114) (lf 9887797112474236461060)) (node (lf 1369155862660497448) (lf 1026919677798285340) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 62128917192721) (lf 918836586081779770) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 1022425978875985968) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632912558071889926) (lf 138546786828295) (lf 127554355527716) (lf 10256632912558071889926)) (node (lf 66524279119897) (lf 1135032458745249820) (lf 66524279119897) (lf 66524279119897)) (node (lf 122609976631447) (lf 9371909873022863589454) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 7674485122781442850828) (lf 7986798647) (lf 7986798647))) (node (node (lf 53328528777241) (lf 136348368306230) (lf 7674737348549831868472) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 1008901981559586862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 9371981940512506298464) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 990883187016384526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3260743) (lf 127553281785876) (lf 1630343)) (node (lf 12550758539) (lf 16912523388) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 1144016568389681206) (lf 130306155323533) (lf 130306155323533)) (node (lf 893003) (lf 1022431474957811738) (lf 893003) (lf 893003))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7674584212968361459744) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 12482723868) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229187940496) (lf 125356808634426) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 1022425979681292348) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 95666438012974) (lf 103365233573926) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 8264952088618760306734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 9150621001731984375886) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 990879888347234316) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11476983971) (lf 1116994970222804997) (lf 990906279847919676) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 9372080992216517935150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1022395190134030348) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 103363622961166) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384583) (lf 3178841) (lf 990893083158052886) (lf 1384583)) (node (lf 1062952877965000868) (lf 1117018060839911524) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12322920480632667160590) (lf 117655261069366) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859787) (lf 124809469231136) (lf 1859787) (lf 1859787))) (node (node (lf 10805715085) (lf 3539327) (lf 120957016981536) (lf 10805715085)) (node (lf 101716973740181) (lf 13825064988) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836757) (lf 9372062984415078187066) (lf 14832836757) (lf 14832836757)) (node (lf 2056403) (lf 1859646) (lf 2056403) (lf 2056403))) (node (node (lf 10404224881745549475850) (lf 12080021509) (lf 127554489745446) (lf 10404224881745549475850)) (node (lf 12685107381) (lf 102266258800686) (lf 12685107381) (lf 12685107381)) (node (lf 16711950553) (lf 9371954913417183887446) (lf 16711950553) (lf 16711950553)) (node (lf 2072827) (lf 9395748876) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 1135019264605519877) (lf 122059749982270) (lf 1368103)) (node (lf 8486466157489772093574) (lf 9371783757939645825076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 1022398488803180558) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 7674521155976508391444) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 84672327663636) (lf 548869)) (node (lf 88859811120682653817520134) (lf 1008919575289135182) (lf 14899970110) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 7896134304032744914996) (lf 5973286983) (lf 5973286983)) (node (lf 135805726957799) (lf 1022408384407977998) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1646725) (lf 3318163) (lf 936831191234363414) (lf 1646725)) (node (lf 1433647) (lf 126452763590758) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 15301640246) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023323630321834) (lf 1022418281489170468) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027202705) (lf 95666571690012) (lf 990906277968871456) (lf 14027202705)) (node (lf 103916265447573) (lf 1117005965339246620) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832672917) (lf 9150512914241415659596) (lf 14832672917) (lf 14832672917)) (node (lf 9224480056518695862450) (lf 1022435875957178438) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236557) (lf 98963563118597) (lf 999902483180912688) (lf 18143888236557)) (node (lf 16980091061) (lf 9297996778346138517550) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 125359358771296) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756220) (lf 118756651761676) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1138823) (lf 3424565) (lf 990888684977258516) (lf 1138823)) (node (lf 7046766629) (lf 1008923973335646294) (lf 14765572166) (lf 7046766629)) (node (lf 15638077641) (lf 138550545711156) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498665) (lf 1022407285298987028) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403045515) (lf 3457383) (lf 127553416003606) (lf 10403045515)) (node (lf 131403384938639) (lf 1144052852877934716) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 1117019159478976566) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751535) (lf 1022424878693253158) (lf 8523751535) (lf 8523751535))) (node (node (lf 7748434236364146507923) (lf 123151744991239) (lf 7674674287159932289060) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 16912449564) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104419557713690646) (lf 1135019264605814860) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16443547829) (lf 1859804) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111055) (lf 117656670355510) (lf 127555160834096) (lf 10403111055)) (node (lf 103366442483872) (lf 963865985285799982) (lf 103366442483872) (lf 103366442483872)) (node (lf 193520556769360) (lf 16912449648) (lf 193520556769360) (lf 193520556769360)) (node (lf 140204511772894) (lf 693632412101591054) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1155205) (lf 3350935) (lf 8560181044298291658772) (lf 1155205)) (node (lf 3959808043) (lf 15301910628) (lf 15571058792) (lf 3959808043)) (node (lf 12249124497688531386380) (lf 1144013269855240244) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136904835915977) (lf 1022431474689376278) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961448974183116652550) (lf 3359091) (lf 10335272986) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 112155286749212) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573325) (lf 8412643141396086767674) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722499121) (lf 15235153968) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429642899) (lf 837765197128482862) (lf 999895885439959078) (lf 14429642899)) (node (lf 12416622761) (lf 1144040757645852700) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 136353267253326) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 666609714825691148) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297089471455625232) (lf 139646903238710) (lf 14765457464) (lf 1297089471455625232)) (node (lf 125907840311491) (lf 9150611976940543574062) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714698912) (lf 9298194966416557129828) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 990888684574605326) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204805) (lf 3457357) (lf 7674584207470803320854) (lf 204805)) (node (lf 12684976269) (lf 17046683655) (lf 12684976269) (lf 12684976269)) (node (lf 8707800064226900869260) (lf 963883575726948406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 15234973722) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 3416479) (lf 8560036935707285307424) (lf 5435957263)) (node (lf 33538930286613) (lf 1135009369000722460) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761491) (lf 139650460008506) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 1044959920737026108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877015) (lf 1135002772535476270) (lf 7674728331454972461094) (lf 14563877015)) (node (lf 103916399648923) (lf 918829986595913774) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601495359512) (lf 9372062995410194464846) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905641107641) (lf 91268860657676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 55528894308389) (lf 1135009369739460666) (lf 1044956072446328892) (lf 55528894308389)) (node (lf 118210990497987) (lf 1008905279020384308) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598382910851810972958756) (lf 1022407284762116108) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162391) (lf 107761669537806) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 990879888884105236) (lf 548871)) (node (lf 783718705347707014) (lf 1035941172919189582) (lf 15570108478) (lf 783718705347707014)) (node (lf 7047028805) (lf 9150512901047276126260) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288167) (lf 936826794463068174) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1384601) (lf 3473761) (lf 7305793441184017317910) (lf 1384601)) (node (lf 34637904994343) (lf 1117019159478976519) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 16912449590) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 936838889090973732) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 9060139036) (lf 1044956070567280672) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 1008923970718318620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990910679371776148) (lf 123158993305676) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121131061) (lf 1022435876628267088) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025421) (lf 1116991671687872519) (lf 122057602351152) (lf 33537051025421)) (node (lf 69823216705583) (lf 8265060175009817395246) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025162959) (lf 138553498501216) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548161054703836) (lf 127552744914956) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1204363) (lf 3473719) (lf 101165002326036) (lf 1204363)) (node (lf 11342766245) (lf 117656670568534) (lf 999917878491414608) (lf 11342766245)) (node (lf 5302214667) (lf 1008905280094470196) (lf 5302214667) (lf 5302214667)) (node (lf 66527500754985) (lf 1022425976996937748) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 747682204699901978) (lf 7453250302387237781643)) (node (lf 1071953480082866318) (lf 1008901980485435420) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62128917192783) (lf 139646433361974) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 1022435873809694758) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182728842672787832836) (lf 126452897726492) (lf 120957285416996) (lf 10182728842672787832836)) (node (lf 93696104703966975552176150) (lf 123152819290140) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 117661569302606) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 2056414) (lf 8121147495) (lf 8121147495))) (node (node (lf 87971266216078) (lf 123154362794038) (lf 936849882932035640) (lf 87971266216078)) (node (lf 13356277955) (lf 123156980039726) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 139654889193596) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195139) (lf 7674566188674247294990) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3227973) (lf 8560226080294565445652) (lf 122887)) (node (lf 1400995) (lf 1089648) (lf 1400995) (lf 1400995)) (node (lf 114912724082829) (lf 963872580610506806) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425608) (lf 1044959918186889238) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9961593105863866925062) (lf 3539315) (lf 114359544709146) (lf 9961593105863866925062)) (node (lf 3691421747) (lf 123151745204252) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 117660227125306) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 1022424879901212728) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 963865986695086126) (lf 7674674288259443916838) (lf 2214797335)) (node (lf 136901614280857) (lf 1135043453861691420) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076770979996205891734) (lf 8486511193479468286030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 81373255860236) (lf 2039929) (lf 2039929))) (node (node (lf 15100813457) (lf 963872583764852794) (lf 120958896029756) (lf 15100813457)) (node (lf 15369576645) (lf 9150620984139798331438) (lf 15369576645) (lf 15369576645)) (node (lf 843875) (lf 9372063007504822370404) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 7674674275065304383502) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335889) (lf 3457359) (lf 7674593214670058078230) (lf 335889)) (node (lf 12685025421) (lf 1135030260326170720) (lf 12685025421) (lf 12685025421)) (node (lf 1695823) (lf 113257214492726) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 1022418281220735008) (lf 2056429) (lf 2056429))) (node (node (lf 3288604689) (lf 3539325) (lf 990888685782564896) (lf 3288604689)) (node (lf 64325524299797) (lf 1008918473160097820) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134419) (lf 9371954898024021098554) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 124807857881150) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 98964972421172) (lf 999913477626265638) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 1008901980485500974) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384969) (lf 126458199326806) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521802424) (lf 846753699920838668) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11342749859) (lf 13690830853) (lf 127555966140476) (lf 11342749859)) (node (lf 118211393151171) (lf 7600896326860307644468) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644005) (lf 1022425976460066828) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293463) (lf 999917874062229518) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3408175) (lf 7231862348601457147924) (lf 286739)) (node (lf 1035923583015338118) (lf 1117005966346223694) (lf 114362363281476) (lf 1035923583015338118)) (node (lf 13490512069) (lf 963869283820683316) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 1044959917650018318) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3375461) (lf 999907978994302998) (lf 1138699)) (node (lf 34637770711055) (lf 138547391594608) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 123152819290166) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 124809335046180) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 113258757996572) (lf 7674593222366639472676) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 1117010363385823260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269854576788) (lf 138552156323916) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980582645) (lf 1044959922079203408) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537050976269) (lf 102258474139653) (lf 990906279042613296) (lf 33537050976269)) (node (lf 12685090977) (lf 8486430111093989425198) (lf 12685090977) (lf 12685090977)) (node (lf 15101321423) (lf 136354743648356) (lf 15101321423) (lf 15101321423)) (node (lf 2089087) (lf 8559955861018387841038) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3277113) (lf 8560136008302017871892) (lf 1597587)) (node (lf 11879653541) (lf 1135024762163740677) (lf 14765654096) (lf 11879653541)) (node (lf 13893198019) (lf 1026919678603984948) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 1044959918052671508) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887580933094851559428) (lf 3457387) (lf 96767358402586) (lf 9887580933094851559428)) (node (lf 62125695688745) (lf 837768490630152220) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 7600977394952135344186) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 15235072038) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147957909) (lf 136348502523932) (lf 114360215797796) (lf 12147957909)) (node (lf 66524279136297) (lf 1035953265466703900) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 963883577471844430) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 6124958620587021942796) (lf 8523800663) (lf 8523800663))) (node (node (lf 122056529330318) (lf 7516635141) (lf 12348538936) (lf 122056529330318)) (node (lf 8338874188302428700867) (lf 138550143057966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 9371972933313251541088) (lf 123710025179345) (lf 123710025179345)) (node (lf 3482023) (lf 8560027918612425900046) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1171591) (lf 3162439) (lf 14765162516) (lf 1171591)) (node (lf 12550791339) (lf 16643981319) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 102262098051126) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020816129196200) (lf 1022418280818081818) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13892706443) (lf 3424633) (lf 127553684439066) (lf 13892706443)) (node (lf 12148170915) (lf 139646432886812) (lf 12148170915) (lf 12148170915)) (node (lf 941365585509941392) (lf 9298122885732774887482) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958563) (lf 1044959920468590648) (lf 958563) (lf 958563))) (node (node (lf 3825410069) (lf 1008901983103090734) (lf 101166210285606) (lf 3825410069)) (node (lf 1531963) (lf 6862999539014284247086) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 1026933972255146062) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164280) (lf 6493974566855176880140) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11208532131) (lf 102262098051077) (lf 107764756545596) (lf 11208532131)) (node (lf 47834058006599) (lf 1144009971320356910) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892579) (lf 9372063008604333998182) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 990895281644470286) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869320014184452) (lf 3342675) (lf 96767089967126) (lf 79791760605869320014184452)) (node (lf 15906152589) (lf 125353251962980) (lf 15906152589) (lf 15906152589)) (node (lf 100949364581849158054887438) (lf 14362001462) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056431) (lf 1022431475360464928) (lf 2056431) (lf 2056431))) (node (node (lf 10805715087) (lf 3441023) (lf 990895282852429856) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 1117004865827602460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832787605) (lf 1135009369001164858) (lf 14832787605) (lf 14832787605)) (node (lf 2023635) (lf 15235530814) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 927840488210939956) (lf 118758396592166) (lf 1269787)) (node (lf 68723570860085) (lf 1144009971319881774) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762043081) (lf 139652339056726) (lf 136903762043081) (lf 136903762043081)) (node (lf 1024123) (lf 103363488743436) (lf 1024123) (lf 1024123))) (node (node (lf 15369314469) (lf 1035940073407561804) (lf 122059078811710) (lf 15369314469)) (node (lf 7896134315035445444742) (lf 837768494254080052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 124809469067276) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375389) (lf 127552879132686) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 747678906165018644) (lf 1138821)) (node (lf 3825541159) (lf 1144027563506122759) (lf 127556503011396) (lf 3825541159)) (node (lf 14027399365) (lf 125356405981236) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 16845488142) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722763) (lf 3539301) (lf 114359276273686) (lf 9597722763)) (node (lf 97318524510351) (lf 1135043454465704056) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 1117018059967332406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2072813) (lf 1022413883576811558) (lf 2072813) (lf 2072813))) (node (node (lf 12013723795) (lf 229381) (lf 7674638258362913259556) (lf 12013723795)) (node (lf 34638441930775) (lf 15301640220) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426915254343) (lf 9371954907919625748556) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 124809469689944) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966595739) (lf 112155286749189) (lf 8560262124484747264048) (lf 14966595739)) (node (lf 12617973936) (lf 117659421818926) (lf 12617973936) (lf 12617973936)) (node (lf 17114587343) (lf 136354877866086) (lf 17114587343) (lf 17114587343)) (node (lf 1720444884832075838) (lf 7674521152677973508110) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 106501) (lf 3440955) (lf 9932619796) (lf 106501)) (node (lf 15637815465) (lf 15033475168) (lf 14765719640) (lf 15637815465)) (node (lf 42336231399437) (lf 9150620987438333214772) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 1022407285433204758) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758472331) (lf 3441009) (lf 990895282449776666) (lf 13758472331)) (node (lf 11216124826914795094032) (lf 98963563118620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553310987325458780586000) (lf 9298077849736501100602) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718415) (lf 1022431476434206768) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777027746147745798) (lf 138547525812252) (lf 6789194543922755797030) (lf 10256777027746147745798)) (node (lf 11511025036863824265240) (lf 1144039658134208540) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 118211661586583) (lf 123159127523406) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 999877191997177868) (lf 7986667575) (lf 7986667575))) (node (node (lf 53328528777233) (lf 138546787041285) (lf 108863999754296) (lf 53328528777233)) (node (lf 11953940559313576148996) (lf 9298167915131978907694) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890961569) (lf 1135030259722092640) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 999890386271125518) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204807) (lf 3293511) (lf 84672461881366) (lf 204807)) (node (lf 11879669925) (lf 16912449543) (lf 11879669925) (lf 11879669925)) (node (lf 121509793800333) (lf 927853678659469366) (lf 121509793800333) (lf 121509793800333)) (node (lf 892971) (lf 1022435873004388378) (lf 892971) (lf 892971))) (node (node (lf 1187857) (lf 3187075) (lf 8560027928508030550048) (lf 1187857)) (node (lf 837768498751226002) (lf 1008908577555300380) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728595) (lf 126456320278586) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 936852083230507068) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 1116988373152940037) (lf 936839987327385638) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 8412526041208705155118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882073) (lf 9371981930616901648462) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456441) (lf 8560009903114404757516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013854883) (lf 1116994971095728186) (lf 8560226102284798001212) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 837768490630168628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328477483077) (lf 1022398488668962828) (lf 64328477483077) (lf 64328477483077)) (node (lf 3227925) (lf 120955809021966) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646727) (lf 3211609) (lf 101165136543766) (lf 1646727)) (node (lf 1062946280492531852) (lf 1117018059967332359) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912858300615) (lf 1117010363385823286) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 1044959918857977888) (lf 1859755) (lf 1859755))) (node (node (lf 11879456909) (lf 9060139013) (lf 10737926176) (lf 11879456909)) (node (lf 103915996995749) (lf 1008919572671741980) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443449541) (lf 9372080998813587701818) (lf 16443449541) (lf 16443449541)) (node (lf 2056371) (lf 2056254) (lf 2056371) (lf 2056371))) (node (node (lf 12550627475) (lf 1008905281503756340) (lf 7674674293757002055728) (lf 12550627475)) (node (lf 1548475) (lf 8264979110216524578862) (lf 1548475) (lf 1548475)) (node (lf 15101272217) (lf 1035945569556414550) (lf 15101272217) (lf 15101272217)) (node (lf 2089211) (lf 107761535320076) (lf 2089211) (lf 2089211))) (node (node (lf 56628540153895) (lf 963883579015348302) (lf 1044949469739221054) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 7600977391653600460852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1022399588314824718) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 7969669061156398088212) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 6789122476433113088020) (lf 90119)) (node (lf 88859811120685952419553286) (lf 1026933971449659397) (lf 127558113624126) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 113261777895476) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 1022413881966198798) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1253521) (lf 3375457) (lf 120956345892886) (lf 1253521)) (node (lf 26941189349415) (lf 126452897808486) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858267791) (lf 15435874358) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 1022420480512458788) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 98959536390149) (lf 8560226086891635212320) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 1135020364117164060) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482261) (lf 9298086866831360507980) (lf 16443482261) (lf 16443482261)) (node (lf 2007157) (lf 124809469542470) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477275) (lf 98964972896308) (lf 103365904662576) (lf 33537319477275)) (node (lf 2072765) (lf 9371783754641110941742) (lf 2072765) (lf 2072765)) (node (lf 16980386013) (lf 126458870415456) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690684) (lf 1044956069225103372) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1204359) (lf 3473717) (lf 999895884231999508) (lf 1204359)) (node (lf 3825606697) (lf 1026938371710943318) (lf 14899789894) (lf 3825606697)) (node (lf 15638143177) (lf 139650057355316) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 1022408384810631188) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3539303) (lf 990879889286758426) (lf 11476787339)) (node (lf 792729753094504590) (lf 95661135872028) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62127843434573) (lf 1135033558256894006) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 1022425978204897318) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 123154362794012) (lf 8560118002699601379364) (lf 1220629)) (node (lf 34638307581975) (lf 17046683676) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 1144026463994773580) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007221) (lf 2056412) (lf 2007221) (lf 2007221))) (node (node (lf 14966546583) (lf 442373) (lf 846777889176649784) (lf 14966546583)) (node (lf 1597507) (lf 9150548926545760272430) (lf 1597507) (lf 1597507)) (node (lf 193520556769312) (lf 17046683760) (lf 193520556769312) (lf 193520556769312)) (node (lf 140204511707358) (lf 999883789201260558) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1220741) (lf 3547567) (lf 108861583835156) (lf 1220741)) (node (lf 3959775267) (lf 15301927012) (lf 15571075176) (lf 3959775267)) (node (lf 12249124496039062568972) (lf 9372080995515052818484) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835915945) (lf 1022435872735952918) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593089371192508422) (lf 3391859) (lf 108861986488346) (lf 9961593089371192508422)) (node (lf 1450153) (lf 113254932594716) (lf 1450153) (lf 1450153)) (node (lf 114912858316945) (lf 927843785336537146) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129454063665) (lf 16845766704) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963853893275631750) (lf 918829990421299246) (lf 8560081975002093977638) (lf 963853893275631750)) (node (lf 12416622745) (lf 136347495825436) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 138552290541646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 7231790286609372577804) (lf 17114783959) (lf 17114783959))) (node (node (lf 10625756950164750401552) (lf 139647037456438) (lf 1044957171689521208) (lf 10625756950164750401552)) (node (lf 15369543875) (lf 9298185929530488422446) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976446263456) (lf 9371981942711529554020) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 999895883829346318) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335877) (lf 3359055) (lf 90170020102166) (lf 335877)) (node (lf 12685025445) (lf 1026943867054456837) (lf 12685025445) (lf 12685025445)) (node (lf 8707854109071898132620) (lf 13825065014) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176133264657432618) (lf 1022407286104293408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 3441021) (lf 91270202834976) (lf 2214731789)) (node (lf 31339638464533) (lf 1144016568389681180) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 8412724206189379584058) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 15235252284) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 1144009971790233646) (lf 7674737338654227218470) (lf 10805780629)) (node (lf 103916399583387) (lf 927837185984872494) (lf 103916399583387) (lf 103916399583387)) (node (lf 103972048137830297584074776) (lf 9372081009808703979598) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136904835801273) (lf 999895883695128588) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10773132748219717271556) (lf 1144016568860000314) (lf 14765490236) (lf 10773132748219717271556)) (node (lf 127007083520195) (lf 1035926877187260468) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678058756990325784612) (lf 1022408384273760268) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211543) (lf 108861181181966) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 8560009907512451268628) (lf 155659)) (node (lf 8486285992611741450374) (lf 1035941173053407310) (lf 108864805060676) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 9298086853637220974644) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 1022431474152505358) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646745) (lf 3490145) (lf 7674728322658879438870) (lf 1646745)) (node (lf 26941189316623) (lf 1135033558861054054) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439695047) (lf 17046683702) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501029) (lf 1022431475628900388) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812127763) (lf 102258473926661) (lf 14765260832) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1026938369496236060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691476) (lf 126457528238156) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389566565) (lf 120960238510160) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888187405) (lf 1135006070465789957) (lf 11811668016) (lf 18143888187405)) (node (lf 69823216672815) (lf 113261375242286) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862871) (lf 139653010145376) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054703804) (lf 6124985643284297842702) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335435) (lf 3522871) (lf 846758097967349780) (lf 1335435)) (node (lf 11879653543) (lf 117656804786262) (lf 8560262142076933308496) (lf 11879653543)) (node (lf 13893214411) (lf 9298167918430513791028) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 1022431474555158548) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3342697) (lf 91269800181786) (lf 1155085)) (node (lf 1071953480082833550) (lf 1116988373152940060) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53331750412305) (lf 1135043453861691446) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 124809335062566) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 136347495137285) (lf 11006361636) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 1117015860944044060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653084887) (lf 8265105228598277226574) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 15571116136) (lf 8121147479) (lf 8121147479))) (node (node (lf 999887088542466190) (lf 125353251864630) (lf 120958627594296) (lf 999887088542466190)) (node (lf 13624713411) (lf 126455514972206) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 8486529217773582450784) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260675) (lf 87970459942926) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3260741) (lf 114359142055956) (lf 188423)) (node (lf 1532075) (lf 1106032) (lf 1532075) (lf 1532075)) (node (lf 121509793849485) (lf 12482723894) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117020816129425576) (lf 15234940950) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745239183) (lf 3252619) (lf 118757591285786) (lf 11745239183)) (node (lf 3959857203) (lf 7516635164) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 8265105217603160948794) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488242360368) (lf 1022425979412856888) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410071) (lf 11677319173) (lf 990893084231794726) (lf 3825410071)) (node (lf 16711622825) (lf 1144050653250650140) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 1008919573745631310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077785) (lf 82472767504396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1843361) (lf 12483338298) (lf 1044938474622795836) (lf 1843361)) (node (lf 15369609413) (lf 9298194936729743179822) (lf 15369609413) (lf 15369609413)) (node (lf 811075) (lf 9372081021903331885156) (lf 811075) (lf 811075)) (node (lf 3162383) (lf 999900281875922958) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3490127) (lf 990883187553255446) (lf 598033)) (node (lf 15906349233) (lf 1135030260460388448) (lf 15906349233) (lf 15906349233)) (node (lf 44535523106831) (lf 1117005965339246646) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 1022420480244023328) (lf 1941707) (lf 1941707))) (node (node (lf 5436088337) (lf 3359103) (lf 96767761055776) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 1026932871938015260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836819) (lf 9150611983537613340730) (lf 14832836819) (lf 14832836819)) (node (lf 2007219) (lf 124808529051710) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 837768490630152197) (lf 8560226090190170095654) (lf 14563942553)) (node (lf 1126002723126591642) (lf 95665028251694) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885015) (lf 14362214486) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 7674692288364302270476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12148056227) (lf 13691297868) (lf 120959432949822) (lf 12148056227)) (node (lf 127007486173379) (lf 102266661453876) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474179749) (lf 1022431474018287628) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 118756785979406) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3440943) (lf 990882087907393556) (lf 548883)) (node (lf 1384489) (lf 1135020364721520718) (lf 8560262135479863541828) (lf 1384489)) (node (lf 14027399367) (lf 9150548929844295155764) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 9530269710) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3391845) (lf 108861718052886) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 138547525812336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 1135030259721961526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 124809469263908) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 117653515763717) (lf 8560036937906308562980) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1135024762163740700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 139651667968076) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 13959454800) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478020867438799912972) (lf 102263507337270) (lf 999913478297354288) (lf 10478020867438799912972)) (node (lf 12685025441) (lf 9150512897748741242926) (lf 12685025441) (lf 12685025441)) (node (lf 17114603743) (lf 138553766936676) (lf 17114603743) (lf 17114603743)) (node (lf 1720444884832141422) (lf 81373390077966) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597603) (lf 3309881) (lf 103364025614356) (lf 1597603)) (node (lf 12416524453) (lf 1135024762768031830) (lf 1044957173300133968) (lf 12416524453)) (node (lf 13893197963) (lf 9150611980239078457396) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 15234924564) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 7674674281662374150170) (lf 81000833945388945089052676)) (node (lf 62125695688721) (lf 12080021532) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 112162668904506) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 11141079078) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 138546786828293) (lf 14765293604) (lf 810731505810817156)) (node (lf 66524279136281) (lf 125351842578460) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804250415255) (lf 9150548944137946316878) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 6493893502061884063756) (lf 8523800631) (lf 8523800631))) (node (node (lf 122056126677134) (lf 8926396470) (lf 7674728341350577111096) (lf 122056126677134)) (node (lf 1613893) (lf 139649654702126) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1035951067114553440) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 90169483231246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3211591) (lf 1044957169273602068) (lf 1237127)) (node (lf 11745452171) (lf 16644104312) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 1116994970222805046) (lf 130306960662733) (lf 130306960662733)) (node (lf 1117020815994978472) (lf 1022420479841370138) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113811198697611) (lf 3449251) (lf 6125057710773940551712) (lf 113811198697611)) (node (lf 12148170899) (lf 918836583665713180) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322190992) (lf 9371909862027747311674) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958547) (lf 15235219512) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 1026916381478387758) (lf 846767993571999782) (lf 5972893717)) (node (lf 34638710399003) (lf 7896017207143898185774) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 9150611994532729618510) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 720652910354235404) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476967587) (lf 102263507779642) (lf 108864268189756) (lf 11476967587)) (node (lf 56630687899719) (lf 9298276001523035996206) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859779) (lf 9372081023002843512934) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 999902480899211278) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187975) (lf 3424599) (lf 6936804516513626652694) (lf 1187975)) (node (lf 15906349197) (lf 125353386180708) (lf 15906349197) (lf 15906349197)) (node (lf 12322920481182758551566) (lf 1008923970718318646) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958091) (lf 1022435873407041568) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 3473791) (lf 8560136014899087638560) (lf 11879456911)) (node (lf 103916265447603) (lf 1135019264605519900) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832836805) (lf 1144016568390123578) (lf 14832836805) (lf 14832836805)) (node (lf 2023603) (lf 16846143550) (lf 2023603) (lf 2023603))) (node (node (lf 32437539397651) (lf 963869282075574277) (lf 14765309990) (lf 32437539397651)) (node (lf 68723570860061) (lf 7600896323561772761134) (lf 68723570860061) (lf 68723570860061)) (node (lf 136903762043033) (lf 8486511197877514797142) (lf 136903762043033) (lf 136903762043033)) (node (lf 1040507) (lf 120955674804236) (lf 1040507) (lf 1040507))) (node (node (lf 15369412773) (lf 112159112429644) (lf 13288128574) (lf 15369412773)) (node (lf 8486430125394151096454) (lf 9150422829054728552500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 1044959917515800588) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391773) (lf 5903633724897170210836) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 7674593213570546450452) (lf 1204357)) (node (lf 7046766631) (lf 1144027564110495822) (lf 999913479773749318) (lf 7046766631)) (node (lf 14564270277) (lf 126455917625396) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 1022399588717477908) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3359079) (lf 118757322850326) (lf 10403029131)) (node (lf 97318524477583) (lf 1135043454599921784) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 1135032458745249846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941709) (lf 1022418281623388198) (lf 1941709) (lf 1941709))) (node (node (lf 14161207443) (lf 1089564) (lf 999895885305741348) (lf 14161207443)) (node (lf 31339772698647) (lf 15435874332) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 8486529206778466173004) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 1044959922616074328) (lf 2072821) (lf 2072821))) (node (node (lf 10805764239) (lf 113254932594695) (lf 118759067680816) (lf 10805764239)) (node (lf 12617973920) (lf 8265105211006091182126) (lf 12617973920) (lf 12617973920)) (node (lf 1144037465621446862) (lf 138553901154406) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 14093884496544902529086) (lf 999881590177972238) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3473723) (lf 7305793440084505690132) (lf 172037)) (node (lf 15637881001) (lf 15033171975) (lf 14899937368) (lf 15637881001)) (node (lf 44535388872717) (lf 9371981916323250487348) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487591464) (lf 1022408384944848918) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13758505101) (lf 3457393) (lf 103364428267546) (lf 13758505101)) (node (lf 1369155862660448272) (lf 1116991671687872540) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461298454544) (lf 7896134307331279798330) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 124809335144496) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546404981246148614) (lf 139646903238684) (lf 7674638259462424887334) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 126451354222620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804653068487) (lf 125358150811726) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114800375) (lf 78074720927756) (lf 17114800375) (lf 17114800375))) (node (node (lf 1297054836503805968) (lf 138547391594550) (lf 990906279579484216) (lf 1297054836503805968)) (node (lf 11953940561512800755716) (lf 9371954891426951331886) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123709890896033) (lf 1144037459111051360) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 8560036925811680657422) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335879) (lf 3342663) (lf 6789122477532624715798) (lf 335879)) (node (lf 12685025451) (lf 16912539772) (lf 12685025451) (lf 12685025451)) (node (lf 130306960629901) (lf 13690830902) (lf 130306960629901) (lf 130306960629901)) (node (lf 909411) (lf 124809334964250) (lf 909411) (lf 909411))) (node (node (lf 1140973581) (lf 3219847) (lf 90170691190816) (lf 1140973581)) (node (lf 1482805) (lf 1026922976333217820) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 12483166266) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 1022431477239513148) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 1116988374025961518) (lf 120957419634726) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 8486313017503677579310) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769417) (lf 1135020364117442638) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 87970325725196) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8338730055520019054755) (lf 1135009369000722437) (lf 114361826410556) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 927840484519755828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 1022399588180606988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 122055320649742) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187973) (lf 3227993) (lf 846759197478977558) (lf 1187973)) (node (lf 1062952877965000844) (lf 1135032459349426276) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 122609573945547) (lf 1135024762163740726) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056395) (lf 15235022880) (lf 2056395) (lf 2056395))) (node (node (lf 14026940557) (lf 1089543) (lf 7674728328156437577760) (lf 14026940557)) (node (lf 103915996995733) (lf 1026933971449659420) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564237461) (lf 113263388508236) (lf 14564237461) (lf 14564237461)) (node (lf 1859795) (lf 1022425980218163268) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 1026919680013271092) (lf 999900284157624368) (lf 12550627467)) (node (lf 16980091067) (lf 8412553062806469427246) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 9150621006130030886998) (lf 16711885001) (lf 16711885001)) (node (lf 2056379) (lf 108861046964236) (lf 2056379) (lf 2056379))) (node (node (lf 56628540203047) (lf 13825064965) (lf 13959299134) (lf 56628540203047)) (node (lf 1646665) (lf 112162266251316) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1022401787338113038) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 82473304375316) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p36080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106420f83b4a75f060c0c78f50a75b10bc24e53ab80f600a40fc4f3d9f4e3e4c0c48f3ca7531c642bf87688f131dd43c453a5871a0e244e253398b9a1abc39d93a48b5b16b4471d33911c54e9e0e783a2a74b07fc300486d8eea21b29d1c155259d4e76023804b27394b9e9738296a7431c3c34787838eea1e0a9cfd129206e0b9c8d5539d8af614329cdc1891ca54e6602380490e3649ba9cbc7f102f51e163ba8784a4a70914929425f84be1a1296bd01111df3d7c0c490aa90db1e0c96b88ee9073230443647898f1220e29cac2dd0e094e4e3bc824507120d6a9c8c349271f0e0c186538d903220fa464c8d709ba2322451c2191d6521ae45188d710d54e2e2b785469137230444d53898af614429c3c8cf0f8201d29a8c4bf26a201d29abc07526ae079a9c2c89911ae239a9c1c16301254e06296853503694dfe43d87e591ba1f929afc16d26bd231e47288c70dc94df628f89fca6d34da43f4537b90fa1f6e46f87daa6f3102c2b4537780ea02d49b187bea6eb1ffc0e352c9821604f23e4d2c90f914dce1fc84a0a6e30e3c5c2535b98b24d6c659482b91ae20aa9b7c8d711932324372487f919e21fa9b6c7fb0f9f23743e7536b90fe4da646787fea6cf229441f5365871232ca9b1c8df0f914d860b7935f8202024a9aec38b26b70e345b9535988461da2523ca47148a024a9abc8050f7d4d562b487c380ea1f0c4405351a6a21f029a9c87f26a3233c438534f80aa0ac2541c7d3100f233c4034a8195022a0c049534d81f2024a28ac1710125143628686ed0a294d2e16d82d926054a263be9288a6931df43a286b70f45223e3bc838b111d4b663bd92d890ef235c43b486f912221ba9a3c64d248d4d160828092a687211c420534185820aa299fc2c10559229646088a4a67b165c3d352df8ef20e2c96f48ef91de20e43ccc7770f321b7c1ad533ba502238299cc8e51111219e4788866a5c3173497053378e661aac3cb533587b217fa999c6ef05b2142c1e18038a663108404947f191ba1fc2997c801265b1f0c03a532b8472195241bc885106d4c862b59320916b1a943cb4667916a199a3d9c7b311c54ca625386cca64f1dfc12a836aa64b036424e5323879e1182990c4e50a954c7e37787030a1d4c762a9850e8f3b1ddc3ce531b8d621e7226bc4d710cd223e39b879a8f6f1edc44752f78d4a4bda98cc58b24854c5e19882b30735153e27384e900710dbe3bf836e8a93153c37a8548a62b1acc3bb8737071e1e62989c1ff22bd4c4621b843500714c3e3bb87330d561e62301c5cd0c054c362ea86b907e61d2430e530b885e4ac2984c233045a17ca458c5d50bb2083a3ddc7bb1162199a983c5910b8d4c1633388e111e222c2981c433086200e2980c24f06d31dfc1b452ff8c42180297ed2e511e94bee2eb85d900714be639a879690cb230443252f78e6e1e5a97ac6cb25e7238c47288baa5e3492c45c52b18d3e4ac2977c6a525db1ddc3cc52eb8f7623bc3cb52e9a1fa40f40c78f7a9077077410a481b81b2095415648158ba61a6495847b5a5ae23ba238c5cd107620fc3d987b5102a228445a82990c0611c433347b98f72206a973c81725cb235c45152e3848a0a5a459c8b30ccd4b861ec8602a5ab1e7c96a8296a5bf0b441ad52dd8cba1994366828b08ed4b6e12282d106c11e5e3bb8796a5b3161c38f878ca5af23c447048199182206296ac819118223da969c20d0d760842968c059041a1aec94752cf868201d441a87c3916e1f0a966c3ad07ed182602c86090542083a18bc049045a07540fc430d861a1bbc18b41c382a6043409581c325971f6c964c8df0ff94b1e07381be8233046408b8704a58b0b4c1b452c38dee1c0c2a352c18826103c88352bf808e05a404952bd8c1e106c95052bb8baa184434252b980b2092c126820ea56f08bc116827aa56b1a5c32852b3a4924acc1fd83f909060eb423052b3882a105c2305249891e4922958c77f049e1a12957c171084e4aa2956c6b9255710bc34250dda556439410c90dca557087c11290d6a543016495050d98452089486c52a980b208c404952a7822a04da952c22706794a8e08a8169026d4a86108803707f14a7e29f85390e094a7620b848309b14a6e02d841b01254a6688986c722114a5e0229295822a0c1c09b529381821a7c13d52918732463a402c8df10094a3e116805903aa0842946c059045e084a000c013000e000403a83db0f7a215646e8854a5171df439f92888f131eec4708788a5131afc3d1478f8ef61a5438e878ea50f0d3c1a88092a50b109404952838d821282940c8f1107149fe3bb82d10e6e0d8492b8798a4fb49942d244d791e2221a268c4d10116135a93dc4a50856111293cc3ed007149de25285a8a4eb1dfc127837d06d549863bd871f24c10d763bb838d0d6609143ce925706b949ce3bf837f0f1e19c41b452718ef61a7438f83870f1d49be1698314a4db174c2f8526b8fd2233c3e9526986920c42933c41f0ed149969258886a4c71dec930c69d0f1d497e0fb925d8ba60f3c2fc525b8efe093c1b652598eee1e6c3ce86d30cb21e0a92bc8f324ab239441d5253859e0d6a928c77b0f1d1e4e3bd869d0f25493e34d877b0b121e42926c66711e622ce47288b28f4f1df43d3524b91e223ba924c3b107f9193e21583d908e5193632680910c9d) (ReplayFast.packedGroup 6 0x49942d3545d8a2605bc20f8582a8b70b4c382545991e6515e3d98780a8ab1a3c3878780a8a7093ca25545184b2096c2a7544f83de09eaa26c74907e613942b58546a8671d04a19544b86f64b1299ac643266951263218768a88f1d14a22c6b70f51510e11d8352a8830d243b5543f9112221c3d9924b0f0219643cb543d8c3e1da2a1dc02f05b950e630f83d30c2950ce32193098c2a186c33486bb261250cc10654378f6a1e0aa1ac6bb0c2950ce0ea85f2a8630eb41fa542fa7be12949de88eaa85b1adc3a28419084e1852a15c4e50a1550a6884910308de3ebaa13c2330419509608c942385f604daa10c84d077d507e1bc8782a83b0ee44298074a837106420d8768a8331d4ca0bc89f11a117c632485f087971a5c1e5926ca82b0cc418752dd8d2a4b72a09c7190afe1db2a08c7b311a5503e26585c6a81b08fc328540b8e16188c3aa5409847e1952a03c69d27c150162bd8768a8071c643b45401855a0abc1298210904320843df53ff82d204da99ac69726694ff62e983cf0a224fee08c8136a7f31efc41082bca7ef07dc187527fa4fe491a9fad08b0a3e480a9f9c7ad0fa14fc609f93ef8fca1eba9f6c72324d94b7638e926c8aef1d0c04685770ee24b743b653eb84961a129f4c585079e13942b587230a154c8e262842f0d2e161499153e78d2e4c8a9f2c4c5085e125a162c73f0f510b0e16282c301254f8e35f87a6a7c30e1c92853df8d261e029a8c69726a14f763a392888d371a6c38f93dc8c9f129432753dd8b121e329e3c52d0b054b6634e92d8a77b1edc2d2537383720e8a967c227259d4d7e11e8650a5270b2494953518e464cd61e7926ca66703c43e052dd8e2e194296dc5570ea54b561228360a59308f432a52b38e7e4a5635e87a8893319dc24c5293858e024a93fd1c90ea248fa929c3ad07f123ee311875291e30b6c99944718d6a11c2472c05326a1237e35a92dc91bb1ddc96a48d78ba64ef246ac02526e5070e0c181c2919f011494945f18ba617c2466c7392669232e02d92b2918b0e2c93f464f8d5a193a460c44b278d1e7e3bb879e917f1de492948b7809e4b22457c23b26bd22ae1c492da915305a494a45e18b961782095c03f025517fe2e685fe83d301040f441eb808207aa0f3c04103cd0eee02183ba8773010c1dc43bd80860ef205cc03d017102d601e80b4816f00f405b40bb807a02ea09fc04f027d04f6027813c8283013c0a0413b809e04ea097c03f025d031602680c48193013406440c7809a031a066c04d0199032e02680ca84070144101420580a20812100c051040104c601f8130877f010c1df420780a2081a096c03f02590f7602983dc87bf014c1ef43db80a60f6a1f0c05307c11e6e3bb879a8c03173430047f791ca1fda431c8e510c5225e47288968f8b23c43e2489f91e2227a00dc8b70035213e45b884e902322dc4084809916e20223e6c8b70f99224645b88aa8fab22dc3ea485b916e216a42cc8cf11512136467884c901f233c40747e9919e1fa23eec8cf0fb9211e4678858905f211c4174829908e20a23fcc8470ff121e644888788ccf230433348ad918222fa44cc8d711a9209646b8824908b235c44c44e3908a138a429c84510a5221642288ae910721144414873908a21ca42fc84510bd21d644288ac904322144104813910a204a405c88510151eb646f87ac9097237c42547ab91ba1eaa406c8dd10191b9646686e48f8f232c37247c5918a1b92271c87509c501d63e380748f7f1f1403a47bd8f7e01d23d7c7bd00e9006e3d7801a8f631ec400d47ad8f5a006a420c841108e23ec97652ff8d46173497f531b8eee4c6a1adc77906b50d863bc836086bf1de41af47818eea1e023c3c7750f0d178e2e585e28bcf172c2f345e58b9617922f4c5cb0bd111f602d847ca763175c9d8483b80b220ea304c22f0c114b4611692d0a5a7016496953098ba64c22966c05b2599206e360881aa7b71ac497c52c58efe4b12924c05b24914a8e02392a2a57b08cc95e52a7808e4a9a94bc169252d083602c820c841f0164107421180b2084210ac05904290fe602d83f887fb016c1fe43f780b60fda1fac05b07e90fee02d83fa8f4b1df43d247a38efa1e8a3d4c77d0f51084e02c82128183011406041df8bb2077a1dac5d7076904de023813681b7015406d461d8baa18720a3c057028d17ce2e985f28bef174c2fb461b8baa186a30cc5d50c31185e2ea86168c2b175430a41f9809207e21e8c04b07a10dae3bf836a86db1dfc1b645f58ba617d22fcc5d30bf11e463bd87908f1b1dec3c653c18eea4f029dfc775277d4eae02493aa9163016445847ab8f56006a9a8c0f126a14f6638c876a8f8301d43e088cf103e0afa9a8c40326a14f5e8bd86c722e14f560ff862722f54f4e8d2919f0ea2460a1d9c3f90bae0ecc38253d18e0a04949e453cf8cfa096c12c8705279b13ac2768038a79743e48ef85a323c54f2633e867b015a4bea9e3c47f0b62134a23ec47d07620fda9e2c6eb0de61da29e1c05500b20aaa9e0c77919c54efe3bb8dac8f3f1abc399879ea77b176433e81f904f94eee21584a508ed4ee638c85810ed9499e7f1828f22c517c638b92670be14ede85a81851ed14ed63a187190ade1db29d9c6b30d562f3a9b9c031086e4dca9c4c4e50a211dce38c93888ee31dc43738772a763)) (q (ReplayFast.packedGroup 6 0x3fbc0288fc100a63f9c02b8e1d1c32183c30996011fea047c3a8814712020fac049453d8a7a151438256098a823fcab03c7ff03894a86047808d254158161188210ac07044c0af8146ac03183c3098768aa07014c7f385a10b463fac7f984172a06150401a8147010e4a72affc15f02c63e5c1738fd296bb1c443878b5cabfb07e418b82390c2d57ee37b86ef24da0eb498455f985b209641b455f782ce04daafac61d284e1852af9c5f9047249b2af8c4b5095a2e22af7c69f050157b60b592a68bc31c2c2f055eb8e7e1e8aaf4c103020a0e82af3c0fd020a1192a3ac10328e9499639592650b4d579602b8055036d4bae39b92ec91a34bac46855e38ade526aaf0c5d50e925312aefc51108ba143aa62c4e529895776a1b8796919b173446655db8dee52d22c9c5930f4d57663c095d7a8221d4aaeac7470f49574e44f88e0aba323a445686c8ab9f0fcc3a48546a6eb4e1c9ba55cd8d3209faae5c62f0ea5572617185e2a55b175495655c78d7a1e8a92ec72324b9234e46985e2ab8b1d4ca0b85feab870e1c3c955c1a5da19841ad55bf913222f2a07c7490c2907360e6940eab7b1bd4273876908420f42addc3d927b623dc41c8472ab730edc22055b78d4a1a3425a86c8ab6b187c15986caab0f1a94395862f2b0d1e4e38f8792ab0f561c97655b384f60a0416480c0a4bf1a7c92f55b187860ed2a0ac8f711ea226c44c85e30eaa0784a0a55af8dee0c3aad6c68b0f0d5666acc88f6ab570c2c28655a98dee0db2ad3c1f70d3209eaad2c8971175568ea7b88f4ab4318bc2f188d30ea9178631785e091a7225c46954c39136530aacdd59b0d162aacace8b7aab3f0a0c13f81ef04a200e2acec3770f0d566e34594530f021c445ac5599915a1b2aacbc68b0f01565638883750f0549969328796ab274bc43cb55918d16563e3888780ab1b10bcac5c69f08c156261e78512a9271a64a495587a5e21b22ac2d33903fe229c417832eab07134426d80f90941560614a8200aaff03840df557d82c61d943af957b828e047e08f811d0e0955e600b800f08de031c1ed957790be1f5aabac20b2ae71aec1545571821604baa4fc6690cee1192235c651293e195a231c46b0cde118aab7c45f089e1a12ab6c8370fc155ae20083a9025a54dc1dc556990162142ab3c2a527d555962fe8202aac71a642f9556182c6557e1188352aabb1f9409d555b807a03ac3d745eb8bd6114c1e844958c0e12541fb555981ce00f4027810b0f7a1f6caa955578ce21a0c2335555806600bc0c05553831e04b2aa8c10d030604b2a96c4272a594ad639285f8a557106c30792b525560fdaaa7c85f0fdd127e1d483b88933126424f554d8b4648faaa5c6552a9302342c15547820a136aaa2c0870b05550e22c84daaa8303fc26c553f82760054100553d88360fea9d6c6bd275954ee37386f50a1d54e6334867708cd4fae34f93eaaa6f214c3f1553582de160aa99c6c7248d54c6048808909b154be31083baaa5b1d9c32a52f58d164bd2a95c407270d54a6337868304f5549e226845b0d0954961118041009e053c9965523847e109c3b38656aa43160c38c87410e0913f627884fd0e09547e24380daaa3b048404f83650301546e3ee87d2aa3304843825517821604b2a8ac1d903f1544e1808136aa2308b4106550f8bde195aa86c12b2a17003c05a55098a6a051aa83c76706a5541608681890259540e241854107e9540604f80c0a9ff203440154fd812e031c05b87d1a6c61f423ccc12b29b604f2370d24b25021e6236dc6db0dc253ee9769257a4ae0d6a93cd3cd29ce151c0a29278a9f308d40fc52f5a5ea1e02998c04b266153de44c8754a9eb1c9c2a78510a9e74e142f046df8dbe0d6a874c0e301c243a2a78c09b018d53be07780e51f5553b601f804300824052a75c40f1e2953a67828ead0bfa3c7aa73d3cd0a95494e20a9252a9cb226447a54e383a6079aa70c79d24ca16a2a6fc24f06d553763da8786a9b71f6c3f354d98d664bb2a6bc82505e121864338860a9ab089499654d38e121e12a68d25b06d61bdc33c87a28f9b1f343ef54cba65a532aa67c6b317755336395879aa99722042b24cc78d261e1a65dccc7094a32eaa64c67906dd531e2a9943ca98b1c9c38248dd8d662372a61c1e10bc5530635c874907e61852a5fc37f24c152f62138656a9770b349b754b986ea22faa5bc2c107060e82a5ac37d260152ce38f9250a9631cb49b754af8e420e1492854ad849609faa02c24b0559302e39f94049807300c2528c0aa9570d9438253f78e4a4fdaa54c7810f6a1e6a9e7d3cf06d9529e2b9949aa8df1e943d386f728dd50ce38b9432a94b187c99c54a38e7e1e92a50c09d0071527e3a0861ca93b1acc5e5549b8e861c6aa0fc711283d5266272854ca92f1cfc38d547985a251e238dc71b06921db2a4ac6792895524e0fb85f2a9234bf499c548f8e92185aa46c2d324b5522e12d836aa913187c30b525f8e46497aa43c255289552161bc94838e221e12a40c7c511c14cbe99781bea8ff4e1c3e9547d83fe458aa3dc70927bd51e61668bf4a4d31c6c93454778d0609faa3ac0fb08c951cea398c4306e633d2a39c37906ee2fd2a38c231042551be33c8368a8db022c1e8546b89ca143aa34c08709b5519e1698310a8cb07dca31c6990bf151863608684a8bf) (q (ReplayFast.packedGroup 6 0x108c2e08582ada3027c467552b80a654aab67c01f004e024ab66c1d905b95b2e00e802501250c2618482f90e0954369b1950caadb55b409856c9809e4cbab63c4230206134a1d7c3af07a15b1646388a10c055b0e00780b6ad8304dc38c8118ad7f1d0c3a083f8ad7b014c1d4941cad770be40fc56b9860a4ffaaa8c1532aa15ade091818081470c1495140a18142028c34256b5807e071c3fe87ff0fb64e1c004812cad6717bc1e856b1852a0312b57c46f018d5ab614780c49caf00fc72b56ab807e055c2078e56ad532b7c55d837516755a9e1d485fd07b95a962728550ad47011407d8092ad431204246868490af10041d483db0772212c42b42a38e121e0a14ec29d05461a12b4fc51f02795a76046808f0c1e1952b36c21d2cd9543e210950ea6d707049b585628bdb17b418b569b8f7e20dc19e420590260812b4cc04102a2013c20994d4ad2f0fec1fe808b0062036a0f5c21903a607aab4ac4e50ade1c642885693a9b604b2b48c85b265a00141ed40a7814e0a7406d568f83824b2c096568d882a124ca185285820a4a12b45c29f041e00bc06d56898086102c9965687813603129f0c69d0dd64f826f5cdeb0326061c6f0568583f209eab41c51f1c99225e2f1889711415a0605292faacff39742d18e5a931b59544c656798cfa59e2b3ece251d0a3b241758e28acf703847075679850253e413f56778d8e39d2b3ac6ff0dd60edc288567385ca05540955671829659be085813aacdb0c6c19e56598ba617546198c370c4e30d2451d65911463a62b35c2eb29c559a60ad81531c61395e99687df025937ae72b81851bd5599e76481931bd1599602480450501598e9968751106a0d0aa7cc5d30bb253e2b30c0f101c6383ab2fc58907a138ae18e831f1d4531060d182b0987b310461e4e25acbe38ac1718e24acbf0b941738e86acbb03e404e965b88b20302b2cc225043e3a02744c04300823a229abc1d326ad595eb2b8191030e3882b2bce2b0306395ab1ac0e701de37ba597d635165d54363ed950c9d873b0c6f5818f1c553b0e0c88ec2acab009403b80c0aca709ecb28c3072c6d593e78a85a31e3d593604e80daa56f4adc1084ec38326377274ece9d1d86086c7594e9d8452087c74e561d88325872b25cf130b463c72b24ce310b4638bab23ce750306396a70fce2d0a3e387ab22c667107e0d7ab21d6131e5d561e3449586ac27174c2ea96128f1b16fc3c65625827a4dfe9bf8562ac27584cb1296418c4e18bc59a4c418c423102b1fc0df265915160af8544ac7b1f3c062563b8f920702b1cd55d0ff558de2e985d9292558d62e985d51656188c59456338c46189c6d85631805a0302b17c14d027958b6060802d026d58ae37986ff0baa175c2a6854b09060fdab14cf2f2c4f3c843a88ed6ac4b174c2ea9623967e188c59b56218ba6176411c81f8ac3f08e413e561d8baa175c29683f89207240c4828092ac373c8478c85a31cfd58662289617883a0f4270ec0471c39585674c8e3505ce3b52b09c5d30baa2d1e59c8b470c422d02b08c59d0b36108caa284d8ac1f01d442983beac1b107407f845509b557fe2e985d500fa01ec3284ecd9d0a177c766554381fe550a410c8210571540e0b880930476540aabec3170551540e11b827ca6b31bcc375842526b1506e37986eb2835524e11b81f89c973c1c78e851f1c95239623788e49c3b04544c6c09f25f526062e985d5011e023432847c39bf2063c71b463d884a184e08284d88a7b1a9439592ec8a131c94a49405d809e01747d040618f86158a02fc6690ce20ab202ece1d1c32014c0288fe71f8214f430786130a1201743b4876b0a6a55f202ece191c3a01447e080531fce14f43098509023e0174a848fee80bb26042ed805d00a23f04ab08fd31c3238740298fe70a7a184c284811f0c1e3fd42fd806100be1d4431e88911102583ca818146930301740288fc12ac23f4c70c8e1d00a63f9c29e86130a12047c3078ff5062e3edc4c08fef0ea22634aff960985ce580609b8f96a543077416e498180a23f0470c8e1d00a63f9c29e86130a12047ca84450980a63f9c0288fc10a7a183c7fa861300ba387470c86ef0e321c8cab083171fa63edc2848fef09fa14047f289811f2d21f634c926c8a7b01447e080531fce387470c887d042200cc0ee96010a7a4a840a3560180a63f9c0288fc110fa084401995091fde4a3c7db805d0e321c8cab08fd30a123fd420d86528a131c8c38c960d0ea23f944c6850905ce3e5aa84c1652a1121f60288fc1251e3edc0298fe70122023443e8fef0a6a0fe401a814690fb01447e082311fa608cc7fa808d00ba154c3a88771131a0b9c7cb8545822604da02ec0531fce58240288fc100a63f9c02e854502c605949508fd31fde183c3a88ff480bb0b7c004805d0a8a04d4a818f9710fa1f6c09745458a8a1c9c0288fc100a63f9c70e8e192c01540e02e806102c205947d78fef2a0615a2b07c0531fce017403085170a6a15947f745458a8a014c7f38419082a023c393851109ca240627481468a8b023c39380531fce387470c81130a8a3f4c17d89008a8b014c7f384190122023c04587270a8958363a885df14f9582e427888093030b9c2ef8980ac03051c01a811f0c260fe22a2c0511f82014c7f38e1d1c321514108803303ba240629e81468a8b) (ReplayFast.packedGroup 6 0x702b1dc09901ce0614b1d57cd8c4e1cb43aa57cb8baa1aec9f557bd8b9a5ef23d8c8130f614e5601a803727295f262539730af8f4b9499c48d991b2229446657c58d4e5e6abe1c09f03015f060918180af7f1a2431786c8af37129c36455a58bc25694364579984965e6cbcc92d104f55ef639c936ea913206445682970d9607eca4457bb8c3e1422bc4c2d52f115ee635b87450c2d5e261269788af6f01240228278a9771cc4a5d57b58856111abd9d0331ee2063c87a57b1832a43d2bd7c24f05a60e041b653298d4e4ca2bd6c1ff0f8d5eae31386ca9ba718bc6e955a18d1256827a5c19103263d2abd4c0a1018156cead9809f05015e9e334867708c15e9632190ed8e82185a858c07510e612f2812d0ed204a060c85857a380b60fc401c57a18c42375abcfc89f11715e763138dc6af3709fcb6c82a6af3309fcb6c9404ad8b015c02a81b490f357cc32a926c8f8f1cb435186270c02505c3aa45278e7a17341ec96c50f8e0c9c43c8526af2f165406c81b2a64b1b04992579584aa0dba390c721280d530e317870b0d12566429e82b311ee530c13d57938d761d2430b861d047e106c32b482d848a0b440ff8329052e206441655af8dce56baa27c24d289d5e4635d82a92b6a185abc7c25525895e36347870f0bc55e2e34f8468af1307bc0ef57878c5e568c29e52e783fe4b9cbbc56458ef25912bc2c23f0cad566635286890a7a18bcacc57838c464ce2bc0c7130c5e5dbabbfc6690dce1e8a44bc6890c42225cbbc577d871e5dbca72853ca86f50dc976577bab2a4ceca5c57798c424ce2bbbc1cf07415dd6198839caedf0ccc3988754ad8b1734b6256b582a65ad2955c233255549e62cc9278a79f1dfc9e753fd8e464ff2478c70311e149363bb924ca8b31a2ca2c56f58d165dbab5ec40b2de95a3e0a9968e85075874141537b82ae4deab48c4012d7954660a79518ab7b014cb4844f189e256f21d9c05b0765210639b8840ac171014b05576182ba5d82ba7c4132e9d5c76395971caee7026cb56557981ca55e2aacc14d2ab156ee0ac957eab0b1ac4add552d847e54b2aa5c4272a951b6e39d95848cbf197c36d4577811e15da46bc66b11ad070e01f81c2a5d71a94975574b88265d2ab95c23b2e555c2e072970aad5f0394b5756a7881a5a9ab4fc1512d3d59ae10c966a931b01144c6568b81ee5a2aaa9c1532aa553f606f94fc893f101424f576782a255c2ab2c21f2ac907362ca81cca8171cb4a0554458e8a5112ba8c1652ecd5ce611c97508bd710942f556f388365ce2b69c16f2da548b6219922ca9eb04cca7a56bb846e5aeaa87c2392a1d541e11f9506ad671084b5956c784665bcab3cc5c12d8d538e10c94e28bc31a242f0564d8cd659e224ac41b0929233635688cca1d3039487454ef81e253ba99ac717266922de0a588b691571de445548a9808e22a215ec0e3057a58f440e40a781ee029a02ec04d00b95196079964c8e4b1c94a325431882a50c223ec41708f94b460ea92d0a59b105496657718d82036415848418716210496f524d8b9a49349875459a8b24baab9bc2d72e6d5dbea1b92eaaedb196432e94faa88b166ca22576b995633d41c48bd28a2b08ec28a5769847a195ab05c1510752147c1de960b0ac95d9e29b8146aecb103c07887aeaad31c8c2fb43bf881a177c0608439077e55a4bac5763882e120c1fd57618ea20d02bafc7490c355d76048808f041a00cc0a3575b809e05449c35759843e177c0e981e8aeaf1c5c2f957558b321522064c01301915d4e360849aaea317bc0fc574f84565d360ae9386ae9705743a88568801b010c4269387001a0ee2ba4c6790d061282ba3c7c9258d5d1607f84592a015d0e04f950125620602ba0c6690cf209eab9fc0f901b54a1611e9284ae7b02ac0548684ae77040c26d57398c0e12141fb565b81fe596ab9bc2d5007154460ea9510ae6b122cb99c0f909a55bd6b7a83b8a8b71dfca2d573188561102b97c6ed0dea1db2b96c41707ed5cae11b839504f15beea78810f2df55ca63e787e5018e5516007813a855f022caa242a7855e19e415357278e225772b92c2d306f649a2b91d2fb0e320eb438282d900715c86474889b0bd15c7e28f91d6ae3b1c24aee522d817a488e12880ac918b09144624fed9fda48b42379222acdf042cb3755178296545a2b3d32d1102159aa8cc33f2d2604ea091c1232a315c6604b9718ae37193492ec69724b95c6606f80b6ae2f098c3424019803207a2b8ac40d26595c4e0e98200ae23010c204932cac7758ec05b570f8b460712b86c41901255c2e04d96aeae13061401e80ef2d930534b645633ac66366a3b2c75f0eca0462b83c05326e95c0e07f9702ae0b105c24383f4a6f704b49bd8564ae0700b4b2dc4550181548607f965a850710640b7852d0b6e54841fc427984f219c4141570185be0cf2a7ac02d004e007c01994f4adff04fcaa783deadfb0b7c09756fba4d604eab7cc5fb04215bde0c7950d838e54343fe56f5ac16158aa83c1712a0d5bce3078210ade321f40fc56ef88ba0302b1cd639037d5bb607d80c0add704acb74d2cb037d5b9e04c80b6adcb08fc04956e3829e08ac09d96e186825a4e41b87ecacdf052cb49966eadbf025c06f80c6adbb1ff40e356db8236051ab6cc09d01e60302b6bc1132a115b5635e87a6ada7)))) (q (q (ReplayFast.packedGroup 6 0x2064452882b11324dbc3db81112f060cbc26e8663087227ecbb787550ea60cdc19a85530abe155c592818714b2367c6b984b930ea351c2d484af00ea1f043df84e3052e202c1d594e30bcd27ee938865f0892365c3178da48cc70b44398838b24e2197c331888e9193223c1c592710cbe11246cb824b30a6232434f94c31b4923261688731071649c432f86638892365c47a882b065e369432f836124e20e2cc2a89fb0971112693883610cbe223c479925511ee22b443286990e46198c612925f164a34542248da48cc71c8c47a88991056197c1b085a124e20e2c39882d106661c34bb783290eae187c10f855726a217ccc35858b03c2198c58b47ab895a3492331c4e5104a226498e82f28cbf1c241c5873130f2198c32f985906ee2bcc32f985906ee1c241c5873124be2cdc34794a88cc761641ba8377156d197e384838b28b10d8693883611b1a0d841c598810e125bd41bb8b1a8bc30544b12432f80a2013c19744479026080a21dc5092b6a569a1b0c38b3102620c9388b253102197c393838b0a7a23d441588f7113649c4c29873105a21de41b081cf08762ed4c1a8d972b9a1614464443b8a7a23dc39388ad10ca1a943bc824529f6063421d8d9724be14240fb87251a2a187c1db868d0d921b2c22384a3094e0acc2148d4704f25d042ca96d9093910ee29e88f7113623d435285cb0d12561c2f088c90cce161421d8d1486c3620432f838b0a7a23cc92a88f5113223dc44d927130a61cc41688779118a0d843318249048e297452c8bb5306a365c38595992f0e561c2f095cb26de03c419b83350756102c030976509c21eaa32fd271310a1c341c5853d11ea20ac168873106660ca419588992ede18e459288f511321d5c412837329f60bbc32f82f12816146cc345885a4e23092c41c70928b16206c3d985930ff0ddc590587d83aa5ce2c3dd2711b4961e634994a89193226446458778cee11a2464c5cb0e162324c3958758b32573ac38c70d2edd1126352838b05a21a3425a86c90c3e49b41db844908821994420818d06c161ae47a8899105620941c5873105a20ccc386837330e20bc4194832b29f661ac17744b9871614f447b889b11ea1cc416887790b961c2cacc97872b0e17849b780f1066e0cd425c83ab28394c6e925931ab0e71784ae583b70aa6142aae5c70b2b9561c61c5873105a20ccc38683730eae22643724d01895a12d46804bfd896a2ff2c37c41f0a2561b61db8512b0bb092c13d585386e261641c3985d06e20e2c168873130a61b9444c882b104a53ec199870d2ede0bc4177832b06521d5c10f986b8aae502cc34c7ed116d619e06c82c10d825012a05c1d328156196966854cb0c7155c2d2586188264e1ac2fc1cf2f2d614e1b8985930a60e1cc2ec3831849616e2a587492599616639887093091614e3869852b0af189c466540b9026202c101940b03d14c763ab81272639615625a9586b0a70dc4398838b05a2197c372889910562094199976f05e21d5c195810b0296104c28d962487e70fcc2a85851895a1692c25c6b125d96126168838b2eda1e0cc24984ab09f40dc808818703264014a808f4cb09b02240438352b08f1d241f5854684bb09741358684af3306347af563d85825ddaae6c2c12f32092c1cd866905520cc4c2353cd903e0ae2462c6b311890f169e69303078a00e2a07c6810559207612795cc816310ac25393290d921114114861f016602c4a0782b907a62074b1e8474a62f1a8c98b584baeda50dac24c8e10cc24a0496f540f8d76503a3c4c78906b5611e0fd8328ab4b18bcad256f58d4a5bd2c22c66930894cfe35f933eb08b54e4234841d09b1610e11d92beb0834824850832722ed0fb61f683b4b07f1a943588d4eb07b015c02a81acb077012c0228468a9af535c4735835858260d2bccc2c12f3120f60ff883d10560ca2bf0c6270e624b9444c97d106361d52a1cc42b0d9250e423945278d5a149a9b3c2532fc122ae31388ab26ce4ce2c1cc163028d60de21284d2a8b31a94a2c58358496569ac19c1ff2fa160c635e859d0f4d60be31385feb05b1cac45a582b8d4a4be2c14d73d0301609e2ea864d1e5d609604f96ecb0470b3c17a505183064142a7dc38d0d660914a7d582181b21b04992981f8d060ab2c0ec6b508561eeac0dc0d9036960669b48140b02f19e413f57a3a8ca06ca1e2d7a3078a0ed2c0ac8e124964a04ae058138d621e5a301c6ab0c055a2e1c694d89b5f18bc6d753178c4e5f3498b86caa9030b3ca409594981308bcb454c0198123002c08d1e323da1d448d54c09985a129c60442fd85fa1c12c07c049008e0c52926c6ab2499603606c82a68cbf1ddc32f580b8d4a1a2ca1b5343a8aa2ca2372c83d3015197e32f86e526de4d0cc05c8f52b81197e331865eb013030c14c5807836a06c405280dab00b025c06f80b8b007106c2a45801a21e41540c78f88afff166c3d257fd86ce1a12bfdc42f08c95fe6a2a8ce6afef4fbc09e57f5ae7a5f02bf9c6b70c295fc6456888cafdf1a542fc57ed8b3a511abf5c04b009217e2bf4c73118b55f9e09382f0a9631734a5857e58f0a5f8e41488ecafc3082cbc857df8bbe0eeabeec50919e55f6e02c805b0c395f66341827cafaf55a44ab57d5840220443f557ab8d465eaabe9c61f0a1233babe8c6a30c4e1cb430057cfa6da) (ReplayFast.packedGroup 6 0x1c445b14b878dd619ac9288b870e261c3c6234b878d121bac3359251170e07f45b14b878e0219f41b485d51bae30fc66e83751db20b041c48bd096c70144375866b24a2168435181ff0e762e1c5b185ff1e063c147458e731142056c07787b326ea507c9ab4b8785822f6a5b1c1ff0e0219f41b4993d05822e1c1ba8b62b27b014476c83230acd2a66375866b24a2174c2ea8dd1153237246568c4528f2376467b871306ea1a3c7508edb03fa159a9a0c673327a19f42ea85d9047e08449a0593d8baa176411f82110ba66504c9e84252819650e1468ec4b2831c042ea8dbb177e32640ff8ea3071252d4676593f8ba61754a06593db2760d24b1087670cfa19acb0d8395073209eac9dc5d50ba619329cdd39b3273063c0c28e20acbf19ec2e9866b0bae597c23383d0b26f577c1e85935aba62332c99c30304fd62f6c5e8754b26308cc107539ba736388ac97c22f116164b62d18562b2571bcc375876cb24f108c38086eb062205acc9359299d3e17f47675927809219f4335827f03e603fc049592588aa0f42c91c5d50bae14d41fc4ea59d02177c75259218b0a0f42bd0d7a11b9d64762e985d53239647e213846ab23b30e43108c3eaf7b1a8c3538d5c8acf3b7c77087750b4239bc077815b0f06159c47385192f79646e167837505dd646674d8ed705ce38dac8bc5d30baa631604580890ca15e762ea85d7318937362ea8dcd0c5e18846ea4dcd8ba61754bce8dccb22b1b1c76256779cfa59dc7355913801e554ac88c6232f615a063b6842726bd506608d96808c031cb4385862328321802c87c76d321b109c328590b88461362c84c58f0f49641e0738153031e06fa9a6c4232699180e99b92fd0c0564160ce9242b207443c91e85a324694fbe20693eea9af535c3c159018ade1da2c7fc6930e12189cae893deb1fb1b9c37698f0b1431c24c5058fba472489c2378ff2ab0b10acac253bd9f0643340c4904e91b74ef446d48fb8e5a23eac40c6b1310163e63108cdcb1ef1adc3a297dab1eb1064211849694bb4c94c728a5cb1e70de4c6e57e386f25214bf182f4b1e3015c02d8550b1df284c5088038b1db1bbc0ef57a5858209f2babd7a50d32190ca889756b1d7147c85158e985f65782b86c05b2e1960ee34186713075639ec26839aaeeb4b342a440c980ea4e1c42f87d301920f7214bc6af052d21b6359886c9edb063c7b652e387120b44971866306520acc1b89774b1cb105c1fc52e18e724b8241ec73b10794c162e5868f260a4e82c71c8e10f0d63862ea85d30ca5495ec5c88e090db21b4c7086d924ad638697686d310d9637e1c592eab1bb1a2c3c1538d8e6e570214bc3890cc607fc9c68296b1b71a2cbbd58d9847e0d4ac6bc2d904b20dbac6ac3c70a254b8635692e0b1a71a4ca0f58d1813e00e2c67c1b1014a06d2c66c7270092011c189400b84420ae440f8807270e002c0f358cb80a24d5ac64d2f310f9631ea239346ab8b1cbc1ec86ad2b894b6e39792daaf371a9cbcd58c588360fdac61c68f29e65152c60c68308c162fe8c885df224562f6a0882a2b177319c0888cc0ab8b188cae258b9a4964c52a1bc38f286d4c4e1c79312af3718bcbcd58b7a472170488858b58b22151ac59cce3316304446464c638222318ac57c11115a55396395982d29ca572a5c1c73516291e763da879c96e32dc41c58b828dbf1e743cd86610dbd62b631092f4b1570e3ca2c58a98c422332c53c10d2dd7054cb7558a587a6180ac51c737309151f61c7947ca72f4e5c3ec58a18e5a1a2c31395d8b13f1a2cbe895d30f01627641a833cb137165c3d255a38e56568cc1658998d4e1aa45cd4dcb8c4e18846e558978af6625638c876cb12760b425a927cb123125cc47c41907f162361db850ab1171f34a8b58898af6525ac43c46f21395b9621296e4b10b1af499e52b38b3a4acac41c4ad0d1616944718780b1031cac3cb47158e2a501a2f9c7230be561e60b780930832108c24c587587d21262c35c40d01d261a60ad8229265d6176a9c985989ee527ac2ac4e50ade152ac29c22f03b60a6c106584ba9ca4be29abc21926ad54fe3f4880f2a7d60d604b80c4b04f059c95357ff8fbe04babf9c087026d5fae2ab942ea8c30954a305385af1a4e14a2a55aba4ba0f3cad557dfa59604c2bdfc10b1cad5ec62e99826aee71034bef576f831e5ec2bb0c22b2ec15d960719772aaf3100cabc55bb830e56eaa26c58d28995c8e1c19834ad771cd4c2546038e66180a605c719181507660ec96baadeb4a6c0498055093150563859414ac4b016cb915393868a4e4aae6c2c130b956fe3118dc8ab6b601c07b81b4907b0b4441e8662a9871e943d386e70cd24942a05c7452fe511c60ff8470a72708e4186488f811e223a994c6bf26794c760c794fc986b189c3118c348d2b1a54bf54d258c5e21f2058c6a70161297606c928293f71294b9848c98d12231631795cb2b7e21f2447c08709a921f635384ad0d91206635186c890170e245b147998c5e2cf2372c7472ffd198e16893928cbf042c3cc45e78d1a4ca2271c6a7095a5efa1f9c74907e512e641586e4895f09341064449875a0f421d5c72310f90d863ee9516866f12b4366432f8d4a1b22088c65f06c249c41c5873105a21de422488c9111e2ed46cb88f711ea23e4359824529f623142e5870b1136)) (q (ReplayFast.packedGroup 6 0x194c27f8e77080a2aa471d854d0a3e5d6c0a88b11042e1594316874d31c239f2554c0c300ae044c0d393c88ca71bcc33986ff0dd6388c28795170b6a38ec298994286c338e478090d90ca639cc55485d30bae10541e885d524a64b3406186730cf612742a08e3b06c2117473c4361887219ec3358de308ce5c6428287cb06c2388a554ce730baa4b342418e7a8ca73c042e985d70ca61074c9283d108722aa4a7e8dec9553174c2eb841d07a217549669253087264940619279033253f4b15856f0c9a584c6fb465381863c04339867b0baa586406186730cf6174c24d8aff0cf619cc061849b0ba63c0458084210de617545548653327e4ee47808421122a187cb51965f25812aa606186730cfa08f41198ebb1d4e0aac1478aa89603030c339867b278a126c78485d30baa2c0478e8afea78b19cc33d85d5259a1274b0e93c52c85436671c8f0121b264dc78c594b9ab62f246ab59378ba6175c20e83d1087253f4c9b57bf82965efac9bd9251bf15d3637985d30baa1bac2e0864d281a1db2b3bc4052e994b06c618b06a1b319ec1e986730186128c24d8e3915f53c763108b029c733c04c9b8e391ca63c7473c99251cea039402684f70a0a39dcc918e232582055c73e803f031639bc139826d1cd64364b3b87c09e3b378c9cd85051cf138e6c9b8f011e3a3c942828e38b29319cc3d15947ac52368c9becf2f322a3c6271ccf0101863c947308e3926fa19ec6eb867309361bccca385b33285651e71981891be94df673084f70de61bfc2a381a10a9939866eb804b0ce619ec37f87010baa016c9669253279212742828541024938e67808f251bae396c27b8e5d0186012c37986730cf61bfc38086f90dd6126c72c846f0a0a39842a693d126fa38e2730c1a11cc149e633e867b015a012c37986ff0e021be42ea85d90dd6016c92993c9028a49e427f93d09e3b030c78086730cf61754c928f1d2c334b34929859909393c76c9b8f1d1e023c942d9845d2c316516379867332871e8c2cf4f1d9e0264947308f071e26651477199431c6600fc79184f708ba648c78e8f2902ae4f84139826d0b163a5c76085a104421b1c4725945831638ccca1c5051e4564ee3b6993ab283175432659258ba6175c20e9924b26f64dc795593d9e2611bc78358c38e1e630aa36c5d30bae027c22e946d2ddd53ae02b811b29d564de0ce8e7eb2471bfc2e985d70dd61084c9b591d9e02141479259118fa202d2c7cc4193245639637986ff00ae016c2a658d1864e250aa50c05529415e861ca992aae430a4415e568582d65a062118582accf044c97d562186ae0c9c5614811829e0c7c1008341102220d2b0cd3e10b153b6602a8ed8abff17542eb98e4ab7f19cc33e85d50bb2066c1568214a9d717642eb804531a122c6117829f1161079e3fe88050fb6055411182e7025600540f34201843a0c7c1004e9985623b6c1564ca19daa3a641718ee49793188c3108da2912f19cc33e805500b20ac2357c70f112d07960f28ed719423bec18d85d50bb21abc5e4541b8d964bccc6e46af83ca1abc79786730cfa174c2ea8ec905523bfc3265357864e39029a0ced506363aca650d3410baa1764650821517a22dd2650c1e50de619cc33e86eb05523b243b58ca0a69f08e413d534183ca3bfc650c5d51952174c650991119613bfe37985d30baa1bacb40876a9db717542ec822f04212a4654880590ce619f49a78a918e022a4276cc0470bb2175c052811500713726345868f1b913b262ea85d91d4708cc1084ea18ff606fa743ce43188e2fec1bb8ac09c87390c1bc837319f9390e5a8837515cd374671f8e4d0bfa390a6e6cec91cda0644b338e1d1c5133ce2ea85d326bd2f2610a8eb48d5f1bcc37581e50c3e1dac74341e583ca3cbc5e4867d0cd61abc6794981869258dc13d46af9b9a26045e483310cfa1c042ea82b306d237446568cf70e761abc1c4882c9b9b26046e682c117a937363358bc90cfa33ce2e985d91d0e0d3c1a49684930337341a4991d0ba61bac3358bc924a2260433e87010baa0da4750837531f233ca750cee7179307947978c3f1d420e4c5e48bd19d6a650c77d4bc98ba617545e88bd50c422f22750c6730cfa0e4c1544e8b8af64f12744cdcf1e05371e6e38e729d0f37342e985d51b4656fc6e84e819d02104c2088f0c9d0353ac78f4dd78ba6175cb0c4dcf9e2a17f47554dc79cd217f473e4a9995323cba659c68f0e1e5c84a2a4c3f8baa1764b024c399dfe177c7454a999d6a17f47854a918b925e524e3c9c7152207fc4b449818ba61754bd048d79e5e3c042ef8e9a8b9305f40bf92fa83cb07942ea823f153264ec3b385d3281a10949a083950b920d2404295ff322e260499888d716c62e1e9ff85852c612d8e37f877295330794c9d83492c4207f633e866b04f50796aff9917047e2604998993b0692588474485d30baa5034a0d842507fe4d042d087670e9a1764108861f0cfa1c0433586eb07320e4c1b49251153207f47568eab1d4e3a047518e691d42014c0ad80ef0582159c40581e517b60e2467e480b90162fea0f2c37506f233cc0f293748acf32cc5f5837518b507f6375866b24a21c0433e83690ba6175402881fd194232a46598beb18b61a2438782cf06ea3a1c76d82190acd07f6375866b24a2174c2ea8b871b8e373c61c81fd0d16) (q (ReplayFast.packedGroup 6 0x19eca3696d90182126c04a84bf007e2a249c38e591bfe1f4cb5744bf82b6174c7168e211bf611bcb8587d30fae21fc9c388730ac615a40208a07097e14743a795a094fb0f841b0815b1e02375c5468e2f007e0182260cf011bae0d8468f96d92c6900167808f251bae0d8453c8f251e02375c740878d0fba24cc00283e106c2056c19884c114fa211c6fc87bd26c627c458a85051c592c566eb85051c5e38842378dfb035238ca53ecf011bae141422e8e2f1c5a11bcb6c8dfa89833c947808dd71d021e343ee893307c20d840ad803f00ea4e1c43987ff14fa37e422e806126aa2a343a684c10c4e2c5253ec36114cf063c0e349f1830a5b9a423c03f008200f46f28ddc87c330fc745400586c2056c7808dd70ba60f8453e8a8d097a21c443f85691e16211ca95800507ba188c533858513e12a361b0815b1e02375c78180530a3e3c4c72281a71cb62a242828e2e9513060c5464a7d9e02375c1b08a7981ba347cb1a809d2ddd0f860ad856310f6215453c80ef01da347c7818ebd07c222c46e74a798ac6220476595bd1e0524ce7808f251bae0d842e985d50bae4b3420a925308da0f4428b8505087211742c28a792c6a24ca53ccf251e02174c2eb841507a211742828dd706c2592c2d196491cc237ba499c15b0ac63b2c4418def1c5e00f40c7892500e91f761b0815b1e023c946eb85d30baa175c78a964f01de1f74966841524a611b41e8851708723b2a3eec36102b63c047928dd72c9e1f746fb89331e2a03bc7408f0900a600f49ba47dd9e12014c1b08f011e4a375c78a80ef2c9e056c74085051c6a00fc53c478d9e023c946eb8e8106c2174c2eb8e3915121f743c68f1f1e2a37dcb2780ef0a0a117471a83d1007e1054784805314f301843de8c3d0fb653acaa88e628f1b3c047928a890fba0d8471c8dd71d02174c2eb85050f1a3b4c7688de91c52168c077845d007e0f4420a8ecf00a601843de851f0fb63904aa894eb1ca91e367808f251bae141453c8a890fba1bcc375876f06c238e4740878d1e4a3c042828dd706c229f47868e311be203bca368b2f0f7a59fc3ed955094fb3c9478085051bae0d840dc875114fa168cb248def08ba51b4b6c96472cfe347c546c10d1cad29f67928f010a0a375c1b08b2f1b1603bc68f85852db237ba53cc6f30dd61dbc2e985d5007e38c43a88a788f1b3c047928a890fba1bcc375876f0ba61754026878d0ea229f45e48a8c8f1b37c43c68e10965f3c941b08f010f7a01d43ed88832e9638c46f8955128da3972544c67d0cd617542ec8a89045208ac112821f1d723a1474f8267256d2a2610b85d50bb23b5410e82111d651f76544836101ce3c047928dd71d021f7449985052d6a38d2499c3611e02063c2828e348fbb3c941b08f010fba24cc0c785051c5124ce7808f251bae1f74544836101ce00f437986eb0ede38e47408b2f2e0e3b3a3eeca8906c21bcc375876f1c723c047928dd71d0224cc3ee85051c611f761b080e7007a3c042e985d70ea2362c3ee850526aa014c716493395120d84073803d0de61bac3b78e391e023c946eb8e81031e2cbc86c875112664dd286cd0d91e092cbe2e985d7082a0f442c28b2e95130d8471c8f011e4a375c74085d52c96593cc8e964915123b4c11590d91e0a494c2a095591c8d43661158361031e039c01e80532a561ef43e587db2a16554a544c3611e023c946eb964f323a59240c7964b01ce00f471c8e810b463b441158a891cc23c0c02987bd0fb6545c0d38e449cc30d8478085d524a61504aac8e4495130d840c78f011e4a375cb2580e7015e1754b3f8a891e064b342498e60951304340298e5694f32a245e48a788f931f2405d4f1d847e4cc26f2cde52ca237a2776c0572ccd3b2e20784bd26a6158a753c15b029a391a745c05300a23a9a71cc15b1a4705647694d21af9e5a1a68fc0ef2cf530f678f96831e1130ee74f93571d952c562e985d51a42348c3178d1e92071754b2c8903179218bc61d4b11821e17823c6c45d2db10d861b0878d1cfd2c3e11f92be95ff16cc7954aa9b22a3cba488c5d90bae015404e80390dfe1c040cf819b0249240e2ea8c3d2cb11f7620a99208f1b3864329c1a31e550d867808e3906c2194c2ea8f0108da4b3437986730dfe1e34c9e87dd09fe073c0d0854d3285225e37999488fbb175423692cd327a030c02586f30dfe1c0437c86eb0342067448187dd112e01e49e849038de61bfc38086f90dd601dc07d93d0912f19f438085d508da4b34c9e819d06de2aa437f86f303421534061804b0df21bac3ee93d100fa01ec4968911112e246c481890d07b20e2477647dd8baa11b496686ff0dd62aa428786f30ba6175c22e992307a21f749d496129553175423692cd327a174c2db99450ade1934b0987dd9e2a11bc784478d9e021e346eb841d0fb9197e0a5865e8fbb040c23686ff0dd6143c2e084d88f5359f448442bd812e0af23c6cf01324a030c025878d00ae044c0cc93c88f1b3c0427f85d508da4b3437f86f30a9a174c20e84a30ce619ac37587dd1c962aa43c6974d1d161ea40f286b115fd2c0654c8a2895ff2c3c58b8b13162a1a3cad24aa9820611b426c47dd883a040c2dc84d88ca7175423692cd00961bcc37f85d30bae39cc2378e751cf610746eb992507a2378c21c803d01be5c643e587dd10fe) (ReplayFast.packedGroup 6 0x1bac10281370fc209a41cb830e8edf1e340e1876f040a200e1cc87e1acc2381c0728ebc8edf59443c681c301ba19f401683950732233a1b6c4831265081602285d90bae52820e1cdf9038603a406f8e07025639ac0d18ec083d359d400241c382561dbc0e18edb073238ec73483271ce1070e3b78df901be04ac0e188b1073238020e1c76f06da1f740f481c32bfe04ac035806f00da00143f083991cee39a46e38e730752147c1ef96ff10ba005410247e18ede04ac1cc8e3a8edf0db43ee81e9038657fc6fc80df02561bcc2ea86eb0ede3b6c3f089251006391c7268e411ba2211a492c6f30dd61dbc73685d51cee39f46e388478ea23292401cedb0de61f74375876f038657fc2ea9629194a31f4a74851f1c96068c70547e19db61f847158e4e8fc33b6c61d41c38de61bfc0e1854c86db0db46fc41e99bf203ac78c81e901ba108c26c87e11bf203a406f8e0709163b023f0c78d03d237e406f87e110e238623f0c3990fc21f7476d8dd1108e200c70a8e0b0bfa3812423cedb0e02174c0248047319a2494423992912fe0e5c71249258e02633402380491d66585476a831f12d91f863ee84230e02174c2ea8edb07321f844018049008e29c4c6689b11306585400283b70bbe3a94766831f1c79200e02a87dd08461bcc37f86eb26c21daca9a8551091654c23f0c0050ba617546fe8e151c0a382418f89b3193626c42ef9361046a380a3c6c12b1cfd07a66fc812b03d20db42e085bb1cf10db60758f1883d337e407586f30dfe07a42a6854b0b1a24cc78c41e99bf204ac0f4836d0fc21e3471d85bf1c911f8673b85bf1e351e362d080e901be04ac035806f000a14747008e6b1ce61f7445883a90a3e371c1ef885510f6158a28ec5bf1e490db66fc80eb025639d478885b31e2507a66fc80df01d617542eb95ff07fa383c2498f128387105cb15412b80de037400280e701c2147409596351bb61f744588df71bce21c46f683a90bfa070c6ef81e91bc2043c1b683df2a9e58ba1b6c8711bda147c6fa8df1091616d4c8541e9835237d20e1c12b01ce03846ed81ab1be904ae28e80ef00d600142ea804504d21e3468f826d1d1e015404e88b11dbe4bec755810903d2177c78a8803124a396c1b68eed025638bc77787e105d620dc0e1966d03563b44a96964a924b09a47478e1d2cd638ba1b6c0ef0f1a391428e8d1f11623aac1368edf0cfa1c0472d836d030e5884777480986ae2b0a401c0ef0f1a14741348e8f1a3e22c47558055008a027497d810904da01ac40188090fbe04ac72288731ddd04ae76f8045025507a6077851d04d21e347478d1f11623aac02a8045013a4bec084826d1dbe01ac77781e9100620243ef88731c8a04aea758eed2cae38bc175812a90e701ac193955c83d3074c03681e88f1b03843c68e1890e3121c499478d8f1a5d140d48f22908f00141db8c390bfa3a923c6c51d11621f74134878d108e21cc4998871124a3a6a438ce3d1ba221c2499c5d50bae5cb2492c873013a14740228eed035624cc719809d000a177c02a804525f60424458892505d609b4771493384da595a492c06b02561f7c40481eb1d6121ce28e87dd1e5d211e28e87dd04d2122c243884690e300142e985d50bbe3642423c51d116200142e985d51d623a5c7838f290bbe17f46c847dd884a33ca3c6c51d013a015402292fb04d20424a90878c8faf0ea41ed478d8a3a22c4035806d01ba3a5475781d30f1a036c1428ef1064e1f36bea813a8f1b122c791451d81da3b12260c229045608943eb8eb8800b3c0400284f71e4912f69b187db0a390f8607395510f9a27c21b0c403265904c6203932c80e304c43ed96dc800b3c0400284210ba61754a0680050de61bacc9d40058f1a00140388f1f043e30fc7564071800a1e34260800507c2087c25e878d1e023c946eb83610fba3aac2d180708fbb30fc3c647d78cfa19ac74199332c6d1d3e935967080e301c40368c3f1c4e379c451963705be5bda1f0c4bd000a01c4036878d1e023c946eb83612c9e38d41f0963705be0c0c77281910e9e54346fb474f8f1a0014260c3e104d230fc74e44bd800a1e34b2883e1987e228a002cf011e4a14140028e3106c259a43c684bd07c23c047928dd71e1a03bc7408a891cba1304a368df0898300141b08f011e4a375cb348e311e1a03bc25e803f1e3e3c14a9587ff0982299a25ec4c106c23c047928dd7000a3c34077878d06623a042e985d50bae4b3420a846d07a214142c2843908ba59a471884bd1be2211c0c78871124a4e1a260cf011e4a375c1b081b92c3500167808f251bae0d8453c8361000a168c3c68f011e4a375c740893307c2056c2e985d7098200fc3de807526c61f6c42f88830e9e0f440458a8d15121594b3f874d0fae54046f747d79e06063caa995590262005c72282df07be5584744474f9e023c946eb83610b4610e422e8def031e1476c8980b689830d840028f011e4a375c2829648897f1ef49b189f0800b1e347808f251bae3a0449983e10fba0d840ad8331000a10e428284c1097e211c9c380610ffe14746ee8e1f1c66069cc9c81c08a3b0f840ad8331108e4d540308a891cca14740c78ded0a3e377c0d38df48a3b1d34b0944bf9e4a3c046eb8e810f1a24cc2eb85d3000a10e428284c114fa0f4404583e10fba0d840ad83310ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c3bb8691115a199c36486cd0c3e177cab48a7b12ae0a2429e49cd8e3a29343528ded12a312d434588f711e622b43d986cd0f0e0acc1b897b68e3b00ec51e44b3896a48d201dc047008a00ec01180490096020c04284b30e3a373c4a8850d273a273492e84630cae128c26285b5316e0fd492391391f16416490d8153244e08940739690939b011c02589510a1a154c259939d149a1a9402489f90e1227aca72861f2ad227ca4a8c4b312a11c76259871d12a316144f7471d8e321c1c2598a4d008e0114024804b0a1a1c742a9895131ba0dc44e689f9307657ba4e6c7230e32539468f89f292a32934470924b305a293435292f9146112ce25988ff949a565c384870f14a6296c52244b3949a238492584b30e0e1b4c3888dcf25de23fc1c68951139a371c4bc4951b056293247fc69112a112ce2d08def14461c8c473889911d222b4526868b0d4a1a4401d895114a623fc6fb8a6d0e56145c36586c90ea61d5415a82b7096605740304a2391c2492c52686a51b9e288a6fbc8e1249629343528a229bdf23849258a4d1bdb1a94023804b2d2a288e97c8a22929b1a44023804b0e561cd44af9695129937a6127966490db09144364de78e121c444c54ddf871a52e26e3c04700921c9c1bd926e9a4b22d461cc7b52b2d291e023938e935316d423149338d4a1b2a38fd49f05511a46040807f0106021434889a90e3e1a54523471f8096371c38c869100921c7ca318a7e8e3f1c7c39b86911a4a30e4499838313a60dc44bf8711309134966e38a5b8e32012c02494629403013cbdf46919bbe1a446e3939d0b0e515452d46919bbe26a451e8d2511ee23e443287b728aa1a4452d491f830a060c7a646918d3627bc348891f1b8e1a6c4f78081003e012c0239695028e1c7c3ca8de91bce28042cf927724f612940c7904a9bd31a6c03f808509b5379e06c8dc70d3627bc38c8047003e00740258de90aa614443818de70b5206e49398181035937a62d28de7896a2932692c71f0e6e1e5c45a86b11a49379638793de9bbf371c02580472d2a2384925871f1bbe2694c1589b69bbf2384940924b0e3e1cdc6f2838b05a2377cae04de58e3e012c6e380472d2a23849258c39139a4f6cc3389c89bbf0dc44994ddb8d1657726ebc24b0d3e5e926e8c2ad25a60a9a6e7c047009613942b585109b8f294c61c871f139f273c08889a89a4b619c50849eb8e56011c025850d0e3a154c4f5984b0ea5347e02380450076008c024804b0106021492e85850a1a118c38e84a30b6a131432b8a7507ea3e2cc5b924720b2486c913815301ce18e4b484cf3809e4fc2597c04500963e3490e843f24752a363138a7094db29343178a44944f1c2417582e731791c7e531928b0e3e2a34ae388c98102011c02580850dce2cba38fca8d2516294c5008a3d0e3e2324536804b0e12012451395690bf2187c34387813192293261dc5570e5e1d5a536c71f11924a2c3838723147a294c513d3dd14da28245138557310629d2536ca0128aa23a4456868f1a4a2932464d28b14da285c54e93dd146e155c3978a950092012c25688c90b4a29fc44695690e4617e4456861f0d0e21f261cc37d12652a36023804b25124f8c37386f5151a16bc288471fa5160204023804b010a1c7c9448b2f8dea1d1c2c18510962b1c0c2894a8d808e012c53ec6e70dea144a53cc7030a21299e02380492721281e06c97492ee126c604b80df322260d2499c2c12f6d1c76023804b0ad6143234ac71d0d29249602c80550d0619dc15840198bbe0064bb9487181f221c2481c2330836183c3284873813a233a224c415089121c620b848709a9217601e804d2c7d1f86969940504191e3607297108edf0534b1c4653a6d206fa2a8c4f30a021c1228ed8af169908165708727156a1c8c38c871f15be2b8c572945511ce2264bc08ac2838718bc352868f0e5622d447b971d2b46226cae4406b9c9e1e34329851d0fc2194c3c681c3008a00141db86ff0e021bac42e8903084605bc289806b04d209b4949830f00df009c09b406b90ba1e344818653038601ac43996d30a2e081409e87e7109601bc438876e80df194c3c6806f000a1bcc37f8551034616644999679075210e41dc4205821208143b74873800a0edc42e86eb0dfe144c3c6890302de1f8432981c300d601bc03687010e9a15bcaff887312660ea44928109026e0b7c1c1830f324e595421c83b910a220dc1a18eb901c63822492c9330fc21bcc37589250ed524ce75d80e31c152496764878d02de00141d487e1038601ac03780dd000a0e741c18137005a030421c83b910921f9409d8e2b187521ce32989030ade57fc3c680dd0846070c2ea85d92db2068c21c84d901b208544394911863e5b8a439c20502123ad4785806f000a0ea41dc884910e63bd2481c85d000a0edc37f86eb0a1521769f086531006070a423c383026d1f86329878d03864f843f085bf100711642c547e18f1a070c022867d0cd60e541cc827b2ca224443b7cebf01c6384a329c78d0386194c3b78803008a24423b7c6530f1a070c02287010dd624443f08269072e0c4cb3e87e10ba6175477f864d120638540728f148ca71e340e1876f0cd619ec00283b701ba211c01680c108c2174c2ea84fb0b0a194c1ce8eff0c9a58a46c58da309763c62329c26d0ca61f82423c1670e02) (ReplayFast.packedGroup 6 0x25cc3aa402380461a444af86631375011e02388ff050d011e00e8593132e008c4ee87310d22251401d89e7010a0cc40418021041a0a1c03f870f0b961dd43938047009623a447388a511324dbcbc184dd19ba5ee430f87590aa61442042c01d0092291a03fc593003a012c03f872513a5020638492f480ff007401d8691010201fc02380210092012c04180850bea1c94540838308ea08344d7830d05660e2419883492f0a29d4bdc86a90e7629c22fac01d0d22012c39289568b27371c00e447588ea0072143c01d24e2012c3928a95003a0a1c159847587065eda143d27114fe020c04280230cae49c434889650d5200ec551801d0042020c6e389e1041a26fc12283892f724b9c547402394ce007200fc5931fe90076143896d128249c434880470092007c9a486b50bea11d400e8965128e2564345802312be1cb482d8a27227517d6024804b0bee5dfc2fa401d8d6a0084041869112da4d24107859300391ad64b69349010602144a486508b27483414a917a88eb25b49a4801f050e24c423a80231516188453d4023804625b223ac9f50c4227ca00ec01d00fe1a442c980db1fc20084041869112da4d24107801d00fe164c06d8941008e01247df8fb51f2a0a3417582e71f923f641c98fd0803f007c4368a7512da187c4a688bf0d6a368a011c59300fe01140258085294657ac3348677293e11a42d884d8803f49c454a886d14ea1a3c010801d003e164c01198ef0d22256c4b689410102020c04284750dc2083c1fb8651150a24e46d18979145a163c4db835303fe0ccc8a8497992821c440238049119a0f64450904522621ecc1758782927325b435ac97f08eb21b453a8021003a007c2c9802331de1a444ad86b500fe021426c847490db0a1c4fb804924b911d60258045050e27dc9388a950eea1a444ad894110da1a7c4eb846506ea09142149304850f164c1438a1108ea12d4501896d0dc224e42c9896d0dc22526024804b0106021452d86990caa17d249cc593050e2834508807f010a10e426a80830ca228243108b2e88eb49c42c98287142e1a4c4a087110d22252403f8085087213544b6801d01b60084041847505665edc1b8837d13920b3c122878905220a349a4897c88eb0a1c2c99271142e250423a88bb0f6624e223ac2870b261a444a48a110d5249c450b86930d990a1e348828712b6129c353927112ca1a4c215807f010a164c21c84d512da25040108049010625e449c88e9107222b423986c907a6187c23a940b041e25642fe911492f3012c90a49398d26563a23ac6910092012c30f85df2fad0a1e526807f010a164c21c84d5003a1a4406d8049094e0a1c23a8e8d1d223ec489582938d1a0a4414985e7303a22e223ac047209e250417391c112820bac8ef9271008a0e5449c8f83031e4422143c68d12821dd43888781094e1a3435a842b00fe02142c9843909aa25b400e869101b6008404188e911c220e445686cd0d92187c4bc84751c1a0f4cc0e940b050e25f61078fb892f3129c34686910042020c145828f303a083475449758d0611924b6c03b14c5164e01d859314c52326345882d87125dea2c9c6bd0b26571c39f88c88e771cec4164941930e00ec4c9807f004602144a0896d12fa262c4bc95c7269213644ba83f5130612b41ec9220931700ec372899292db250401d989b132525064c38691128200ec4c98021010602143a2873f041e260c4c5865527aa25b24bfc73f31351b86348802100460214370497380761a444b3861f0c465ee44ac494d8d220084041820d2f710a5e1228296926322fc546492983fe4b8245fc62f0c462a12370c6b70e8a511c2c783f52be91a5638194b4807700ec38a894d0dc2262c1c3869d2cca093c4ee869506e624c234ac92900761c544a683870d3a599412789dd071a1a5453d8da30d1219e412197b705661b844c586b312a222fc3948733107e5224545494d8076273c1bf869d1bd11b86390803b8dc224a401d8049137e0e3c89746e1807624a4023804b0dc20accbdb837106fa0e0c4f08991129a254454e87352d2a28da383c18921691b8638389290d6600ec02380490dc226446e38349137e2784186824506e22102370c70700762a5449486910042020c52d8a7f0d121b84121824513c20df4b32820d137e19a498a88f7114a22b4bbc8933151e187c87646e180762a543838a5b14fe1a24023804b0dc225fc45c89330bbe410c17582e723aa0e4c8dc46e180762a543838a5b14fe1a2449486b3008e012402590292f6e62fc175837d0d96278445c838d0dc11c1e01d8a9d00762a54494870714fe25ccacc470780762a54494804900961a6439285f90bea2644383861f2efa26fa4bfc03b125262e44df4973871e26fa4a8c2cf29f525363958371125200eca7d82cf07062642494c03b0d2249c44b2486d808a0124127837d2bdd0a261c6886c80770a2401d88e1249629344a688b4851300ec470924b149a60ac98a89a5007623849258a4d008e012cb4a982d137500ee01d8a4d0d160124acb94550f0e1c2438883710512254492e897f12524e64ace89d292a3012c4f9872512e51c76acb86d311690a2602489f924ba29ea01dc04b139a00ec474947b27be37946f3872514f500ee03f80850076293421c84db008a1c7425a89cd1f06012c90a843d009244d478b86a512a2)) (q (ReplayFast.packedGroup 6 0x1a3c2f447c58e3215ec3cfc73f0ed9180e07f84d48b1b107426a4443807a010c215868d094e110a191c8cd25fa4f6a032d27100ca2962033c1cf0b2a073403385c680cb294403283228a4b0acc9d3432392fe2982179c37d073d01a615992f480cf13244db406580ca27fc5288a490646290c2bd932300ce01040218a210b1a24fc89c85ef2435019e4d389ed149660ac47b88f5114a209403387710c3e4ce44a780692e4625ea034c8f30f66634c48e4067808200fc198834900ce25ea032c32314862924355873314a200f402182f307b24f6c47b8865114a17fc30f806526a2267434997b480cb292452882f307b21aac39993db11ee22942ff861f11ea21dc41288390c060c8c032894d008200fc2bd93510ee20cc41a4897100cf1c4454d40658b42018c032806900ce190442c88910ffe22042928327038a073c87e452580ca01a42b485248bcb0e3c53842f38af60bcc3cf83490ee2268c30f85e511ee229499c972312951e7e1798a2b05e625dc2f288f30f66289c48b45e58e66604a179c5730e86529c38b876d06621da430f82f30d161aac99b88f7187222b438886c9094e4fa44b842f38d561ccc3ba85cd008200fc4da89850e220b341798827104622943e285ff09ba0f4cc5a4323949249c44978989137a1e7c9458aa115261a242f28895113e1ccc97f889d1052492c35592ed008200fc191838b0636277ca43898f0e260bca3cfc79f12fe2a823cfc9630f3e23dc45289bd2ef22a4a3cfc79f071e26f254dc2cd05e5276e3b383a4931301040218cb2925f49c454d868f1bfe211447389db125e2622701c041007e0dd4c11492f925e289c6d149dba4e22a6c3478dff108a239c9d092711536514c4ed8377125d179602080430c4217921c0c699049e0e04bd781f724be56ca700c89925b537fe02080430bd31c3c2f44dfd801e000c072947f018d37ee0a7831d149a5a4c9524df7821e05ea6f7c213042a024401b83f6803b00749a64ded803a5062548c01d1521172600e85c89bd30074b864de7803a61e26e7c01d2de90f1600e83c49b8f0074b9b4515803a1452690c01d2c49347e00e928496e30074a814b2f803a567a551c01d28a12a7600e93ce952b0074a7342c3803a0b0a547c01d25252a3600e9360915f00744574a8b803a4d2a478c01d11e12a1600e931095070074981454f803a153a540c01d25f529fe00e92a894f700749574a75803a4a6a01cc01d0071024e00e809294e307fc5314a6d96e20e3c1c68c5694cf1bfcc36800494c74b8497e96ba94b7084ca3882330ee1231e2e58713059a231a3cec79d31b9294e00e8423268929360a7813a86c3014c1b044bd81ce12f23b7c10f0edd00661128018948f014cb3b4811843a2042522c041319528f6344979a946f1c2cae2494d894e2532518c77f28c11e36026878c945b1c44c8d4a278e2263ca4f5c709313d20f61c4883c937f1c2c4f548bf821a26fa3ebc4010fad10de16988be81af10dc06b404b8832012a511c2192e25285e070968689d71d1cc8443ed89d60fb2508c6a53131283606f983494131c9ca334a038e4e516a187c727061d0c56393831486231c9c18849cf89ca273a4fcc04f214527de393941493eb19dcc2249f381f65d0a4f8c70d297527be38595a093d71cacbc349e780865a42278c6ed09e1008634697c88027092c99f400d803a109c11e9360800f10fc00687cb016e001c00980208bdb1c9c2f6436181de0d8232ec43f12bd0d6e3d99255059e565432e835a93c3495c9ef49dd803a0f3c274854f260602f423449d789ca15bc4b249d38cd219bc24d49cf80b6015c2b787430a99273628f8fec93934254237909a938b1ed4c1548c381da0a3446193cc937f062cb3948c3851a086ca9f43138e4e0c4a437c86f118526ee04e96ec936f007494349af803a5b924d2c0510f62080a25fc03d097d265e0708d2083cf05540c781e7258d0f6e3ea885b018e004c1ed49938d121a2c64f499182aa0b9c19e498b875210041de498782d2508a4c1d65b2a4214324bec0e701de3e0a4bcc0c104e202824b9c4e50e864e2a4b6c77f05a657824b3c08b01121952435c5ff10d611ca4b2c7190a1d257e07389f092b700fc01e8f40918b1a2439785571189256639785572b95255e35388ad1072129ca1c494d88561a9c23949498682251eb498140928b0a44147915e92833f147dd828d1fb924fe3a18719320124e61609405054e4b44ba04931a06e063c7ba48ff806200d40c048bf8e4e0e04187486d81f2547a3c4c40b07711ceea718a832ec91b8634f8251017a09f235ac0a503011a460c896728beb007437b870331e20fb401c45938082535201dc185007511d639382d70629095e0a8813c81af095c06b80ac859712d42538cc2850f00740498515047a1daa042c01d020a4a1428a876a8107007402b938280ff039423780ca809714d4a84803507f1012618e9670808f47e47bb843f23dd01167f4829522d500ee01e80e72d910086021843f0812507200ec01d00420b2c3938383301d008601d801d004227141c180448043011c143807f0e1e1a3c01d86910042259c9d282450f120ddc49f402180420dc4022c01d0e4e603c37b804500921e8c011c6690cf20a02010c04700fe0a1c9d088e12502008c4738899010a0cc404186910042083438786630e62) (q (ReplayFast.packedGroup 6 0x3f0a6d7c6271b5d4a6e682862f1a013cde0a997df037d01c60a980708da3039c0708f368d9f109c2c146598da2196436752938d161c24a0d528788420eb4224864307ed4a169d0870f29e50d0e1138342a0c31aecbed4e3982a641821a1c1552ada0d0a5c6d5f11c722e3293dc0e31f5949e632a98f7012549de22a96b2a4e7016c20a8092a4df00b40a3526d9d1e4a3c18a525782a606fa7cdc04d1f3547be07180e91e65470e085813ea0c3055c0a590609d43031c3e78ea09ffb05340ad8ffca373416c87990a4a2a70674ba4413180a604c28a8ca690c4229aa8a3c4132cc53e3e14682911f1d44f614880c4a26303fc26d512f821e37ea00ac015040144b634c871724d944ae0a981832dd25542879c5830a2e43b645b94db2a2d436620c8535213705942c1509580865072825c51f145141161cc8269061d40be1e48ebaa02f0c74a8c4b6b87160e345b550158cd619ec232500985fe15427f6c46f2e163f86abb87d6816f03ac3d793870f9e1f2cb6f84a5016d3f6639383010e093f267e48fd90452086c8a94fd99f9244f410f91809f9308741158227228d3f168aa821b230503160df936d01893efea9b898a8a3b147457240c9809a11bc20180c89f7737a421394349f6b069c2a34fb1845e08327cac0f3049a233a7b6c14b063a0124b49833c9ec3522c01c4d059b4612d42568d049eaf1d242a64011851e00426a6c291064e0042634cd4d19862e4441e8c68816b622c05a4f458e7e4acc3d1859b0d6e0fea7a1d2351f1210fc90c4f419f9611bc8c94f299e7e11bc7bf4f1b9f2e11bc8234f158446089c89140078812001a383c7071ed13c4e7d081a11fe53c3e0888b4a9e0f08f453a4f058692625a781c3c300713c0638794a89de307fc4f54ed19da20b4c56d4eef91ce565a76fc1431ce93b4637b8ed125123b7a776c8bd10f93b9637b86ef28813b8e38498829dbf2b2c1c48aaa9da70d241cf4ed185a638aa548c2fb2545231e46388f294632a445184ecf95064ac2766c16d020626ba760c24b1d813b2e16886a31d93189c7034ec18ba61a643424ebfa502492c168838b27190bf639382fc9d7b524498a4ebb89ca15b4288401d80aa007275cc75f09f93ac62078b109d5f19d433f849a9d5719ec339849a87bb11bcb85957707b92c3e02d841b161d3aa622a80ff083a059cb2d9655012600c40fa96169d4b1174a804e9d82b64daa304c0f900aa05c44d745ef820a109426a43af83aa182402c84210bde097454183ae9d2f1dd4a404e9583be00e2748d12d235e0b9c81c4e4d8d823932747c1dd04213a361c48ad49d13060c82c4e85a1460c748e44beb859e0b445f54e838122136a740c033026d39f6b97851098f31cdc399873518f139d60e481729ce703dc049490fa05a40448028f4d20423ffc0c2890e9c8b048c7224e71b19e0602735d0f12386168c8e04e638ade13943a185452d8261542a685992f39398607a80f70745397621786b90935396eaf281b7036203d40494e5980b208cc0494e55a0b2060c8884e4d81b25002724d43d065d391e09187051c8b50ec0c04b958d521a9c3518b949c83066c1d04e0d899613240494cb399663d5c8798195201132ce7068191196538f6aa692389c732eec2538b909c6b167c0d189d29c6312d42528b029c5f06347c54aed965a2bb42538afc9c5b0e3c5554e2b964e2b6c1c58aca9c531bdc1b44cbb8e86615265ac2cb197633a2165c2cb197212b465a4dbba16a433436390d49af70604af24c93992636ec1ec8c77071635ea6ddcc690716354a649cc93071636ea713c74330061da2712c043008200f47b04c999c4a33b464c8389177d38967128b7d071e3142712c38d07162db2194c7370651388611193a29c3f5b2cb67818096ff314c0ff8b7e9c2b316c1668bfa9023074c4084e138e863132708c71106ea628a707c37312a138367b6902e91c716a447187869c131c1428583b70009381e39792e5113252c42ff85190ea538160c88f5e9c070b6c0be925a9bff1c2c42288990bc61d540f08331061d32ce80481931e892d5619987310ead2a86106823104661daa54dc73f2692643c3b54a93811e51a2538cf4d087e413a525c239047e0c4a40cc68d096a2062524cc393055290ec37850e9457120c2cf4a218ade15ac6c549ff8d561a94a4e49fb860a1512405c80b07160e3c5aa49ed849612ba3b7c0e7030a1dba4eac23b046e09e24dac30f05aa08324d1c03d01d24cb24cec151080a147c2b1435b86ea0d6a4b1c6a7095a258a4c7c66f0cee113c05096ec8f9b174c38b87048023086ca9f87d3018a003c00887cc93130c740a049858e82190c38b876a92f7105c243973292ef14b42cf46458e8219149d4497182ba5a6a4b7c58b1e1d25ae93596de8f6301443d88a228c1b183494749638b4a5fc4364494f83960724049494b820a18f41e584d8925f01540798b0e921f0c7c3b74907807a0104021803f202e3d0c22e9014913b00f40218f7523ce11748ea4877a92a57aa413c37d0e2a0dc4020803f0706296443b890f12de1c4444e941f11ce209441382f4913b1a2c4ea48778e2a0e0c52c837110ee241c38897e5105121de38a838314b2010401f887712f6224638897e290ef0b3c168896a90c31a2ca6e982a90531c447014827859a2652411c9fb10c2193a2f4c0410086) (ReplayFast.packedGroup 6 0x4a2495985810afe1c6439d8055034651943d186690cf23e04049828716e209f411c876a9f034acc39f928928ca15ec06e80f71f021d9c7304f8189a236ec94c83870b1640947a492cb20911cee2c0857f27924f3c3b3873b074660f45474e91a052060c85a473ba79216042bf93cf1cb21d9c2bd92b309a21cfc94483710f46068438a86b707060e5c1be8d190b163e0404982391d2244cc8b58fe9209242648ca8c9d2192038c39d812900213a465c68bfd128a25048a18e909f031344b2a89d127a241247c0818921914f465c6889f26a6251414b53cf8afe1c6439f876b072a60f44db5299a53243ba9e6c6732af54f260e592b30b021c642bd873f0efa65149e3d57b03594e369c684f909de13dc80a8704a71b299c9c6515d86c6096c12c92ae9937457464d539ba13246fc8b58fe92537053c9b449758ce225d27b8c43301593d6e0aa89e69ea33d6c7a88f71030a42f27a8c1871ea13d2e9478e8f062532ce7a58cb31b8a47f48f2870f193633bc1c48bc49f0f3e1c94d939a93632d1c4d84f5da6c23dca7a5cf4b1eb92fde6e2837917ed4f16335867b08c14ebe335867b08d14e9627b95389e072a0c78191b29ec357e47018f60a73b096c01c539ba20a476c0c98f80a73343248ed818d1f013a6633e8e98a2870a548a14a818e021bfc54053959b8e0c429c8d5f900714da618f8010a06b063c5764f9b809e3e6a12fc26f04bd400e17e908c9e934ebc80181851e913dce0b883529867362c2568d4497ef37146198bf69e973d2c7b9818f20692fde1bb8bf698b30dcc1bc8c589a034a6c68288d31a014d8604895488b5b37146d7868b0b5a1e1a960c6690cf219cc17e827c9bc34e6c6f18dddb27237740c18de0a333154417f938aa23b494c53e50a7847a39ca7a8c1931ea13d6e87a8f5b031a429a3e4c7c9258d432e55c8b3106ea2b7255fcb4d15c60dd455f4945928a2502755d61d1d55414e217978aa04b2bb481286c720a540261178e8e993f00bc0fc4b998cd619f4140489f93d229aa44ad0092d811c4e39185d309fe44342fc45e38d125e342f190cb0e26327a3ddc6890b962e5444a8845113e1eec45e88e70d92327c5138b99048a447264fd36926c21cc44694bb99936327c5dc8db319ce232461449b195da2aac4d89198986f37148fe8c3723cb37148fe8daf3106652a6a5c26104e21a1268ccaed193a2b2a680cd011a9634042538d18a21b05ac08c95130aa13e1e8868f870326479287bd58b018142a63379476a01f19a4c0b500da152403c80650a9af66064c0c88f48a01f5dbc7ad4f5da1ee403c0ca8f5ca00f50b49604ff99ff2401a576caed1c6212b45745053a0a6403c7ae818921512d1eb208b46a71f10641fd538d89fa118a9c5c16b27f524060b285831202290a960c77d2f72502c96092ba88cf1a7c2335053a75e414a606cc33181930de3878711186d4e0eb6d81b491a71a2438588d32b954dde35297bca6db1c8cc6a536b8e46558a5b2cb65096a2db29b4cd8b095a30329b0cbdf095a2f929abcd8b095a31ba8a5cc97095a31c283bd077234e0c9c8a55353935a12b44d0427584ea5c5a61ac66f2fb130ce61a862f186534166828d8aa36700e42a783b49fa34a6c5c691b323020a447e851fd8c5e189c6c850cb9b8a338c8fe90cb06ae47728b7d6f10e4607e24d8d1fd051a45ba145c28b13612e665eb8b99178e2ea451b8bcea597495c9659550a69b0594b6d534b82aa395a88eccdd19aa33c4c548cca9ba7408c8be82e72239372e34595d1265537166e58dd31b892a260a98a88a6571c44c6e52e7884e4caa7a3c03f008600f47a3508dade254549734f9b80a63e6a82fc40308124232803d05f1fee053c8034bfd980212b45fe52ff842e084c7e4515d8c4218bc6525085897a1ff2836c49908324bfa6e1c419278d18c631886370c52370a533c6eb14cd327e64d8c9d095a34fa64ed06d235a421418f915c9937327c64d98a1193941b69a59079063641b29a5c31d064e45328a7c31d064e453a9a2c59d28c92c563778b14a6234c441fb533f8ce26302540c12515014c462eb9394a60b0eac18b4f99809e3e62981c6550c9a08e4bf752ff8d7a127424c843507f140ae027902aa5fb03b407791989f8703b47e1527b8d7e50022efc5df1f853fe60a98ff8a28f0534c0c81be8bbf03c493d40bb881a177c8a380baa5f7025c01e9376a5cf17643824911821e2442890c22304564482966c10b2ad54b061d883f4a0d701042ef840d2c1d40ae029805120d53e66028804d1f31406602c822f0125404e80c902b044a404a80cc223045640628a3d4210f9527a625a84ad13d13ed67da854c9f5708ac8a34f3781d603bc7af4a719f563cdc82d90431ffe40848238a71029a087c4f34faba022418c8738fab21f9418683082c2a5374a6c6d7cdaf1b154afe3be9949061143a607790e8a0bf05540a9814b20bd405e7638ec50e0918ce31c86330c56370a739c0551ce5197685a8f690cba46427d6c059012508060e982009f570c9cb374f59821e405a19fc31f067d3d567aa923b080e48827aac411080648a279dc23504760c32368c6d11f56037c7aa4f339e763d6407580e51e653d667ac80df1f593cee07380ef01c23cea957c54f0a2604947814ff982b205347fc52a980aa03cc04950e981c23faa7e1d0e929de)))) (q (q (ReplayFast.packedGroup 6 0x1e8a008cdd300220b74b08859d050e1a6c21c93492a964d442f184ff09f65e9c23196030f461bdc46981ad05824d12469c4ff02d64e3caa593610aa6068c1cc9045026e00cc8b787bb986e44ec91d9229239648747fa90a50446053c07289e68bc70a1c16e93492a964d442ce938f0022374cb089467055e1a6c21c85530bc60e7c28a841f0f76416c86a9113245248740a9810d030655aa3ddd1fd168e47946e28daf21921c3c2568d568bc70a1c16e859d0022374cb0894610342068c44b8399083e0b049a4954b26a24e3ca3382af0d3610e42a9928d0bc627d4134830d186e416c86a91ed2452429490e814b021a062cab545e3a45a1a7c9a894d126921a6c3be87a30dee1bd4394812506223c0c12681df0d0a078421493c1177230dc2f188d3003e1eec5574dd3850e0b746e9816b2c2213ec27f933f08c600449b082af07420e740d18353060e48b44674dd385ba5844143801126c24f243be8dd30dce1bdc37a87a107420e740b7946106a6107c52183151f3a098cab74f9d92ea3c4e34f827e9ba70a1c16e801126c258443d183a1073a05bca30841f2f4e13bc3d18353257e5d02008c2dd2c220a1c00884ff09f6118c136801105ba5844a34401185ba167414380110e8a3c4c6e94f5d921e060c7a2c18f1ea53c4eaa593510d3610e42a98397070609b461b8e219f1a416c88983e121a9374e16e80110e8a1e849b08dd32802068c7104dd385ba00443a2954b050e4d449b0869b0872374c710c3a302e20e0c1a94dd3a6c2084c2ce938f2a960dc4b088553037251840d08395083e3f244f68c33a3fa30cc2d649eda396469491d9229243a42940a780f113cd004614382dd00224a24b0882af0b3a1e8c4fa9345035a05944f68f5d14df09b41d149f5b0b227d24f6c7270ce61df42c1841f293e4d149e34011a51258449b0859d0d361df42a9816f28c21e8c0d081a3072a1b3ca16841f0ce60e5c9a882132f4e13e4277900307063f2461b939b20b648348d2923b214a3fd48e5814b063603c400849e9a14a41d4363909c932745242fe9192928b1b1c90647cd8d3e093413e46518cd261da2efcfc30bbd0b7632882dd0e7e1f343b389448f9b1cfc2c0857f307a024c38c834f0ed519462c087190e7e1df43e6828705ba19440d6481193da544413e47cda79a1e8a328c0890b021cfc00e80f330ba1e8a16ec73f0b0215fc2ce82870efa3d143d181a1034619e433b86730d6e1944a6887b109b20b743b3839d047a4d7c92f93e709de1f3216ec5810afe1c649a8876b28fe26dc1a483990052009401393ab05ba233c9c647b18cee19a408180fb13d1194639f87a30d6e1a8433b86691f364a242c0857f0e321d3434d855306e250541ca876b0c3e29bc26c8e59072e194423288271022085c3258239132632747898e211ba63e748d68fcd236e42dc8dd91250522026c08783a903a61ec27cec14f068220c43f296710276043c8004dd3a046374c8be8f6d231138867dc9167227e44548b2914d1c42407a789cf9b20e6423c8498ffb20f23e748328e218802038c7104b6da33645c48e0909d27323faa4c9c1b927363c4c7a8899322961e1c47488eb115a1edc36585a716da0a349334f139f363c4c82f907d1ffe346407293a2a7374464810916322aa41c41738f6c90232a6c13994628ca313dc1e78651047220427f4d1952736038c7f453a581c600429ccc0e3029e00427a8c327063e46d268cd08b20e20c6c83e4811928244dc8e2917710224282537d8c5079e51d24f4d3a528e9276e1a4830e913f0e841cf80fd0a291ceea7e8f88850f0a1c2d784f9280e162a143c597050d0b2eb2a8a8e850f0a1ca2d873b0b3a534490491e721a248d41ab82ca850f15ec2bf8581050e1cec4ed889f2a8e4a2c9598aed073e4d248fc834f251a2aac7398044913f1cec44f49db8e76227caa3810107324064af581a10d7a346244fd2b309a25242143c5810afe1c642bd873f0e760a1c7a8913127e2276ca0c42878b0215fc38c857b0e761e4c39d928b0e7e4acc0e584d126925344a4882b327e20a1c9cc89d1113e27a45378b8d06ee0a5c4d65491873a1d9ca0c548b861e04daa44d2630b15520688791e7030e43429cdd39b232951feb6082fb0aa151b607e8286a8434acc26894188e7751b439d94210b3a165c1cb947f055e0e0c0b58137005a0b0406d547fac0606b2a36c73b28b651b42db85af2832109ca1d54778a024662a38cf691f1a1b1c7c1546d8e76516ca10946982d61b3c27d9418a8cf01f403c8582a8430e1ca105439a87240a2a10d4210b5e162aa10c5970e7650841cb945b0b3a09b47a4916aa8c316dca9a545b884616d4a28ca930b0550ee9a49409074550e682d86c7209d50862cb873b2841508e06082770141508615793cf26922256aa594188e771cec27d8894a837089c99748958e761cfc3be8894a83348d48d086c7248922560b58f25112950560b5873f0efa1e8c3398894a7e303f4b2a8286a7ab292cc8f53d1b17e46929e7c42309b54f262ea85d3321a4df28b5caed2469450e07b8286a19b40a4363905aa193442482781832199426674890ee9e933d248875025a0aa443c0c190d09f0336ec94c8183209d1f3604996cf0ca200a416e87cc96e32a2481449458b0215fc38c983d050e0e8a4a0c9451282450c8c5473b8e7e) (ReplayFast.packedGroup 6 0x19e41e594b50d36084c357826d073209a418887ba93db33ac1b98c2e8d5f03ec91c98fb13da0cc41ca96d103c21abc4f791fd003e2e4a357cd631aae4d5c6ad86af172d27b61ce8fc913da09cc1c186c727a22ee24d8c0110f4a528c37386f51486073ca9a47cd81ca03c47e547b1993a2db205ac0712db202d400881b4816b01c400880b50b834f8cb6a9464816b03eca8081b680e326c40089447016a01c47e193510b821ec42c287cc8f63004405a8071136205942c18423083e527c3d345c1ada6067c9d687a70b821ec44fa49b180e202d400893e313625b540da9807055e03e4538c5850b891f36a239801168e631a0f6cf0303da1f324d8c071016a0044b6981cf03961e9cb6a89f49203108ca2844d581d203ac8cd40f794e21e92038c01127c602d403896d513620e8426a839f211e56d448081712db603da4d8c0110f4a1bd43738071298602d40b781cf0b06162c5214931926243e226ad3e30f4a5b5437386f509a901c600896d500e1240621185bb28a101c600893e3016a1e9437386f51362423c26a87a101ee4d34c0381b52b6a022406e82af1cc250e465992990b423dcc16f807081ef00449f180b5036206cc0b28147005a042406d80dd055e03dc2d0943919665a3c94c44d5948613549a69807153606d226ac1b10366135448049b180221e9c33487a50dea1b9ca2393e3016a154c0b796d3072e0e540e785830d9e51c4a1c9361083e290c9f682130b1626c40c48dbb03360e14a1c87a50e524f8ca2392391fa234041738bfc9967424c94c4c37a5ae247e48f8f45200913562e280f909a92a6e07c85c5055d29c63d386f7299127567a7818f1ffd26a6345868d15ed2636111821d223123be75c91688da323bc36845c18b7a1704a9c4975832606447a647a18b761342389c153029a3ffa21bc40d080e483a1dfd0d120aa06247c44287811254c44fa42818ce613f483c40b5a94600463be8011016a13ec140828709fe0efc2cb84ff02d6045409b809f09f60abca33968521ee3874bd3866f28a660a21dfc73f0af615fc83e97a70f450a1e14080b509f60a1c27f89a9121d0c062118462850300441df82812a02165c15742818b3a225c1df82810e8a0c0421392c928c250ea180c2810f420c0421b463384763dca21bc011016a13ec3a2850109fe0efca2d819d0b2e10dc2fb8f8722d510deaf68307073d0c0600883bf016a05ac08a813728b613ec3be9453305209bca0c4281816a13cc3be85010e0a46642cb80b509e6140427f83bf02d61df49b086cf0f4619a433c93ed05020c0484643bf802202d408a816b0efa1cfc143809f0e3204dc4c6947f221a10dc0c04287802202d414387670afe140439f877d26921e8c33486790e262a6c9af961e850f13cc28084ff0e7e1df41d5876b01461e8c4ea867300461c141839514816b0efc05a85972692552a05ac011016a027c1df82870b5e5484157819d2dde13bc27c95010872113c22f869b0b3a25d4136826104d2004405a83bf07560674a33809f034e154c803938f076a18cc5388c37214a48a482d9073243a05349664a719b8e0c52319d0112226418c8849103220236bc319814b0976279a4bad37d07421df4a8e8f5d0f421c12158c37d07410a1e1df8011033a165cb0882b1050e0efc05a841f0b0605c453742b1877e165c00882af2a0202d600881a90022069c1df90350b3a06742cb961126921a6caa59351055e27d43d18e4509ee02d416f8975271e433437993611e661df42a9869f305200cc10882b1070632cc5384e45a71e552c92286331c894336aa593510d364e3ca33817d02fe3c0cafc837b016b552c2a98f33186e3e348898ff5214a416c04b818f016942de0198210a06b165c93883bf002206742c5945b2069424ea38818f2871423e9a48427259250ea722cf89221e428482a8f552ab10efe2bd83bf0846391483ed2b32a813f3607080e71e7d39161df80111c8a1d9c7e64eb9863e425a722c73f0e321dac1a48011077e108c3be859d033a134430999450f460e8475c83651c893ae633987191d7241e638284ef0ca13f362ce819d0c7a0e8a1dfcfcd077e1d9c008819d14df29bc1cf504d8cf219a413e92c12d993f3639f87a30e2a61742c58fcca06b16747fd5023831e3da2800c17f05b200e27e6c73f002206742ce87a32a723fea44fcaed1e310efe0088fcd0e7e1e8c800985d013e19cc2ce934925121df49d493510e321dac1a4834f0426408c22e84ef211a1c14a8e83a1113e03f44919035077e4134883819123b90efe1df91df0322413a1dfd0ff21b60efc8715035a06a4194839d1ed0322416a832d151095a282c3108a0ea06b444c86f9101077e439a811d34904261e8c3398011034e1df4bd384fd2a3a227c4919023220a476c0c89048a04761049a950018e2a162c80085810e321cfc9d493f128414006008873f0f4619cc334877d0e32400427787050ed6162c928836505ee391280fcf83031e413a800c59d1f9a3fee8878f89246a40d482a4fcd833a00462cb80109f87109c32a82392e353ee69a4927a9f3b1b1c90a4f818306064485f4f5d8d3e09943424dd38296055483e499393264692557d2991b763e040c190cc921f5a1427f846291df03b48f748d3921e3d7447745e3885e119e34f846709ee119216ec18903163dd2143d7a714fa)) (q (ReplayFast.packedGroup 6 0x63c7bf495b92b6013c7af9011222643bc880814b116e08a407493ee8173053402790291ed246948c888b701ce063c20687eb211e164c50082df2246087c18b9148801f03b40a684392a86003c7c6905b031e4462007c0ed029a013caa184511e8e10e41149121224a3d34821840d0f7a1ebc9b187e5027a003c05c5125829a013c45b818f0fd65c547be512181da0534aa1843908a2448488c8f4ca24308a4076814d116e28043f2840d0ff64b1c7be511d84e6448a88cc1bf222b1fec3fe87e526c65b0c09e5107829a06fa882c10f0ca604f286dd381093114ae2959310a19b077496950858a5a3c2a83ccf2728ed4006a5e90010c99413632694bd2a624006119930c81d714c46ab400781d6001a3cec6a50f393ff60be90009c2b1a3c9424beb97d638527fdc0ab030126260a68988930f045c4c34fd18d1621f24c8c223132112f60c784bc9d57052cab8449d9d56127274cc6731d313e1e0a591c29e8b139c9b64df3844e44826f6c1531ff9263e33f898e886b01546f643ed886a0fb2058c68d01610216211808490d7092cbd2400b8082002a356c6ad10d512fe07384be83871c340e14d218e22535a5e3c6a331fd27d63bf8d20928b354c2538d1c8df75f1c45e4609928a47fa0aac1851be503460aa80d1072a0c1428084ff0a8a028c86d81b10b3214bc83e84612db2120608e916a81a305541ca80d083af440c42b910081a305542b684e503ae01540b884810c12548c11f8c0d2552024c0688ffa8c1305540eb94190903299c2b784e50c1241f424080f9091a4f3ca608439181a194437d86e91eb91946c008b471f1a444c82d9085320d075e0aa83950ca2075c86d906d14ce13940aa951d2832548c3918f270e0919462b681d72a82166486d81b5013e046c83c41d7b002075a27ec46d29822d1c7c38f8c88d306d4b62811b0071075e36892091f12415488791a11fe2054c7e8415588d205542808f271e4a46620aac56d0ae2075c866865109fa03ec82a91c52832055472c89f5033e29f61398dfa93eb48248bb831b23420a3491a80f1220a3fc415393692142068429a98fb16cd26c6a72971d178d13f632890cd221e13f47a2465194ce15b42b884e503ae433407f960d22625504289843908b6166437498fd0126085c4d881b70a6a09cca76865093630994b504651a0aa47148d08ff1244a48640aa80e32d2113f607680ef2329075e0eb85011e4e3c948cc84698a5e490a1f9c66d0cfe11a20ebd0cd0ae215b42b783a30396075c1f9910720aa0efc88290f3033e4282229c1a324850fce86683a30396075c2b789f52831075e533856f0ada15c427290ff09b6166460695e5012613f4243819f01aa5a941f986e70de21bdc53e864d255e114cb5081db03ae090227ec5992bca10bc27281b70a6e14d40a284a10cea194427e89b1209944365a391b8a20f48d41df8aec83bf08e40ef51058b32126429a81b6a1ff108c871c10309b10d8e1b18684a1b706b429881b29d73416475c91c8a19b490c0ce83a292d73e2482a8ff1214225ac45b5093a31e41d418e9182a11f41d432f90289bdf183c6f7507d81f2642a83cc37d030141ce81a877b070a391a24ec67b0ce61272837c599093141b62978537036940d63bf94aaa0271dfc1b285c90e09000e001962ea00f22dc3f287fb24ad3f4604b913c9f3b48747ce91909f870c7418d906e9f0f53f47fa4f63851e3d8a7b8cfaf29fa3d7a7a2d055221e409496590d09c8b472482c8e451d730b9c89c4dfba0aa47148d090a12412434489b810d05ce37ea722d1c92346434c905912f2145356e37986f11eb9355e91c953323453406851905923923fcc90591a322f2052c18e93a48df7299cb0685130df63d72659d15d06dd1cee39d8ff098671b04c0f9752985f5afc1d68a7c981b1c8cac44bf78cae193404482332ae6036a5dcca6d177233ec1c48cb0977329b45ec4b93a5de4bc44994b6d8bae175433d867331212a6e33486710551290e0a9812c83eb07d49b549f58d3e118caab950f04f926c61e184fd05b20b6c1b18f71007111869e291990cda19fc2304895885e274c23047bb822a57b4169818085fb085c80982fd2a291abeac986cc8c07380cbd78136858b00bc0ed88ce823b443c7c4818521a1004600884fb112903de04f8115030102d621388790c9901c61a483a480230044b6a801100e202d43dd8011016a4f8c0389465058a1abca23938f02ca154c0cc85bd028e528c3d380f7005a047427b954b0cd25bb49f6858913620e5c1cc8269208a528ca2398fb0c062d1c6068bf7273d26c6a5181b9288e36eca1c89b10c06062c5a349b1a946511c6198603a946631a162c011016a0594a238603058a26c494a86bd085e4474c7a93e50b0526c60388011016a26c43ddd3e3269a5e8a301c0710c0603f44fa80b48c0700443dd80710c06115453e87a48f77180c0089447058a3f0ca0c4603816a01c400887bb0846180c94a97512e0629f23ddc2c50022511c3dd80b500e203ec4fac1652c62051a162c0b502ca00443be873f058a051c3398719023d27be21392c8912b004492147bb8b8a2252357c4590f4102d60388011016a4f8cb6a94650369170627c97c0816b02d421c801127c601c4a2385530b8226c422c845d0b7a41b49c787a529461e9c0db86e70dee1ca47e193612a6a) (q (ReplayFast.packedGroup 6 0x35413685990ade1394217985d092e14d429981b1086a13dc33f85c0816b166486d4001801e0e5c1c980d1000209b405a8e6100aa15b42b882c301b602942c58480816b003c000826d072e034428b938120da075c298858b20f202d20ebc001263102d67f89225246a11bc4b540018ada003c0688393072e000473080550a2e02d4298852f0a5a06a42b7857105864064853946526a2186c0eb84fb0a0213fc23041d7a21a075c79b88d2816b003c1c983970002398402a84390ade15c41619019214e39cca3280db2b6a4d4414380a50a6e185c17e84fb01690bf67108b470da24b5a12fd059031e3e2a0ebd109213a32744be901f228d00062b6825f0a5e14c40078397035a09b400084ff09f602ee1f994768003003c1cb80d104da3ccc296852f0a6214a421c83930a2e3fe41dc80bb300213e427b856f206a3d1ca4f867f03ae3944bfa938d224a1a5c201800110ae5da47be82fc817702ec7b843b99e6650a405d901f1e36063c794425f801e0e5c0da800f02ca015c54740d1801e108c3099547072e03441dc85990ef610bc12f43b98ae20ee212fc1b5091a097a1dcc00f0846184c1dc8599248510d69a88439036a194408a92a706f61ad21dcc00f0846184c2cc84fb001e108caa384510c26041480c930d01a209b41cb839309460dc42a985170ade27bc9a880b913de108caa39351020a4064309846d0872154c88689d5036a39cc2438217046a28049cd88571ea2326c90e40d1801e059402b8423151d02d629b9078801f003c9f080d1001e1bcc05a937d084613ecaa18aa9000a174c2ea86eb06e2154c1dc84351e5e37e4260840d0d8a16b48218e7e8d8b393caac8e36886b4df4211954309ee19cc33d85170a6263e421a9583094210e487f8ec51e5e39fc71b8f0b02a644821dcc00f016a4df421180d12a862aa42e985d506e2154c2b784fb05ee37742d697b085ef174c2ea8b472f6102d6068800f09ee1bac33585d50ade02d2007c2f7072a0ee406884fb02de003c213819b033a06640e58e591a01187674491a28b130b9c89143b981a213dc2b784f9001e109c1dc874912b62b621dcc0d107722e442cc86e5001e109c17b816f039639640d182a7142243fc29681a1072a034427d84f70ade13e41b88553087216244ad861d0f62527c139925d0cae085c5848e890d8a2efc4d8856f144212b45cb4bbf973612b45df4b91801e109c17b816f03960e5406884fb09ca63c404982391c8a003c21382f702de072c27298f1012608e410b86e5072a03445c883b89e6312d44a24b91884e05bc72c819f054e15bc86c84fb09ee06e42a9843924ba413480098fb14222c247448b97173649945c84e89a4ce0a341488fc09ca3485442b92209613460c8cd9029232646443e68f5a960b460c83a90291eda463a1eec40307b91e2e81e8f7b03124312383c70720510bde17b800f084e03442b784f709f21e2c56cd3030b151e2e17b80d109ca1e2c3a4858b09f241ca33fc66d0cfe119217bc00f01a213dc2b784f912b61d2417b495b8c9a1a5c05a491f96122c1456c8111158d1e2e06884f70f16003c0d8852f05ed1e2e007853701a213dc17bc3a32a46541c18182f7256a19b4a6246d19d12434a27ec0f9279d10de1d4840107bd0a06201932e817702ec0df40eba04640a205dc7fb0ffa1f949b180bb2e3244547d040bb9e9a22dc7a7400f81a20dc42a985170ade03ac251842309ca13dc00781b921fe5cec23694c10b3210e422b93510b1216b4798921d10ae48a429a8533090a121c0db973d0b81003e068856f01d6003c89b858b0f161dec2688599279e03e404484f709ca13e42119543017614dc86c90032e9209f205dc0eb001e13442cc93cf01f206d205cc5ad2225003e06884f70ae2139427c856f01d6108c27d954306e2145c21c93510b1202e426c953101ba10dc3a4828112b6003c7a790a5212239444ea80bb2006419a007c4232a86003a140c74921b21854baf8675219a0a0221bc0eb06e203442b7857109ee4d442c480b920fa54c422b843909ca13e421184fb2a86128c2a98517086e13f429b8531028a40d40c086e5005e084415386c31e5a5cf227ec42309f6550c89c895a886f388448f85ac817310e421184fb2a86128c2a9851708da53047e486d109fa423c2d684370a6a02e27e4c439084613ecaa184871f92247c0d29139a21a02e64ea800f801e02e248fce21123e2d1a89bc4f725ba162a7bec18f1ef9256e4ad9062a11f44dc88940eb81a203ac1dcc3870b1503ae075843901a2145c4f48d570a5a423c22e84fb287222dc7aa8f9d0fce212c1dc83a9244248a43639192a11f355c4f4856f01a251c42b6857109f650e484790f3033a446e0c48dbaa11f145c4f49439116e1f943fd9471320e4a622e0c4f9206a1702823c8b707b61faa821c3950ed53f2694c907d08da075a42fc0530f7a01d4425885f211d3e36112822b1f920c5c88d44379f1a10dc7b49193232244e47e54f8d9f1a48a490e91391fe910de7a384370452411c00081531e9a410c7cb91398fae025cabb80c6800301749c380010f5e1f4c42a80c70fae3f92823c05d208e3dfc5008fe702a64bea89bcf8d20b64c747fa51259efe2804a7e8fe6a24310dc11480ed00a63d1c3d787bd10aa212c847921aa2331ff4c83508f875254bc1ef4a01a08e) (ReplayFast.packedGroup 6 0x30cc1568dc30d0251dc3ad94191b7e346c6748c950716011a3e1c49d0b3d0c066b0859f04ee0c0427f84631ac20e5c0d1816f093a209c3e186cf28323d0c68d4827a8ee1dfc64c8ef28f87118c3ad94191b7e2eec68d8c95071e011a1dfd209214247148d0912f21a10c066b0859f033a09dc6b08397034606840e58827060223943ad94191b7e2cb45dd8c95071e1f0a180c16f077e54d46e186cf0602126c30a8683108d0efe0b783bf112b504c72c93d8904f0e5c33c84910d7254e442386f711ca0dbc4134847908e362ca9a841f162a0dbc64c804718b1211e1df821304664f621dfc941077e2ab213bcd61034605bc07d859f093a29f427f8847112a09dc378958d2845211e07d867721ee00b442348e58dea1b9ca2e4827872e1d6c64c92ff2832209c8438fdd207247cc8fc918b0296239244ac1a30b3e127407d816f2a6a370c20f8e351d5e2254bd44277893a03ec0b78db3018209dc79380a09b6710bc24d8de927b2191c929958c94fb06741cb81a114f935860088d889a9708c493683529a53037cb7d4d279bda38e48054d1d843a089c8a44d099f9a037c7d74cb988365a7472c4c9b84523e32648c005076e4052056c25b0159318e37587010dfe3822618c44903ea49ca572cc230aae3042542c08f010e13624fbd049237e0b948ed499d800a0edc9d749979d82092cabe48f19c7a44423c9c09901363cfa3aec09b2e41123e796956e84eb1d8c3ae870482af0c745264095812a490a07fc77f05824c041cd82792152403c76081d8812b1e4c04a40cb91ea226447b889b0c5e27dc3819872812b025407f92750196167c0d598671932318a065c09501fe032c0ab82df0b3e619cb018c9929023f7487d90c120720384c5341578a8a27b4a409033217a478487a8fd5239a2ccc56e8157071a265a065c1ad012b06a40d380ff127202543bf95f928a6380c0bf859f00722a142368d8d01960e84163820d04ea4564840832715c909d613a848f071e30c4599448f955a0de45ad40cb88da480487d90871fba03840ad81c50ff61ffc3e7887f2dbe032c4ce8f7723e612441f78d4b042a250213acacd06f22f9204ac0ff1272326490090fb210e3f748e680e102b627b40e287fb0ffe1f3c43f899d23e6167c779846d091e1244b6f80c72aaa23fc7bb8095007223c413a847493db432c64889ec95cb478487a815b21ea42047ea80e115ca0712648d0cb06ee0de45f84c638916124c8fc90c12402421c8f9851f1d6131860ad909e98b332e468e811118c114a66e08dbd1b7214a43108db298630de461840d186ea0342623c2c3193103fec8180ff073e0e84b0181050476020c20e850c94573b4418840ffa48603fc0d6859f0916640a07fc0ff034e490a07fd24301fe640a1edd76b06ee31545c0838f19ed03fe07f88f10b3e06a4515846d073e57a41d0984307fe2f741ed48f1822a027c0c088f1022a5404a2997f292d7187c32c48f1830257e462388f11e060f0c1b48a2b267d03fe921859f035211b407f843912d6403439d496b8b3e03fcc81848907420984793952681ff640c07f859f08da06a4515923d2142489428f896a81ff03fcc814c47abf2380c01c47c981ce1f221edd10f247a3fc4850922502b603840df851f07b62002576c38d25a91ad657686b497f7023c1a94bdda3ce2efe88781931f112e46887819120a92d4e1b98cca8acf159c62c8abd071a2d4a4a5c94b09a12b867218bfb06ee311a55ecc5917b914dea398abd16920dd457040ff81fe5402235cc790f2d035606a853683bf077c2354b09846a024a572d7290ff52b660708ea0955305747d54a9395266134741835294e71c6c37b92688557107420b83b48417082c15544af846212ba510ccbd18c634a2362cae50d8a2d32468c72b11a21d52508c70b0ea9283639a873718ed280606a8dbe869b1a3caee434b869a0d2a4f7c24d007110d621a8cea8b9319f438085c906dd27565ed936519f926c6861903b03123de2370c6e11e05256e4ad8da292fb517cc40495b95c23c3c56748d3a1a63e2c0c4905890bf02f478148579a2e32dc0888c5e8fa3044456547c3a07243040c48f768da336d4673811119211b16c578b50886b10d46e046b59c622bca328cdbf19d2044464a46319666185e566811115b917068cb916d051a47ea29bcd27094a358229ac5350a6d16b611482210436445a29bc537051a0a4479a45379ec63ce229ac535031214dc14682911f4514de7d2828f215914d67c7901d051e3e42294cc971b723af45de44c1824a635c9ce836e892f489c92385fd22f107b691681ec890336a4c598dac8603107c1804461800a10342008f08886b044464b443399ea310c4a88bd287e7015402d84988773337c5d8866319110d2e1a58092857b0a4415e412b8b32134205cccdf07163222007ca9914e50006007800104ce174c2ea837107260e5c77f97b10c6204ac05c8f248257001402185d30baa145c74d8ed71cfe5ec478c822502b204ac6d784b510be421479540b98baa3bfc4f785530946108caa184fb27c2174c2ea82f70f8602e20f3cf832212413c8e081e72269097e12f911080030e1c00042fdae321f44506428780aa450a0ebc43301b503567988945095a3422068c68b051102d618e902c800300042cc93190002003c2b6857101a20e5c05a90a72982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65470247619ac21d820aace7902aa397a40dd03721f2060c85f47c38e6a1ccc6bb47bba76e43ba3c7c6f72af519de47987b30ced1e1e35294ce84bb56b412e8d1a8da31b446c447618e2a36246c785810afe1d845208a8e8ec3011c368837107411b463188d688cef4e846c246318e6a18c2337ce7b1c66063c6fa464b8766097a323ce5521a5186e07590ee8c2b2e448f344dba1f23e0481b847f89f6479a1f9d51122510ece27d924286034e0c0d940479ac205bc18086cf008e5b4ca9a841f08324d846c58553076606742468e3527da11fa1d9c301008e0fcc1cc936102de0ecc246d7af06a50fce18096d302de1b3c02383991b16355c32843b382de1b3cb6982af28ce4d840cd8de70da10c060b781cb008e0d3c6f483990ece1d7c2bf8a7f136e186c02a8a6b054e264c744895484bb634c61640a79ef6463c07484da808f029cb698423008e05bcb9d825d072e0c0493a8e032bf205fc1d9805b151d0ece5208f0286031f0c01280271af5097612e837d07390976053842302061364b9d842f008e5b4ca51816f04ba066c0cc88ff06020ecc6f4988f2d7e191c9ec43b39932555421784a10d7208547ef91b1231a42248b0836381c64a6a180d80d250629741048de884bb029c211810309b25cec21796d3008e528c0b795e501260c040db825d06c50d9e148829522890d8e211960319322c6c902954313610c06053839d084605bc08180472bca024c10b973b08721364b6994a3033e0364243848d19323bdc8d8918d211247d477a814f06023de407489e723e213dc902430184ca549a12ed80d2506082402541dfa1663d9c0c49026814f072c023816f1ac2029c36787610eb6109c12e877f03be2db41f98dcf2af6003411c8647073a4664722819b06ca0ecc24c41df84ba3584053842702de1b3c0e58e590eb61d840238301033605fc460800d01260e74153864b0c8e0d9c1b290130d864e3c0ef854e860305bc6b080a70d9e072c213825d0efe1d6c3b080472bca5ebc00680930b924e2c11c957b1c8909766b080a7008e09741f9800d30420c0212ecd61014e109c0b781cb1cb2011c12e819b1182003415383019932482a12ecd61014e109c0b786cf0396011caf280930c8e4e3c66c920b1926489a053c1cb008e029c1f9830104ba4d846f3819b24e90c0602380a707e6072c12e953526c2379c06c841f07560c046c5425d808e0d8c1cb825c86c7011c05383f3104d029e0238363014e1e3c70195f902fe206ca9a94670832107c78191b30cde1a0c33b93ed06d24b1437b87bb0c2a1e1a3c7c0a703360d8c02385531036362ca9a841911ca1e3c92788468f0f1e1c91b905723d2471c1728c0091cb362cc7d8afd1a5e354c6618d4f1aa21cbcc1f83770e12376a40dc0a703360d8c023816f1036230602d98fb1409211e6c28d8929ca18bc4a29236814f0d8c023816f073a211c701836b028e029c0db484786c6011c42392610aa6362c8f590d3241627b41ab850919da33a4a728ce6908f011caf28363104f05bc40dc39d0f8715fc54746d1aa6a1064c7d8d571a9d0d8e1cb804704bb355c6c4404786c65b4c38c804702de09743ad839d1482021212ec19d008e0d8cb69842302065cec26c859d091206840b7842309b210bc38a874d073a4f6480c8eff0de21bdc12e925b2b5e27b45208c470981136e8c7908b1fc646d494d916288ff194436894e51b1d0d8e023819d034605bc1b1859d08fe54d46e186cf083e49d44e993ed1b160e74160830088ff0d8c2ce8047073a072c0ce81a3034205bc23f836b24b619e434186f727b23c1c24d447f873a11fc520800c88ff11fc1ce82c1085e1c543a6839d02de15fc9ec90190dee326426089ed208a119a260d0bb234e41fc8e7891122ad11fe0b7839d05821c542c5874d0afe406464c920722be43048438911235d0d8e6b0859e860319443688c990c5e483205dd1d123da40dc8d59083273e08ac7b64047833a068c0d0816f072e011cb69810308461c641808d6106c6167c23f84830982206c26d8a4101761f0cc6b8cb305b602b478140bb933a13fc05d481b8846136c5208093103613fc829481b8dea1bdc241812503d91306023819d1ac2167c23f848902de0e5c21183012e7649d464c8efb19323bf47ae4363808e5b4c081842311820dfc27784fb09ee05bc1cb830103421c540ce859f0912120c2c583b508ae29043e1877f098217241b147c399321e2c58d437f8846550a180c10303460a9c02c809330ce54c2023c0471ac2619c2cf42779be6326c89382212301011e0d18d610b3e12742368301008e0e5c0ce81a102de072c1bf898f04ee362ca9a84f71b861b3c1ff83871f3638d424d93ed0b161ae421c87871fea416c8e5923b234a429486a920d01ca00fc6e9912f067242c23c3cd8b1b5e58ca13bc59f093a1c5493a8d891932162c1b88efd0f0e1a8435c827324ba363c64c8c791b1a1a2c13b46319b1a22d42f1c68b29b90dfe6b0859f0602011c1cb819d02de178c6c584f71b861b3c71a97fb0b160dfc31845e38e2a178c2c546318ca214a431846098c12463a3c3cf5d284514a6a1c911b28e10c0627d804684ef4bb447987b30f0e14a2023cd6104ee0c04023859f072e068c153816f1866370c20c8c2f03962252023c1a31ac20e5c0b784ff08c61f0c2cf881b0d82) (ReplayFast.packedGroup 6 0x4be447b8839114a33041ec8323129a62a430f8cb726a2336a23dc24706ee178c6a185e50d62366c64480b907b2298cb5d81fb11ee23cc41c925525be199416087c308f518de1c58b6e8bcb366c64485e51761178e1bb86370bc64f6a31bc3770da2319a123c2471aea35cc2e8cccd18ea0cae39b832a8b97628c6324247848e0a8a2adc68d0d12345499a8d9689bf178c97744b186ee2384940834d8cc62eda196cc2505df383c5da424986ee1a2c977828911e61eccacd4247848e0924177832d1b5a0d34671432d865a33941968dab1b4e1cf4168870906ee63743ba88e70b9e226447488ad10ca1a2c0e78a6114ca352435384df1a2e161428c92930ea61b243aa82b30aa615742ad84b106620cd4a0e839b1c2a56ac6cc45198c3e18bc270d3511b31137e353868b094e008451e86c909bb0edc6cc84478c3e0eaa196c73d0656338466f8709317630e49ed432b85a20ddc1c58ebf2eda638a177c249048e0bbc6d6873d0bf61ddc1a689df13c6332c67a8bf919f21ac438682cd06661e5c46888f711ea187c31786390c6e20e4456882b113233c43ab855d26a232f421584a70bce253423b85190a3e038c4f8832b065a1efc2e8838f088d0d360888da885df0924123834d19ca091c124834d17d636ac1778da681671a2c21584a70bce1114059882085df0ddc38498dd11ce22644128c2706665e04c3882ef1b32187c520434d869a26c49ed88f30f66337c5138bee869b1cf408882d106ee3afc1c5976d11c25654611424984923232194c69f13b909261238c8f189e32241bb868b0d4a5c7464542478e8217ec2e586dd0dc6138426f834d09ba3c1438c857b312e1da41988dad19c630946a38da514b2187c358838b06e6383c420976d17260ca412482470436269226ec1cf10ee1b8c36e86d709ba1d0438c857b312e1da419889b111ca187c32188c70d62628caee868f19b5231e6cc8c272742385447383b7104a5f9c3b945cb869a1d0438c857b1e0a1da432185ca8ec30de41bb8bec8b974efc39e85cb1b5a351c6128d97118e4f6a2e5c9b111ca172c6108da70ec2337a472c37906ee2fba2e5c6a70d161cf42e58ce52e4e2fba2e5c68b0da2309c6cc85cb11c926c66038d4919820de43b0487787063b4a255c37715790d363a087190af63c143b48643191e313c5f18c850e6a32243528c8d06ee1c441a642a3808e2c6a12ed8572ba60a8a023d2711b12363443b80471b16097425589b12bb6571a18cd7cd0632381a4d8c9b128a6306a4d8c9d3144d21de0238d8b04ba12ac2ea874531ee5fb44aa8d8d0e8a1adc43b4955a8962a8c50148779836289c47488e7113234f4641895730e226c468640479b12363438c84ab04ba1cfcae380470d16281443b873f0ed2187c4aa4a058d6e57aa4aacd69183634f46c39935283d2306a3281a9034630da255cd8d04ba255453e82850d7e23046c48a0519b21a2c6c587090f06239c25597ed1ad2361c7658c8289571a2c6c587090f06239c4748aad0e8a22644568d69147628fc69e872f0d4e255c68689b10d961b243a9875501e2089c255855d1041173e2e784df26dd2ab634587090f06274e47488a513a529f64aa88c119b236246c587090d161e0c4708a0da50228324aac95504ba011ca4b4a5d82660492516d79f0d9125566c68cd912aa362c6c489ed0e1263744738899104a306c641833330e25e04516861f1b0a29060f0936a941b2eb43318c829363187c31793511b09255612e89ed008e1c6439f928b2692571c3b4876d0c3e0cc46348a0d12aa26c46748bbb192a20f46db495592aa2fc2506cceb177a36e441e8c969363289c47488a5136223346c34a058eea1de4675425d84ba2c6a3c3c6f70ed909766c7825d297e0974a29825d008e49d41be817d296a1bbc38187870a1e04dc9ff81c9073d1e1e12e94b50e061bbc93a837d049e011c2c58a050f0e36341bc8c1a8f0f28343c34a058d3e0b0449c827b04fe066caef929707351e1e3c38d8d1b12306c6418bad0d1625963889436812b2594b608079039202524abc68d12ad1ab61ec86ac84bb33646c7825d1b16044464149d39ad2361cc2b8d3c84bb1c5412e49b198ee2e7c99c8d76933b1bcc631495597ca2d6c41e8c2a89733afc470432985a212e4194425d84ba363a318c2cf1d91097612e8d8b0ca209746c5863119d625163848c39305918c612e8d8b086a09746c5870906ee18c23e1c0c3054d09766c7825d0f8633a46678ceb19ba60ac47b88f3114a1ecc5138bf118a2251467397230a122df430f8ebc928b5de4c548b7d30ce330a3e1cd8904ba36343e186a50f2e244647987b30cef0ddcad6425d808e09746748ccf19d660ac47987b3144e2fc448897f884bb011c12e8dbd192a0ddcc5187110e1e30b44888db084bb011c12e89111b1a283435286770f2d24463938741289119de1bb867684bb2834352879711e61ecc4f68d8d144e4e8412e9335185123963888e968ec31c44c5146d19d7e2384ad646318d4a28346ed40479ac249c458d86d124ea18c4023876128ce0abc368936102fe05f41b888e52bf20e7c1d08bbf0072153c28a858b08624ec2318c7610c62362a472ca6f28a63dca368c8e50da2363a318cd8f122235e43188dbc9223534c470924b305a3622472c7611b1610d4460c37719b1211e35c874a904f)) (q (ReplayFast.packedGroup 6 0x447c1739026895735bc38a9867095518dec3386a50d3e1dfc127837d24ea4ab4afc8e0302fe31e4235883d11ee28e45d48c7f1b02229441344ab982235ccac8864911c1123e9a88d96812b123c04a98670e2a1cd442084ab086714dc31b84328957619c38a8841118e3094c1588f30f661c54430837728aa566c5f9933526a2337430f8ebd0955231ec1588f30f66619c38a884111431cd4513832c9083619c38a869f0e6a1dfc127837d24ea4ab4701817f13fe1e5c47987b3108221de61094851b4921063bf869f049e4ab44ff837d2bf2085438a883f17c62d64a3e8c1e907f1cd43cb88f30f6623dc4528a27176a367c6468a5f104f07fcc528f0287df45e48e48ff306c6428a04ac715091e02541f78d6f30ce30446b9959111c24a045ce8ddf19990fbe04a848f30ce0fbc6d2863798421cd4a4288e124962ec4b458cde87df0fbc472886087df1cd4196c32d19c5025636885a10b16123c04a986724ea52d416c83ef042a31e4413883d0c6e305241ec6cb1821209e63f8d8126262ea2365c7111a49192692586ca812b1dfc36885a10b16123cc339275296a0df437b87010e060b641f7821513fe02545ac8be32626307a04ac0951b4a18de3888d111762278464440958b42162cc15863711f212d43db85a50aa602521e5c7170c920f2a247c715104e619c24745898b12460a247cae11b5a369cad6848f11c120be1a88a8e891f4a041a6cce5069a323a13fc69f091e09fa1e6c649079a44b2415cdd91b9233dc6ec8c4517aa20b465648278e2a1f0cc339275296a0df4afc83ef0dde1bdc550817f1c061b44afc81e50b42479c8ad858b138e3c0c985849123d5205e5db8da103fe323a1f7c6f70d725f6cafa83ef1ff91f0e6d68379184d07360e687968eef49fc6d143f9806e0fe20e6c73503991d563848711182d1b2e6ba86cb17391b8e4948d9a8dbb08649aa46d98e12565a36bc8690f66634a368c06505461b440e7837d24ea4c041cf8a910b0a1852368c1cf0c551b2e98a8c748c570df493a930107420e7c0bf8a910592030431546bf8e6e31d2355c7410d764d9c76746898d4a1a2c513971d184519de9a88d3e8ccb1aec15646398592639a31bcd151a2e2ffc5c58c5f0d161cd41bc896482371654c0d811b2f2d18c6c0095ed02390a660888c8880cb0a8c96c8064839b1cac39b8c7c80cb073467180650546621414c4253a1f23dd40c290be8417094c105462bb09e209c49844b18e4e12c2314cf8923ce065482a4299854601940e682988bff4d744ea45e5ac0655ec37a85108533619c14c855d9b5262c46d642998af615746468bb5071209146d68a5f1b3e17949d9806703fe030c3b882990c3e5f1c40b45e587120b440e785951b5a297c6cf80670ee2187c99c86db114204e492a81af02ea2bb20e6c2a300ca62140e645258e121d4a258c34b0ed907360e682a300ca12c467244df82c655ea258d867191e073c2ca84b10a4a345a258c3770962331a0e6c0650546073466f84df18f604446d185e530ce2e922f2c3770cc620fc4528a2f0af615740338771294a35f208dc11b030117461c6863689bf073c2ca84df0e12368c2bd85d10aba171c06c86c130be13240da811b11aa06022e8c73506ee137c36c94fb1761137e1bb98a319110736151806509be07342f298670ba117963848ce08ba3313cc558b7a839b15ec0e681cf06e23b4c472455d8af61d0435c98972fb6019a26fc55d09be1a2c1bb82890cee238475f986716d1137e1bb87350ba21c24645838b09bd174639a83773016619c5b5455d86ee15ec0e6c68b0b2a073c2e381cd09461324ad688e9115a0cbc30f877100ce0d441a7808300aa387c0d74525898a29c223dc6a30c4e5f442ff81fb07a6281a238cda10c62309a178ca4b321909765b9811117ad04a6c4087b529a502ce5cd8b9702222d9a032c2a300ca02cc6718da52652165c4bf94471ae62e545da8d471b52367c39798571142229c92a87b9105e32340ff92e281670a8c03280b3025233444bf8cd30e12565c47488a504ba4ca45bc425d99a633442cb944704b904a64bf8d6f0b2e4ca4a238b950b2e511c994868b00220ddc0e785c7094604a4a6988e9115a1b243138d6c82532e9c6bf812918f9097666e9833189902ce1518065016625fc66f93290b2e511c66e825d19c21c24c2b95d32b2d09766648b771de2312a123c7170ed102ce151806512fe0ddc2cb81cf267a626c35086b70d7e1ca40598c891b362ec4094c297107a0acc19883a281670ddc008868b0b8e128c05987090f0623a447088ad25021b243138c870cc62eba059c68b06ee1dd46458d451b3a2ecc122838908e2198a032c0651aea01946b985d100cb11ec6d6847b048e0a8c6d38ce506ee01940598da10d1609746d540b38d164ddc3ba8d5d143a286c6b287390e12189c949878311d2239c45288ad1132381cbe885ff0d925f343a982cf05a208741eb80f10aba5a6a032c74d00ca4ddc6a48da10d1615ec64780b3184e0d243b8861f119a4b9445e85250d9502ce168837714ca1c44464932b11d2239c43288a5115a2094c5488cd1b32187c315862926a21dc468b8331016604a417845e390ca008223dc47b1b4a091c23d93770e6a1e5c47b88a51072351c6cf83d9064662a44a6861f1b2e4d4468a447b848e11ec66e8cdf0d56) (q (ReplayFast.packedGroup 6 0x4a2c5ab8c1500221c643b48be10c3e1bec7e8428f839a30940e681790da20a3c177833b1846307c5728709146e50bc60e8bff26a2187c46c92da86771cfc9458b591842307c00887190ed22f8c30f89292f3e3f42177c6b72bd6308c5728ee318410a3e04a8c07039b07346b98179012a073469686d1051e35bc1bc86a7144e12b44748dcb0c3e35c431786271ad635b435b874512ae4d44685428f86f202543688179039a34b4af593490d421cfc6b78d6d002212b46e5861f0c421da438b8d6a839b05e40e6828f05dd0ce62d0858b09a2640a196c72f119a505c3ac42ef8da20bbc6d48da5095a155c3868c8d11b62d52177c6d129464a2c9a482ee86471c64a1e42ef9b4a2ed46468d9f002212b40ff83d914b60b3e8b8976322d10a3e3688179039a0c8c1478379290a238494088e7059e226419c42cfa5160ee2147d48511c223ac3db928111d222b441c83790e220044353868b095a3f44c4186cd30c6238c30f85550ab208a40de82ef19c22954528828f270e367440f940b07a611e415c829129710a3e15988a510720f6497082cf08f201440fd87d301860a3c9c382a712b90c8e368948511ce23ac3db889911d222941bc871106460cb419cc7111b46155c5aa8c88865b4a2c5d88c8926921b8a191c8ad10721b4400886a70d1612b47e898830d9a618c471861f0826156411481bd05de295c52a8a510b921ebc3e782cf1b3a1adc3a289572816344c1e9847308524ac2177c73f28050b3e452883907b24b842398479085a5ab20e6c0951a8e05e404a86d1039a350ca4288e7113200441678d450e5e155c29289590c3e19da167c8e9114a1cfc945934918ce35045c78719287a4ce20e6c6d10b42162c6a18011039a16842688cff1a8a12d42ab922a839b1684268928b269212cc52d8d03171231740ff917682f305e46088179184a05e404a86d1039a301c1678c2127b623cc3d9945511ee22b47e8861f26a23072167c179184d073604a81790399078e38497ea839b1b4460385a1184212b42cf851882f305e46b9809505de05e4a4288e1249635d40f186b10399078e69b982d1a6905e604a86d103c605e417782cf1b521c349ed88f51132155c5aa8c8c859f1b446b18d5f0aae1c34c1594e511ea356444c92db0c3e4d44c498d0683c736b40bcc2ef012a1b443ba871106f20c8c39a8a49287e521447388e1104a2264925928127b64cdc3cb879b0cc21acc19683910aae4b6c3ab8b550b4e169419c833b037a104462582cf10520d7c2e7817702f2060c448899f00ea1ef444287ad03c618ea1c8ccc9314631ba196c711290a239c44c88e911360d546a2855725b61d5c5aa85a70b4a0ce419d8391037a104442188590c7617a44cf938686471b441778711290a239c44c8dab0aae2d5464742ef85de35cc04a86d1087a521419682ef11c2492c19186b10f2e1cdc39488e90e2231ec456868b07cd0c8e1bc87110b9632fa177c43d065a025436885a108e2167c6a385c10646338c1778da50d761d04358982b095a23dc41c88ad0ab621f4366861f0566123a177c73505dd123ea1a940507a6030c23c4471a90a238492593db1362319a1f3c71908e10cb604a843d065a35cc04a843d065a5214470924b07ce1ac435f879687cf5214470924b1a6a4bdc632432d8da2168425583e70b3e138419683239b3e3694191861f0c42123a196c32d0da117062d08519094a1eaa1f3c4ab0da216842cf84e10da24f6c47b88ad0d6217542d0837d29be4c04afc8e0302fe297c6d28ffd095a156c36682b30a323b3c3558f03201e18445da83e72a82170228cc4d10b1648ca270cd4709571c44524948511c2492c9ed8d42887b35d425580951b5a1b44a4288e9115a22946a48da71b423f4421e98a90c3e138468b44ab9b5a1c4404a86d1290a23a44568d490e321d046d3868b08e321f4a639882887b1b5c3274433a8e62fd45b08be90cc64ceca694095b062025214cc29919bd0cb62d0931884bb09745c241e5adb23d2204ac1e50d360252068c62b19bd025623880950956619c196843d01a2305c60c872b0eaa3492068c0d10e1a1cac6928cd51c1e2ea2196c73508661cd4c1588f30f6614645f7832d06ee1a2228cd82b11e61ecc45044ab88e2079434f842f012a1dfc1278a31255a12ac31b8d6e895727fc39a879711e61ecc1be92752bf2380c0bf84ab10ee20fc6128709149112ae4ff8da3107e308a238c1e50d36079404a86d11aea369c6138dab1b5a1c34a4288e70a3238020f2c0950da20794238986709561a7221ecda3182a1cac21e469d999a30446b8872b1c1e2e72255c4ab19be308439a862b9c1e2ec2255c4ab1846155cc498bfe895760ac47a88990e6a12ac2ab870d16aa624c6248e0f171512ae39a8ce11c1e2eca238d4bf0b42162c1be92750c560724c1292a70c5110f66688e0f174903466d18cd31b0603445d341e5812a1b4425587c330ce35d46138d17070e1a743bd95c31b4e33946d5870d0aae0b3c1b981e50b4212d43468bb7048a1aa423886b90ef2240415784f709f63b74bd491d320623dbc21e81892c891de641391d888e31de46d084710c4e2062413cc8f15260ccc8d44819917a20623e1c0950da235d42d0858b0b4236ac2ab923d1b4e345c48084b2895752fc36885a10b160df43e191e6812b02542554649a2fe) (ReplayFast.packedGroup 6 0xa140d0819d014e145c2148689015e37ec41e858b100600fc6e9845d24ba193413b85890576000431588210f9a038c7f542bb8576207c3f488b720ba422c3ae8fa087e30e8c0e780950dca4ed41ce83710342068c0ce8599014e06e4243858b07e21a7c401877a890f37eca88892887e3025437293b50746073c1ce8371120206840d1819d0b32029c2c5922d0d3e0fc438381890f164ef42438529095a02cc3d58534890f2ee427083330cc10fc62c5869f012a1394372827304ca113c92e80d10002577c4a486e90dde016c243812525760fc474a40d19b461384415872b01a1029e93880a68df7355c3bb45c9829e1bea247c9652335121e361864d26fa1a12053c3a3304e49d405342bd953621aa053c09507461fe415e84290496029c0e781cb2486162c6eb8545091e13ec28287490a924a3c243871e857b029c3fc80950746073cc138545039606dc921858b09f6141434f8549090e075a053c7f9012a0e8c9da81cf0dca16640d1839d06e210a448082bd012a0e8c0e481370ff2068c1ce8429014e1b949da81cf06e224042cc8033304e15140dc869f0ef617244949427283117269da85450a2e141c28285c90e9214fc4d887b112ca12b44bf442980be1d52053c09507461b940e793b51b4619442cc80a7057b162c26884292469029e1d1839d06e2025437281cf276a068c2cc87f90a8a06e434f877b014e24a415e821710211dee251953110221dea053c3a30a0a141c34f8095039204dc9da86e50866068c3fc8545024e17242328749186a26c40f080a72ed61984a3c88908ff302541d193b5039e1b940e48137005a1394c138545024e072c0dc80af018249d441e87f5073a09cc00081b724ba15242a584870e9219346ab47f59b4651cc0cb87f50ff223b4a698cab19ea3afc6ec483d839e1b940dc8599073a0dc40cb87f50ff2492c476883d1052274cad6914b095a4bdc6b349d39b46534c19d8cf5022237624e3c5a320a2433a4d8c213042a023474049a5a87222dc4f449498a9a3d5c3618d5a8a5f025429784fb1e4a25224cfc4e50ada3ed4373953b1d760f242c542bda3423fc47c482bd241125fe74480b381662dda32dc65b1a0125f6744918f22920a547e54885910a15b470f48938e865cbc2a6480789ca201c44943e9826e15b4016854907d2036a4b3d1d130222ee24b2d1931f9646447f690b492bb456c1b191869017482c75c880b17c51dee3bd80a68b132c142c4902892033264480452b8a6614aa4abd5fd04f925267939477204924a68509177238a46841b18ff09203362c41488e124962834a668cec91cb433c0c28f8490b356a442c43e781fa0f9a247c4e5091d236e9c8818091b341dc18e831b20d1235638c95de91931fac3f7932d110664b486e43e787ce5ea2463c60f32612286112906a9137453c7e1907a91271bb4a3548858ae239d243bc2310fc1097612e8bda90b3152c37687031539210e2a28cba90830c743a896e2907f239424047338e561cdc399483d91da224c2d488299b16534c21a477b99321dec2d448278e5a32a2403c7850dda14423c2c4f72ee910f64f68ae1087a1e14358872b177253823c2c9ed15c210f42d488872496604a2b3cbb9100e159a3bdc8870f0a2ee492587090ef520660f485110dd20282403c33310151f0e4f68ae1087a169c4be888717724c6a3e0c16931b11eae11988108ec301343b0479b8efe5ff215fc2bf0f82207c201840920be1fa445b903e8daf37b436b47859112221c3d9924b0f0a1dee9ad85ff13aa4c545c2476185224fe2276c14f09d910f63b08b5308791de61f483eb0d851d660cc84ab0a951bb637386ed0a951d5e2a4805b0e9255d454a475584961a2413e47338e66329231ccffd296917d604f81b50d560514a7595f9296a17d4b62809f2bf2380c31c94b5256200e40d292c307e224e436144ed863a2522255c70309da12aa37dc31d19e5000e02787fb0ffe1f9400193868dc703e424346d79c72349c0a88ff68d5706d40d981452f8518e6b6298cf06fa52d4afc86f7152918ae31c862b245e1034908469da4ea093cb6842b99972183c4b340198572208440f8051100e213486b90e50032438231cc40f0c711a26a0292d1054d19de10a8213005e022406d466390fe581a330cc550ba232b2260c08f026d11c65dc84c081ab0354238465baaaa56fc10a87491c8d075ebfd81d708c9121e243842c88530354214463b97922dfa2f4c09f0bd1071699688211002071487546398812104490b46378c6e467410d91728c6f087c11491408c57102c20992128c2300fc02190408bd3555454a81450301173e106975f0d85172e31c950086e737ac73740d59a0a035465a872b06e625440888b8d16dd1726648867f02310b160ea82c48b8308c4969455b8b463ac22aac6070d85035606a8a008a3315bc27287431f6a05fc4fa4433988610cc6d144e19886368c1be84328967189c3178bc08957027c1b48180891f151427d854a80c3103c0304479abf25552238c429180110f63b08c0e885b105c26c44298b422ff460143e784c255ba0c4d02d217206247b54391a17e0b7481b433ba29632aa177c59f23d50a3e972865b1dd90736256986282f3155c5aa4095a4e202543688179039a0a3c6028c1905de304c19d8c170eaa30541afc6272b2e4bcc7e8433b8e7e)))) (q (q (ReplayFast.packedGroup 6 0xe549308095014e00640b68353047e08c42c88395073208dcba0948f2e5602bc2cc809121c6085c93a81bd034624e40d081b90b36145c1f8858b08ba07d40e2943913d2269441f8f9d02961fac8ef878d1fb5071604a859b0a2e51cc6d187f5105610cc6cd915b23da461c39582bb1c1e18ea0dec0a7012a072c0d084e5037a1d0c2b7893f161e15320dec095014e49c40938591072a0e640b681b90b32166c3e0835301225cac87180af0fea20fc8ef91870d8e47b200cd2710031065e11f8bfb0cad006604a80190a8a065c0de4107927e275cb4a858b0792114422e9331151e041a0dec09500321504298853b035615140a1814500ae1644053956106a60b1c11b90250b161b840f695df049a63b20cbc591186e409427287190ade577c2c540358e861394b4a856f30c9006604a8035003216440d681e50ade139438c95df186d006604a8591035a00d40f2983d24ea16642cd80a70a2e613461b90251182139404e880308ba0b0454090c907424264078837104e6241c00c855302e225dc2b68f73000229fc10b8da313a640ac12088eb057e1edc38985a68033079492e9099219203c41258285186e409422e844f08721b5caef86e92ade559c35d864d155e0fa42d68da30032271c1204035835a60f404a8599014e4ffc0b484e5006a00cc0cb8743127e15bc2a68e6308362c3c1fb84950cda1a044978a8f019e5d5c4ab4197814e4ffc0168169035a49d404a85990b22145cc2687c106a6036c0fa82c7046208dca98828504965e4c1d08a9b055221ac1b8852f0d4202bcb6c8439032e141491e9903214248d475890d0832f025427280a702d20d4c04893ff006a16641fb854d0e5208c481587c10b2254c42cd8f55046e085c08481270662145c0cb88f30f2e2fac22f8f9d253227a402181bb1b5e36ec97e814d162207120ddc1bd03765fda22fcdd9188a372469041978f661fdc4148197037a06ec08e89d30b4656b46e2924083cb162c0f2443d8e62209a1f4c411081248721c8d1cb20b60b9c89d435d864e455219cc3392f3242aa19cc18703263d4a179d0f1217206147b542cba3c6178484142ad849e0ab47148758855b152402d8858854b055c935968684df5d1405d418991b241dc83f831f22ad03567c0818b215502ee49889751ebe065480840a78176029c04a80d5039e15ac2e385c30b0a09bc76f818904bd09de7e68d091ebd0626082856b09ca1b94136965505960304b1e82c704e2347c2648417083a00bc2e7881881ab035413781890332029c0e581c9012a139405d82c704ee01f4c7886f7296a387a0c4c0a701aa02ecaf2826f072e072404a93b50dca0b0493a8a8f054a0e443c5818924e2159a152c0950ada07a4272826104e252cc1f8898f0b16577c37386e90a8e1de4342427789ca0b1c547856d0dda1524939851084df029c06a81cb0392025405d8545304e57940db854505820fa454740d581760354537825e81ab0e7c2a281b1022a0df473881b081a7061c80240bba4e2034c0ce927501aa02549da80d3033a029c1cb86e5017620fc1c840bb814e034c1cb819d01aa025437293b50b220fc42c5845f089e06840e481b90b320b1c160826924ba09bc2a994bd0f8602ea137c261058213940f495df0dce1ba42a6868500b61b0c1f58a8e81ab02549da80d3033a029c1cb81c9037216642c886e50c06035425190ff0c7a0b0421e896681ab02549da826f01a6072409b8117004e1b942c880a7072e067430181a30b320b04547964d107e3f6c85f91df01aa477c28b83c90cfe118c283929f23aa3fb48eb426f81a6072409b8109005a009c01980950dca16440538397033a180c0d081a30396145c06082c7058209a4547820d07fe20fc8f3880323563f6c84191d1113a477c4c680e50b91034e17980d2848336f46df81291a9d079e1e787230a21047689a9215114248ea069c095276a164405386e5073e0b04133826d04de034c318800109f213dc2fc80d081a7025437280a7276a0e7c1b8859105822404137826d04ce0b2416385990672497406880d3034e5554106811d0c264a7454292a7133d04760ba99031cd6263408e92e903ce4e6c256831b0166312c1ae8c72823b141408a8ffb08c9034e04a85990b2230dc08e85450a0a06b406d81d7005a2a1409b40a7a4e202549da82a5073a0df41d180d3033606640e78095073a09dc053852930ce092c15686a10cea0a9c0fd86650f0a017c40386890aa600042b684f921fe17e46d18d9b0a560902294c39d0746073c2c5869f01a6066404a86e504ee029c0e585290002221427c84f72be620ac05c920a8a530e8c04a84e501a6066c0cc8277014e1bb42a586f10cb50a9613b924281a749d40694241b1f618046aa40d384ee490c1ce83a3039e162c34f85290496619c04a84e504ee029c0e480d3028a067c15394050d1219943aa8e99254219d492e88030a6a13e4ba8870481a7162c34f824b2bca06dc0698a810e2e15b427c84f721fe396caf9871f17ee3cb413e8241054a55ba38fc24b04e6617411682a88e2f1d5c40345358c9a1bea294c0950dca029c13b839d1016138613988d2890f139437695de87e34154868818b23cd09de1d1819d24ea0e8c0d081a3012a0fc415382770e8615bc3b687171126240c3b842778746068c0e7809500ba0fc41ce824b0cca) (ReplayFast.packedGroup 6 0xedc33d866b04da11942c545f98af601a22f4c069060616b61a185d30baa17d21a1c1550e9a1bcc37f87010dd6405c71b8ed732320d0a181c5d50bae01a42b7988f0ece0c0c0aa8005076e174c61f8a9911ae2cd22a6c0690a5316bc795406980d264aa0e3c52911623a2a034cf2503d201a40e396510de619f433586eb0ed21f7413e41c7aa4200b41a493fe80d307a40e3961b0de61bac3b4861f2ca205542e985d527c22cc45948b2b0e1e2cb4351854d00d207f22a6c6eb0de61da4c8b8b0f0dfe27ec2a682a2860700141db86f30dfe1be42e986eb046e0c0c84641c7b256071c37985d30baa1bac3b493592819071e37586f3038e1db229ac5912c05086674d82191d69071e29a82f10b420d24b28874d000a010c2ea85d90a8a01ac2aa96050a5e071c73b8e670dba39a20e3c1550e9a001402181c726ea1ffc43f93791d26086475645559d4e15522b3c5671a4639da294c053009a382a178c0050812102c786415580320d240aa85ad0de61c042e985d50dd617e43b541558b5a17a40aa85ad0de61c042e985d50dd60e5400c82f10ed50dfe3de884b131505560aa85e90b5908563ee876a82ab299c0aa866f02aa37842ea85ad0ade1bcc00c85d903523a6410a85d7311e1baca2086730e02174c9ea41558b5a14a41bf81548bff0d2400c41558032055437986eb288117a627d8f2482ab3cac2d685290de619cc2f486010bfe13ec0aa8ed9093a650a300c5ad0ece4ed22ffc5ad0bd205ac2138767000a0edc37986eb09f64f14b2a946d074517e618785f5847264322f4c5ad0e02174c2ea82f10031174618280188a97152c73b45cf8a3e3fb22e4d35b0bfe4dc22d6c6f30e3600622b3c15d02b639b2294c5291e55155673b81511c7514be028804f1c7d14a629785af0a5114be37986eb0eda14d40b4852f0e364a9a2a5cdf103263b8229ac005076e2d8a297c67d0a561c041b743739bd60dcc6f1818d1ca514ae2d0859100c914a637c857b133914660c98f7a8a072d945b744ab8576520224fcd8b14d2188c535449585762f72243c07d00f66382231c32727ad0efe16f83be88bf546c7554433aece54dc24f4429a3fe168c90143e9a9b63aaa1afc70906bd0f2644d920886bb346418e835c86731c9c3c742cb8a86580a15fc8e522150af64a392a485770e0c00c42b19a3a3f12156cdf91cfe061473242a98a0e4fea129d00f04f242a440a81f8849b3b0c6f18e6f032a388a120c103253903568b18f512115034e40d80d501a640420fac08f01220d4a0f2c45909a105165108d2a81a30224046962c814f0ce412940958a9e079a00cc095003203440a281cb014e0d3c65d893f12e6106c041417d9ec205fc01c4145814e03440b683532e56051400c9242828b49c406881cf02fa162c22c80d1014e0e641ca80fb02da0d4c11b869d01a2029c1cc9507003205120bec09500320344053839502fa0ab40ddc19924e905f606881cf014e05b41a9823f073200642c58459028b355c06880a7072a0064a3991ea81a349c40a280950ade03420a2c0a701a20254319856b02fa0e840a285450375051604a817d028a151400c864705625f0a0bec17d03ca029c068817106a6085c118920920aa428488791a122ee052c0f6c327118505f600c817d014d07960f280d109f607b4720824101a213ec0ddc09501a20004372837d014e03440b8950706a608c411b81f525d20af40dd4241812a03440f284fb03da390400084f70dca09cc1be8265014e03440b880192a0e0d4cab48091046223fc90581bb01b255cc1fb84971b3507b600c864683cb00640da41bb905619841c7882b0ba22e020cbd695250e25ca068c0a7003203440cb92a304bd065e0688c37003215140d840d1803203442e385c32e8a1164b6c81b281a3065c00c809503765b6406881a5090d03460dd96d9012a065c06881bb2db2065c0f28459204907960dd92752db2025437281970032029c47884870286510c6c580a7012a050c1a9823f155e19420ddc019014e02540dd874306a2079493a824f06fa12acb62863907423ed41f28a8e83cb06ec00c80950e8606cc65d80570bd1071693888028377025400c819703761aac1be86148377029cc2680950dca00640dd927506fa5404752844f0be906ee04a80190d55065e00c80a70a8a05f695181b08253087c098410782fa1464b4a40d189ca235200cc0d1003206a40ce80a7254602542c8834f06a21c544e7810681a300640ce80a7254603440948387017504a606880190352067405392a3012a16642cd80bb06e20e4c1be84292aaa21dc30d92e91d122ee412e80b302522eda08ec0e31a9903460cb80a7309a0064a80869b012a16441be859b03520e4caaa8877054e09cc92e811d0002034208ec19706e2029cc2680192a021a6c04a859106fa166c0d483932aaa21dc1538901034e3e6413992a3120e5f0c084925d04ca139434f8439013e06742cc85170dae07a44c195df0bbe640c37386e90a06113c7da86850aaa0344315811d13d2269494c81bb119218da0cbc0a7309a0064a80869b012a13940d3819d254616642c8859b0a2e0e8411d826906a63dcc92e8a852bbe18540cb86ef0a0618aca5a97c3021220fc9e582ca837b233c13c4019812a16640538019034249d40e581bd038a00d64e780350c8a26da0e2c019014e)) (q (ReplayFast.packedGroup 6 0x1860ae8060890f121c2508b20890f121c250849f0b22529c421449f89ea127c4d493bf0b8e165459386a516162bac57d982b0856129c47b88f31e2e219441c88ad1166111423b828b0bcd12862d08019294e1b4224fc7190efa1cfc60587c504eb00140b4942504e9121e243849d8b2e171a243c719271211a43b986f50e361a545938b25087b10f455b847186ea2b6a234c5a10da111869448aaa887b56b4470924b116a60ac35f43f795c60e2c56843738d4660ba1b6d8df2fc2337207fd48706fa172c07f43438a7a4c3c9758ca4867f1cac5c142f78e224bd2156d5ad15e50a1e35286b1160509f63778786849b4ee444a41ed843607b210cc18529f908560578d0881ff0df407f41c7811e071a042c14f010901a62ba806884171cac21e41fd8d76082a058c285016102de02680b683d311a40d940c581c20312064c0e5019100260048dfc838f02447dd4155805e3e52042c21d067d01ae38c8e7c80d31bb4713400f8c2e362a003c2df1551001679293e1000a001c37f86f300d616f4034807d2a6a63c40ce800f05760064bd78ee71df627441ab8e64800f4f84003406b800a6394034848700b6016402b85d51e42393c54c904b1e15001e0078005004a001ca90806a801f001403485d30baa24f449a892b125a003c38494550e5a188c2a995d680d7001403c807700f601f433e870105760dcc1b48e1e801f6394034848700b6015c2e985d5123624d4495892d0c4630f2003c00700d2001424380850576003c27d824d0741003e034848700b6015c2e985d531ca586c512849f1879001e0348005090e016c02c80570de61bfc2ea800731e2003c2dd8e4b1601003e339800500aa19ec02d800709421bfc37998f10b423864c9e86d11229001e0348005090e016c02c85af0b62001c9be806b001e3cbc773826904fa584a035c5b100d2001424385af000e4df402d805904ce003a003d8e500d2121c02d80570ba617545178a77150e2f2461e40059e5619ac375821924a20a1c03594f900d2006400381a107323b6c10c81550de619cc33e8701000a59f465084fb304e589c1b48c410f462afc238406b850e001c1cc8edb0432055403486730cfa1c0418884fb06d2310444b81e8800b53e400283b70ba6235c55d4007800e0ab40aa806b09f601a417b96291b4501ae0038155055a59440348005076e174c17b85ac800f0554003836d08c20a1c0e382ad09f6086400280430e02006416f8215061e159c13483730a963734160992f03fa069c0358aa92d364d0477c4215855a594410c8b991c3a0852003c155010a086433586eb24a20ab410c800704290bc608282f0855b0a1c10c82ad049b1c0400c824d04d20c52178c4230a290a1e10c82870cfa19acb29839c800f001c70e8342850f086414380690ba61754326819d1c6e3994042818b1dcd0ab603485d30baa19340424287874208660aa82bb0109001e00385b11e55001e294800683d358a45dc8efa800f2bfc00385c70a6a07a2003c219000e16840f4855500d60bc40348005008619f433585d50bb22e64b2892b70a5e0a1c0aa962903fa584c9aa8f1e850f14bc2aa806b05e20014021854b02aa58a40fe935484fb39fc0c98df88433001c0f48e1d00d20554b2182159cfe3b9c0c38e6482ab174c0349940810b01a4b2140078b42171c04281e902aa0e4c2b380071db23ccc0d382671db614bc1788069000a010c2e985d50c9a58a445193551e41001e04281e902aa0e4c76d82670ace0ab40028f191bf2086400341558cfa19ac0aa965104f9021604281e882ab01a42e985d50c9a651a042c0690ba61754136864d26fa368cb148305309a2e1a034c08500d21bcc37582150ed61f741ce40858a9a00141db93c5010a0154143849d02aa0fdc493891512261294788454d80d20a1c04284fb02aa1c042e9821524d21532034c069010a01640aa86730cfa0e5c9e18bd1120915369d587a8850f1bac379876d042b021403c802700d205541ca83492c6e242409b85f4810b175c034854d02de0a1c08184230126085433586f30cfa1bac042934f0ed5175e2a680690de61bac2eb85e9001a1daa2f4c2150a9a0e742ebc06907321d9c0aa8005076e174c9be8b37069258dc46b454d8dd61bcc3b6828780d20e6414343439922162a143c2150cfa19ac4c042158de61bac14382150ed50a1e14380690ece00342f483431e490fde03485b71e450d0e27d8342850f5e840344215872a01a2037c07900dd07f60fe822b043e3a7a0feced5043a3aca034c1fd00d23bfa007c005076e174c2ea88d7001d01a6792806909f63c940fe85d9042a1c042fc831504d21754b02866b0dd601a411d876702e2055400283b70de619ec14395e707ee1192143c1fd0bb21754b02823b00d21d9c0b881550de61bac143810507ef02146f4861a850f01a43b385d50bb258140fe81710de61bac2a68601050e175c24e83f702aa175454c889f167d186e2ea8a99125918062bf80688bf301a43b3866b042a07f4a7c86eb24a2055400283b70e02174ca5a8ee711ae5aa22facee71c6e0bac74d41fd842a0e941a482152c6e07f22f4c6f30ba6175437585f50ed516b646b8b36842b0854792430380222bca10ac06909f61bcc37583030bd2085418186f30dd61dac2d680688bd30c0c37986eb0ed617a42fc8715000a) (q (ReplayFast.packedGroup 6 0x41d48c79093108259bc331d19f09f640a204cc08d0122040c72c91490c8a41d404c810f021642d4814819b304e3f2c8c782df002902663229075011a02440818e5922920c7c11c912303a600f40a78217009e04ec3f687e7102620dc5118991067a0a1481482df304e04dc85a802d0132463c3d6829507523f2c43691928cc318dc383865baa86468232bc2df0031194613c900f2152265a322c1a1234518e62128e588c6f4684328863720ea015c2a9863900c118de8d08637233616c48d146378c8a467c20786571f9618dc8d085a100c2016c8c9851f2af21782322c6452341195e31b91a100aa19140304651a33e19162d791a2876300c41d890f68c77048cbe146398b66468a31bd1a30b664682264c4c92db118ceb6c8fca8c63120ca18462b8ffa1f6ca8b461b9da211ea30bc40d2349180620784030812467c8c99191092614b4a1845f98216549417397fe8beb08fc53a45e993923e7a2f3c6a90c4e28b4c1945e58cc6158a2f1c3571bed17660878327027502de04b804d01ce00f405b93748b8f0a440624587864e1d3cb584515884e4e4c04944dd9f820c7c7d044cf8b1648d2266c0610b8512cea2b88ba86db08bc1b643e784e20f9a21ec59b05451086bd7801887db0044a4b43b58dca0a8a1d2c7430e32139423d4015863a053cb36829510621f94406801514990db6a8889b4869b0d345e48bcb0c5e2f321a6cbc509662f0a156c25113dd0aa638495d8850f16bc030426f84aa2ac47468ae684ab38b4561838d154d05ce37285970b8e4ca4c18888f0602019cb9f926f0361051e0b98ad680c3161c03040ab84de034a030c0ab00c24ca42d886e5310a0a1c07c973f300e00b412a8146850f16c418082558b0a223a033c0a52e7d01860308b2500c202ac2d086d10032019c26784cd087a0d32033c5a10da2018405585b100ce0d32058c7390d5901c6ac28b1e80c3161403083c100e202ac2d884a309ca019c5758b21164e2c8c5e386a50e122c7c5658781289a1d24088945911d2223c990854715b638b4456841712da0954bc890612ac24e9a030c019015616c4038806707da1a2c0308287015616c4038806709ca128c121851506da1c241da81112b2e317c47480b1023710ac43295b880c30064038944d08da02ac2d8806709ca0a1c2d083a50532139428b8515023604440308c5e850f01c405585b10946345c6d3828700ce36aa143c6930e122f1c9ef8da111d2513443288ad1a925cc451e84dd2f8901c62c282a908d202ac1568b0b164227145909591050e2adc1b8834900e229cc2108770855311a4593419787260da2033d49b276a24fc4218067032d001600282a88673001419c45d7800a1e6a1f3c00507cd137e00284de84ff001413f45d5800a17922e9c00527f5172e00289548b5b00147ec4595800a51da2bac0052069159e0028ece875f00141d74555800a60a22a8c00512f1153600285508a970014985453d800a5cf229ac00513e5028600280a08a5f0014b50429d800a0a72294c0052d81048e00281228613001418444cb800a1d9208fc005023d132600293ea8963001495544a1800a549a08cc0050231127e00292b0893b001494f4487800a1a1223dc0050e090cbe345832e887b1d0c25843a5800a132c2648a03074a0d141a38e0c874b0dec24f83a52b5e04d45844421826a347a055c58501550a6614c8da287bf0ea41ef40ab893a02aa1e0c68b0d262bca19fc7d1164505ce562811115e902ae055817308f6171c59384870a3902ae983847b164a02ac23d81730a0a2c9c250843d16410ab619f8b21055a23cc45a4173a4ea05cc2e342ad8f662c8ca3d8aea850f331c15641738156141423d85950b22069c1db8173164e0a1c19f879711ee2bac59085e315f505ce1be863902e60e841e0882e82e71dc41d2817308422a3a28acda31916338448898de89731c3c677436d823632dcae7836c81ff0df407f9326896f16842c886d089430e0c539449f86f62822030cc8b134e31d4030849e890f16545938b230e122becc4088f30f664f7c575447b8b424c1c368417dabf205f2055c49d01562c8424380ab07db368c12182998532369a055c49d01562c940558487069b1204121d453003102ae24e80ab090e2c8c105c945164d02ae24e801929ea1a2c24385a10da2164427280ab0e12565c47488e7115a2264105824310ae02c61da87092b2e2384940924b11d222b441c886506da0ddc2538a3d178e0fb4058834d16d614f21f6c7251b210ed6c5d8d4886db1c24acb88e9115a20e44328c4f19ca046c66089e101622dea121c4e50e4e512c4b6837b068619c43419317076a0f9443c8d0f1a8228f46c8420b8e12565c470924b11ce006423683ed2b9e0d0c08d820b1b42127c1b6853c8417082c384959711d222944f5847b102e2dac124411b8e12565c470924b11ce313c672836d28b102ae272801929ea1a2c6898dab191602ac6a2842b0486338408d83770971090ea43944b12da2ecc1218d9d071e4932055c59101560062030c7092b2e239c44c88e9115a1a2cc5089eb178e5eacbe68051043612dc03040ab87da573c1a1811b0f6a02aa1a1d7af06f605fc46d411bab5a51541bb872519dd02ae1a18a6d0236617c055932486331c24acb88e711321dd43518627063227aa1b9c72d06e5127e63395cf190d) (ReplayFast.packedGroup 6 0x41d408786370096085c04895350e9a02de83a814f0662463c84996e102ad026622c91a080a306e41dd4007800610e40ba804b1ed2001c87787bb02b25d1c4af400782a63da400180090096085c7e5800721de191483a814f021e014442e87eb0cb501463229075029e037c0468089012201448cd84110812103c8d29191233e39648a4831f2df611b4a18852d23450146028919108a24682028c0990c2d001e7e5805d1ed2000c21c80090096085c044863702b20864b1d84bf08da12a4216919a800700240258089012218dc028805d1f96001c00184d30906468a001d0ef01c205640ba8217011202448cd80eb016e000c23694f10fa64e1c01f8043234240a4140c505232102de8778f690f7602da001d0ef018200c41fa8517000641d42a091a2800703840ac810f2c5e000c3f595bb2a4a44748c3400780a23f2c02e80090096085c0468089012218dc3229075029e043c0038f69018200c4898919b0f9a03ac14083f50a2e04f43f597112a4a4644891823918610a068cd87cd0096191483a814f1f960cc423690932df5001e0258281000e466a140c0df007a012c3229075029e085c07587af0fca196a075c40901d50146004804b042e18dcb6c897b1ed2466c01e84d500a243bc3229075231e013c0a7810f02ae1facb88932d01d7464420791a109ee467a028c0090c6e25ec8cd96d91ed2085c8d181ab20ea1804b8440098122464c02880eb216a0024877804b0c8a41d408782810fd61f542ef8f69234218dc4dd95431f965c2c8cd45dfa34203ac85a803d0096464c00490ef0c8a41d408782810fd6053c0288089012218dc2ef84d501be134c7e5848b2345177e0298217265a10142ef42818c8a196c83a400981d6464c029804b042e05640048f69276e00f407386630502466a331c0910112085c025919300a203ac85a80091ed24edc8d086631f9618dcb9a91a28cc7039c01e81590cde198c8cd466f880602da331c0530c6e134c23694f10fa64e1c52385df8802467c27b9190801346840258159037201448c98217012218dcaa196d90b16466c7e585df08063d0400445df80a2464c029804b042e024431b95432db21c848cd85df00320344201934b205103ae8d0866300a2464c044950101d618cc87740eb9ed241d4025833101ce424c337851f233e13ec81480eb2cdd19be0259075029e0cc410b918f212626248a387ed003220dcb8046638c8a0eee025833126e643ba057c455232101468d0919300a6012c10b80af1ed200f41dd90ef0c8a41d40a7805123361354201932d0c661fac85a810f0cb7055c8c7405180960eec877864520ea053c0578f690872464c228919100a2037c0a98fca8c6706748d143bb815e3da421c91930096085c0ac80e70776466c22889e723210eee8c98053080612fcaad90b50f9e0eecb6f840d8cc23f2a1ddc6611e8102be21c91930096116422e919b23220eec05790ee8777464c025864520ea053c02881530f9907ae7a081538346468a057c15901de014610b89e6809702340448091230629fc11b823f2292448c8d281d3015e43bc025840d0cb6466c0f5919300a210e48d0845d23224f441d483bb10a2212440988552aca5a9c142846d28ca3d02028d19b047e103411b9123011202440468a7f2292468410b80892a0242d4028815b02a6198a028c0ef008201443d787cf2e1618ca0f5d183015e43bc32d919b01de08fc025840d046e448c02080890122023453f914900a2085c33787bd100a46840f59501216a19c42828b708ce346948919759232107ae8c18237047e012c8d091a503d61174c5f41eba30608fc025840d046e448c02080890122023453f914900a202bc877865b233603bc10b866f0f7a20140f582df00324cba337c14d02b6054c83a919f2dae40a232dc04b012218dc32d440da34a18dc208840d233658348c8404b8096460a101cf6921de03ac3dd81930146461a025c0af21de3da411b912300820224048808d14fe45240e9823f042e463c0258fcb040641d4335c1ab2345080e10b80890122023453f823f046e448c8a481d3008202bc8778f69231e012c7e580e7234a0534101919f2d321fac2ec8665a16a19860d491a2840705347b480e7047e46940448091011a29fc8a48237042e080c81480eb0c5606fa101d1230082014427f9191081a1ef440297588097039c8a48051234a025c14a96b10fa6203cac08203064e17ec4c990750096467c0ad9860815f191483a823722460224048808d14fe45241ca9291068a461c193801915660bac81492a3216a180c40440078c6e0244003865b1ed1001e330864520ea053c10b808d0122040c00391a5047239648919149063e02bc85a810f02761fb441b8991205214148d040af8662191483a819b1f96463c2c4801505be609a003c03d0662085c3229075015e42d40cd8fcb2126037c0039029160a195cb3740078c8a41d402784ff304e001c8cf40af815e191483a918f021e05d44208157233e1f9c27f87db20521c1ca8b46618662085c048864520ea464404c91a5081a199400c82df0cd642d4330918f1eb2468427d93d28cd700f43229075029e0cc4027819b1f96424c06f969a8ccb103401e864520ea053c1988217009e468433590b503363f2c849866501be59bcb4d810920520b7cafb466b8c8a41d408786658662))))) (q (q (q (ReplayFast.packedGroup 6 0x1b483a804d1f960024877801d216a19742ad85170a3e468cb46919280a3000c8cf800921de01448cd85a3016d01460268fcb00a2000c8cf806d20ea147c8c98637013225ea05bc637016e01460268fcb2db2000c8cf800921de01b483a801d216a156c0a9401d809a103200dc04d1f96006c04e87fd0006467c00490ef00da41d40a691a12a42466c077970e80371ff400490ef009a3f2c7b480e7003619843dd401b801243bc036805080070024877806d20ea05340268fcb234606a406187fd00063da43dd92c6800701347e5800921de00748cd91a300da41d40d490b5021e053406187e70276424c0b8918f0bb245243fe860101de013c00180f3255229ec20f91a52322010c3de82252246006c0df40c3a34213ec3ed804d1f96002487791a3035242d4aa89028803b0024877806d20ea01347e58003003a05ac0b890292306042c8c7909300921fb43f387e5106e1f6c3fd89910d22641c891918704e63da2036c04d0cd63f2a026c06d216a030c00490ef234213ec814804d01c203ac28b91a3034e401c83a40eb818601b485a80eb269a41d2075c0c3001243bc8d084fb2052042c02680e1015e290a061c0090742030c28b806d216a468c0d39075001243bc8cf815b009a03840df91470ff6424c3f280a3116e40a2061c06d216a002487791a101d6466cba28f69012e467c0ad804d15b2468c8c7804d0186000c31b846d0b3e3ee45559349052a084c8a440eb801243bc8cf804d01c218dc2d1840f1d3a02de28b82a2809b01b485a804d20ea069c8d1404d801243bc8d0804d233e13ec8148191016d013603690b5001243bc8d0804d2306080cba2919b029a038431b85a3081e011c28b85e4809b0024877814d00320b7c8d0806d216a0384026863701d604f427d919f0282466cba28f690326461c1858f15313a5a241404141829a168c20780470a2e4dfc0a0413d81d6006416f902907d259c2075c3310272424a046c517220901b6046806d050a05d4061800900063b1c8c781ad052a45240758113130e60e410998e9074a5582075c009074502360ba800921de03848149099011a02be3ed87fd24ad023681480092aa243ba036c175001243bc0708a170f9e1fec036800921de285c3e787fb015e460cadd9187057600248778a170f9e1fec0469075029a55fa057c00921de285c0469075029a1f3c3fd80e1037e00248778019030e0c148c3408d811a00248778a170f9e1fec0ba80e1018606cc057918302b256ec0df80b78576461a057c2cb02263b1c4c398390a7611ec28391a0811b00248778a170f9e1fec0ba80e100db40a484c925680a3441c83a401b82ea002487780191d22061c18591868013191483a91a3033a068c85a8fcb231e043c0049149054e0a54193801b0fa61fa440781572ce2288c8c1902922460c1c025c0191555006e32290752346068c0ce90b5231e006c00491490096467c7e58295013618dcb4380cd01ba1f34236990b2335012e1938fcb052a145c0a8851f0bb2464c3f687eb10261f54b43806d0f9a081c8cd85fb2ec5002600d85170c8a41d48d1819d216a043c0d18fcb009e000c02c800900a200dc0e881fd03aa393489183fd0082464c28f919f0096253a028c0590006253c00482850036191483a91a3033a42d40d18fcb009e01448cf851f2326105c20d8415233646948c887cd00865a1c3e9974f23061704a024051a346068c001819d216a3f2c211841f0832466c8c8919307525be41ee404b8136108c20f919b23225c2c1d493f2801300248cf816f00b2468c0d18fcb033a42d400182130bf6072c4a78de90846107c8c9919b23220ea41ee4009a346067485a81a31f96026c3229075021e463c001804b0fd61fcc0ab9183095e5444106802f03960e548c388cf0012178a025c01b0a2e191483a851f2326012c8d291a30346000c046841723361f34028408d80b2253a025c41b118e183c1fc401ba346067485a81a31f96026c3229075021e463c025919f04ae1fac3ea801b23361f34b8596b12d0e031c8c99149050a11b46f791a3033a42d43229075021e012c8cf82570fd61f540d18fcb0036466c3e6918f01365ac48a49687050a4694028d6992a22448a00dc64520ea468c0ce90b5021e012c8cf82570fd6216c0d18fcb0136013c001805107fe109420e84172322464c02183a907be006c2fd899303a20842028d1a30206463c0d18fcb000607244a78fad22920a9c14a89528097191483a91a3033a463c0d18fcb000605bc028808d0206012a046d1a3033a068c0288003011a016c4a7408da346068c8cd87cd0c8a41d40ce8fcb2326123c0f58403208e13fc81440518846107c20c848e80973eb40499149054e0a54c684009831a3da2003c1d52d8d000e02583310746000c31990b48007000c0258637000e0144877864520ea053c087808d0546145c09e87ef110600248cf8eb10ac6466c20580ae8013014487786450c6e02341518007001214cc05b408d80a243bc3229075021e03ac04691a2816f012c19882171d8e0e7413985950b11023632290750096053c28b813d0fda204c0048331042e02340448091034614b47e5918f016e4f4c11c8e592246452414a820081d70144877864520ea043c0258331042e03ac8cf839d212602dc2ab82bb1591054e8d08459233503ae02890ef0c8a) (ReplayFast.packedGroup 6 0x427c83185a32139009630f85090699005649180190e42009c49186d1004a015402d8281002a1264013802b0022015c51c804d1431015ec7b805500b60a0400a8499004e065402b94a31465015e02a805b0502005424c802731ee0654013801100aa016c140801509320134a518a14809b0054140805b00aa015c256818f0bd100ae491801900aa016c14080150932013401589a0809b009402a805b0502005424c8027124600ac4fe8a1f14321cf469288610e1e0ddc5058381139500ae00a828104cd009602a805b0502005424c81b2802b248c00c8721035a248c16580190502016402b807d004a63dc2ce8015072a0d241cc9409005626ac00189e908c6182200ac0250b3a63dc03c892300ee06fc00c80270502016402b807b00fa00542c5804d0022525c93c89ab26a2346464e90651ea245ea026c59d31ee009c02d805900ae26e40c888ef2379009652781ad0596016402a81ed040e00941cc82a700063a244b4894512c100960f681ad0372248c01381bf008e1a2c02681cd004a0ddc25688e283db248c0df81ad0372006401380470692297c345804d039a0ddcace88e311c212b49a9924b31be287a0e6c2cb1246009c0df80470502016402b899b039a272a026c015059606fc140805b00aa07b42c5842f1cba126c35089d1035a248c013805900aa0ddcace826d11c20e5c925800308d63a244b4401580aa248c026801905be016402b920922ee428400a91c4835b06b4165c243124507362568c9c837f12dc49141b3b1f6284a015c05512460134140805b152e2764509837723be00a623791d6804f248c00c8727280e0b2c2cd828100aa016c83789cf00aa0134140805b004a06cc0e681bf064e26aa012c027004a00a40158a1931de287c4a28a148597248c03c8077003201ec03e95e528a6387a140d271050106b603c807700aa015c03d807d1c3e06b2140c281124612dc0e796c48503293c52f828113a2248c1bb82810d16009c012818100ee01f426c84a312465794c1e85990372238c023428186fa01dc03e84d90596248c14080aa8597248c02d80550032512c8a997ae850301e40139453026d02ae0558614832328bc0c88a1284db015c02c80550312250c02691d1052a456a133c05b00aa63ea103c2071549091635286ae843305346304215a0e245a428f9174840f270c4f28111153d080e91f98eb244d080693e879683fb456c18f91aa83db016c02a89252ea507ae19395452d61073602a804d00b6015cc439096837f47fc23791f683670154026805b00b245a42379170832b1c24acb88eb0f6e0654514835f13f906562ab81cd3142283a0c8c3d9150d063e4e6921e831b3f44437894c830f1a9c19b4175aa7651ac28685470e4611220b5c62706e65e7c32c40b7816e1c920acc50918a5055e3938dc708f5054e2c5850a82831c9c12882ad02324e5209ec69710f104e61688389048a1aa44558627306607fc0ba86db114e04e43dc9809036d04c69c7953d0ed103ae2d9828681af152437684e530b650aa061c42921f902de1e382ac8143028406b40858ade0042037c37b05a6276a036d3ff046e00cc8b740519f7e04b2026c04d1fa6015c7d08077004e009402880c100de02147ed80c31f5e05340c88f971fe24ffc05b806c818701347e980591f82015c7d0839900063f8c1538e8931a102160268fd3072a02147d7406f80b23f0402b806f1f4101b616f804d1fa6016c7f380591f820c1c0368a451f6d02de22c90e8810b01647e08051009a3f4c02b8fa1004e5ae47cb814b04da000c0f68fe280a301447d78f3f00b23f0402b8fa100f2009c04281371f2e063c03740859e7e014410a8faf009a3f4c02b8fa105be02141828f970216063cb75408580ae3e840288faf1e7e01647e08fdb032601be48683271fc5014679f804d1fa6009c0288f9727fe0c1c182839904f101460268fd300b20e541cc8fdb00060a9c0ca8e8912090136026805100b2015c26e8fc1043a3e840a78947067901b620084051fca13fc7f7404d80f2009c16f804d1f6e01b41398fdb05ca5802036c2df005201347db805100b2015c26e8fc1043a3e840a7805b1fce017479f803d00de3e5c7c382e50fd63f6c133800301d2268c09884011fea5ce47f2404d85be0132028c079004e014416f960100f2145c03680571f42016c7f3851f1fde3fcc2da96810e9a016426e89ad094623f402882df0a42148c0a783311c2e386c02e82e705ca0ba41708fb71fb64dbc9d5888b130a099c13985ab1366000c7e683d7259d01b603687df00b63f9c7f5840300a2015c7d08ff300b23f0410e814f010a3e5c17382e51f6e3f6c1398f3f2ab254147d7819d1f510216028806f85be01ba028c0571f42016c7f38ff30a3e3fbc28b80591f8201e403e805100da20d4042874d0b0616bc7f8406d80b63f9c7f5840300b2015c26e88fd1f423fcc28f8fef1f8208740a7805d06c24cb47d785b7135a12ec4dc405180b2015c7d0805b1fce3fcc28f8fef0a2e3f0403c85b52d021d3404288330fb63aac7cb84fb1fe1013603c80272c110076315925680375484aa1802d0981002630384912a79000e0268fcb0cca01347e5801d2336002487780511ed2039c00d93630006467c0369075029a18dc087818512be10e44bd91930133194cb4f401d80a2006c9b18003233e)) (q (ReplayFast.packedGroup 6 0x43e214fc245230e101c01e84370fae17ec2fe86230c4a11b48ad94cb04c3302406f8fda848b101c01e80e904521ef43d794cb109621544c58623086d074e0a4814f009a46ac11b824481e703cc775826904c209c4894852f28ca17bc142829f23da1634438915b23aa475c0e9975929fe559217fc0ef01c2479c8ef965d1fb50a268f3851723c60184140856327961164a44428187fe103caa191de840346ac775821d044e08ac8ad9187040247b2122c23122b6024402d8003068a00648e8828d15562a6cae64233adbe3f6a100d87d075e0b5c099831083e7101420591d7075a475208fd1ed0c1a07542f682331dd6042408f908303e613a423d8e8f2a0e5b1c2fd91e3031a475a0f9ceeb0c1a13a418441db82e20a042c1406b8b0201aa0e0c425098e01320c6d69f2a9e147c21b41878ac6070428b804682fb0eb4b7985eb2d8e183c0ed847d090d05d611d841d020a020a03bc22f00ed04e664b837718a1046e37b82ff0ba503fe151800f0b36046c55580ff15ba2cb4a5194451b162cac09c8acc823705d4007cacd001e2aac08d817d2e462ca20becb2d166603fc56e98df11e61ecca2a83d6801f03fc56e83d7165a1a2c599828906e21a9408d8acd001e637c1a488f711e622b43d981412685046e07f8add07ae2cb4345927113da046c55583b505122cca08dc17507ae2ae438880ff24e227b456e811b166505d69ee82a28237628c56640ff87ae2cb407f8b3328a62ae456687370d9503fe07f843d294503fea2983d71b161c245968acd15720ccc07f8aab2f5a2cac08d8b33087a511a08dcb2d1b160f5c38498aa81ff0df416093271c8224e203dc07b04961a7c789827b017e07cc02640d78c3e2d1c9a88af0816f1b941a540859132211439398730e0637fa010c3dd15f649c4042802101ae1a3421c80b716462b2c0888adb0efe0df408d948701fe0b0499398250ca1046e565811115b6093c1be8aab1c5a4c542f3958711ee2c7c58e8e03115a1a641b4817d065e187cafd40b787ba2bec93880850042035c05b8b4e81af2d4434686a7169a1cacc0988f7115a10ac41c847307a628f459d86c90c4e2d0c391861f0a3a576c98440b78e121a9c346959711d221944569731147a1b241db8447167901c62b5833c80430214593802107ba10e403884010b2201c421c80210af6529c06b4071804215ec38c927115f60f743468071162e4f6cac288f7168622b43a08e4880e32bec01083dd016e1d040388b0a816f2c2c2bd871927b623dc456943d065d00860428afb0d4e0f740c380b70aa615bc01082a304021b4ca1740218eea10ac353868d16662c641a68021285e16944b18b4507a61b54446861f0e8250d43338839115a0ff205bc187010a49c457d83dd016e2ccc01083d302ea2c643a1949929361a3421c8ac10a8a56440b9811b11d1008621586a708e60634434861f10c61ecc0108de5076e44b459e417587a60f645a2817511d23794a198b3c82eb1d0438c86a70d1a22b4a1e86c8816f061c57d83dd016e145c151868d0e6a09149ed88f7115a0cbc114842b0d4e20e423b80e308e60f540298865088623cc3d982011bca00842ac837e816f061c05b8919122e2c341dd924b02e902de0c3871909ca2bec938842b0d1a248448e8b1b016e05d4432924b11d21c720c3d271010a2bec1ee8b5107ae24dc49d842b0d4e1a340c388691072219c431888d1172008422285a930a256dcc3586cc830f24dc49d842b0d4e11cc23b8ad30d1a1cdc97b8245040223dc47c80e3080a22b43db95b730d216a20b9c58b0a1902160b994a302e6021457d868d06c2163c605861f2f8a22f4972818686c349c41ee843909a2133a0c3c73f0e321da430f98950efa10e40758b0b119a62241a88b1f0ba6190c1b04173964605cc21c81870b2e13420c3c17324e22bec1ee828b030e165c21e41878eea10e42d0947b11d225bc0c3428ba4e22c920b9c43902e61344145417388721b94008817288030fe4075923885170f7491c418788561a9c3468865107222b4333844527760a2c0c343fd91be2aaa1fcc4d10f420e921f4c573039e0cf21efd271160d0f762538afa87af49c459843c787ce12240f2434b8022165c0e7834b0b850f16701817c82831c940fb843b078e56bc340814087774bdc5644175928a12d434686a5110e22e42d285a90d9a1b24209815b01da08a4a6540d789ca035c2a28174874b16fc0304381836e06c407a80da85b713a416d847a86e7006459043618a1e13c4286434d894a193c26b85a484cb0994250407d817a01f20b9c1cf02e50d2e0e786e500220182065c727019502de21c84b50882162cc464015802a02da0abc01502ad050600a814081d700540754343802a1452143c015050d0cf600a84cc855b00541564061802a01820bec01502f90bc600a82f0866f00541a14329802a3b3204ac01501290ba600a894e85c300542e542cb802a610a161c01510bd0a0600a834a84db00543704267802a4e52103c015236507b600a8f02839b00542b341bf802a3c720d9c015065106b600a8a52801b00540064195802a26ba0c8c0151bcd063e00a83c48127005468f407d802a2cba03dc015058501e600a8a8e80ef0054546405b802a22ba02cc0151515015e00a8a8280ab00542a74039802a00e2026c015012500ae00a89b6804f) (q (ReplayFast.packedGroup 6 0x47b4b4c9129046a013420e841723aa475c02183a9031a04a43d685fb22b6074410740378036420c0a887d5002e00a48ef810302ce013cbb2915b0c7247b420982292d325a2442e912923aa3aa47ba4029800a023485f802901ba005c080800301ea3f6c07d8f75007a11fc8f1840f018e11b4045846f23ae0fd401b808901ce5a1cbb2828501fb08348ad40e7802e00a407d8f75000a023485f80dd0202000c07a8fdb007a11fc8f1840f018e11b423791d72862475421f808b07ea0e9c3e9884d0f11031e00d9083021e53c43e987e92eb65a7c114821b23ae025e8f692bd22b500a623f802923ce478c207801b2106054404690bf021e00140278ee90a0a475402180e71fb6026c07285cf0f1a1ebc3df91d70fd61f3c43a82570276031c8f5851b01fa025c8f684ad0aae4744320863f064a177429340fd802e059c00d9083083629d45878e59047a25748d540e7802e00ee0d191ea8053479c8f1808d217e005c0b3801b2106085c0148f750a0a475401d91ed14ea475c2e780e1a3d603160d18fda8053479c014843f0a0a4752014c217002e006c84191e302a2023485f810f02ce47ac0d191d11fb603148d58841063a47b46948a750051031600b839900060a4411082fd22520c1c00c409781d60a8a046c075002d001600b800500eb06748f54005a3d6005c04690bf012e475c8f3853f0a72006c841810f00ea475423f91e30816054428b801702ce3bac00287270b5a095c24e91290fd61fbc17d888323561594a92981101ba29d411e839c812f42fc03a91d50752006c841810f08fe478c20581510a2e005c12b85e1031a1f9c3f587ef1096216c4418789077a1f5c2b284390c4611b425291ed23be040cc1b408d8b66479a00bc01708fe478a00bc01723aa01d628291e6807708a4112808d230d005e2a990f923d6026400b801b210605341db840b0076461c07e8075012e46ac0b480c50bea06548eb93cb0a3e0ea458896bd217e10e4a8040c5a3da089410f912922b60c1c982409981de03848ef8fdb0916031204bc017044602361349128807743e40768075044e00ec8d540758aa6005c0b1801b210643e40a6804f2d121fac03a93cb23ce5d1485f9543021e105cb4f91d680eb006c84190f9029a013cb4488811002102c0c3403b8452088410d912922b60c1c08f93fe802f47ac00d908321f205347ba80e723ce13ec28291e323aa102c00b93cb00ea42fc053810f011a025c01d809923ad00ee0019763007608a410d91ed0c1e456a01dc01b0076420a04bc08d23ce13ec00b93cb23c614148ea840b21f23dd4073816323d6006c841814d009e041404b851f23ae120c20b863d07ea0b2c26991ed074e46ac21c822b2129025e0468075014e2c2a046cf7500ea42fc87c801b2106029c073814d011901d68f384fb002e4f2c28291d523c63dd40b191eb0036420c87c814d03523f6c04b812b023a04548e885c7230e041431e8075253a475a08ec01b2106053408e412b8036420c241971f0255047600d908305de474423c93492ec6475c03a863d1d46000c08e915a822b43e400b801b23d6479c0d48fdb022a13ec9e5850523aa478c28384f51eea039c01e81632106013c7758517025605d48eb849d152246ac00c82df05a6134455488ff0302115c8f696f30a7905d68f1801b21060f4c03a94991eae10943a1864d027a1342095c46d09065b7c7f091d6802f479c28291d51eea058c8f58017087210fc8ef80ff0256011a00bd1e709f6478c28291d50816058c00d908321f2053407f80470a2e005cb5e4163a3d60a1c8f3415f8c62475200bc0170bc103ce07780f323bd050e07382ff1ee903ce07680e701c203148c38f751fb6131407940c59dd603b407380e1230e3dd47ed96d928ca113422d829c8037006c8f54083aa860b72029c5bd23cd006e0d090f9048a006c029814323c64f2c1cf81a7217e47440d5815b1fb6026c2e391870476041404180c5050a0a54bae915a8287069c85f90f90512479c89584fb206d014e0d390bf00a640dc08690f905120914b4740538036580a020d1ab04460804894401b8082006c81b803f21f20a240a182608083010429891e30a82475c20290f90a2e0a2412285990b223a748f381e5279501060b1801b206e14c48f1854123ae101402990f902b6145c1448245034e06ac85f91d11fb61e4c74e810d0b8e4f2c8c38175012647548f68051151218d49bd401b803614ec2a18eeb21f20a2412285170a62478c2a091d7080a0104140815f02b6069c0d58e9d217e47447ed93cb0f26479c2e38507230e11ec049810505960bec3b481f4803714ec2a18eeb21f20a2412285170a62478c2a091d7080a164474e91d12796479c283861b003501067758041225216b42a2428981c206ac7ed428182be09868d5853123c615048eb840500a643e40ad8517048a3a74a0d93cb230e024c997822b23d9091687c8eeb048a15140d381ab09b61c9ca4680a700ba3f6c8f1852b01c2056c8f38505050213d48ea804304c20a242a188810b5a11ec996912905f6088c8d54261ac0609160d380d280eb054428f91d523da101c01e804f048a461c14f898b2c1621244298855086e1f5c2fd85fd0c5a11b48ad826100e90a7e02791ed23aa147c0a88245230e154c203803d053e215443d8565302218d43d780e70732) (ReplayFast.packedGroup 6 0x3962004c005000e050c87c4007800a3bac01d8fdb01ca037c07191df1eea461c8f585b9078e479a002c01b2106001481b810b029600dc00b91e30036420c014851f23ae145c00e91df23d6103c0029037029600fc0278eeb0fbe4cb400391ab0bf20874113822b2252456c8c391ed03aa183c463800904d6492414d8486800f006c841804f000a40dc01f814b002e478c00e91df081e1f7c99680290a3e475c28b800727960e6400182290436025a014c01723c6006c8418005206e042c01e80290fb100f600d9083000a40dc0a5810b006f04b432b812e80531f9412b401da3d6006c8418005206e042c0a5801d21f202ac014401d800e168400e824123ad007600e80070b42005c8f1801b2106001481b810b0296013c202851f009200f4081803723aa010426884390cae10ca020c01723c6006c841851f080a001481b810b02964decab58051087218d4c1b91ec803b007400d801723c6420c02091d70a3e11b47ed8005206e411c00b91e3080a475c020c48323d5007600e91ea806f1074020401d800e005c01b91d700860072020c217008205b40264043802e478c00d90830a3e068c01ec005206e006c84180ab21d900de0038005206e006c841803721da00dc24985a1002e478c00d9083000a40dc085814b0a2e5a348ea812d0fbe213c00e80f9082e5c1426983a708721e2201bc017008600760d193ca800f0014003803723d6007401e81a30352034a021c005015606a42dc84170085007600b91e30036420c28f91d723d6145c207840b003900f600290370036420c0a580371fb6001c28b801723d6014c01e91ab0bf244a48f1851f23ae00fc0278eeb008e03ac2dc83f10c5203ecc1282690d3e098c00188cb255a089c1b1943126aa456c1d897a709626042029c0050c2a0a1c023403d802e478c00d9083006e147c8eb91eb0a2e001c0029037029600fc0b6804701d616e431491df01f617d48e8839923da000c36382290ec100de003801723c6006c8418005206e042c2f0801723c6006c8418005206e042c0a5840f0816104c20281f323be47548f691d701560ca48d58037027e1f9c3ed803d273e3aaa01ed6b324ee114431440378036420c775831f02fa456a003c03d002e478c00d9083000a40dc085814b009e145c8f5851f23ae04b43ef80072d565a2400ec15f23bd001e00d9083000a40dc085814b025a1f8c441801723c6147c8eb80730ad2007487c966f066a46ac1cc8006803b006c8418005206e042cb4740178036420c00290370216005c2d0801d21f203ccb478017003a001430a80eb23d5001e001821b045208848ad91ed000e44a200ec053002f47ac01b819d002e477c87c80ef006e016c002801d0c2a06a427b8fdb23aa006c8418005206e052c027801923a211e416f8eab0fb21f7c3e787e52e2207ac10b80fc803b005c8ef90f901de007201bc01723be001481b90bf006e43e4077912a806f42fc02d801723be006c8418005206e052c027816f00c60fc416e80fb09ee00dc8ea81a3003210247ed91d105be0d0c04d85871d5647b48ad87df0b260fca031d0bf0036420c00290370216052c096966f0fb21f3c3f881a31fb6474404d8075071237da02dc05b033a006c8418005206e042c0a58063025a1f643e7805b050a005c8ef90bf018a01d6072968680c7016c142801723be001481b801b2106018c85f8037034600647ed82df08be5a1a031c19d00b70a1400b91df0036420c00290370216052c77590f901de44ac85f805b1fb600a44988615013e13e400c82df2f1e3aac0c088ff0fb2048c13387cf02e21d7c03f8dc323ad016e002903721f203bc89581a9217d012601f8e57265a00643ef96fc806f03bc07280c521f1005e21180170086006c8418005206e00dc87c816f21e601248e84037802e42fc21191e72a863dd4021801b2106001481b810b029604b41f087d908721f3c01b40498e9a108c081816f009a00ac10b801b2106001481b814b2356012418e96e0808742fc002903701060fc200bc423000a005c055816f0206013400c8f3b068a0e7200bc0170a2e00f60029037003643b48414037884644c426884fd1eea11b41194017800a00f400b8043006e47aa021c4230e2a54d201ec423015605bca9a8103009a00ac00c8f3b073900de00d9083000a40dc085814b21f202640144017a3d6067487c801723cd007600d9083000a007481b4029815e04b200bc005206e5d142c58f75087212f488c4005802e001403a90be800b006c841810f002e00a48ef8103000a00dc02196d30846074c015813b007a0e72021c0170052477c00d908323c65a7c8f591d70b72090201ec02923be005c00d908308460bc403b81fc806f1fb441b803723c6005c01491df0206059c211804d042e006c84181d3000a5b4c3a6802b23560d0418e91d0806f005c070801b2106043c00b802923be040c0b3809b006e018c06f80e31eea461c049803d23aa107422a965b009a0344018850907a100f601491df002e059c04991ed0fda20dc3f3801b210600f48ad804323ae105c02d91ab063e5d82021c5fd031900f600b802923be040c0b3801b2106013c7759019045e105c8eb83a9031a1eb42fd81d1041e0a8414d84a10aa100de04d801b210605443f587d50fce043c00b802923be040c0b3804f2d0e0a1401b91870126)))) (q (q (ReplayFast.packedGroup 6 0x82404085f301965e5491d84ad123d013e1be826e807f0e1c0038395000a0aec0e780ff0dca000c28b81b913f2428c90591c9009e0334113803f15aa242c569870d01dd00fe18e814f05790016002819f000e04041538053033206840798aab00321c9cbd7803f006a0d2437292630112002201fc199033e001c08082a70342014c0798aab00325ebc0028395070a578c372825d1772000c1588ff321a6018c3ae894516e900160cf800702020a9c02981a1039200140798aab003200fcb018315072a0c4a002c19f000e0404153805303320684b0180f315560064bd78b7b022600140ef90b304e60d5c8c240059556580c2708b7b000a0d5c869400581c60012089cfa71e7a0d5c1398fd6820304041c181a102020e54068854502264a3c75c4113800e067c0d0805302020e542a28113022b1aeca02411381a20064a888aab02260a4432441139f9e3e4c1738fb2821719d4a0741018202001c0e58105041a08c401a4105aa220b1413c4101833e24e203ac6c100e903f61bb82bb001103ee0c9911081eb0d1c1a2804c81e70d9c7de828d1f8d03c6341825b04b2081a075c231045a0c3a00ec01d12b50386070839524c103860038395001203841a280eb01cd03be395943f0b4e16a44a2855f0ac24cca075c3951c0608dc93a972b2e8254a429a40e7956e08fc11b874d0a3a0dd410285372ac6070cb5440e5860e09e2070c74d02da0d4c1ca80070662038428e80e50e1200243a6879512725c8cc338e410346247c358920b21a623441ab8adf0c5e256a072c74d02da001c1a980e10a3a1c24395879515560954a6c88f30f66565c4ad40e1af5e521ca25819b155612bc4be40df8a1206fc39240dd80422be206ac2a712fa2aaa069c6931045034600c8ab6819b089c2764033a7fe0f34019802d03f206f2063c0c7049e03341b580fb2da26094afc9453006a524c1e5802a819b093c1b580c701f6093cb68803502da08dca298352818f031c01a40cb968e588c6d140c7849e207413c81d906d1031695193ff022e496a05ac0190e4e144c27484e700320cdc1c186292f860fc2057c72b019660b2055d88125e2138a050c37d00690266aed8460812f2bdc0108b4881271cfc123408d8b922752041c5b1078d01b6183806c81031bbc08d407f8e1623ea03ac53d0141011e21895b080831dfc16d403f8dfa0ce201dc5bb074900d61ce8007073d003601a93b4801715fc2c0804c800f002c9a48397000e00ec0e78399056660c43728077054601fc00c8727001a1c84014803f19560cec6538c7f18e20f640b5403f86ee3374625835f18a9002e03f801928a61c8403f801905be07240208397000e00ec0e7839902720b04163807906da0ffc01f83770016316a01fc9c1137a32ac9ad91b52116458c0a7821d2d3612ec8ff8093035a01d401f80288017001c39382b306ee2dec62a86b3001600a4023830f27ee078462993850e1e187c5248e130ed5002e4cc89950102002c30f815880ff00ec5654041858201040d081bb00762b5412a920a80b71e645a74041872e001c0cc81a100320104a578271009101060e78161003206640cf81a1072e0e6402d83111e761bf416b82e90582010419c405b8226073c0b08199033e06841cb8399058201e40209602809338bc869404180320db4bc49319245a07b41f2803880770e5c1cc803b02ce012400c805b05821c8403c836d000e0104b0181a100fe1b9404484e50ada611c041408b8ada1394c3a841d0986054a041c083011633741bb855c811707fc8b18bb9071e0e244f58cfc81132dec1bb825c81070f6c905407fa76a580a039c4e50ada0fac7ab4063a3920c6c8bc405b84860122027ce852415012601d8397073201240cc982700c60102024c0730076059c1cb8603009e0e64160804906da016a027c03b02ce0e642a28137008200cc0274075812606b43b84073a69200ec0b3839707321b94b018041045e0844804928f0066522a020c35d01a900ee02083970732001c01d807306ba066403a818b215e0c6c85c4075873200ec039835d033249d403a4077a8de0674a68407587320e5c01d8a2b000e010403f934924e20b0455585370712081455a8cdd001a0bb417281ff0f8e2afa039c03b072e614c039807706d201d403fc2c100932aac716804880ef07740274073872e0e6400c806385820db201dc03b033a482a01dc06300820e5c0038399236a0b940e7803b218a043445f87d90f9e1fc4029908b0642197c28b80752416001c0d18fe3013605ec1ac807280eb4d24160928c80e707ec159859f08da033414288dd06da2b02031c39900b70354029c1a12415013e1608fb0801b1cfc006879e808f09f437786f7001b00343b54043aa220622020c041207a0e6418d902c8083408402083970732011c021903c808f04040b09019045e068400c836d06223d2c37e86f70e060ce41f581c70a8d010e021804680930e245734047872e001c0208199200a0d5c1cc902d30a60dac186901b05c62ad2021c2c12a21010681e8fff073202d201fd1b524061d44906403d8dde29e201dd0c5031640f201bc57900f100a6657837718ad00760108146801718bc352868f0e565154c61938501020aa447488e711c2102c11088ad1132492c1978a1125da03c40ae82e300160e3c4b8401b8576114ca404017884e) (q (ReplayFast.packedGroup 6 0x1c2042c1b701c651940eb407f89de067409280e3008e01a203ec23f084e0ba2038d1791fe6428c82c9247092e48e4913821f02960322031c34906f600d202fc34f0015014e04d8090803b1b4400acb0b002a0074593401585162b2c02983c11642005456d8e11156e0d241c1838b0e6a1a9497788f711e622b43d9814100bd014e56d8e11156e0e2c39a925f00c6014c7808b3680c72b6c39a838b25de23cc3d9945500c501a634f944f00fa00e2031cadb1c222adc92f8b1c80bf515458e401595b6017c555801500c60e3439a86b325da23cc00e814306b62adc1c1977680c72b6c02f8aab071a1cd435992ed11e600740a1835b156e1ecc47b88ad0566256c34589330c3e1424a2a8c8502222ce200ac0ff0e6a2b6c02f8aab071a1acc97688f30f6623d444c88f7115a007403283830286256c345806328aa2ce40fb8015026611d200ac0150875018e39a81110aae018c292406595b62adc036895080bf00740a18adb00be019455b8383127252dc0d1920a80bf38ac00ecadb0516007439f928915562c8428b868b07da2adc4168aca803b2c84591828b0d1600b407f934900be10e4c1887090e5e155c00e878311ce22643a9862701ad017ec18851700d2037401680ff09a200cc2ab81e3060648c2029c68b00bd013e2848b4680434e84a08807e803b00740368ab724be008407f8afb0e121a2c58e84b309c5008656d868b005a00740368ab706e21d342c2925f00422b5459e873100a50086088804e803b0214010807101ba1c240368ab70e9a0074acb88e9115a02bc05b80fe815f138c7e897bb15dd0216c18820b00e3025c3a69831028501b6238828a80cb0d6c47983750dbe4cec92c4029822e00641598383074200a412180b71b1600641c19831037201941bb800880cb1a2c66484ad0b52223444488ad0f6621f4a2a97d280530064a29811700320e0c004837719f60ddc00c838305660e8401a81cb039229b401480df09725162016d3290b4213ac2cb87a52bb601949a49885016e073c19e802d0b764e3c555806d167e07fc58198fb0cee45e2036c5a100ca2b3a016c33d0b8a00b40578300805b019cb9f81b1005a5d4202dc3a1033625f2029c3830bb6016c5a781130d1e1c3c0428eee805f0b5c52e40258b2201c200bc1cb039e005c0128167005e0044c1880530b0650b428086cf09fe154c01a833100da04645898da316062cfc2fb870901960cb2029c77d00a500be0128007005e03043bf8f2d09f6068c085826f1de500be0178025002e13fc0b385830d9e106401a80e11c0603c496280c481c3001c59380e11b460fdc30440c1802e059c029c0350692132c09b402f802e5b4c211802b0069005e0038025072a0ecc0d184fb002e5b4ca0a802f0de2093406a402f8b3e122423693cf0872099439d40178346067400380d5002e000c7f89209248a43448e2941904561d72012c159006a05640e7801909fe001c012830701ea0d2421184fb121e4cfc05e88ce804b13ec0a980e5304a05640b380c1005a04dc27d802f00620944b6c84f30aa600140db93cf01d60c1c17d83450692014c43b827b2e82053c141854d1ba250644a086870c321ca46d18105004a0aa2075d3cf1272057c00b87e101d63b949b0415f9fd20f244a0850281cb056400c80e50069056627d99050ba2001400c8007077d054e234859124850546c7d80dc829f19b4340827a829b0c14af480f4828f577c0714029a4e200a20a2d27102e5022e938808a812f49c404b4143a4e21b1209fd271028904ee9388480827349c412e408da4e20232097d271086904b69388536825749c46534129a4e22f3a091d2711751047e9388a34823b49c469c411ba4e22d3208cd2711691045e9388da8822b49c46b94113a4e22d42087d27118e104369388cfc820b49c45e94101a4e2351a079d2711b2d03be9388b3a81cf49c467840e3a4e2162a00bc16f002d00de2be803681bb2ba40108b02819b167c12f40af82ca06d2048c10d272e04b2044d3e303463ee2040c1192d9a11ea034c0691b4501ce07a803480d3008457a40638c3e18bc2848c8480bf1a3c59b403b80760792029c1710ece1b3a027c0af190900fe00a95a680671ad407f401d803a03744ad400d807e00d4006803f000e07240e58033009e0064aaf80d4809f002437294530e4224e4027897d01120352027c10510ed00ce01f86e5001a00cc04881a3000e00140e481cb009e0064393856d0a9249cc1f2938929ea0c1c156887304f1013e0d1803f0dca00340198091039200140e5835301be01cc06593468067002400381c90396013407a82370032031c13c96d9013a233c125869f00661e4455f80e71d0d00ce11f8237000e031c13c826f12b65484304400d807e00140e5800d034600d4034802a801b00fc0028007039600d41a4802b003201a406a859900560d3c1a4800d00e64ae4019403f872a4ed401f81a3033a073c15d8395000a001c0e4804f05d20e1c00180d500a60a1402f856d00c613942c5838301a202040f38317019619341c84081a16e04da031d20921a247148508ff1021e038c152405f800e00fc0d180050576013c174811500a7001c06a80730425013e048803f034606742cc81cf057603fc00280070392072c87180d51cb22c8406a822d0dca145c30489e921da50e4027810b00be) (ReplayFast.packedGroup 6 0x1c8c288802d0d9e2a14213909b055e54d492e92e703e2497c01b8467007602f433a86b70d76181c23d859f01b607b409081ae806f00dc02b403b805600c401e858526a200b43678a8524be4974233849f04e600ea01ed25d03e206cc606402b805a00ac018925f24ba4d4411c8045011e195435c803c808b49740f8932326a208e41e786970d9e070404a80bd2ff500ae018925d26a208e41e786970796013402280870055013602681c1017e5fea022c3cf00d500f62a58032807704b40044031824e497c92e81e1184200c4644987b0e220b3417a882511ce520a01bc0410067006400a4031a4be3084c3d8379164100b692f802d0efe13949a883cf0e4600c43a19695266a14a413a8576806300b4272925d26a208e41e787230062144401986f70e92195404792a7049e0dba019c3cf09ca1c8c01885110a8a1dfc9a893fd008211eca4c808f05b204f430381cc80631dfc9f484e524ba4d4411c83cf0d2e1c8c2b6857125ce01343a4804108f60b6402c818f039a579c05f86b930ba207483e8365015900b692f802d00624d4492e8723079e497c019944525cd00ce2728511005a1df43a380808063497c27283cf24ba1c8c3a1969501021df4016d87b0032034456d8acf1c222d2a013c037005a009c01a402d806e380c1e295f9001e60c4016803100ae00cc0388703260100ce01b95f91c0600c402b83c50786562a018c0371c060f140079831058200b42688033155647e401895db2bf20b8455b803b026e021c7d880db008900ee8ed90491e8a27dc1759493226500de00786e50029003e01a823b006e003c0b882c928a601e400581f4801f00dc0078035296a537c548931e806f003c160826f2411003e1608035004e0054137800f02e215b403c400f800e009400780c3241616641fc8439000e030c77e90fd2406482c041815b0f923dea013c2c9078a139c11d94b529be2a4401380e3008e0f0c01e81711bd1009e003803700c1008e30f862f2fb9007e016807d003e008c008801701120d24013402380fa007c011873f0e36009e00c8b1280471cfc38d807d2512528c9a4802314b6006403b81a301a9008e0168065006a0d441a7873f25124d2452d800705661c6c00f807d0f461af4350866929460b2403c85f100320a8c013934501b6327c01140278076009c08e8d331a621c3cc56403b82462e8c5ae98ad1741009e63a8d6d095a17340ff8eb722c63f04873917122ea0a4c0ad91770f9200ec7b2401f8136009c042807f00fa1cfc94494a32692296c00f809103fe45d48b185590a3e0e248389603034e06840d59021215e439c7e0818300a50246013801f07b2026c39f92892692296c03f87a30d7a00b438d8bdf01260024032809112f9024e3d186bd021e0de45634091a9461cfc3d186bd0346009c00f83d9013601f438d8bdf00ee043c01681a900ca0024a6883751895007e04d873f25124d2452d8091004e021403f807d2946024c00f91f722d207fc14a8fe703524d140d181ab218e3dfc881876f212d007e04d873f25124d2452d8091004e021403f807d0f461af433c94a32ec65a5c929953d026225f48968771003e1bbc00381970c42030c63583891989024e25680970c3e18840498c8503fe0b3a048c09b0e7e4a249a48a5b004e01fc03e87a30d7a1df404880a107b231b40ff871901326252050d16903fe322204dc07d002e026c03bc0770741026e016807d002e02240b8857f00f1022601a80650745009e03e8027269200446cd40278e7e1c643b4861f312a0244042807f00fa1e8c35e86a125124d24016877d0e36026c26f8089051a000c31e8007004e0c9c651812b05ee2f9a04dc7630133137c52d8214812301f439f87a30d7a4d241fd953d2751021601683b480ff1cfc944802d175a01f403f80110e7e1e8c3509289269202145bd80910132026c1918096813712b40948b5f06ea0c8c6e5409980fa0fb403f4097895a02c414788cc81231cfc94487a30d7a2e3a044d3f523ed02160318019013101fe39f9289176101f62cd94a280e30aac309406580ca0aec03e8b2680cb01fc038837d1b461cac15d82c107060194555407180e201fc15d82b306e203fc03b86a50b320214345971d1645021608d83df012e60b405584ad11ee03bc456896b26a101fe1c993b500ed01f6372807680e301c4aea807680e301c403bc37d05760052038c38300320e4c55b93b506fa0b0456d8aab04de256cc6d814280d3003400b405f800e031a00bc05f002a005c050405f802e00641c18034802f073c0b780170206108c026834f002e108c0069534802f00340b7805f26c20abc6f4807100fa0e5400b80e100ee123470195f902fe07b200bc07f072a017ca9a841f02de4d841578de900e2006400b8e0301e24b1200bd535083e005c05a84ef0032001c004800502de4d841578de9010a011c034802f08ea066c0ce86892a2263ec0c8897d0165021665b8377027d01fe038805f2a6a107c9b082af002e01f421c807701c602d203bc16f1bd20384246819b033a06440a8405f8396017a038c0710bfe0e5403b801480e34d24c18938f002e01f40b79535083e07d40038005072a01dc6a58015016a13bc038819d00fe00bc07182d505f209b2038d535083e005c03b8015016a4d8404482af269260c49c787a70cd202140cd861d0c22))) (q (ReplayFast.packedGroup 6 0x1144a7a8021030202a400380371e250086009800f00025b4c00c924301c61144a7a8457005a005c01080f1289500860818417085a12142eb803a80375d149214017801e005c0e29242802f0124020400f8002003400b81cb000a001c0078f2d00321c9c01b802101ea006c0f7830707e2038c34f802b009e52b2015c0370002001c009800f00420064210920b0662002400180290046023200dc1b700325d0413c9529013a055426483812db2006c22e827f005e53d41f182ac804300dc01a400f801e00040cd81990026012c01e802b000e003491c84ad0042106c6ab403d80d20002015c0010336066401e802b31f61524010c203004100f600080190077072c039402b80020e5400980010336066400380030df60ae41f740018026006401594b7057600d4198800928a60154071800100762ee41a38727007a00a40018efd00f263a481740018026000400c8055057600ac01a83310012514c2cf9867007600f40148bb90d72000c77e90fd07ce146201dc023027500ce07389bf0219008e36c8709128a0ddc4738023007653da015c0130002006402980550b3660c4071801d24be00ac08086d911ce226469f89591a5900ae01580f3118a0452015c6d90e12620c4748557115a138c6b54001801e0004009804b0056011c323402b8002004c018805501c610e42288459014e30dc185804d060a38947c582bf05e6434c0ae81852202437c205822300561b8c88189e700660194001402b80ba3ebc13b93870f966012000c0310026012c02a802b034a000402288f12416128cba286e301f2019c02b9755040602345dc808900861a2c36c80f50d4a23a4261841d115a051436688a901460acc13c4045800200ac052803100aa13ec47f80e32d6e02247968345068e055c02286e50021011602a8013008a519422792a90ada211cc7a400180560294018801300aa4f8c06c80cf00a213ec79688ff01c65adc0ab80590ada00042b8807a80b3038c066874b089e5f2a028c1a50026012c02a88f11e5a5d1401686e309a2014426c843908a20a74212800300664444923921b244e086411489e6805723fcaaa802b00aa13ec0da81e9269a027c00080ba8057016402a80130096038c0159555006223c479694f52e8a115c0c08f8b015201d4a9880891ba20e4c07d800880b30154009804b01c600ac018872700b6017c27d8f2d008a18ec3a482af006e00d402c81da80bf0154009804b01c600ac018872711e23cb4a7a84570aaa1ae40da8089150a1754c749388805713dc015405b80aa038c018872700b65d1422b864b1e5a53d42aa825f026a022418086e5029a022c361405b80aa038c009804b006223c40238f2d00b2016c00080bb006a02fc07a405b80621c9c0098011008a1d2c31d4059811e15b41804057b062019a02ac00f0576125425580f70c29014e009800f0095008624c8020802700dc009405188ae0fe2009c0130031013e0718147017a0152026c0012d09012e1da8cd91b1603f40974047876623c2022c015006e02ea021ccd719020e245d54021997e0474632832b1a75005600a8047008a00840214045808a011e0078adb0dca0cfc5934045abc600c2021c0630efe1d0c006808906a214a40839274802b003c00a4041806e002200ec117004e60c49a48d9d1a8a1b946b8801d012e187c3108d9526a2344c06983b7075500f609d803d00822f6467d8dd5164e00a41bb8296808300c45dc873325d623dc452804104922d045558ebd0c3e013a020cb7b19ba5de4be98ebc807b2ee46588c570e660924568403b8e565fa201cc11506ee3332015c45111e1003ea298019004e00dc015800e806f0e0c1be8030806703a40768f5e80630064068801500620dc4372800b164e0a2c3888e2b0f3900c6004801900da0342017c01f0585009eaed9289004e514c025402d8896038a013c28528a652d41be934924ea20ec00c805b06fa009a015c37d00bd00862c883e8803f13a4017400f801e0e82009c3490069002e005801f00620a62005c02d1ade007c6d1802b1b12155cc3d8709191200cc00588e7113205e496d8c210c3e004ca238d9b004214246c94013803e368cc3d802b1b121c240168d6f191200cc00588e71132238494081791842514c1dc8c3b06620e0c160801303460e6a019c03330f500ae2d0802d0055007ec3d801f006700c4019402b8da22c8200fc01f19be00b4644802b06e60dec1a4972500de580c021402ba90e0dca00fc02b003e00da015c355191202e41c4802a806f369c64482d1005a35bc39e9815001500cec3f8cde805b00b4018d45306e500b666f802d30fe61ea016c00b11c24a045908cdf30f60ddc01693dd077100b666f8c8930f6369c1958b20801761ec9d08cc71b26002c688402b97624a2c6d3400b8e461a5c92e83cf005a497c018802b03e200f42c2800b09d2139c02a8057055a02f4232894b1e260df4019400b805600b4018925d03e2497c9a88239079e1a5c391851100764cd4005875b2a7a02fc023803708ce579c07c80330082094c01c8575244500de92e9351079e00c4391851100761d6c01681f124be00da01dd351079e00c43918511084e00ac016803d0b0a49740f885db25ce54d43678149008a18143a2860b0076167c02b844f20b2489c90d825f02120142022c02b006200f42c29351079e) (q (ReplayFast.packedGroup 3 0x1b94008923f0aae000c37281148003004c00180270096003408080310002001c3728005033a00e400f88c5007e03ca006c003004e0ddc0068c4b001e511c3728cdd063232fa007c0130006009c02586d911d61edc00081b90b4e155c2cd8cbe801b004c001802700961b6447587b7000206e425685a8800700040098019001e0aec0ce81a103460024a46804b002e000c00681cb039201a401d803507fe0cc4010801b006a0cc402e948d1272037c0468139218a480c019908b056a0adc0bb85610aae047cbfb40218046006e49c8028802f001c000400f801e0034000400f8002005c007801900265b4c00d924301c6) (ReplayFast.packedGroup 1 0x15001600042d086d1000200940e780018576000c009801d0012000cc18800d0002004c00180270096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36080 : (runProg 6 (evenMask 217) (s36080,get4 s36080 0) p36080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36080 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,Z7062,(R u1 Z4 1)⟩,⟨Z938,(R (R Z4522 u45 45) u109 109),(R (R Z7787 u46 46) u95 95),Z938⟩,⟨(R u4 Z1822 4),Z5356,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z6042,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z165 68),Z3729,(R Z7253 u46 46),(R u68 Z165 68)⟩,⟨(R u86 Z1127 86),Z4690,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2007,(R Z5480 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2750 117),Z6350,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3963,(R (R Z7467 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1322,(R Z4854 u78 78),Z1322,Z1322⟩,⟨(R u106 Z2178 106),Z5657,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2943 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4291,Z7641,(R (R Z650 u78 78) u109 109)⟩,⟨(R u86 Z1531 86),(R Z5231 u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u106 Z2284 106),Z5809,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6870 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3550,(R (R Z7106 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z4589 u45 45) u109 109),(R (R Z7822 u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z5393 u45 45) u109 109) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,Z6106,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z207 65),Z3786,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1162,Z4729,Z1162,Z1162⟩,⟨Z2029,(R Z5498 u91 91),Z2029,Z2029⟩,⟨Z2806,Z6410,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4019 u45 45) u78 78) u109 109),Z7510,(R u65 Z430 65)⟩,⟨Z1351,(R (R (R (R Z4879 u45 45) u78 78) u109 109) u120 120),Z1351,Z1351⟩,⟨Z2204,(R Z5698 u120 120),Z2204,Z2204⟩,⟨(R u121 Z2979 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4328 u91 91),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u79 Z738 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5279,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2454,(R (R Z5831 u45 45) u109 109),Z2454,Z2454⟩,⟨Z3254,(R (R Z6916 u64 64) u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,(R Z7149 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,(R (R Z4624 u45 45) u109 109),(R (R Z7848 u64 64) u128 128),Z1018⟩,⟨(R Z1945 u46 46),(R Z5412 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2692,Z6190,Z2692,Z2692⟩⟩,⟨⟨(R Z276 u78 78),Z3830,(R (R Z7366 u46 46) u95 95),(R Z276 u78 78)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4798 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2056,(R (R Z5534 u45 45) u109 109),Z2056,Z2056⟩,⟨(R u117 Z2848 117),(R Z6482 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4190,Z7573,(R Z518 u15 15)⟩,⟨(R Z1419 u32 32),(R Z4895 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2233,(R (R Z5727 u45 45) u109 109),Z2233,Z2233⟩,⟨(R u121 Z3027 121),Z6733,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4363 u91 91),(R (R Z7722 u64 64) u128 128),(R Z780 u15 15)⟩,⟨(R u106 Z1740 106),Z5298,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2498,Z5852,Z2498,Z2498⟩,⟨Z3353,(R (R Z6970 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3671,Z7197,(R u4 Z147 4)⟩,⟨(R u86 Z1105 86),(R (R Z4645 u45 45) u109 109),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1971,(R Z5447 u91 91),Z1971,Z1971⟩,⟨(R u53 Z2729 53),(R Z6282 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3873,Z7415,(R u4 Z339 4)⟩,⟨Z1291,(R (R Z4822 u78 78) u120 120),Z1291,Z1291⟩,⟨(R u57 Z2099 57),(R (R Z5563 u45 45) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2927 57),Z6550,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4244,(R (R Z7602 u47 47) u95 95),(R u68 Z577 68)⟩,⟨Z1473,(R Z5204 u120 120),Z1473,Z1473⟩,⟨Z2261,(R Z5749 u120 120),Z2261,Z2261⟩,⟨Z3092,Z6798,Z3092,Z3092⟩⟩,⟨⟨Z864,Z4414,(R Z7759 u46 46),Z864⟩,⟨Z1790,(R Z5318 u91 91),Z1790,Z1790⟩,⟨Z2581,Z5966,Z2581,Z2581⟩,⟨Z3418,(R Z7007 u95 95),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z7073 u95 95),(R u1 Z9 1)⟩,⟨Z950,Z4530,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z950⟩,⟨(R u4 Z1831 4),Z5366,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2646,Z6058,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z169 68),Z3759,(R (R Z7262 u47 47) u95 95),(R u68 Z169 68)⟩,⟨Z1131,Z4697,Z1131,Z1131⟩,⟨Z2011,(R (R (R (R Z5484 u45 45) u91 91) u109 109) u120 120),Z2011,Z2011⟩,⟨(R u53 Z2754 53),Z6370,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z387,(R Z3988 u78 78),(R (R Z7478 u64 64) u128 128),Z387⟩,⟨Z1329,(R Z4858 u78 78),Z1329,Z1329⟩,⟨(R u106 Z2182 106),Z5662,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2947 57),Z6646,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,Z4301,(R Z7654 u95 95),Z657⟩,⟨Z1564,Z5247,Z1564,Z1564⟩,⟨(R u106 Z2391 106),(R (R (R Z5819 u45 45) u109 109) u120 120),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3183 u46 46),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R (R Z7117 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z4604,(R (R Z7832 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1871,Z5397,Z1871,Z1871⟩,⟨Z2672,Z6126,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z218 65),Z3795,Z7305,(R u65 Z218 65)⟩,⟨(R Z1177 u95 95),(R Z4773 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2035,(R Z5502 u91 91),Z2035,Z2035⟩,⟨(R u53 Z2810 53),Z6425,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z452,(R Z4026 u78 78),(R (R Z7530 u64 64) u128 128),Z452⟩,⟨Z1363,(R Z4883 u78 78),Z1363,Z1363⟩,⟨Z2216,Z5705,Z2216,Z2216⟩,⟨Z2999,(R Z6702 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4338 u45 45) u91 91) u109 109),Z7692,(R u79 Z746 79)⟩,⟨(R u1 Z1663 1),Z5283,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5835 u45 45) u109 109),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3263 u95 95),(R (R Z6931 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3632,(R Z7159 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4629 u45 45) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1950 u46 46),(R Z5419 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2706,(R Z6218 u46 46),Z2706,Z2706⟩⟩,⟨⟨Z304,Z3837,(R Z7384 u46 46),Z304⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z4804 u78 78) u91 91),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2061,Z5539,Z2061,Z2061⟩,⟨(R Z2880 u64 64),Z6494,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,Z4210,(R (R Z7577 u64 64) u128 128),Z546⟩,⟨(R u96 Z1433 96),(R (R Z4899 u78 78) u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2237,(R (R Z5731 u45 45) u109 109),Z2237,Z2237⟩,⟨(R u121 Z3039 121),(R Z6744 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4378,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u106 Z1749 106),Z5302,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2506 u128 128),(R Z5859 u120 120),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3373,Z6980,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3682,Z7217,(R u4 Z151 4)⟩,⟨(R u86 Z1114 86),Z4652,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1975,(R Z5457 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2737 117),Z6298,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3877,Z7428,(R u4 Z346 4)⟩,⟨Z1304,(R Z4838 u78 78),Z1304,Z1304⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5568 u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2931 121),(R (R Z6567 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4252,(R (R Z7617 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R Z1495 u95 95),(R Z5213 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2268 u42 42),(R (R Z5789 u45 45) u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3099 u128 128),(R (R Z6828 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z887 u22 22),Z4472,(R Z7766 u47 47),(R Z887 u22 22)⟩,⟨Z1796,(R (R Z5323 u91 91) u120 120),Z1796,Z1796⟩,⟨Z2585,Z5986,Z2585,Z2585⟩,⟨Z3425,(R Z7023 u46 46),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,(R (R Z7081 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z967 u91 91),(R Z4538 u120 120),Z7803,(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5382 u45 45) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z6082,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z173 68),Z3763,(R (R Z7271 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1137,Z4708,Z1137,Z1137⟩,⟨Z2020,(R Z5488 u91 91),Z2020,Z2020⟩,⟨(R u53 Z2759 53),Z6379,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z3996 u78 78),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u1 Z405 1)⟩,⟨Z1337,(R Z4871 u78 78),Z1337,Z1337⟩,⟨(R u106 Z2186 106),(R (R (R Z5683 u45 45) u109 109) u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2953 57),(R Z6658 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z664,Z4306,(R (R Z7666 u64 64) u128 128),Z664⟩,⟨(R (R Z1574 u15 15) u32 32),Z5261,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u79 Z2434 79),(R (R Z5823 u45 45) u109 109),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3208 u128 128),(R Z6892 u95 95),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z7131,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4610,(R (R Z7836 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z5402,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,Z6150,Z2678,Z2678⟩⟩,⟨⟨Z237,Z3801,(R Z7339 u46 46),Z237⟩,⟨(R Z1181 u95 95),(R Z4783 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2040,(R Z5507 u91 91),Z2040,Z2040⟩,⟨(R u53 Z2820 53),(R Z6438 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4038 u78 78),Z7550,(R Z466 u42 42)⟩,⟨Z1394,(R Z4887 u78 78),Z1394,Z1394⟩,⟨Z2222,Z5719,Z2222,Z2222⟩,⟨(R u57 Z3003 57),(R (R Z6712 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4350 u91 91),(R (R Z7702 u47 47) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u65 Z1698 65),(R (R (R Z5288 u45 45) u109 109) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,(R Z5839 u120 120),Z2482,Z2482⟩,⟨Z3325,Z6953,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3639,(R (R Z7166 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4637 u45 45) u109 109),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1961,(R Z5424 u91 91),Z1961,Z1961⟩,⟨(R Z2715 u120 120),(R (R Z6232 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u79 Z316 79),Z3858,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u79 Z316 79)⟩,⟨(R u57 Z1248 57),(R (R Z4810 u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2077 u120 120),(R Z5555 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2885 u64 64),Z6510,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4222 u45 45) u109 109),(R Z7585 u47 47),(R u4 Z555 4)⟩,⟨(R u96 Z1439 96),(R Z4903 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2241,Z5736,Z2241,Z2241⟩,⟨Z3072,(R Z6775 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z811,(R (R Z4392 u45 45) u109 109),(R (R (R Z7740 u64 64) u95 95) u128 128),Z811⟩,⟨Z1761,Z5306,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5865 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3384,Z6990,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3691,(R (R Z7226 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u86 Z1118 86),Z4674,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1990,(R Z5462 u91 91),Z1990,Z1990⟩,⟨(R u117 Z2741 117),(R Z6314 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3881,(R (R Z7443 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1311,(R Z4844 u78 78),Z1311,Z1311⟩,⟨(R u106 Z2164 106),Z5575,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2935 121),(R (R Z6586 u46 46) u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4265,(R (R Z7622 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1500,(R Z5219 u91 91),Z1500,Z1500⟩,⟨(R u106 Z2272 106),(R (R Z5793 u45 45) u109 109),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3103 u128 128),(R Z6844 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u86 Z897 86),Z4489,(R (R Z7773 u47 47) u95 95),(R u86 Z897 86)⟩,⟨Z1805,Z5333,Z1805,Z1805⟩,⟨Z2607,Z6010,Z2607,Z2607⟩,⟨Z3441,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3540,Z7093,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z4548,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5388,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2662,(R (R Z6098 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),Z3778,(R Z7279 u46 46),(R u1 Z180 1)⟩,⟨Z1155,(R Z4719 u120 120),Z1155,Z1155⟩,⟨Z2025,(R Z5493 u91 91),Z2025,Z2025⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6394,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4015 u78 78),(R (R Z7500 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1343,(R Z4875 u78 78),Z1343,Z1343⟩,⟨Z2191,Z5687,Z2191,Z2191⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4315 u91 91),Z7676,(R u79 Z732 79)⟩,⟨(R u96 Z1649 96),Z5266,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u79 Z2445 79),(R (R Z5827 u45 45) u109 109),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R Z3233 u64 64),Z6904,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7141 u46 46) u95 95),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z4616,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1924,Z5407,Z1924,Z1924⟩,⟨Z2684,Z6170,Z2684,Z2684⟩⟩,⟨⟨(R Z251 u22 22),Z3826,(R (R Z7352 u64 64) u128 128),(R Z251 u22 22)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4792 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2047,Z5525,Z2047,Z2047⟩,⟨(R u117 Z2844 117),Z6450,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R Z4042 u78 78),(R (R (R Z7565 u47 47) u64 64) u128 128),Z493⟩,⟨Z1409,(R Z4891 u78 78),Z1409,Z1409⟩,⟨Z2226,Z5723,Z2226,Z2226⟩,⟨(R u57 Z3013 57),(R Z6722 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,(R (R Z4356 u91 91) u120 120),(R (R Z7711 u64 64) u128 128),Z758⟩,⟨(R Z1734 u42 42),Z5292,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2489,Z5845,Z2489,Z2489⟩,⟨Z3339,Z6965,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3645,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4641 u45 45) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R Z5429 u91 91),Z1965,Z1965⟩,⟨(R u53 Z2721 53),Z6266,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3862,Z7399,(R u79 Z327 79)⟩,⟨(R u121 Z1279 121),(R Z4815 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u120 120),(R (R Z5559 u45 45) u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2918 57),(R Z6534 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4234,(R Z7593 u46 46),(R u4 Z563 4)⟩,⟨Z1455,(R (R Z5200 u45 45) u109 109),Z1455,Z1455⟩,⟨Z2249,Z5741,Z2249,Z2249⟩,⟨Z3076,Z6787,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z845 65),(R Z4408 u120 120),Z7754,(R u65 Z845 65)⟩,⟨Z1782,Z5311,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5871 u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,Z6999,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3722,Z7242,(R u68 Z161 68)⟩,⟨(R u86 Z1123 86),Z4681,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2002 u47 47),(R Z5476 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2745 117),(R Z6334 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3885,(R (R Z7452 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1316,(R Z4848 u78 78),Z1316,Z1316⟩,⟨(R u106 Z2174 106),Z5584,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2939 121),(R Z6594 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z607,Z4278,(R (R (R Z7631 u47 47) u64 64) u128 128),Z607⟩,⟨Z1519,Z5226,Z1519,Z1519⟩,⟨(R u106 Z2279 106),Z5800,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6853 u47 47) u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z914,Z4502,(R (R Z7783 u46 46) u95 95),Z914⟩,⟨Z1815,Z5338,Z1815,Z1815⟩,⟨Z2611,(R (R Z6026 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3458,Z7042,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7064 u46 46),(R u1 Z5 1)⟩,⟨Z940,Z4526,(R (R (R Z7790 u64 64) u95 95) u128 128),Z940⟩,⟨(R u4 Z1825 4),(R Z5359 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z6046,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z166 68),Z3732,(R (R Z7256 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u86 Z1128 86),Z4692,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2008,(R (R (R Z5481 u45 45) u91 91) u109 109),Z2008,Z2008⟩,⟨(R u117 Z2751 117),Z6354,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3982 u78 78),(R (R Z7473 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1325,(R (R Z4855 u78 78) u120 120),Z1325,Z1325⟩,⟨(R u106 Z2179 106),Z5658,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2944 121),Z6630,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z653,Z4294,(R (R Z7642 u64 64) u128 128),Z653⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5232,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2293,Z5814,Z2293,Z2293⟩,⟨(R Z3180 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3563,Z7112,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R (R Z4590 u45 45) u109 109),(R Z7824 u47 47),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R Z5394 u45 45) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,Z6110,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z208 65),Z3787,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1165,Z4730,Z1165,Z1165⟩,⟨Z2030,(R (R Z5499 u91 91) u120 120),Z2030,Z2030⟩,⟨(R u53 Z2807 53),(R Z6414 u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R Z7511 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1352,(R (R (R Z4880 u45 45) u78 78) u109 109),Z1352,Z1352⟩,⟨Z2209,Z5699,Z2209,Z2209⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6690 u46 46) u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4333 u91 91),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u79 Z740 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5280,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2472,(R (R (R Z5832 u45 45) u109 109) u120 120),Z2472,Z2472⟩,⟨(R (R Z3259 u95 95) u128 128),Z6919,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3609,(R (R Z7151 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R Z4625 u45 45) u109 109),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z1023⟩,⟨Z1947,(R Z5413 u120 120),Z1947,Z1947⟩,⟨Z2694,Z6206,Z2694,Z2694⟩⟩,⟨⟨Z281,Z3831,(R (R Z7367 u47 47) u95 95),Z281⟩,⟨(R u96 Z1213 96),(R (R Z4799 u78 78) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2057,Z5535,Z2057,Z2057⟩,⟨(R Z2857 u120 120),Z6486,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4196 u91 91),(R Z7574 u46 46),(R u79 Z526 79)⟩,⟨(R Z1420 u32 32),(R Z4896 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2234,(R (R (R Z5728 u45 45) u109 109) u120 120),Z2234,Z2234⟩,⟨(R u121 Z3028 121),Z6734,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4364 u91 91),(R (R Z7726 u64 64) u128 128),(R (R Z781 u15 15) u32 32)⟩,⟨(R u106 Z1743 106),(R Z5299 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2503 u128 128),Z5854,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3672,(R (R Z7201 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u86 Z1108 86),(R (R Z4646 u45 45) u109 109),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1972,(R Z5452 u91 91),Z1972,Z1972⟩,⟨(R u53 Z2732 53),Z6286,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3874,Z7417,(R u4 Z340 4)⟩,⟨Z1299,(R Z4823 u78 78),Z1299,Z1299⟩,⟨(R (R Z2105 u42 42) u45 45),(R (R Z5564 u45 45) u109 109),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u57 Z2928 57),(R Z6558 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4245,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u68 Z580 68)⟩,⟨Z1478,Z5207,Z1478,Z1478⟩,⟨(R Z2264 u42 42),Z5750,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3093,(R Z6809 u95 95),Z3093,Z3093⟩⟩,⟨⟨Z873,Z4415,(R (R Z7762 u64 64) u128 128),Z873⟩,⟨Z1792,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1792,Z1792⟩,⟨Z2582,Z5970,Z2582,Z2582⟩,⟨Z3420,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,Z7077,(R u1 Z10 1)⟩,⟨Z956,Z4532,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z956⟩,⟨(R u4 Z1833 4),(R Z5369 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2647,Z6074,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z170 68),Z3760,(R (R (R Z7264 u64 64) u95 95) u128 128),(R u68 Z170 68)⟩,⟨Z1132,Z4698,Z1132,Z1132⟩,⟨Z2012,(R (R (R Z5485 u45 45) u91 91) u109 109),Z2012,Z2012⟩,⟨(R u53 Z2755 53),Z6374,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3989 u78 78) u91 91),(R (R Z7482 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1331,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1331,Z1331⟩,⟨(R u106 Z2183 106),(R (R Z5672 u45 45) u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2948 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z658,Z4302,(R (R Z7656 u46 46) u95 95),Z658⟩,⟨Z1566,(R (R Z5250 u45 45) u109 109),Z1566,Z1566⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5820 u45 45) u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3204,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,Z7126,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4605 u120 120),(R Z7833 u46 46),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z5398,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2673,Z6130,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z219 65),Z3797,(R (R Z7306 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1178,(R (R (R Z4776 u45 45) u78 78) u109 109),Z1178,Z1178⟩,⟨Z2036,(R (R Z5504 u91 91) u120 120),Z2036,Z2036⟩,⟨(R u53 Z2817 53),Z6426,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z461,(R Z4028 u78 78),(R Z7533 u95 95),Z461⟩,⟨Z1364,(R Z4884 u78 78),Z1364,Z1364⟩,⟨Z2217,Z5707,Z2217,Z2217⟩,⟨(R u57 Z3000 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4340 u45 45) u91 91) u109 109),(R (R Z7696 u64 64) u128 128),(R u79 Z749 79)⟩,⟨(R u1 Z1668 1),Z5284,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5836 u45 45) u109 109),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3317,Z6934,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3633,(R Z7160 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4633 u45 45) u109 109) u120 120),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1952,(R Z5420 u91 91),Z1952,Z1952⟩,⟨Z2707,(R Z6222 u47 47),Z2707,Z2707⟩⟩,⟨⟨(R Z306 u15 15),Z3840,Z7386,(R Z306 u15 15)⟩,⟨Z1235,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z1235,Z1235⟩,⟨Z2065,Z5540,Z2065,Z2065⟩,⟨(R Z2881 u64 64),(R Z6498 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4217,Z7578,(R u4 Z548 4)⟩,⟨Z1435,(R (R Z4900 u78 78) u120 120),Z1435,Z1435⟩,⟨Z2238,Z5732,Z2238,Z2238⟩,⟨(R Z3050 u91 91),Z6746,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4380,(R (R Z7732 u64 64) u128 128),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1750,(R Z5303 u120 120),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5860,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,(R (R Z6981 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3683,Z7220,(R u4 Z152 4)⟩,⟨(R u86 Z1115 86),Z4656,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1976,(R Z5458 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2738 117),Z6302,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3878,Z7429,(R u4 Z347 4)⟩,⟨Z1305,(R (R (R Z4841 u45 45) u78 78) u109 109),Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z5570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4253 u91 91),(R Z7619 u46 46),(R u68 Z587 68)⟩,⟨(R Z1497 u95 95),(R (R (R Z5214 u45 45) u91 91) u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2269 106),(R (R Z5790 u45 45) u109 109),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3100 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z888,Z4478,(R (R (R Z7767 u47 47) u64 64) u128 128),Z888⟩,⟨Z1799,(R Z5326 u91 91),Z1799,Z1799⟩,⟨Z2598,Z5990,Z2598,Z2598⟩,⟨Z3427,(R (R Z7026 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,Z7084,(R u1 Z14 1)⟩,⟨(R Z968 u91 91),(R Z4540 u120 120),Z7806,(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z5385,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,(R Z6086 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z174 68),Z3764,Z7272,(R u68 Z174 68)⟩,⟨Z1143,(R Z4713 u120 120),Z1143,Z1143⟩,⟨Z2021,(R Z5489 u91 91),Z2021,Z2021⟩,⟨(R u53 Z2761 53),Z6382,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4004 u78 78),(R (R Z7488 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1338,(R (R Z4872 u78 78) u120 120),Z1338,Z1338⟩,⟨(R u106 Z2187 106),(R (R Z5684 u45 45) u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2955 57),(R Z6662 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z666,Z4310,(R (R Z7672 u64 64) u128 128),Z666⟩,⟨(R u96 Z1643 96),Z5262,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2435,(R (R (R Z5824 u45 45) u109 109) u120 120),Z2435,Z2435⟩,⟨Z3209,(R Z6898 u47 47),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R Z7133 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z4612,(R (R Z7837 u46 46) u47 47),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5403,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2679,(R Z6158 u47 47),Z2679,Z2679⟩⟩,⟨⟨Z243,Z3803,(R Z7340 u47 47),Z243⟩,⟨Z1182,(R (R Z4784 u78 78) u91 91),Z1182,Z1182⟩,⟨Z2042,(R Z5508 u91 91),Z2042,Z2042⟩,⟨(R u53 Z2821 53),Z6442,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4039 u78 78),(R Z7553 u46 46),(R u106 Z476 106)⟩,⟨Z1398,(R Z4888 u78 78),Z1398,Z1398⟩,⟨Z2223,Z5720,Z2223,Z2223⟩,⟨(R u57 Z3010 57),Z6716,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4352 u91 91),(R Z7703 u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u65 Z1700 65),(R (R Z5289 u45 45) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,Z5841,Z2484,Z2484⟩,⟨Z3331,(R Z6956 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3641,(R Z7168 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4638 u45 45) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,(R Z5425 u91 91),Z1962,Z1962⟩,⟨Z2716,Z6234,Z2716,Z2716⟩⟩,⟨⟨(R u79 Z321 79),Z3859,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u79 Z321 79)⟩,⟨(R u121 Z1268 121),(R (R Z4811 u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,Z5556,Z2078,Z2078⟩,⟨(R u57 Z2914 57),Z6514,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4224 u45 45) u109 109),Z7586,(R u4 Z557 4)⟩,⟨(R Z1444 u91 91),(R Z5193 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2242,Z5737,Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4398,Z7742,(R u1 Z814 1)⟩,⟨Z1765,(R Z5308 u120 120),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5866,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R (R Z6991 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,Z7232,(R u4 Z157 4)⟩,⟨(R u86 Z1119 86),Z4676,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1998 u47 47),(R Z5463 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2742 117),Z6322,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3882,(R Z7444 u95 95),(R u68 Z361 68)⟩,⟨Z1312,(R (R Z4845 u78 78) u120 120),Z1312,Z1312⟩,⟨(R u106 Z2166 106),Z5576,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2936 121),(R (R Z6588 u46 46) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z595,Z4266,Z7625,Z595⟩,⟨Z1506,(R Z5220 u91 91),Z1506,Z1506⟩,⟨Z2274,(R (R Z5794 u45 45) u109 109),Z2274,Z2274⟩,⟨(R Z3104 u128 128),Z6846,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u86 Z901 86),Z4490,(R (R Z7778 u46 46) u95 95),(R u86 Z901 86)⟩,⟨Z1808,Z5334,Z1808,Z1808⟩,⟨Z2608,(R Z6014 u46 46),Z2608,Z2608⟩,⟨Z3446,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R (R Z7094 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4549,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z5390 u45 45) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2663,(R (R Z6099 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z186 1),Z3780,(R Z7280 u47 47),(R u1 Z186 1)⟩,⟨Z1156,Z4721,Z1156,Z1156⟩,⟨Z2026,(R Z5494 u91 91),Z2026,Z2026⟩,⟨(R u117 Z2787 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4016 u78 78),Z7501,(R u65 Z424 65)⟩,⟨Z1346,(R (R (R Z4876 u45 45) u78 78) u109 109),Z1346,Z1346⟩,⟨Z2193,(R Z5689 u120 120),Z2193,Z2193⟩,⟨(R u121 Z2976 121),(R Z6674 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4316 u91 91),(R (R Z7677 u64 64) u128 128),(R u79 Z733 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5267,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u79 Z2446 79),(R (R (R Z5828 u45 45) u109 109) u120 120),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6910,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7142 u47 47) u95 95),Z35⟩,⟨(R u68 Z1013 68),(R (R Z4621 u45 45) u109 109),(R (R Z7842 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1925,(R Z5408 u120 120),Z1925,Z1925⟩,⟨Z2689,Z6174,Z2689,Z2689⟩⟩,⟨⟨(R Z254 u22 22),Z3827,(R Z7353 u95 95),(R Z254 u22 22)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4793 u78 78),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2050,(R Z5528 u120 120),Z2050,Z2050⟩,⟨(R u117 Z2845 117),Z6466,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4043 u78 78),(R (R Z7566 u64 64) u128 128),(R Z514 u15 15)⟩,⟨Z1410,(R Z4892 u78 78),Z1410,Z1410⟩,⟨Z2228,Z5724,Z2228,Z2228⟩,⟨(R u57 Z3014 57),Z6725,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z771,(R Z4358 u91 91),Z7712,Z771⟩,⟨Z1735,(R Z5294 u120 120),Z1735,Z1735⟩,⟨Z2491,Z5846,Z2491,Z2491⟩,⟨Z3341,(R Z6967 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,(R (R Z7172 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4642 u45 45) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,(R Z5430 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2724 53),Z6270,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z330,Z3863,Z7405,Z330⟩,⟨(R u121 Z1280 121),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2082 u120 120),(R (R Z5560 u45 45) u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2920 57),Z6542,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4238 u120 120),(R (R Z7596 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1469,Z5201,Z1469,Z1469⟩,⟨Z2250,Z5744,Z2250,Z2250⟩,⟨Z3086,(R Z6789 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z849 65),Z4409,(R Z7755 u46 46),(R u65 Z849 65)⟩,⟨Z1787,Z5312,Z1787,Z1787⟩,⟨Z2560,Z5954,Z2560,Z2560⟩,⟨Z3413,(R (R Z7000 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R Z7244 u46 46),(R u68 Z162 68)⟩,⟨(R u86 Z1124 86),Z4682,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2003 u47 47),(R (R Z5477 u91 91) u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2747 117),(R Z6338 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3886,(R (R Z7457 u46 46) u95 95),(R u68 Z371 68)⟩,⟨Z1317,(R (R (R Z4851 u45 45) u78 78) u109 109),Z1317,Z1317⟩,⟨(R u106 Z2175 106),Z5585,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2940 121),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4281 u45 45) u109 109),(R (R Z7632 u64 64) u128 128),(R Z620 u15 15)⟩,⟨(R u96 Z1527 96),(R (R Z5227 u45 45) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2280 106),Z5801,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z917,Z4505,(R (R Z7784 u47 47) u95 95),Z917⟩,⟨Z1816,Z5339,Z1816,Z1816⟩,⟨Z2613,Z6030,Z2613,Z2613⟩,⟨Z3469,Z7047,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R (R Z7067 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z941,Z4528,(R (R (R Z7791 u46 46) u47 47) u95 95),Z941⟩,⟨(R u4 Z1827 4),Z5364,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2644,Z6050,Z2644,Z2644⟩⟩,⟨⟨(R u68 Z167 68),Z3756,(R Z7259 u95 95),(R u68 Z167 68)⟩,⟨Z1129,(R Z4694 u120 120),Z1129,Z1129⟩,⟨Z2009,(R (R (R Z5482 u45 45) u91 91) u109 109),Z2009,Z2009⟩,⟨(R u117 Z2752 117),Z6358,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3984 u78 78),(R Z7475 u46 46),(R u68 Z379 68)⟩,⟨Z1326,(R Z4856 u78 78),Z1326,Z1326⟩,⟨(R u106 Z2180 106),Z5660,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2945 121),Z6634,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z654,(R Z4297 u120 120),(R Z7649 u47 47),Z654⟩,⟨(R u96 Z1539 96),Z5233,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2385 106),(R (R Z5817 u45 45) u109 109),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7114 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z4596,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R (R Z5395 u45 45) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2670,Z6114,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z212 65),Z3789,(R (R Z7292 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1174,Z4732,Z1174,Z1174⟩,⟨Z2032,(R Z5500 u91 91),Z2032,Z2032⟩,⟨(R u53 Z2808 53),Z6418,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z436,(R Z4023 u78 78),Z7516,Z436⟩,⟨Z1353,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1353,Z1353⟩,⟨(R Z2214 u47 47),(R Z5703 u120 120),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2981 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4334 u91 91),(R (R Z7687 u64 64) u128 128),(R u79 Z742 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5281 u120 120),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z5833 u45 45) u109 109) u120 120),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6923 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3613,Z7156,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4626 u45 45) u109 109),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u53 Z1038 53)⟩,⟨(R Z1948 u46 46),(R Z5414 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2700,Z6210,Z2700,Z2700⟩⟩,⟨⟨(R Z302 u15 15),Z3833,(R (R (R Z7369 u64 64) u95 95) u128 128),(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),(R (R Z4801 u78 78) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2058,Z5536,Z2058,Z2058⟩,⟨Z2875,(R (R Z6490 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z532 79),Z4198,(R Z7575 u47 47),(R u79 Z532 79)⟩,⟨(R u96 Z1431 96),(R Z4897 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2235,(R (R Z5729 u45 45) u109 109),Z2235,Z2235⟩,⟨(R u121 Z3036 121),(R Z6739 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4366 u91 91),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨Z1744,Z5300,Z1744,Z1744⟩,⟨(R Z2504 u128 128),Z5855,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3357,(R Z6978 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3675,Z7209,(R u4 Z149 4)⟩,⟨(R u86 Z1110 86),(R (R Z4647 u45 45) u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1973,(R Z5455 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2735 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3875,Z7421,(R u4 Z341 4)⟩,⟨Z1300,(R Z4824 u78 78),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5565 u45 45) u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),Z6562,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4246,Z7606,(R u68 Z581 68)⟩,⟨Z1479,(R Z5210 u91 91),Z1479,Z1479⟩,⟨(R Z2266 u42 42),Z5751,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3094,(R (R Z6817 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z879,Z4416,(R Z7764 u46 46),Z879⟩,⟨Z1793,(R Z5320 u91 91),Z1793,Z1793⟩,⟨Z2583,Z5974,Z2583,Z2583⟩,⟨Z3422,(R (R Z7015 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7078 u46 46),(R u1 Z11 1)⟩,⟨(R Z964 u91 91),Z4534,(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z5370,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2648,Z6077,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z171 68),Z3761,Z7265,(R u68 Z171 68)⟩,⟨Z1134,Z4699,Z1134,Z1134⟩,⟨Z2013,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2013,Z2013⟩,⟨(R u53 Z2756 53),Z6377,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3992 u78 78) u91 91),(R Z7484 u46 46),(R u1 Z392 1)⟩,⟨Z1335,(R Z4869 u78 78),Z1335,Z1335⟩,⟨(R u106 Z2184 106),(R (R Z5680 u45 45) u109 109),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2950 57),Z6654,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z660,Z4303,(R (R Z7657 u47 47) u95 95),Z660⟩,⟨Z1568,Z5251,Z1568,Z1568⟩,⟨Z2432,(R (R Z5821 u45 45) u109 109),Z2432,Z2432⟩,⟨(R Z3205 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R (R Z7127 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4606 u120 120),(R Z7834 u47 47),(R u68 Z999 68)⟩,⟨(R u53 Z1887 53),(R Z5399 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2675,Z6142,Z2675,Z2675⟩⟩,⟨⟨Z225,Z3799,(R Z7323 u95 95),Z225⟩,⟨(R Z1179 u95 95),(R Z4777 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2038,(R (R Z5505 u91 91) u120 120),Z2038,Z2038⟩,⟨(R u53 Z2818 53),Z6430,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4032 u78 78),(R (R Z7535 u46 46) u95 95),(R Z462 u42 42)⟩,⟨Z1365,(R (R Z4885 u78 78) u120 120),Z1365,Z1365⟩,⟨Z2220,(R (R Z5717 u45 45) u109 109),Z2220,Z2220⟩,⟨(R u57 Z3001 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4344 u91 91),(R Z7699 u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u65 Z1689 65),(R (R Z5285 u45 45) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5837 u45 45) u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,Z7161,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4634 u45 45) u109 109) u120 120),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1954,(R Z5422 u91 91),Z1954,Z1954⟩,⟨(R Z2713 u120 120),Z6226,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z307 u15 15),Z3841,(R (R Z7387 u64 64) u128 128),(R Z307 u15 15)⟩,⟨(R u57 Z1239 57),(R (R Z4806 u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,(R (R Z5551 u45 45) u109 109),Z2067,Z2067⟩,⟨(R Z2883 u64 64),Z6502,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4218,Z7582,(R u4 Z551 4)⟩,⟨Z1436,(R Z4901 u78 78),Z1436,Z1436⟩,⟨Z2239,Z5733,Z2239,Z2239⟩,⟨Z3052,(R (R Z6747 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z793 79),Z4386,(R (R Z7737 u46 46) u95 95),(R u79 Z793 79)⟩,⟨(R u106 Z1752 106),Z5304,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5861,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,Z6986,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3684,Z7221,(R u4 Z153 4)⟩,⟨(R u86 Z1116 86),Z4666,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1977,(R (R Z5460 u91 91) u120 120),Z1977,Z1977⟩,⟨(R u117 Z2739 117),Z6306,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3879,(R Z7430 u46 46),(R u4 Z351 4)⟩,⟨Z1307,(R Z4842 u78 78),Z1307,Z1307⟩,⟨(R u121 Z2125 121),Z5571,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R Z6574 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4254 u91 91),(R Z7620 u47 47),(R u68 Z589 68)⟩,⟨Z1498,(R Z5215 u91 91),Z1498,Z1498⟩,⟨(R u106 Z2270 106),(R (R Z5791 u45 45) u109 109),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3101 u128 128),(R Z6839 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u86 Z891 86),(R (R Z4481 u45 45) u109 109),(R (R Z7768 u64 64) u128 128),(R u86 Z891 86)⟩,⟨Z1802,Z5329,Z1802,Z1802⟩,⟨Z2601,Z6002,Z2601,Z2601⟩,⟨Z3428,(R Z7028 u47 47),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3538,Z7087,(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z4544,(R (R Z7807 u64 64) u128 128),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5386 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z6094,Z2660,Z2660⟩⟩,⟨⟨Z175,Z3775,(R Z7275 u47 47),Z175⟩,⟨Z1146,(R Z4714 u120 120),Z1146,Z1146⟩,⟨Z2022,(R (R Z5490 u91 91) u120 120),Z2022,Z2022⟩,⟨(R u117 Z2784 117),(R Z6386 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4008 u78 78),Z7495,(R u65 Z418 65)⟩,⟨Z1339,(R Z4873 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2188 106),(R (R Z5685 u45 45) u109 109),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2973 121),Z6666,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z669,(R Z4313 u91 91),(R Z7674 u46 46),Z669⟩,⟨(R u96 Z1644 96),Z5263,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2436 79),(R (R Z5825 u45 45) u109 109),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3211,Z6899,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7135,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z4613,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z5404 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2681,Z6162,Z2681,Z2681⟩⟩,⟨⟨(R Z249 u22 22),Z3806,(R (R Z7342 u64 64) u128 128),(R Z249 u22 22)⟩,⟨Z1189,(R Z4785 u78 78),Z1189,Z1189⟩,⟨Z2044,Z5521,Z2044,Z2044⟩,⟨(R u53 Z2822 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4040 u78 78),(R (R Z7556 u64 64) u128 128),(R u106 Z482 106)⟩,⟨Z1403,(R Z4889 u78 78),Z1403,Z1403⟩,⟨Z2224,(R Z5721 u120 120),Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6718,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R Z4353 u91 91) u120 120),(R (R (R Z7704 u64 64) u95 95) u128 128),(R (R u79 Z756 79) u95 95)⟩,⟨Z1706,(R (R Z5290 u45 45) u109 109),Z1706,Z1706⟩,⟨Z2485,Z5842,Z2485,Z2485⟩,⟨Z3335,Z6957,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3642,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4639 u45 45) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R (R Z5427 u91 91) u120 120),Z1963,Z1963⟩,⟨(R Z2717 u120 120),Z6250,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u79 Z322 79),Z3860,(R (R Z7397 u64 64) u128 128),(R u79 Z322 79)⟩,⟨(R u121 Z1270 121),(R (R Z4812 u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2079 u120 120),Z5557,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2916 57),Z6526,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4228,(R (R Z7587 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1447,Z5194,Z1447,Z1447⟩,⟨Z2247,(R Z5739 u120 120),Z2247,Z2247⟩,⟨(R Z3074 u64 64),Z6781,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4405 u120 120),(R (R Z7747 u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1770,(R Z5309 u120 120),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5867,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R Z6997 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3706,(R (R Z7237 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u86 Z1121 86),(R Z4678 u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2000,(R (R (R Z5473 u45 45) u91 91) u109 109),Z2000,Z2000⟩,⟨(R u117 Z2743 117),Z6326,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3883,(R Z7449 u46 46),(R u68 Z365 68)⟩,⟨Z1313,(R Z4846 u78 78),Z1313,Z1313⟩,⟨(R u106 Z2169 106),(R Z5582 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2937 121),(R (R Z6590 u47 47) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,Z4270,(R (R Z7626 u64 64) u128 128),Z599⟩,⟨Z1507,(R Z5221 u91 91),Z1507,Z1507⟩,⟨Z2276,(R (R Z5795 u45 45) u109 109),Z2276,Z2276⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u86 Z903 86),Z4494,(R (R Z7779 u47 47) u95 95),(R u86 Z903 86)⟩,⟨Z1813,(R Z5336 u120 120),Z1813,Z1813⟩,⟨Z2609,(R Z6018 u47 47),Z2609,Z2609⟩,⟨Z3451,(R (R Z7036 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7098 u95 95),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4551,(R (R Z7817 u64 64) u128 128),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R (R Z5391 u45 45) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,(R (R Z6100 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z202 65),Z3783,(R (R Z7282 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1158,Z4722,Z1158,Z1158⟩,⟨Z2027,(R Z5496 u91 91),Z2027,Z2027⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6402,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4017 u45 45) u78 78) u109 109),Z7506,(R u65 Z427 65)⟩,⟨Z1347,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1347,Z1347⟩,⟨Z2197,Z5692,Z2197,Z2197⟩,⟨(R u121 Z2977 121),(R Z6678 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4321 u91 91),Z7680,(R u79 Z735 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5277 u45 45) u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u79 Z2447 79),(R (R Z5829 u45 45) u109 109),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6911,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3593,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4622 u45 45) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1931,Z5409,Z1931,Z1931⟩,⟨Z2690,Z6178,Z2690,Z2690⟩⟩,⟨⟨(R u86 Z264 86),Z3828,(R Z7358 u46 46),(R u86 Z264 86)⟩,⟨(R Z1207 u32 32),(R (R Z4795 u78 78) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2052,Z5530,Z2052,Z2052⟩,⟨(R u117 Z2846 117),Z6470,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4044 u78 78),Z7567,(R Z515 u15 15)⟩,⟨(R Z1415 u32 32),(R Z4893 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2230,(R (R Z5725 u45 45) u109 109),Z2230,Z2230⟩,⟨(R u57 Z3015 57),(R Z6728 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z773,(R Z4361 u91 91),(R (R Z7717 u64 64) u128 128),Z773⟩,⟨(R Z1736 u42 42),Z5296,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2493,(R Z5848 u120 120),Z2493,Z2493⟩,⟨Z3351,(R Z6968 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3649,(R (R Z7187 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1103 86),(R (R Z4643 u45 45) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1968,(R Z5443 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2725 53),Z6274,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z334,Z3866,Z7409,Z334⟩,⟨(R Z1282 u91 91),(R Z4819 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2083,(R (R Z5561 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6545,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4241,(R Z7599 u95 95),(R u4 Z566 4)⟩,⟨Z1471,Z5202,Z1471,Z1471⟩,⟨Z2252,Z5746,Z2252,Z2252⟩,⟨Z3087,Z6791,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z851 65),Z4410,Z7757,(R u65 Z851 65)⟩,⟨Z1788,(R Z5313 u91 91),Z1788,Z1788⟩,⟨Z2574,Z5958,Z2574,Z2574⟩,⟨Z3415,(R (R Z7005 u46 46) u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,(R (R Z7247 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u86 Z1125 86),Z4683,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2004,(R Z5478 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2748 117),Z6342,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3914 u91 91),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u68 Z372 68)⟩,⟨Z1319,(R Z4852 u78 78),Z1319,Z1319⟩,⟨(R u106 Z2176 106),Z5586,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2941 121),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4286,Z7637,(R u79 Z637 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5228,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u106 Z2281 106),(R Z5807 u120 120),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z926,Z4520,(R Z7785 u95 95),Z926⟩,⟨Z1817,Z5352,Z1817,Z1817⟩,⟨Z2623,Z6034,Z2623,Z2623⟩,⟨Z3470,Z7048,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7071,(R u1 Z8 1)⟩,⟨Z942,Z4529,(R (R Z7792 u46 46) u95 95),Z942⟩,⟨(R u4 Z1828 4),(R (R Z5365 u45 45) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,Z6054,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z168 68),Z3758,(R (R Z7261 u46 46) u95 95),(R u68 Z168 68)⟩,⟨Z1130,(R Z4696 u120 120),Z1130,Z1130⟩,⟨Z2010,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2010,Z2010⟩,⟨Z2753,Z6362,Z2753,Z2753⟩⟩,⟨⟨Z384,(R Z3985 u78 78),Z7477,Z384⟩,⟨Z1328,(R Z4857 u78 78),Z1328,Z1328⟩,⟨(R u106 Z2181 106),Z5661,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2946,(R Z6642 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z655,(R Z4298 u120 120),(R (R Z7651 u64 64) u128 128),Z655⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5234,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u106 Z2386 106),(R (R Z5818 u45 45) u109 109),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6879 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,(R Z7115 u47 47),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z4598,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R (R Z5396 u45 45) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,Z6118,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z213 65),Z3792,(R Z7303 u46 46),(R u65 Z213 65)⟩,⟨(R Z1176 u95 95),(R (R Z4769 u78 78) u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2033,(R Z5501 u91 91),Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z6422,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R Z4024 u78 78),Z7520,Z440⟩,⟨Z1358,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1358,Z1358⟩,⟨(R Z2215 u47 47),(R Z5704 u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4337 u45 45) u91 91) u109 109),(R Z7688 u95 95),(R u79 Z744 79)⟩,⟨Z1659,Z5282,Z1659,Z1659⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z5834 u45 45) u109 109) u120 120),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z6929 u47 47),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3620,(R (R Z7157 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4628 u45 45) u109 109),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u53 Z1041 53)⟩,⟨(R Z1949 u46 46),Z5417,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2701,Z6214,Z2701,Z2701⟩⟩,⟨⟨(R Z303 u15 15),Z3835,(R (R Z7382 u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4802 u78 78) u91 91),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2060,(R Z5538 u120 120),Z2060,Z2060⟩,⟨Z2878,(R (R Z6492 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z543 u91 91),Z4206,Z7576,(R Z543 u91 91)⟩,⟨(R u96 Z1432 96),(R (R Z4898 u78 78) u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2236,(R (R Z5730 u45 45) u109 109),Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z6740,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4368 u91 91),(R Z7730 u47 47),(R Z784 u32 32)⟩,⟨(R u106 Z1746 106),Z5301,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2505 u128 128),Z5856,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3359,(R Z6979 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3680,(R (R Z7214 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u86 Z1113 86),Z4649,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1974,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1974,Z1974⟩,⟨(R u53 Z2736 53),Z6294,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3876,(R (R Z7422 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1302,(R Z4825 u78 78),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5566,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2930 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4250,Z7612,(R u68 Z583 68)⟩,⟨Z1481,(R Z5211 u91 91),Z1481,Z1481⟩,⟨Z2267,Z5752,Z2267,Z2267⟩,⟨Z3098,(R Z6826 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R Z885 u22 22),Z4418,(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z885 u22 22)⟩,⟨Z1794,(R Z5322 u91 91),Z1794,Z1794⟩,⟨Z2584,Z5978,Z2584,Z2584⟩,⟨Z3424,(R (R Z7021 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7080,(R u1 Z12 1)⟩,⟨Z966,Z4536,(R (R Z7802 u64 64) u128 128),Z966⟩,⟨(R u4 Z1836 4),Z5371,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z6078,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z172 68),Z3762,Z7266,(R u68 Z172 68)⟩,⟨Z1135,Z4702,Z1135,Z1135⟩,⟨Z2014,(R (R (R Z5487 u45 45) u91 91) u109 109),Z2014,Z2014⟩,⟨(R u53 Z2758 53),Z6378,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3993 u78 78),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1336,(R Z4870 u78 78),Z1336,Z1336⟩,⟨(R u106 Z2185 106),(R (R Z5682 u45 45) u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2951 57),(R Z6657 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z663,Z4305,(R (R (R Z7659 u64 64) u95 95) u128 128),Z663⟩,⟨Z1571,(R (R Z5260 u45 45) u109 109),Z1571,Z1571⟩,⟨Z2433,(R (R Z5822 u45 45) u109 109),Z2433,Z2433⟩,⟨(R Z3206 u128 128),Z6888,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R Z7128 u95 95),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4608 u120 120),Z7835,(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z5401,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,Z6146,Z2677,Z2677⟩⟩,⟨⟨Z228,Z3800,(R (R Z7331 u64 64) u128 128),Z228⟩,⟨(R Z1180 u95 95),(R Z4781 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2039,(R Z5506 u91 91),Z2039,Z2039⟩,⟨(R u53 Z2819 53),(R Z6434 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4037 u78 78),(R (R (R Z7538 u64 64) u95 95) u128 128),(R Z464 u42 42)⟩,⟨Z1367,(R Z4886 u78 78),Z1367,Z1367⟩,⟨Z2221,Z5718,Z2221,Z2221⟩,⟨(R u57 Z3002 57),(R (R Z6710 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4346 u91 91),(R (R Z7701 u46 46) u95 95),(R u79 Z753 79)⟩,⟨(R u65 Z1692 65),(R (R Z5287 u45 45) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,Z5838,Z2481,Z2481⟩,⟨Z3323,(R (R Z6945 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3637,(R (R Z7162 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z4636 u45 45) u109 109) u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1959,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1959,Z1959⟩,⟨(R Z2714 u120 120),(R (R Z6230 u64 64) u128 128),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u79 Z315 79),Z3854,(R (R Z7391 u64 64) u128 128),(R u79 Z315 79)⟩,⟨(R u57 Z1242 57),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,Z5552,Z2071,Z2071⟩,⟨(R Z2884 u64 64),Z6506,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4221 u45 45) u109 109),(R Z7584 u46 46),(R u4 Z554 4)⟩,⟨(R u96 Z1438 96),(R Z4902 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2240,(R Z5734 u120 120),Z2240,Z2240⟩,⟨Z3066,(R (R Z6763 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4390 u45 45) u109 109),(R Z7739 u95 95),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u106 Z1755 106),Z5305,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5862,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3382,(R Z6989 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3686,(R Z7223 u46 46),(R u4 Z154 4)⟩,⟨(R u86 Z1117 86),Z4668,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1984,(R Z5461 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2740 117),Z6310,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3880,(R (R Z7433 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1310,(R Z4843 u78 78),Z1310,Z1310⟩,⟨(R u106 Z2163 106),Z5574,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2934 121),(R Z6578 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4257,Z7621,(R u68 Z590 68)⟩,⟨(R Z1499 u95 95),(R (R Z5218 u91 91) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2271 106),(R (R (R Z5792 u45 45) u109 109) u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3102,Z6842,Z3102,Z3102⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4482 u45 45) u109 109),(R (R Z7772 u46 46) u95 95),(R u86 Z895 86)⟩,⟨Z1803,(R (R Z5332 u45 45) u109 109),Z1803,Z1803⟩,⟨Z2602,Z6006,Z2602,Z2602⟩,⟨Z3430,(R (R Z7030 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3539,(R Z7091 u46 46),(R u1 Z16 1)⟩,⟨Z970,Z4546,Z7810,Z970⟩,⟨(R u68 Z1851 68),Z5387,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,(R (R Z6097 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3776,(R (R Z7277 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1151,(R Z4716 u120 120),Z1151,Z1151⟩,⟨Z2024,(R Z5492 u91 91),Z2024,Z2024⟩,⟨(R u117 Z2785 117),(R Z6390 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4013 u78 78),Z7499,(R u65 Z421 65)⟩,⟨Z1340,(R Z4874 u78 78),Z1340,Z1340⟩,⟨Z2189,(R (R Z5686 u45 45) u109 109),Z2189,Z2189⟩,⟨(R u121 Z2974 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4314 u91 91),(R Z7675 u47 47),(R Z678 u46 46)⟩,⟨(R u96 Z1646 96),Z5265,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u79 Z2437 79),(R (R Z5826 u45 45) u109 109),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,(R (R Z7136 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z4614,(R Z7840 u47 47),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z5405,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2683,(R (R Z6166 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨Z250,Z3823,Z7347,Z250⟩,⟨Z1192,(R (R (R Z4791 u45 45) u78 78) u109 109),Z1192,Z1192⟩,⟨Z2046,(R (R Z5524 u45 45) u109 109),Z2046,Z2046⟩,⟨(R u117 Z2843 117),(R (R Z6447 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4041 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1404,(R (R Z4890 u78 78) u120 120),Z1404,Z1404⟩,⟨Z2225,Z5722,Z2225,Z2225⟩,⟨(R u57 Z3012 57),Z6719,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4354 u91 91) u120 120),Z7706,(R (R u79 Z757 79) u95 95)⟩,⟨Z1712,(R (R Z5291 u45 45) u109 109),Z1712,Z1712⟩,⟨Z2487,(R Z5843 u120 120),Z2487,Z2487⟩,⟨Z3337,(R (R Z6958 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3644,(R Z7170 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4640 u45 45) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1964,(R Z5428 u91 91),Z1964,Z1964⟩,⟨(R Z2718 u120 120),Z6254,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z323,Z3861,Z7398,Z323⟩,⟨(R u121 Z1271 121),(R Z4814 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2080 u120 120),Z5558,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2917 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4230,(R Z7588 u95 95),(R u4 Z561 4)⟩,⟨Z1450,Z5199,Z1450,Z1450⟩,⟨Z2248,Z5740,Z2248,Z2248⟩,⟨(R Z3075 u64 64),(R Z6784 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4406 u120 120),(R (R Z7753 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1773,Z5310,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5868,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,(R Z6998 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,Z7238,(R u68 Z160 68)⟩,⟨(R u86 Z1122 86),(R Z4680 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2001 u47 47),(R Z5474 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2744 117),Z6330,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,Z7451,(R u68 Z366 68)⟩,⟨Z1315,(R Z4847 u78 78),Z1315,Z1315⟩,⟨(R u106 Z2173 106),(R Z5583 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2938 121),(R (R Z6592 u47 47) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z605,Z4277,(R (R (R Z7629 u46 46) u64 64) u128 128),Z605⟩,⟨Z1510,Z5224,Z1510,Z1510⟩,⟨Z2278,Z5797,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6852 u46 46) u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u86 Z908 86),(R Z4498 u120 120),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u86 Z908 86)⟩,⟨Z1814,Z5337,Z1814,Z1814⟩,⟨Z2610,Z6022,Z2610,Z2610⟩,⟨Z3452,Z7038,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7101,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4552,(R Z7820 u47 47),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R (R Z5392 u45 45) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,Z6102,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3784,(R (R Z7286 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1161,Z4724,Z1161,Z1161⟩,⟨Z2028,(R Z5497 u91 91),Z2028,Z2028⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6406,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4018 u45 45) u78 78) u109 109),(R Z7509 u47 47),(R u65 Z428 65)⟩,⟨Z1349,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1349,Z1349⟩,⟨Z2198,Z5693,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6682,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4327 u91 91),(R (R Z7681 u64 64) u128 128),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5278,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R Z2448 u109 109),(R (R Z5830 u45 45) u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3237 u47 47),(R Z6914 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3594,Z7145,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4623 u45 45) u109 109),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1937,Z5411,Z1937,Z1937⟩,⟨Z2691,Z6182,Z2691,Z2691⟩⟩,⟨⟨(R u86 Z270 86),Z3829,(R (R Z7361 u64 64) u128 128),(R u86 Z270 86)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4796 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2055,Z5533,Z2055,Z2055⟩,⟨(R u117 Z2847 117),(R Z6478 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z517,(R Z4046 u78 78),Z7572,Z517⟩,⟨Z1418,(R (R Z4894 u78 78) u120 120),Z1418,Z1418⟩,⟨Z2232,(R (R Z5726 u45 45) u109 109),Z2232,Z2232⟩,⟨(R u121 Z3026 121),(R (R Z6730 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4362 u91 91),(R Z7719 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1738 u42 42),Z5297,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2495,(R Z5849 u120 120),Z2495,Z2495⟩,⟨Z3352,Z6969,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3651,Z7191,(R u4 Z146 4)⟩,⟨(R u86 Z1104 86),(R (R Z4644 u45 45) u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1970,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1970,Z1970⟩,⟨(R u53 Z2726 53),(R Z6278 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3868,(R (R Z7410 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1288,(R Z4820 u78 78),Z1288,Z1288⟩,⟨(R u57 Z2097 57),(R (R (R Z5562 u45 45) u109 109) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2922 57),Z6546,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4242,(R (R Z7601 u46 46) u95 95),(R u68 Z574 68)⟩,⟨Z1472,Z5203,Z1472,Z1472⟩,⟨Z2259,(R Z5748 u120 120),Z2259,Z2259⟩,⟨Z3088,(R (R Z6792 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z859,Z4413,(R (R Z7758 u64 64) u128 128),Z859⟩,⟨Z1789,(R Z5316 u91 91),Z1789,Z1789⟩,⟨Z2576,Z5962,Z2576,Z2576⟩,⟨Z3417,(R (R Z7006 u47 47) u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,(R Z7248 u95 95),(R u68 Z164 68)⟩,⟨(R u86 Z1126 86),Z4686,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2005,(R Z5479 u91 91),Z2005,Z2005⟩,⟨(R u117 Z2749 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3943 u45 45) u109 109),Z7462,(R u68 Z373 68)⟩,⟨Z1320,(R Z4853 u78 78),Z1320,Z1320⟩,⟨(R u106 Z2177 106),(R (R Z5655 u45 45) u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2942 121),Z6602,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4290,(R Z7640 u47 47),(R u79 Z639 79)⟩,⟨(R u96 Z1530 96),Z5229,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2282 106),Z5808,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z935,(R (R Z4521 u45 45) u109 109),(R (R (R Z7786 u64 64) u95 95) u128 128),Z935⟩,⟨Z1818,(R (R Z5355 u45 45) u109 109),Z1818,Z1818⟩,⟨Z2634,Z6038,Z2634,Z2634⟩,⟨Z3471,(R (R Z7052 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36080 ok36080)
