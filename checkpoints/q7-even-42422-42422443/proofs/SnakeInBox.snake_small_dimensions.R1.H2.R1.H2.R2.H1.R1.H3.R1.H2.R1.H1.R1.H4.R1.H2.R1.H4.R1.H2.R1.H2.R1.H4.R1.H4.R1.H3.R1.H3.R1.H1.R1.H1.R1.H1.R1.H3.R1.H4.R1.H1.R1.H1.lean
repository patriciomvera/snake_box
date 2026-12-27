import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s40293 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 8560145037491505184828) (lf 90117)) (node (lf 125906229436579) (lf 138546787385372) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 1135024762163822678) (lf 13356277955) (lf 13356277955)) (node (lf 136904835899593) (lf 107761535320076) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 126455380754476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 1022420479841370138) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 96767089967126) (lf 958547) (lf 958547))) (node (node (lf 12080840850) (lf 442375) (lf 12080840850) (lf 12080840850)) (node (lf 1466419) (lf 963872580610506806) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 140752723509296) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643491687329514818043960) (lf 6789194540624220913696) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478164998020239958028) (lf 94564442800156) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 94905178115550791936065562) (lf 16643981388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057693) (lf 5903597691702104670220) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260675) (lf 8560118003799113007142) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3342661) (lf 120959030493246) (lf 1335435)) (node (lf 127005338427555) (lf 98966650126366) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 1022405085738827788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056431) (lf 84671925010446) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723237347941498886) (lf 3473785) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 846773498580123812) (lf 102266258800686) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912858300559) (lf 1022418281220735008) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023635) (lf 120956346138646) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 14362001415) (lf 5972893719) (lf 5972893719)) (node (lf 11363716799950966136882) (lf 139646433067062) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116066455) (lf 1022425979681292348) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 1153022670414479392) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 105014166282391) (lf 6442893340) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227823600260169882) (lf 139652339056726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 6936669403027247153164) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 17181229094) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3260753) (lf 118761215164496) (lf 1368199)) (node (lf 7046897705) (lf 126454441230366) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 16845471756) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 7969786151448175050766) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 3539327) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510351) (lf 8486430111093989425198) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396576851988690042896) (lf 1022420480512458788) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980582645) (lf 6936804518712649908250) (lf 16980582645) (lf 16980582645))) (node (node (lf 50029859676187) (lf 16912539772) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638307680279) (lf 138546787385398) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900407449987383320) (lf 1022438074846249028) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 68727329366077) (lf 114359947362336) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 53328528777241) (lf 786460) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 136354877866086) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 90169349013516) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 8560226095687728234544) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646761) (lf 3408225) (lf 1646761) (lf 1646761)) (node (lf 3959808043) (lf 810742497369554988) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 1022405086409916438) (lf 15638143177) (lf 15638143177)) (node (lf 17248936169) (lf 120955809267726) (lf 17248936169) (lf 17248936169))) (node (node (lf 14027071633) (lf 927828393717252126) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959233624260750) (lf 119858847760436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1022435873809694758) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 118757591285786) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983952621714) (lf 126452897726560) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11511308765289750265880) (lf 7896134307331279798330) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 121510733373595) (lf 140752723771472) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884832141374) (lf 1153018272636338212) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12013838499) (lf 1117005965339246620) (lf 12013838499) (lf 12013838499)) (node (lf 69823216672799) (lf 126450683084876) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500755045) (lf 6936804511016068513804) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522863) (lf 8117504242315940200504) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 8117459208518689669180) (lf 286727)) (node (lf 810742502202319010) (lf 1135033558256893980) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14161633475) (lf 9150612001129799385178) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 114358605185036) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 981879282807177260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 1022425977399590938) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974899) (lf 1153022669743390742) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 12482723845) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 622646) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 1022431476971077688) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956299961) (lf 7969786161343779700768) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 34636831121435) (lf 927837185984806940) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559963) (lf 119860592590926) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555800657) (lf 7010402336126691033100) (lf 53332555800657) (lf 53332555800657)) (node (lf 3383707) (lf 8117414160427787976742) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3375437) (lf 7969930296323065118788) (lf 1597603)) (node (lf 1035923583082487942) (lf 86867861487646) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127007486173379) (lf 1022413881831981068) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859755) (lf 6789122473134578204686) (lf 1859755) (lf 1859755))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 846773498580074636) (lf 113261375242286) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532684431) (lf 1022425977802244128) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056371) (lf 6493974574551758274586) (lf 2056371) (lf 2056371))) (node (node (lf 1253527) (lf 14630838362) (lf 1253527) (lf 1253527)) (node (lf 12416622771) (lf 1135020364117164086) (lf 12416622771) (lf 12416622771)) (node (lf 9076770979996205891734) (lf 1130524465366270012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9187586568371679461560) (lf 8117414157129253093408) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 105014032031887) (lf 139646432886812) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 136354072559706) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 8117261023746805940236) (lf 1876069) (lf 1876069)) (node (lf 3227927) (lf 7010609521500759752752) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335879) (lf 3490135) (lf 1153042464845299792) (lf 335879)) (node (lf 15637749927) (lf 963857188119035934) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 1022401787338113038) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 101164599672846) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 1105948) (lf 5435957261) (lf 5435957261)) (node (lf 131404458762415) (lf 9371927869829187059758) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448465) (lf 1022435873675477028) (lf 14027448465) (lf 14027448465)) (node (lf 2072821) (lf 1153022670011826202) (lf 2072821) (lf 2072821))) (node (node (lf 50031738740763) (lf 113258757996620) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104703966975552176150) (lf 12482871354) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885001) (lf 1022431477910601798) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050138345532) (lf 8560262115688654241824) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10625756950164750401552) (lf 16912449564) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 138551150198964) (lf 139654620758136) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563297027211302) (lf 7010510422517748121612) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309861) (lf 127555160834096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1812045835) (lf 3391845) (lf 1812045835) (lf 1812045835)) (node (lf 11611234443) (lf 94564442882092) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 1022425977131155478) (lf 6107537483) (lf 6107537483)) (node (lf 16040730801) (lf 6936669408524805292054) (lf 16040730801) (lf 16040730801))) (node (node (lf 1237139) (lf 1116987273641295877) (lf 1237139) (lf 1237139)) (node (lf 11215841098488869093392) (lf 136351522422836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777875) (lf 16845684774) (lf 1777875) (lf 1777875)) (node (lf 17114800375) (lf 17181130778) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888236557) (lf 1144050653250650117) (lf 18143888236557) (lf 18143888236557)) (node (lf 101716906541208) (lf 9150566947541339553850) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126020867820175514) (lf 1044959922616074328) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304358953151) (lf 103365099356196) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8338730055520019054755) (lf 1035945568885194780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 1135043453861691468) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500738601) (lf 8117396131735627300876) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309873) (lf 1153040264211398712) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3244349) (lf 120958896275516) (lf 548875)) (node (lf 1026919682631073957) (lf 6420241643651337650206) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11953832472922519257092) (lf 1035953265466703968) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909411) (lf 1153040261258608652) (lf 909411) (lf 909411))) (node (node (lf 9664831626) (lf 3424627) (lf 9664831626) (lf 9664831626)) (node (lf 97318390292621) (lf 9298122878036193493036) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1130524463084568602) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 103364159832086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 711652314142883974) (lf 1144016568389681159) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 786486) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713690646) (lf 1022438074040942648) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141303956283625) (lf 6936804522011184791584) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 17044242358287) (lf 1035926877187244060) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911276715) (lf 138552290541646) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401323098192) (lf 1152999579327774732) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260681) (lf 1153025969352065062) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3539277) (lf 118760409858116) (lf 565253)) (node (lf 3288670247) (lf 9150422816960100646942) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 1022424876948422668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1126030763894587562) (lf 8560009904213916385294) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 6420178585566483398790) (lf 3506557) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060967) (lf 125356003328046) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071971074416656526) (lf 1130524463487221792) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9224480056518695862450) (lf 7674566195271317061658) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1319065) (lf 15301640197) (lf 1319065) (lf 1319065)) (node (lf 103916265447589) (lf 1135024762163740726) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 140754334220348) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040507) (lf 1153025968949411872) (lf 1040507) (lf 1040507))) (node (node (lf 855771900802187414) (lf 981886979388424220) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33538661785629) (lf 15435874400) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678058756990325784612) (lf 6493974566855176880140) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375389) (lf 1153024870511509552) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253511) (lf 3359067) (lf 17181638744) (lf 1253511)) (node (lf 12416589993) (lf 1026907583170740254) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 1022420479036063758) (lf 14027399367) (lf 14027399367)) (node (lf 1958095) (lf 7969840194643703595022) (lf 1958095) (lf 1958095))) (node (node (lf 9731956877) (lf 9060483100) (lf 9731956877) (lf 9731956877)) (node (lf 105015105872015) (lf 1144009971320225838) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 140752723410980) (lf 6107586627) (lf 6107586627)) (node (lf 2007221) (lf 8117414153830718210074) (lf 2007221) (lf 2007221))) (node (node (lf 120407194820755) (lf 113258758144078) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813337) (lf 12483035194) (lf 31339772813337) (lf 31339772813337)) (node (lf 50033349713947) (lf 16845946950) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224522429) (lf 127554087092256) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805821584) (lf 6443073564) (lf 10805821584) (lf 10805821584)) (node (lf 34638576148527) (lf 1035941170838618188) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 8560036924712169029644) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 7969840217733447778360) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476770955) (lf 3359079) (lf 11476770955) (lf 11476770955)) (node (lf 12550758563) (lf 837764095133827116) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 16845553686) (lf 14698537163) (lf 14698537163)) (node (lf 17248690353) (lf 6789122477532624715798) (lf 17248690353) (lf 17248690353))) (node (node (lf 10403111059) (lf 11678048302) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 98962489573428) (lf 97318524526761) (lf 97318524526761)) (node (lf 1810649) (lf 1022420481317765168) (lf 1810649) (lf 1810649)) (node (lf 17114783959) (lf 1153011675298037792) (lf 17114783959) (lf 17114783959))) (node (node (lf 51129237069837) (lf 1026907583170199580) (lf 51129237069837) (lf 51129237069837)) (node (lf 136351858360472) (lf 1144016568389992506) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332555817037) (lf 1044959922884509788) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153061709118619838) (lf 118758262374436) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 55528357437477) (lf 119853210615836) (lf 55528357437477) (lf 55528357437477)) (node (lf 139650796044462) (lf 9371909873022863589454) (lf 139650796044462) (lf 139650796044462)) (node (lf 136904835916005) (lf 7674692288364302270476) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473717) (lf 127555697705016) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 107764890763326) (lf 1138823)) (node (lf 56628540203047) (lf 783713203023888414) (lf 56628540203047) (lf 56628540203047)) (node (lf 125357748953282) (lf 124805710831654) (lf 125357748953282) (lf 125357748953282)) (node (lf 811051) (lf 6124994650483552600078) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 810743596881182766) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551566) (lf 140752723329050) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007251) (lf 108861718052886) (lf 2007251) (lf 2007251))) (node (node (lf 963857191810515078) (lf 13825064965) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538930286643) (lf 16912449590) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 1044959920468590648) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 7969822190140798730272) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521357615255) (lf 5100716060) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150620029098) (lf 125358687682646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944727638820388896) (lf 82472767504396) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244301) (lf 118758396592166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3457359) (lf 1153042464039993412) (lf 319495)) (node (lf 3825541157) (lf 117658348077086) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1022438071088152588) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 91268994875406) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842271574514024582) (lf 3408255) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122169894) (lf 139649654702126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 140752723378208) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131061) (lf 90170288537626) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563942553) (lf 16643981319) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424759972) (lf 1117012562409111606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769369) (lf 140752723623998) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 1153029267484344352) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 622620) (lf 1318945) (lf 1318945)) (node (lf 11658900734477227950124) (lf 126459138850916) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1099005867797004484) (lf 87970325725196) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178785) (lf 8560172052492199690288) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384593) (lf 3490139) (lf 1384593) (lf 1384593)) (node (lf 1400875) (lf 783720899605282860) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 16845488142) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 104463134605326) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 86865042718727) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 837768493180338228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728707) (lf 1022421580158320678) (lf 1728707) (lf 1728707)) (node (lf 8121147479) (lf 104463939911706) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 1035945571099918422) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119913) (lf 138550948364346) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584816600607743361050) (lf 1022438075651555408) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1139548161054572732) (lf 6789194542823244169252) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2617548835) (lf 139646433067036) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 1026940568519524428) (lf 69823216705583) (lf 69823216705583)) (node (lf 8781695141208057757862) (lf 7969786150348663422988) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506477) (lf 104465953177656) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624270987) (lf 3539303) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350181) (lf 117659287601196) (lf 33538393350181) (lf 33538393350181)) (node (lf 981897982089117834) (lf 1022407285701640218) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753461969072) (lf 87970996813846) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14161240211) (lf 12080021511) (lf 14161240211) (lf 14161240211)) (node (lf 11879702673) (lf 9150611980239078457396) (lf 11879702673) (lf 11879702673)) (node (lf 2007261) (lf 1022438073504071728) (lf 2007261) (lf 2007261)) (node (lf 66527500640313) (lf 7969741125347505913888) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384602653) (lf 94561624227868) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064487963) (lf 14630469708) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398229021) (lf 16846225512) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249067261) (lf 96768163708966) (lf 17249067261) (lf 17249067261))) (node (node (lf 88255274414891845003001860) (lf 1144034160575987740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 9372062995410194464846) (lf 1597507) (lf 1597507)) (node (lf 136904835915945) (lf 1153024868095590412) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473719) (lf 7674701321951836094524) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 1153025970828460092) (lf 548869)) (node (lf 99517413531813) (lf 139646433230876) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 1026940568519573594) (lf 13624713411) (lf 13624713411)) (node (lf 16712016073) (lf 8560172032700990390284) (lf 16712016073) (lf 16712016073))) (node (node (lf 42334217805837) (lf 3359083) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 136350985551916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140365) (lf 1130506870898262042) (lf 51132727140365) (lf 51132727140365)) (node (lf 958515) (lf 7969822184643240591382) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1105974) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 981886979388424246) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 1022420481854636088) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543862660726840) (lf 6936768493214165762080) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1302559) (lf 1116987273641295900) (lf 1302559) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 16912449612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718491165) (lf 6124958620587021942796) (lf 68725718491165) (lf 68725718491165)) (node (lf 3416479) (lf 1153022670817132582) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1153042463637340222) (lf 1597579)) (node (lf 783718705347707014) (lf 9371756724247253647390) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118210990497987) (lf 1130491476795719692) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958091) (lf 1153006176531857422) (lf 1958091) (lf 1958091))) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 792728653582860428) (lf 837765194645454894) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858267791) (lf 1022420480244023328) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023603) (lf 1153042460952985622) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 14362402902) (lf 3825475609) (lf 3825475609)) (node (lf 11363716797751741530148) (lf 963883575726948406) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108004270019068102) (lf 1022431477239513148) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854497302812360920) (lf 7010609512704666730528) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 105014166282383) (lf 126450682740764) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548349) (lf 14630518874) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 7010456379322219577356) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 7674674293757002055728) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3342673) (lf 8560262142076933308496) (lf 1630343)) (node (lf 11342766245) (lf 136350046027806) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 1044959917515800588) (lf 5436416069) (lf 5436416069)) (node (lf 7449927759) (lf 96766553096206) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 1105925) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155303) (lf 9150512897748741242926) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632502259728) (lf 1022424878559035428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712114405) (lf 7969822186842263846938) (lf 16712114405) (lf 16712114405))) (node (node (lf 50029725442067) (lf 17046683653) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638307581975) (lf 139646433230902) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 15235317828) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347548) (lf 8560226086891635212320) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10625473221738958618640) (lf 15301640220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021037) (lf 138553901154406) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273252903) (lf 1153011673955860492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522851) (lf 118759067680816) (lf 3522851) (lf 3522851)))) (node (node (node (lf 900812294652559494) (lf 3490145) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 11745468587) (lf 11543167020) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1022408384944848918) (lf 1663051) (lf 1663051)) (node (lf 16040927441) (lf 1153042460416114702) (lf 16040927441) (lf 16040927441))) (node (node (lf 14027202705) (lf 11543085061) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 12080382004) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1022438072832983078) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 1153040262198132762) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983952621706) (lf 138547525812320) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11511308765289616048152) (lf 927843784262795322) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 120410684874907) (lf 1022438076188426328) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884832075838) (lf 8117396144929766834212) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11476983971) (lf 1135020364117164060) (lf 11476983971) (lf 11476983971)) (node (lf 69823216607263) (lf 138546787385420) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273498697) (lf 7231952416195958210572) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178801) (lf 114361557975096) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 108864268189756) (lf 548871)) (node (lf 1026915284316102818) (lf 1135043453861691420) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8338874188302428700867) (lf 9150621008329054142554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 1153035863212032012) (lf 893027) (lf 893027))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421238059478307602444) (lf 94564443062316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 1022431474957811738) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 7010609507207108591638) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 12482723847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 13825065014) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788998) (lf 972878681226281016) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775456473) (lf 96767761055776) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18144022421519) (lf 98959670804508) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399648939) (lf 13825212494) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800609) (lf 7674485122781442850828) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178761) (lf 103365233573926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 873787397950750854) (lf 3440973) (lf 114362363281476) (lf 873787397950750854)) (node (lf 1035923583015338118) (lf 1116979577059983390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 1022418279878557708) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 7674566188674247294990) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 1071971074416656582) (lf 1022431475360464928) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859795) (lf 6789122479731647971354) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 786437) (lf 10805780631) (lf 10805780631)) (node (lf 103915996995749) (lf 117654187327542) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270018969750) (lf 15235252284) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445854497302006923448) (lf 103364830920736) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 105014031999119) (lf 12482723868) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064438813) (lf 138553095848026) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731139018789) (lf 84671790792716) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 7969840213335401267248) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598023) (lf 3227993) (lf 17181573200) (lf 598023)) (node (lf 11879653541) (lf 981871586628550686) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 1022405085873045518) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 1153022669206519822) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288604689) (lf 5100503045) (lf 3288604689) (lf 3288604689)) (node (lf 131403519221903) (lf 1026916379263762478) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912791167120) (lf 1022438072698765348) (lf 114912791167120) (lf 114912791167120)) (node (lf 16980549813) (lf 7010609509406131847194) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738707979) (lf 6443073543) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730988573316399126) (lf 113262180548666) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711884953) (lf 1022435875957178438) (lf 16711884953) (lf 16711884953)) (node (lf 114852565098911132447113276) (lf 1153040262600785952) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521290481808) (lf 17046683676) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150198956) (lf 139654889193596) (lf 138551150198956) (lf 138551150198956)) (node (lf 135805324288199) (lf 7969741114352389636108) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162407) (lf 17181311024) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1812062219) (lf 3424613) (lf 1812062219) (lf 1812062219)) (node (lf 11745452195) (lf 1144008871808253996) (lf 11745452195) (lf 11745452195)) (node (lf 5167996939) (lf 1022435872735952918) (lf 5167996939) (lf 5167996939)) (node (lf 17248886993) (lf 84672461881366) (lf 17248886993) (lf 17248886993))) (node (node (lf 1269907) (lf 95661135872007) (lf 1269907) (lf 1269907)) (node (lf 11215841098488869093392) (lf 138550545711156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810643) (lf 1044959919260631078) (lf 1810643) (lf 1810643)) (node (lf 16712130791) (lf 6493992592248802672672) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477275) (lf 1144050653250650119) (lf 33537319477275) (lf 33537319477275)) (node (lf 136351858458792) (lf 9298140900131284402234) (lf 136351858458792) (lf 136351858458792)) (node (lf 9224362949183415074970) (lf 140752723837016) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358887615) (lf 1153024869706203172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 1117010363385823260) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 1144050653250650188) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282196222757367775272) (lf 101164465455116) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3326257) (lf 120958627840056) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286739) (lf 3277117) (lf 1153042463503122492) (lf 286739)) (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 1135033558256894048) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 120955675049996) (lf 909387) (lf 909387))) (node (node (lf 94567664820362) (lf 3506547) (lf 94567664820362) (lf 94567664820362)) (node (lf 103915460059301) (lf 1135001672419639340) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523106831) (lf 15234973722) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023669) (lf 1153024868766679062) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 622597) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 15301640246) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 12348842040) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303956283609) (lf 7010591498306157215776) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 34636696870935) (lf 1135006070465789980) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911276699) (lf 139651802185806) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401323098144) (lf 6936651388628737638412) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8560262135479863541828) (lf 1105927)) (node (lf 3825541159) (lf 9371783745845017919518) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 1022425976460066828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 1153009475066789902) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600770206283894702214) (lf 3539325) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 126455514972206) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416623758) (lf 15235022880) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007157) (lf 7969714100451206758426) (lf 2007157) (lf 2007157))) (node (node (lf 1515673) (lf 15435874309) (lf 1515673) (lf 1515673)) (node (lf 12685090997) (lf 119853210615862) (lf 12685090997) (lf 12685090997)) (node (lf 66526963769431) (lf 15235268670) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 7674728328156437577760) (lf 1007707) (lf 1007707))) (node (node (lf 855771900802187406) (lf 102261024309276) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723570810925) (lf 16643981408) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 6789122472035066576908) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473693) (lf 104465416306736) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1384583) (lf 3391835) (lf 127558113624156) (lf 1384583)) (node (lf 15637815465) (lf 1035914782559698974) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1022431474152505358) (lf 14564270279) (lf 14564270279)) (node (lf 1958063) (lf 8117414147233648443406) (lf 1958063) (lf 1958063))) (node (node (lf 10805715087) (lf 126452897726492) (lf 10805715087) (lf 10805715087)) (node (lf 131403384938639) (lf 12080037940) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 1022413883576811558) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 103364428267546) (lf 2023543) (lf 2023543))) (node (node (lf 102815008776331) (lf 1117005966346223694) (lf 102815008776331) (lf 102815008776331)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388745191374922) (lf 1044959921408114758) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153060609606975708) (lf 17181179936) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521290481808) (lf 125351037075484) (lf 88521290481808) (lf 88521290481808)) (node (lf 34638576148511) (lf 1117005965339246668) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805189808295) (lf 1153012773467504652) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 8117414170323392626744) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13624254603) (lf 3408231) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 9371783753541599313964) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 1044959918186889238) (lf 13893197963) (lf 13893197963)) (node (lf 140753462165712) (lf 6936696430122569564182) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 12013723795) (lf 95666572099630) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526737) (lf 9298122882434240004148) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777861) (lf 1022421580829409328) (lf 1777861) (lf 1777861)) (node (lf 16577781975) (lf 6494001599448057430048) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569883) (lf 1035914782559158300) (lf 51131384569883) (lf 51131384569883)) (node (lf 1116994424494424216) (lf 9150611983537613340730) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057755) (lf 140752723869788) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153061709118554302) (lf 120957285662756) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 55528894341157) (lf 1035947767908483100) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650796044446) (lf 981897974907617358) (lf 139650796044446) (lf 139650796044446)) (node (lf 16712016103) (lf 7969840193544191967244) (lf 16712016103) (lf 16712016103)) (node (lf 3506485) (lf 17181376568) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 108864402407486) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 8412499010814847860766) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1022395190134030348) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 6936651389728249266190) (lf 614443) (lf 614443))) (node (node (lf 43433863667727) (lf 3408249) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 11677384750) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758518798) (lf 1022407286104293408) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2007219) (lf 1153030366324899862) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 13825064967) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 17046683702) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 140752723574840) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 8117396142730743578656) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521357615247) (lf 113254932594716) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 126458199326806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 1153003977374351372) (lf 1859683) (lf 1859683)) (node (lf 3260685) (lf 120957419880486) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3490127) (lf 118760544075846) (lf 581639)) (node (lf 7046766629) (lf 119857371365406) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 1130524462145044492) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 1153012773601722382) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 927837185985052718) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 1022408385884373028) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566565) (lf 91269800181786) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 16644104312) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930791) (lf 1144034160575987766) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438467608) (lf 140754334236734) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056411) (lf 108862389141536) (lf 2056411) (lf 2056411))) (node (node (lf 18144022470681) (lf 13825064988) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714816837451367415836) (lf 136354743648356) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1099005867797004452) (lf 1153009474932572172) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211553) (lf 108863462883376) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646737) (lf 3539291) (lf 1646737) (lf 1646737)) (node (lf 3154485291) (lf 8486285994806401679404) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 1044959917650018318) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 1153025967741452302) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 10603446277) (lf 11879456909) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 12080218164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728659) (lf 1022424878693253158) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 1153025968546758682) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868939) (lf 1117010364392734806) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279119897) (lf 139650460008506) (lf 66524279119897) (lf 66524279119897)) (node (lf 12765696388194831515674) (lf 15235416144) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 8117360116132747804708) (lf 2089087) (lf 2089087))) (node (node (lf 87650737709102135901454371) (lf 981897974504865820) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705567) (lf 1135026961187029068) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076843046387410583718) (lf 8117360102938608271372) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522861) (lf 1153025970560024632) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 1022408385213284378) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753059315888) (lf 1153009475603660822) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 1253523) (lf 12080701492) (lf 1253523) (lf 1253523)) (node (lf 11879686313) (lf 9371972909123995729972) (lf 11879686313) (lf 11879686313)) (node (lf 2007237) (lf 15235153968) (lf 2007237) (lf 2007237)) (node (lf 13872496543863466164312) (lf 91270202834976) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51131384569869) (lf 11543085084) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665770) (lf 786508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 2097379) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249067257) (lf 8560081975002093977638) (lf 17249067257) (lf 17249067257))) (node (node (lf 99517145063587) (lf 125351037239324) (lf 99517145063587) (lf 99517145063587)) (node (lf 4765294659) (lf 981902372954128470) (lf 4765294659) (lf 4765294659)) (node (lf 16712016101) (lf 8117423153333391573004) (lf 16712016101) (lf 16712016101)) (node (lf 3522871) (lf 7969849227131725791292) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 107764756545596) (lf 90119)) (node (lf 125906229469349) (lf 1035953265466703900) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624729795) (lf 1135026961187078234) (lf 13624729795) (lf 13624729795)) (node (lf 16712016041) (lf 1153029266142167052) (lf 16712016041) (lf 16712016041))) (node (node (lf 80999653353768227677749252) (lf 3391851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421184014633310388236) (lf 138550008840236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132458639373) (lf 1022421579353014298) (lf 51132458639373) (lf 51132458639373)) (node (lf 974947) (lf 8117396137233185439766) (lf 974947) (lf 974947))) (node (node (lf 47830836387863) (lf 126452897726518) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 102261024309302) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1022421581366280248) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956300009) (lf 7231916398394055458848) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 18144022454295) (lf 1135001672419213340) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559987) (lf 17046683724) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353243) (lf 6493893502061884063756) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 7010609516003201613862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3260743) (lf 127556100358206) (lf 1335443)) (node (lf 8486285992611741450374) (lf 10603642910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393167559) (lf 1022407284762116108) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958059) (lf 6125039686479826386958) (lf 1958059) (lf 1958059))) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (node (lf 846773498580123788) (lf 9371783754641110941742) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405666967695) (lf 1130506871300915232) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056419) (lf 127553416003606) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 14630469637) (lf 5972959257) (lf 5972959257)) (node (lf 11363716799950764785700) (lf 113256140750902) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 972895731106496662) (lf 1022435875286089788) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445854497302812360888) (lf 7674692299359418548256) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87421577519247) (lf 136347495350300) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 125358956118106) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859779) (lf 7674539165976971395084) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 8117396151526836600880) (lf 3326223) (lf 3326223)))) (node (node (node (lf 139271) (lf 3424599) (lf 1153040265822011472) (lf 139271)) (node (lf 11879653543) (lf 138549069316126) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 140752723214348) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 1153018271159943182) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 229381) (lf 2214731789) (lf 2214731789)) (node (lf 97318524477583) (lf 981880382721572910) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632368042000) (lf 1022425978070679588) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2040053) (lf 8117396139432208695322) (lf 2040053) (lf 2040053))) (node (node (lf 50029725442059) (lf 17046683655) (lf 50029725442059) (lf 50029725442059)) (node (lf 93696104730989123407855654) (lf 1135033558256894006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885015) (lf 1044959921273897028) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347516) (lf 1153035864554209312) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87046200935750735069642768) (lf 15435874332) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100905971885) (lf 139653412798566) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214782563847118798918) (lf 6789149493632830849036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195173) (lf 120958090969136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 94563100704812) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1022418280549646358) (lf 5302231115) (lf 5302231115)) (node (lf 17248936145) (lf 127552879132686) (lf 17248936145) (lf 17248936145))) (node (node (lf 7674638256168252850316) (lf 11543085063) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941189365801) (lf 125356405981236) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 11140882470) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 120956614574106) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 139646433230853) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614280873) (lf 963872581281824826) (lf 136901614280873) (lf 136901614280873)) (node (lf 1126020867820241098) (lf 15235481688) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14093884496544902529086) (lf 8560118002699601379364) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013854883) (lf 1144027563506122780) (lf 12013854883) (lf 12013854883)) (node (lf 11732412989545260630046) (lf 139646433230924) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66527500755017) (lf 7674674273965792755724) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244337) (lf 1153035866164822072) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 114361826410556) (lf 155659)) (node (lf 1026919682362613922) (lf 1144050653250650140) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1613893) (lf 9298276025712291807322) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 8117540246923703418892) (lf 893003) (lf 893003))) (node (node (lf 95117487743115) (lf 3482023) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 1116987273641558060) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 1022435873004388378) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 7969840199041750106134) (lf 811059) (lf 811059))) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 14362001462) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788950) (lf 1022435875017654328) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775456441) (lf 8560081971703559094304) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636831121431) (lf 12080021532) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399648923) (lf 126457662455886) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555735073) (lf 7969633027961332547596) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211529) (lf 1153024869840420902) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3457357) (lf 8560226106682844512324) (lf 106501)) (node (lf 1384489) (lf 102265185058846) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 1022420478901846028) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056363) (lf 7969714093854136991758) (lf 2056363) (lf 2056363))) (node (node (lf 113811198697611) (lf 3441021) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637904994343) (lf 119858445107246) (lf 34637904994343) (lf 34637904994343)) (node (lf 936862535504150670) (lf 1022435873407041568) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1859763) (lf 6936696432321592819738) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 786439) (lf 12416393367) (lf 12416393367)) (node (lf 12685058227) (lf 1035945568885194806) (lf 12685058227) (lf 12685058227)) (node (lf 1108003719927611542) (lf 1044959920737026108) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445854496202495295672) (lf 1153024869437767712) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7010483411371519295630) (lf 102259682131996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 139652607492186) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 8559982881516640485388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 8117414165925346115632) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014184452) (lf 3277145) (lf 120960775323736) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 9150566932148176764958) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 1022407284896333838) (lf 7047159881) (lf 7047159881)) (node (lf 1958119) (lf 7010609502809062080526) (lf 1958119) (lf 1958119))) (node (node (lf 5436088337) (lf 5100503047) (lf 5436088337) (lf 5436088337)) (node (lf 96218744414351) (lf 1035923578652721198) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 15235055652) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7674692296060883664922) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 9060483148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 1022438074980466758) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304224719069) (lf 120957017227296) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521290481808) (lf 113254932774940) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150149804) (lf 113256140750924) (lf 138551150149804) (lf 138551150149804)) (node (lf 135805324288167) (lf 8117315066942334484492) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 7231970454783723536440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597722763) (lf 3457381) (lf 9597722763) (lf 9597722763)) (node (lf 12550791339) (lf 102266124582956) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 1022438071759241238) (lf 6107553867) (lf 6107553867)) (node (lf 17248886961) (lf 1153006177068728342) (lf 17248886961) (lf 17248886961))) (node (node (lf 1466515) (lf 837765192095219719) (lf 1466515) (lf 1466515)) (node (lf 1369121227842846736) (lf 139650057355316) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728709) (lf 140752723427366) (lf 1728709) (lf 1728709)) (node (lf 16712130775) (lf 6789140497428692369440) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129505521691) (lf 10603446300) (lf 51129505521691) (lf 51129505521691)) (node (lf 136351858458776) (lf 9371927876426256826426) (lf 136351858458776) (lf 136351858458776)) (node (lf 1126020317460381850) (lf 15235514460) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118619886) (lf 104464611000356) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 29140078338083) (lf 1135024762163740700) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551768223) (lf 963883576398102606) (lf 140200551768223) (lf 140200551768223)) (node (lf 13282196222757233557544) (lf 1153022669072302092) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375413) (lf 8560280143281303289912) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 127555966140476) (lf 548883)) (node (lf 30239724199971) (lf 6641611579735509680158) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369543875) (lf 1144052852273938528) (lf 15369543875) (lf 15369543875)) (node (lf 909355) (lf 1153042460281896972) (lf 909355) (lf 909355))) (node (node (lf 11543879818) (lf 3539315) (lf 11543879818) (lf 11543879818)) (node (lf 95119232770189) (lf 9372062976718496792620) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 16845586458) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056437) (lf 104463671476246) (lf 2056437) (lf 2056437))) (node (node (lf 963853893275631750) (lf 622599) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 837768498751226002) (lf 15435874358) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748167) (lf 15235219512) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 7231952427191074488352) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 34636696870927) (lf 102258474139676) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911211163) (lf 119861129461846) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401323032608) (lf 7969669056758351577100) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326217) (lf 108862791794726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3408207) (lf 1153040265016705092) (lf 122887)) (node (lf 7046766631) (lf 10603823134) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 1022431474018287628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693645) (lf 6789149494732342476814) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770743823) (lf 136351119769646) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071970524325265550) (lf 16845635616) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389599349) (lf 87971265249306) (lf 8389599349) (lf 8389599349))) (node (node (lf 1777817) (lf 15436144742) (lf 1777817) (lf 1777817)) (node (lf 12416622757) (lf 1026940568519524406) (lf 12416622757) (lf 12416622757)) (node (lf 53332287348761) (lf 16845881406) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007675) (lf 7969876233336327274528) (lf 1007675) (lf 1007675))) (node (node (lf 855771900802154638) (lf 1116994970222805020) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570810909) (lf 16912449632) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705812644005) (lf 7674566187574735667212) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490077) (lf 1153025970023153712) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646727) (lf 3440987) (lf 17181671516) (lf 1646727)) (node (lf 15637881001) (lf 1134993975838244894) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1022435872199081998) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 103363622961166) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 136347495137285) (lf 11879456911) (lf 11879456911)) (node (lf 131404458745999) (lf 98962489393204) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761491) (lf 1022418281623388198) (lf 1761491) (lf 1761491)) (node (lf 8523817079) (lf 1153024869035114522) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407194820747) (lf 117656804655190) (lf 120407194820747) (lf 120407194820747)) (node (lf 66524279136297) (lf 126456320278586) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388745191374874) (lf 140752723689542) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153060609606975676) (lf 1153049058693939232) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805772432) (lf 126450682920988) (lf 10805772432) (lf 10805772432)) (node (lf 69823216705591) (lf 117654187327564) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 6936768482219049484300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440941) (lf 103366441533496) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10403045515) (lf 3424615) (lf 10403045515) (lf 10403045515)) (node (lf 6862972516324592599178) (lf 11543347244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 1022405086678351898) (lf 14698504387) (lf 14698504387)) (node (lf 140753462165680) (lf 7010483406417541988374) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14161207443) (lf 1144009971319816199) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 9150566944242804670516) (lf 11879702701) (lf 11879702701)) (node (lf 2007257) (lf 1022424879364341808) (lf 2007257) (lf 2007257)) (node (lf 1144050661371723990) (lf 6789149504627947126816) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 33537319477261) (lf 1116979577059786780) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 13825065036) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 140754334482524) (lf 53332555816989) (lf 53332555816989)) (node (lf 1148555360443678910) (lf 6789194543922755797030) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88253503491431971867082756) (lf 1117012562409111580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196232862) (lf 1135020364117311566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638257865) (lf 8117414146134136815628) (lf 15638257865) (lf 15638257865)) (node (lf 3408183) (lf 7231979464182001549372) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 114361960628286) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 9297942726354516951070) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 1022401787203895308) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 82472901722126) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81604190059559036492267526) (lf 3424633) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 981880382318624814) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920480632667160590) (lf 1022408385615937568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056439) (lf 114359276273686) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 13825531982) (lf 2214797335) (lf 2214797335)) (node (lf 11363464596172608782372) (lf 6443073590) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804250415255) (lf 1022421581634715708) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956185273) (lf 101165807632416) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014166282395) (lf 117653515976732) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150619963546) (lf 136353804124246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827491) (lf 6493947545257412608012) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 1153042462026727462) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1171591) (lf 3211601) (lf 120959567364166) (lf 1171591)) (node (lf 3825606697) (lf 10603986974) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 9396051980) (lf 5436416071) (lf 5436416071)) (node (lf 7315497005) (lf 6936768483318561112078) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 3473791) (lf 1140973581) (lf 1140973581)) (node (lf 97318524510375) (lf 1116988373153185838) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395921) (lf 1022413883442593828) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 6936768489915630878746) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 16912449541) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 125351037239350) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900403601495359512) (lf 1022425980218163268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 7969930276531855818784) (lf 2056379) (lf 2056379))) (node (node (lf 18144022470673) (lf 14362001436) (lf 18144022470673) (lf 18144022470673)) (node (lf 11658900734476825231388) (lf 138553766936676) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 9003056068993060733092) (lf 6936714439023520940044) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244321) (lf 7969930285327948841008) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384601) (lf 3318163) (lf 1384601) (lf 1384601)) (node (lf 3959791659) (lf 98967589650476) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 140752723230734) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 114358739402766) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 10603446279) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651726) (lf 113261777895476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 1022425978204897318) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 108861986488346) (lf 8523800679) (lf 8523800679))) (node (node (lf 837756402512576650) (lf 119855827910746) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511025036863824265240) (lf 102261024456762) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439179) (lf 16846028880) (lf 121510733439179) (lf 121510733439179)) (node (lf 1720444884832141422) (lf 96768029491236) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11208532131) (lf 113256140750876) (lf 11208532131) (lf 11208532131)) (node (lf 34638307647519) (lf 1144034160575987788) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870067985174806694) (lf 96766418878476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408175) (lf 1153029269094957112) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13624369291) (lf 3228009) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350157) (lf 11543511084) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 1022413882771505178) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 91269531746326) (lf 974965) (lf 974965))) (node (node (lf 1482899) (lf 1144013269854748677) (lf 1482899) (lf 1482899)) (node (lf 11879686289) (lf 12482723894) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854691524) (lf 16845766704) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13872496543863466164280) (lf 8560036935707285307424) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127663781805736280076) (lf 94563100622876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 15301640268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 2097403) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050873) (lf 1153018272770555942) (lf 17249050873) (lf 17249050873))) (node (node (lf 99517413499043) (lf 126450683084828) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570601027) (lf 9298140915524447191126) (lf 5570601027) (lf 5570601027)) (node (lf 15638241481) (lf 104463000387596) (lf 15638241481) (lf 15638241481)) (node (lf 3178809) (lf 8117423179721670639676) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 8560172059089269456956) (lf 155655)) (node (lf 125906229502117) (lf 1117019159478976540) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 1144034160576036954) (lf 14161600707) (lf 14161600707)) (node (lf 9150634525732254580904) (lf 108861046964236) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 139649520484396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 1022424877887946778) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 101165136543766) (lf 974931) (lf 974931))) (node (node (lf 47832447049751) (lf 139646432886791) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 1116994970222805046) (lf 3557187619) (lf 3557187619)) (node (lf 65426915254295) (lf 1022424879901212728) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956299993) (lf 7674638256163890004000) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 18144022454287) (lf 11677319196) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559979) (lf 117661569302606) (lf 105016045559979) (lf 105016045559979)) (node (lf 16913244378) (lf 6936615359831718608908) (lf 16913244378) (lf 16913244378)) (node (lf 3547567) (lf 7969840207837843128358) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3342663) (lf 17181425726) (lf 1597587)) (node (lf 1035920284480454790) (lf 963857187447685150) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 1022408384273760268) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 6493974567954688507918) (lf 1859787) (lf 1859787))) (node (node (lf 113811198713999) (lf 3375485) (lf 113811198713999) (lf 113811198713999)) (node (lf 846771849111306380) (lf 11677564974) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813078204559) (lf 1022424878290599968) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056403) (lf 17181098006) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 14630469639) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447603) (lf 1117005965339246646) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068054) (lf 1022438074309378108) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445854497302812229816) (lf 7969840204539308245024) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 105014032031895) (lf 138546787041308) (lf 105014032031895) (lf 105014032031895)) (node (lf 33539064504349) (lf 126458467762266) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859747) (lf 7969687071156861091852) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 8560118009296671146032) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204807) (lf 3473751) (lf 120960238452816) (lf 204807)) (node (lf 12416524455) (lf 139648580960286) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1022399588314824718) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 6936804512115580141582) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 229383) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155279) (lf 8412697177994545545262) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448521) (lf 1022431475628900388) (lf 14027448521) (lf 14027448521)) (node (lf 16980549861) (lf 101165404979226) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738724379) (lf 17046757502) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407855638) (lf 1135043453861691446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 140752723673156) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675216444) (lf 118757993938976) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10625756950164884619280) (lf 16643981340) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916332548268) (lf 138555109113976) (lf 103916332548268) (lf 103916332548268)) (node (lf 108203214782563847118798886) (lf 6936723446222775697420) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227941) (lf 1153042462697816112) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006739467) (lf 3375461) (lf 1006739467) (lf 1006739467)) (node (lf 12550774955) (lf 981879282806997036) (lf 12550774955) (lf 12550774955)) (node (lf 5167996995) (lf 1022420479572934678) (lf 5167996995) (lf 5167996995)) (node (lf 17248936113) (lf 17181032462) (lf 17248936113) (lf 17248936113))) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365777) (lf 126455917625396) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832836819) (lf 15235072038) (lf 14832836819) (lf 14832836819)) (node (lf 7986667575) (lf 1153042461221421082) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539877081226) (lf 1144040758250029158) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136901614280857) (lf 981886979791339578) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126020867820241050) (lf 16846094424) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304358953199) (lf 7010609514903689986084) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013887651) (lf 981902372551442460) (lf 12013887651) (lf 12013887651)) (node (lf 105015911243935) (lf 1117019159478976588) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500754985) (lf 7969822179145682452492) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260721) (lf 118759604551736) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 118759872987196) (lf 286731)) (node (lf 1026919682631049378) (lf 1144052852273938460) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55530505150531) (lf 9372063002007264231514) (lf 55530505150531) (lf 55530505150531)) (node (lf 892971) (lf 118756651761676) (lf 892971) (lf 892971))) (node (node (lf 94567664820362) (lf 3359091) (lf 94567664820362) (lf 94567664820362)) (node (lf 103915728511147) (lf 1135001672419475500) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114897932) (lf 1022438072027676698) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 8117414151631694954518) (lf 679987) (lf 679987))) (node (node (lf 118208171532435) (lf 927843786880041018) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 14630469686) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 990893079735795768) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775325369) (lf 1153018272367902752) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 34636831121423) (lf 98961147199516) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399583387) (lf 136353267253326) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287299617) (lf 78074720927756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 104464745218086) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3490125) (lf 1153035866970128452) (lf 303109)) (node (lf 2751782949) (lf 837756398552432670) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 1130506869958737932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1663147) (lf 87970459942926) (lf 1663147) (lf 1663147))) (node (node (lf 113811198828687) (lf 3473789) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189316623) (lf 11677728814) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781587041621250719886) (lf 1022438072430329888) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1728691) (lf 7010483408616565243930) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 1106016) (lf 14563877015) (lf 14563877015)) (node (lf 12148170917) (lf 1117010363385823286) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 140752723607612) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 104464342564896) (lf 1024123) (lf 1024123))) (node (node (lf 720663361889681550) (lf 927843783054671900) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860061) (lf 15301640288) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280612) (lf 1153006176397639692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195163) (lf 103365904662576) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1187975) (lf 3293529) (lf 1153042465382170712) (lf 1187975)) (node (lf 15637749925) (lf 9371927861033094037534) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1022408384407977998) (lf 13490512069) (lf 13490512069)) (node (lf 2089199) (lf 7231970431693979353102) (lf 2089199) (lf 2089199))) (node (node (lf 5436219409) (lf 117656804573212) (lf 5436219409) (lf 5436219409)) (node (lf 105015105904783) (lf 1135002771931267118) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107619411) (lf 1044959919126413348) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 7969840201240773361690) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 136347495530501) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 15235334214) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 1153042461624074272) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805821592) (lf 119852807847964) (lf 10805821592) (lf 10805821592)) (node (lf 1564735) (lf 1026933971449659468) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 91268860657676) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260711) (lf 7674692312553558081592) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10403029131) (lf 3506533) (lf 10403029131) (lf 10403029131)) (node (lf 11745452171) (lf 837764093791649836) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 15234940950) (lf 13893198019) (lf 13893198019)) (node (lf 15638077617) (lf 6125039690877872898070) (lf 15638077617) (lf 15638077617))) (node (node (lf 1728659) (lf 11677319175) (lf 1728659) (lf 1728659)) (node (lf 1369121227708629008) (lf 981883680853688372) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14832836805) (lf 1022418282294476848) (lf 14832836805) (lf 14832836805)) (node (lf 17114783975) (lf 90170691190816) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537051025421) (lf 86867861291036) (lf 33537051025421) (lf 33537051025421)) (node (lf 1116994424494424216) (lf 1135009369001033786) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1810525) (lf 16846127196) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 108862657576996) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894275619) (lf 1144031961552699420) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015844126878) (lf 9298122896727891165262) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638257893) (lf 7010609501709550452748) (lf 15638257893) (lf 15638257893)) (node (lf 3424565) (lf 1153042463234687032) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 17181409340) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 95668115193886) (lf 56628003266595) (lf 56628003266595)) (node (lf 15369576645) (lf 9298276032309361573990) (lf 15369576645) (lf 15369576645)) (node (lf 811083) (lf 17181016076) (lf 811083) (lf 811083))) (node (node (lf 11543904397) (lf 3252619) (lf 11543904397) (lf 11543904397)) (node (lf 103915460059277) (lf 98967723868206) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920481182758551622) (lf 1044959918455324698) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007267) (lf 1153025968278323222) (lf 2007267) (lf 2007267))) (node (node (lf 963857191877664902) (lf 1105996) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1482805) (lf 16643981366) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 16845832248) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238745) (lf 7674674284960909033504) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696838159) (lf 442396) (lf 34636696838159) (lf 34636696838159)) (node (lf 102816351084699) (lf 14362083414) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401054597152) (lf 8117243009348296425484) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 114360350015526) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3440975) (lf 120959433146436) (lf 188423)) (node (lf 3288670245) (lf 113260301500446) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 1022435872064864268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693613) (lf 6936723447322287325198) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581174406) (lf 3383707) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637770711055) (lf 138550143057966) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 1044959918857977888) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 1153009475872096282) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 16643981317) (lf 12416458905) (lf 12416458905)) (node (lf 12685058213) (lf 1035947767908483126) (lf 12685058213) (lf 12685058213)) (node (lf 66526963769417) (lf 1044959920871243838) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 107762877497376) (lf 2072827) (lf 2072827))) (node (node (lf 855771350710796430) (lf 1144016568389681180) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570745373) (lf 17046683744) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108474179749) (lf 7969714092754625363980) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522845) (lf 7674728336952530599984) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1253521) (lf 3473755) (lf 17181769832) (lf 1253521)) (node (lf 8560118009301034123428) (lf 95669054717996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399365) (lf 15234875406) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 1153024868229808142) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 783713199668314119) (lf 14026940559) (lf 14026940559)) (node (lf 7010555477762724118670) (lf 102266661453876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1794259) (lf 1022420480646676518) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 8117423161029972967450) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 1026938371845161046) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136281) (lf 136351925076026) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388745191309338) (lf 1022435876628267088) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445872513900345000124) (lf 7010510435711887654948) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1335331) (lf 136347495530524) (lf 1335331) (lf 1335331)) (node (lf 34638576082975) (lf 119853210615884) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394278) (lf 7674638245168773726220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 1153024871048380472) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476787339) (lf 3457383) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 113261241024556) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 1130491477735243802) (lf 14698504331) (lf 14698504331)) (node (lf 130857454665904) (lf 7969714098252183502870) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12013756563) (lf 12080021509) (lf 12013756563) (lf 12013756563)) (node (lf 11879702697) (lf 9298140896832749518900) (lf 11879702697) (lf 11879702697)) (node (lf 1810629) (lf 1022431476434206768) (lf 1810629) (lf 1810629)) (node (lf 2039929) (lf 7010510433512864399392) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 1144001175226662940) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638710399003) (lf 14362001484) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605901) (lf 15571116136) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304359002361) (lf 6936768496512700645414) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274378863047984037892) (lf 1135026961187029020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650795946142) (lf 9298276019115222040654) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638257833) (lf 103363488743436) (lf 15638257833) (lf 15638257833)) (node (lf 3424567) (lf 7305766440476973973564) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 118760007204926) (lf 1204363)) (node (lf 127005338443943) (lf 6862999530218191224862) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 1130488178260787212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 1153003977508569102) (lf 1958115) (lf 1958115))) (node (node (lf 81605370651179753903570950) (lf 3449251) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915460010125) (lf 95663954509870) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 1022413883174158368) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023651) (lf 118757322850326) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 14362001413) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 136347495530550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 1022424880169648188) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956054201) (lf 8560118000500578123808) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521357582479) (lf 119852807667740) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224218816401005428890) (lf 138552827412566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843875) (lf 6789095450437302304780) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 127554489745446) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3244369) (lf 17181491270) (lf 1237127)) (node (lf 7046832169) (lf 125354929586206) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 15234859020) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 7674638246268285353998) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 3506559) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155307) (lf 927837187193028654) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553310987325458780586000) (lf 1022418281489170468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564533) (lf 96767358402586) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 16912449543) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772698647) (lf 126450683084854) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048137830297584074776) (lf 1022431477776384068) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 8117504229121800667168) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793629) (lf 14630469660) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665325) (lf 139653278580836) (lf 103916399665325) (lf 103916399665325)) (node (lf 1099004218327990436) (lf 7231862344203410636812) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277089) (lf 114361021104176) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646745) (lf 3375457) (lf 1646745) (lf 1646745)) (node (lf 3154468899) (lf 7896017206044386557996) (lf 3154468899) (lf 3154468899)) (node (lf 15638077641) (lf 1022401787874983958) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 118756785979406) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 10604306462) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 117659824472116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 1022431475763118118) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 114359544709146) (lf 8523800663) (lf 8523800663))) (node (node (lf 981871590588432522) (lf 1117012562409111557) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 94300641405253634983526424) (lf 1144016568389828666) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 121510733439131) (lf 1044959922079203408) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902529086) (lf 8560081973902582349860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 1035941170838618140) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 125351037239372) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 1153018271025725452) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 108863999754296) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 125355869110316) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 1022418280818081818) (lf 51132727140421) (lf 51132727140421)) (node (lf 958563) (lf 1153012774138593302) (lf 958563) (lf 958563))) (node (node (lf 1482905) (lf 102258474139655) (lf 1482905) (lf 1482905)) (node (lf 797232803100295312) (lf 102259682132022) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 1044959919931719728) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466033208) (lf 1153012774809681952) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478164998020038606860) (lf 963864884028997660) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94905178124558541550600218) (lf 15435874380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555702301) (lf 140753059471464) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304291885304) (lf 8117396146029278461990) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 125905692565667) (lf 136347495694364) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570617411) (lf 1035945568885276758) (lf 5570617411) (lf 5570617411)) (node (lf 15638241449) (lf 7969876222341210996748) (lf 15638241449) (lf 15638241449)) (node (lf 3227961) (lf 104466221613116) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p40293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16148864845913e211282dc4d720b5474e432883aa3a304ec12891cf81c6018a85fc735028e15e485f51cd9032203a8e5c7f910ef223443b51158c3a445440551118e6a0f5488851c98e6a0c241e9837aa38f10b42ea51c586021ac245ac8b5100a1d7e398875f0d120dea8e1d0ad114d47062678552a37f1cd40a48556a37b1cf43aa869b073146ee8978630a37322ac43051b7914e20ce45b8832a237167c88d51b58dba19043ae51b381aa02ca8d8c6270d5615aa8d7c107069546b620e85c4a263218c89851ab8afe18f404190a2a0c3116c031505f8e7a417c1cf906106220c4c8a051a98f7e469e3c8804ca0bf1cf4317827104e6417a3ffc8970ffd469604d8e66909f213c401c85d1005468e267850ca3431cf41f487728f131e243e9519fa2261d728cec8870c39466e327876ca33311c48b251978106385a8cac6f10ed944f639e86af06220c4c89e856ca327138c01547838f0622a2889c57b0e6622d445c87890f06229c42991130c1a1d22894c73308d218e489451918f12229c3a2518f84da18c28c6c73d04da0fa432e87750d460e828c5c0af0961458e8b18844a313135429351878e7a09b41f4865d07321a8c3ba5185916e2142898c7330aae15543099130a3071d447a947638e621d8a8c0c73d04e6056c1cf517f8c8e1d8a8bec64f0ee545ee32890dea2f31b843b048638e5e22d445c87890f06229c42991788f0b1e1443150f9809a43e41b151798aae155430686810e8545de078815ea2eb03c408c517387be08647c7517182de37f28b7cf4d0b1e411a8b6c4d909b600aa8b5c73d07d61dd28b4c0a505fd14ae39e815720e5149629586a10a49459e32487310dc20f7c3af51658ca218c28b1c89f11754586239846f0055457e398874322bb1f848adc7310dba19043af45c98b3e17228acc5a30cae10b437985dca2af1de43b751558492090c2dd51258c4e09241219124a2a7168c2d38224a2a341bc3ae514f8916442c414868b11071e24441861c910b187415c888511561f728a6c74b2297187445388b7110545263c28858a28f18e42bb8731228a1d0c84bc8a70f12214445a9096a28b11b432387310cfa1a043ae90a50aa5450e4558852a28311dc89e513f80fa056489ec475005542968528852a277009c0af51398d6244de03e840901f200aa89ac3c3054144ce88f88baa2631a1c3ae512f8b4a169c015512d8dbe1d72895c8af105b2234416512991721e0c42988b50f12229c2bb87430d02154a893c7310ebd449636685baa247168436385baa24302bc13683e705b91f8688388b48f0f1e1c3f0511f913e21d288ec26105710db61b6861ca23710742e4511990ee223442351058eca441415c51178c3a215c88ac88d110d427684e8764a2271ccc2bd85530d021d1a888c30906f5443e130830907051d76398875ca21b1b243a9510b8aa6122c42888b7105144264289107916e229a3efc88d0fbd44163ef888d1179440e05c80b7003e015c08951018446196411350ff8082088c32c90c6a1fb001c08050fb86c2013487cc8010f23222c3c850f7880210c287ac24303ba0832879c0df03a943c602082450586088a877c29d011d053645287ba81df13742b3400781de03b43584005800a001c0a64f4986160e627a1cf431e92112c79e4f43889a11247a150ed8266018a875c5cf08aa4342874c5a30ba218c2873c1dd041543962d085a50831438e1228243054143860f18274a1bf1cf41338630a1a301048684001801e000413c81f4a1bb01041238062a1b703ac08050d987de19741f950d781d643560998100a1a7016c02c804f21a3089c0148432a19f010c22a8062a19b03e426b815ea197168c39c86ef0d614326075833502011f1645287c4a18f090c86341d3826e074a863c04103ba089a862c2c3218701041228228904700440028001009a107c3c588a3104543063978805101a1e243c288a710b215542ab86810c1a1d2a85fc3810d1e156285ec267054e0a841cf90bb80de42e606d8090a16f1cdc3638754a16b1cc437083e10ec942ce22f80628c17182c3a588a70f122014447837b0c321a42305c60b0c1e1a441bd8891113e2022846c73b211942c632f84b4a15f05440aa802aa15b22dc40250ab8e620c243708383210e1d7a854d0910b21429e45b885ea14b1e0c45c50a38972119424541d183a215b2850c4b90b29201e3988807101a1e0c3c288b910b21d743098556a10718f4841509f840e0a8a84ed08706fd426e0d882c7035d42662d085b8850707ac1718282a12f1cc4323846d0eba1a1c2a9509588b21c8a849c14907054246833885ea11f1cec26e908d88e2159283ac73b20e9422e35e863b07661d12844c7310ec21d8c33e86090e89421e45c90859156201a841c08305114206182837aa0ff0dac790507d8972164283dc73110a2214c3c48783114e22e43a186090eb941de0a4826120ee155283cc3530dfd41de3478382a0e31cc43b088b90f06214c234863d20e21a2c2a9507588e241ce26e856ca0e31cc4324825b0ebe41be30e88b906db22ac442436b86da01741b5506d8d6a18e43a2506b86120e02834c311044d419e45b88b4a0cb1b243ac50638f0a22fa830c56b0d5e0e7a0bec08302f9417e2b581d189c6139401541cf839e015c0e8505d880a10da82dc5850ac94166232841d092d) (ReplayFast.packedGroup 6 0x227c44e47ef913e1fba410c89f10d5205e40b882090bb205c4404843902e210a413c817104d206e42e887e902b217440a47e990ba1fa23e8c85d0fa11f2642e87c88f97229440d47af914a1eba3e1c8a30f951a4644a86908f2b224c3484793911e1a4230ec8890c39076e3e181da809b1e54026478d8f2601323c5c78d00991e063c5804c802f1e0400b509d87b21924398814704c24272407c80f10322304893529587b605241be868f0e620dfc30d86890c2a449c45c88539156214c2ad517f8e6245fa1bdc73506f50e0e39a838286fb1cd41be43818e6a0e023a1c72f0e851d2e397874a8e931cbc3a4506d8e5e41b22abc7330aad156e399855a8aa71ccc2a945558e6615522acc7330ab116be2ce85ae8b6316742d845b38b3a16ca93fc04324fd4a060219280a4f700f493d4797807e1e5a918c739246146ce01e91b2a45f168c91751e1808647828f3c26323cd45f639c917ca3371ce48cd51a18cba46828cac739232943fe12190fea203010488050ef81b643ba832c73720c945562d09154a1ef010c87b513584ce44d2890c65f224145d601f9174a527191c89650738e7641ca077c73b01dd3d2639e8f48a1cf090c87350eb849243aa864c1332191088e0208222844b010411242278082089a115c041045510ce0218432886f010c21b4431808610c2217c043085d10d60218434a0bb010c82e47718e721dc23b7c7390edd1dce39c87728edb1ce43b647758e721dd2114c041045141a602090688ad31cec2b445678e76159a1d0c73d074115b639d856c8acb1cec2b2456b8e7615aa82dc73b20b51d5e39b875683d3169c0f4440b8b4a102a05ac03d016902e601e80b88bbb168c2ee4113807e044a08ac03f0229046601f8118822f00fc08b40b7807a02da058c03d016102ce01e80b2822300fc08845bb8b4216ea2dec5a10b79176e2d185da8bb3168c2ec45d78b46175a2eac5a30ba90e6639e839887371cf41cd439d8e7a0e721cfc73d073d422e397908a8b7f16842df47598e6e1d623aac7370ea91d4e39b8752a50b00f494252778e5e49da8d8c73b2361454e0209152a52309f413c8dc2a51f033c21e9222a51b02c403b928b80f218c2944c62904e609c4358928789be1384015407f8c52189c03f912ea0c7009c00f8478a01340242e18f88907719042e347658e62191c24c876520c620ea942c0d7094249ea941c26301ae037416d90c705454a0624f927f880a10c293ec6970d3e1c8a93dc079016549e601e804105b549de399873516d549d62d085bb0e4a093492f52738d8617ec39151c78dda19442d185f3238d1cb6396927180861492937c5a70c520834151526d88ca12e424c526b85fa4942934ce5b055e3e4284ad0531ee616ac81b45b98d8642542dc52678dda1b14932c5450e4d4826011847324111cb637685250a4e101c218472b8e561a4c396526388e602ac03f52618272075292fc7230e4a04ec1b4525d8d8a496e26b86b0a4b32f0c20e8b9ea4af396480e84932035495600c801b02bd494e5228bb5037e2722928c651099219e28dcc6510c06131c33945ad8e5e16b245ac59f0c8a1b9445a48a9a37222a245ac2190b8d201639788b48f131e24402524f8d7618cc3a2c72f0e89491e2d19246a4631ba4918524d85c619d23ebc88d0fad492e20e8d4ea493194433a47478e5e1d1a840c2612101491e2f986eb245d49161478630a323457410982e3057145762f991078c9a19d27fac4cf0aa922d63a291071169221e44390009073223441c48878b563fd22d6d19110091456397915d0e8911f628a86b088f718d435f859d0e6a0984182837b100a202c45b888d10ce221c2d6861d08fa11ec61a5243862a1ac2920c73504c20f441bd486d863e21b444687f0a47f189433c523d8fbe202a91dc1f3198148e61178ceaa41f483c026523785820b1c1d05235809a483c045523385ea0f32918c64f0edd48be32685d690eb1684917483790ea227c41b522f8d8617ec2dc522d8a8a148a915c88d10d948a639c873d058e0fd2913ca2d244b0f8457e48418c821712261c4c3038e210444587be8f1f225c3c7804c8f83210c0e288170f81488e261883f907e0132910c86b113e22b290fc12d00c548761618224a43747ec8fc87268f4f228c3d351f9826e47e290cd21914da0ea452e5219875a0ecc56b521794ae0eb45505215809a1e3c44b87e505d9484e2bb8be4a4230134042920fa3fe1e32906c7bd0391482e0208ce88f2f04bc088414d829a1e5a904c43309691fde44f87f6a40f1afc448c89f11221a42425c897109548163dc879f91461e7a901c84b112e1ef28fbd1f716b1480643b880aa2331b8c28591190b8920f641e91ff914a1e5a8fec0d500c547ee09c91f981be018a8fbc3d516311fd684287f4a3eb03840ea51f38a821e460268791109947c619983c8907f1e3c44b883ea3df0bf403151ed807a0b823e3c8970f8d47ae06b8062a3d304ec03148598a8a149a0b1c6df099e155442c8865101a22fc1bf86150ec905860b1801f02c1479e17a91e58ca60b728f1c37f23ae156a8f0c4dd080e10ba8efc73b0cb611c43ba86a10ac947762c091db837e16528ecc407080213f2849c73306120524849855523af203c40c885aa3ab1ce437786550edd429e39a83d522f121468538850a35f1b9c8d7510d8e76)) (q (ReplayFast.packedGroup 6 0x57a9fac0d1012d4fce3249126a7e31b2c1e08754914b12e48d588a5106620a29f7c6b50e8d4fb613683a0a7d711a424653e5a34e4f929f4d1850f614f9e36a8760a7cb213429e53e38d821c8a9f0c3c30ea94f7e36f8760907b20f404453dd8c721d229edc0f102254f6634386130aa54f5e1818346a7ab22fc45893d38ec61d8430493d18cfa1d0a9e7c6d10d614efe42d9149239a22fc9df51058c9244129e6c13d04b20e7a9e5c6570de610b42ea53c983e61afc2d753c787c221f29e2c30311214f0e30d8382a7830f8c3b053bf87b61d8c3b086150d120e0a9dec3a911394eee3658754a7731b0439353b78dae22429dac26305494ece13182dca763098c31853af82920e029d6c65d07d21dd29d5c30b25123d229d4c41b0a514e9e1c686b0a74b42942ab53a3a2c218c23ffc7e50ffe0d8a8e0c6cf23814e863a187e10ec14da61d7814726d14e7e944839ea6c31dc43b986a326c14e7637986b0a64b195c992539b8d9e42622edc6c30bb54e6630b8552a7031af431d9380a72f177c45a539580da00aa9c9c63b0e85058e0a38162a5e71af49795391881a12329c7c63925994e3635e907ba0f644c29c5c12902214e2610385baa70f086415c5385a26622d29c1c6f30bad472e8e58344a7030ecc3a5537f8b3e1b94448537d86160e6a9bdc8630ec14de6139839ca6ef0f4c18481490706186c8df5375876a1af43a35373819a46a68d481c2a4db026c325926ca6e31ad495b536f8c5e0a929b6c30906f94dae0df8eb6a6d343041be5367825e045a9b2c24704514d8e2ef85baa6c318941cc51bb82b605641ca91baa2731dac3b4913921bd4d7e0df8f46a6bb44242ab535b826e0dc29acc50520794d5e09f837ca6ab3cac7978eb526a70e240b053518de21dd29a7ce9f0316397a9a6c12b02214d2e10385bea6930c141c053478cbe18c29a2d0910b254d0e1c483f2a683099c1cc533f86161ac299ec26d07ed4cee2258241267320fc2605337a29222fc3b053358daa1ad499053338c661aec3a1533180ee02e2997c2671e914cb6138932b84e645b2994c1fd05414c9e2bc85568bb71bac2ed5325885a12aa991c6ef0caa1db2990d07b0aa6183430987430fc21d7298fc5330b254c76430885f0f06419c98dc7430c121d7298cd0670aa6184c3ae5317839e3cc298ac571028205f22edc5f10bb54c368a485548bb717542ed865922aa4c34111531389ae13f2988c7e10e894c3e0f08208a61b07742dd530b880210ba984c57d256e12e494ed29d11614c1e3a291c306f94c1632a86ef08a611842ea530389aa13f2980c23724294bfe1248222a5fb22c43a152fb82660da297cc0070652040297bd149117e46d297ad1430aa54bce1da874aa5e3020c6dc52ef837e3d4a40bc411102e0132976c6c70ea54bae37d860190ca22622dcc6010b714ba613682e0a5cf0d3419c4795a2921e52972c07501614b8e3c1889aa29b11948a652e1804e10c296fc6b70bc21bf296ec25106d14b6e16e82df04d6089a96cc50b25af211442a52d584da0e62969d2cd0aad4b461ed880f25294b3e03a80b8a383081c19c5057a382415a966d1090e9521460df814110a14b2e3639098a36701d48d952c980ea02ca963c0f102b94b1632e92c38dd21db2960c571257f11a444752bd89ae159295dc65d23294a662b89298a57319743b9417d837e05f2428c55510a2164a95bc57d256b18e43a152b3a2121d1a958c4b911494aa613092a8a55f1ad4956c6390aee4a6c955d1090e854aa61d7874b254f470c1bf52a581ae02da951c83910ad4a8632d9194a53f14cc82841cd81c2073294ec7850b214a6e2678577253311a42a9514d8e5e09841d7914ca52f38cc0c68e1ea1f708f487d528f8d821c92946c46d0aa54a0e0788110a4df1e343f482eea4bb18e42be915ea46f149429184e1022148d626e8564a43b14cc37d520984c20e0a8fcc65b0ed9478e06a80b6895b188c25651c19fe61be482851ad880210ca8cec36d10e545e62f086faa2af048c87d514f8e66453a88cc03b251d443e0169234a2171cd48f151058e624412881c733221542f639e90bca0ef0f5c83b460b8e5e182a85fc03d25190bce1799282a1571684937509380324822840c59f223141ae23490bea0b30f4c84941638e6a058a7fac13121f9074639d81d08b7316842dc48b78dc646b2455c3d52155229632190589077167c41d48a38e76497244fc73d246d227639a90809083167c42048978082487244ac25123f1224e3988ff4911f1ccc8e0488d825a0da2445c03f2205222639c915691030f44887487d8e6245e2000c23700010dfe39a837e8b8b167c2e241f7805e07da0fcc02f03f107d601781f4882300c420844138062104a044c02d011102160168084810f00b4043408b805a022a085c0370215042601b8108813b00d404e40a1806a028204fc035013d087601c821c843700e410d48718e6a41aa210c03b0841107e01d841e8ec31cc43b045c78b3e171a434c8ab10d11e4e45b879290cb22dc43840179116005a40fc88b103d1f3e44587ce8f37222c3cd47e791161f9a3d1c88b0f4520964458824903b225c43e4819912e20723e6c8970f991ea644b87a883b720640ed47fb90321fea3edc8190fb51ede40c87b690932194424482f90ca20ba3dac8650f6921fe446919c90d7) (q (ReplayFast.packedGroup 6 0x551468d5575a1ca55ce37b86ab0d2e13f43a894371a3555c61e2954b0c5216842d195570c0e55be129805d054655b6048801f020155ae3a88d7eaad30f14aa0954b2a55557e34f86ab0a4d55061e295292a81346e6bf8d6b0df2346aaa0d5430dee5504aaf861f0b42168c339867905f6559e2308606aabf1d44aaf8cb2aacb27142f089c2811b018c046912eaac7029425855618b46169c113555f9ab616346b655419ac21d446ac8caf2a8232b26accd590b1e16346b14d599ab2162c6ab555d8702556e30d8558aab313c439355578b42169c127820caaab006c0288100aaa709548765551828e553e2678554aa9b0bf433c554b80b2037407190aa9037206c3c655498c8a11ea6b0cd6b1ac2163c65c554788ae1062aa1d5430ea235eaaa2c2fb04aa19d2a94d5292a55550e1e186970ea61df43bc89c707462c5c31386ab0b462f045e48b5707aa456c45c908526da04f40a3856b175155062c48caaaa7f22e4a9ed08506f954ee31482a32156016402e824f03aa32da683ccbf0b56341aa9cd539195e30e40b494ff191d54e6a9c8c2102da53fc60e553982ee05c4a7f8c74aa6335c40b69530aa6f0f0c1f9553581ba132a925c15502a244ba4b0c69f0c3e189c35585a3007e00f402189610a5a12d44aa924b12a1119e126820c860f13c43a9425f9a9e35942828c6e842f06a425a41ef85ea19d20edc25f042e07bc18381da881f18d42078467091944662499118aa6709541b45531992e35c40bb8c432a5f03aca96c06f225d54ae09881d4aa53016406f80d92155549e02c81d4aa4b216c8e6837caa4711b42ab552180da0242a8fc779233554763638758a7131b3c9c4551b8f2214eaa8cc1e50629545e22a8606a8d704bca35551581d2040240fc81f1099544e23884b0aa23147c29086b0aa1f091c113550d81d204a408a550b83ba0822a84c0db011d3dde15b8f76a87b133ca1e5507862209c41cc550582620402a81c5dd25fe1752a80c5bf049e4262a7fc13521b553f66fb8f6904f63ebaa7dc7090e2a1ac2a4ed49d0b2519a63348630a9f300fc01e81b6a9eb055c89e94f4a32718bc13891930ac953dea79839ea9eb055ca7983a0a27b1abc89e54f38c5e09c413981d0a9e3037c93054ef820e3a82a76c779232908461268210a7571bcc9d554eb8d824f82a74c64d0be619ca93ac6c30bf649d2a72c5a30de64f3e26a93cea71f1b7c26794e4a5374a6c2bb938ea9cf4c443ae54e58ae64c8245bc59f116d538e138820aa21344242ac54e18e86442494654df8cb645aaa6ec6d90ae614cca6dc74329b34b8c37d4797885a4f2ca66852d0bba1e5c12494d7804a088aa6ac1071cf1534e096811690cb219445354d180ae044289ec56d08ee44f2a67c4dd0a45533621686f30a4548363c7920ca997119424b54c98a56055c31783a0a98f01bc1ce54c58b0a4192a61d067236953060ab944ea97f1de43aa54bd84960bfaa5dc6352961180637d86010b8952e6893861506f546563279194a837506c893479386061e4aa5bd0d50e4d52d620e9293117a20e424b54b3a29222c43a4532b8d5e23d4995839ea96322f445d92e7a45621ac2d786fd03d64b9aa57c6a3067152b6351839ea957081c15054a990d2226aa53c1390399529615482a503fa09a401554a38d421ca2a50c3af130d527e35e83a90e895276848875ca93711c495e53ab8e7a4eaaa4cc60500c51c5e38b870b0d61525e08a949581ea03cc35847a580da03440484015802a0034249809f083e209c3d2549384d6088432c82d88f83034c0cd81ca897f03343e084be91eb0c44138839e86df04b4123836e8967198c31844ad895a12ca476c03b006e3a623f4c6550ee90bae3c687e905d523ae47a88ed07aa23aaa48c58f20a1523e02e854ca91b015c2a6548b8212004c10d5489826e0752a43c4550869521609c947f2907016c0ea54818cba0fb43b9547f82721532a3ec0f10f2d51ee06c9260a8f311043c754778d961d62a3ac4a3016951ce07b86b083c31ac40f0820ca8e30cbc080546f8486088aa36c4a3086951ae28d8114a8d3172c303546780de0242a32c07b02bd518e5db8b850afa2f2aa30cbb3170215f45e3545f80ae132aa2ec0670141516e09a8062a8b301b406880b28ebf1cd4a2b887f101622f43af54578d0a1a34a2ad12728a7421c1bd545181ba0242a27c4710ad95136125820ca89745849fc537b8ae64deaa24c5770af62742a23c18b023a50cc07387a10f52042aa22caeb150a0e945ac544387e202bc1f9544189ba149aa1fc86b0df950f636c85330a1550ee344837a967b0c2459e5439818202fc783543782660ccc1b9543584d60fc2a19c06b013d50c606680c31c4d50be32884b0a85b11246af4ce19a9633842e18d68a85703541639229217d50a63c6881b0bd9509e02f806106e1507e02c941ea84b4a1c29354238dba456c8998840a84304cc1b8541f80ae0dc2a0ec05f06e146b622791aca83721ac45d54198536082aa0bc3ab13195056a0a83a5074e25eaa0aca6d076226aaa09c2c701aa0bfaa08c3b512f5503e1619364a81b0c2c99ec39f267a0e6aa05c3b7281318ec3a454078fc24dd2a02c26728024f82a01c2670739500634d839e864b020c0c041ed860e07b419253ff81b2025a9fec12b022d4fee06980b6a7f3195c31853f780de) (ReplayFast.packedGroup 6 0x27fc0918c1b1a5a3494226959e86bf0de40319467023611ecac88af90b4a168434b837908320ff45f386290eaa168c2d38277054e083418b80eb025204d4897806500ea0ef44ff8c1b1a5a347c6168d2518a2319c22682410062031437c803503161e048d3879f100202741af82ab067e089466b4c1b82ea310c6188c37183611341208c8693ff340c0ba8c2a877b34241de8d2d1a4a1be4338959513fd0de61fe8be72b221a5c23d87550eb218a42d085a704ee0154030843906f22be4ace952f054e083418b80eb225e13c403283bd1a5a563c3389594877b1cfc1de88130f36559462180c50109342668c8d0d2b1e19c42c78d08ab3b56746968d032a5e567e09182410c5216842d382a7185a0834075802d018a0c5c89784f100ea349462886f9006a43e2acec6290b42169c0ba952f054e310c615820d01d609040918317225e13dc2788075186230dc60d8c8780621be401a80bf21f12be6314952f05490de621c806100b60ff45f395910d2e11ec3ac86290b42169c13b83792906048c57c82a5054213dc10683172b3a05ac64b8c7d190e09040658031012201b462484f1006a566c646559d824610e402a8d2d19e2347c12080cb0062567489780e918ce00dc937559d848210e40368c5109e200d4692959ba34e1be4400836295f311ec5f3837900be016c1fe95910d2e1d64356831b190205a4616829b067255b218dd4830d5a168434b817502d6307464b829b09ee0ce463c8c8709e20c6c2d58c8d0df22be2a41cd0302d631fa1bcc06107fa56441bc85b11a4311ec1fe8be72b2209dc39f95650b42169c6968c971a420834667831b1319348669686ad0b42169c34b831706720ef4a0c881318861e6c644c0c50b3701a404243798c5211ec21c806107fa1a5c3aa85a10b4e09dc15081eb041a1cfc3bc83792aca34b21bcc6ad0c520e7c2cd85a10b461a5cab28379192d16c6ab28d1887fb2f9cac8869708f61d543ac86290b42168c13b873f0bbe19ac3bc866d054a0a8427b81eb2aae093c30380550872118422a952f07fa340c6868d0918fe163c0b589c087fb1ab4314839f0b3616842d1869719120ff41bc8c7d047a231cacd43fdab2a27021bcc317077a271c4e189ab138a272c40886d70d6e1cd41bb837922b6206445e88bb296248ac44886350b620ff42084c89991200eca41823d19e205ac63e4c899a4205ac64454838246566c0b58cf12906347aacdc12318fa321ca41c0312ae951362d085a728992f9e34b847b0eb213c45f34ca780be520a5f3c47b0d2e1d6427b95910d2e11ec3aa87590c521ab42d085a304ee1614acd8ca1195a329c0938031088a2f9c15282a1193e562c11e952f073e31d4ace8cb7049e181c3358455195632a4067803b24dd567637c95651752051c5ab4be78cda0bec33882f517cd566eacb813121e60a92accc0df2a5555ae1f6877497cf169c2d182250b4232846568ca7196e32ac7a18c9d024e00c412086f9007255aca0c820d18420c5c0648481234e2f9c55e880104320d7aab5cca319421ab42d0869719360ce418d956aab2f04c406c81d4ab2b348c2c78d24ab235644a0ec5a30b420954a0e8606ab231a5c23d87550c3e5644ac38676ab2708ec11a8cba9a7f112c2238d3eab2318a4ac855658b42168cab289c6ab2319c4ac482a0ab1f55044ff558d93aa17844e9558b8032013c0485589866a119aac3c1332b0b09441b855839abe163c6b45581807200d4627557f80da02d2abed0e3044d55eeabd8cff046233aaabdc23f046a334aabcccb31ab6163c6b2553b818a01a4a9d557390fe202c1c05571855e316a1b9c05f00c20dcaab7cd6d02da324aab5c5ab15f155260949514aa871e7c04e553b810a05340e255298f721e9c084499986a6265a23dc3c50d5616842d186972a861bdc23d89992a5232dca9d860708c2116c65c875109f954ee23d8999078a54a465b805900ba094cab6953a93332664aa185a10b462ec42f08bae88cf16842d38466aa8316842d189fd0bc227ea496cd110df2358a23dc47b1332550c2d085a3138224bc5d78bb10bc255aca98447b9332550c37b83c3078a0e8c34f861f0b42168c2ef9541125a181c22f845b2a961d4433c829d05ea11ec3b783cf175e2b8c5d88b5116f65524557447b8b42168c5d78ae317622d445db8b7b155e19041ec847aaa971aac34b84fc925b24b412980612a861bdc30f87512ae219e2496c25304aa08b4aa0954313320f1434b82770ea619ac495892d15c6552cab4c3531621552e6868d0919de04942249574aa830f14aab95430dee168c2d0862908c2181c02c956ea88f007c04849998d2e5504ab989990cd60c1a4ccd5412ae655a4aa186f7078a1a5cabc8753288e32dc1b58caf0c4e1aac2d0813513320a7c64d954b0aea13cc86d8ca70ad616ac5d2554b9936168427989c3221f16ac6534999984254e46508241195e117431485a10b4a09dc3388c9f0546031c87a8c9d007210646538447090a443c1ab8998a88f1a5cabc87532a8255cc22e83c52a96550c37b81350202436c2a6801f01d219c427f869f0d56168c2d2852d0862128c2488091187e33ec6378c571926031ca23557989e255caabbc03b006e31a2abac0cb24dd55ceaa095432aea018422f84572ae555d6aa095430dee187c35586972ae255d487284fd0ea2)))) (q (q (ReplayFast.packedGroup 6 0x470c9de567186a61b6c37e5239887e48e2adac1272b6952663019498a897168ca25539f8e7a4e7a8ddc73d2375453e234914e88231114208519384e6464a001c03b000521462ba8850a5131cf4944417d8afe05f2881c469220541de39a9076acd71b84b35553b82d254ea00ac0c300294e2e074938aa96b191ca5a54578c22515a9b4c57b26d159a61849668accf1954b334517825e145aafdc0c32bf556ce06195b28113030c04441db8b3a076aa41c0d52905505e09881cc874b0e94a0b566f8ae65122a08c3b328214b7e36b92deac9f04bcb2744fb849e13eab23c4552c8d57be1e09476abab04e4ae555a181a25752aa1c2492bdd32260b48c88916f190c45b540587865012a2ec0bd28b950661259418a873030ca1c5431819e50c241dc6dd1075210636e8840912f091444b48898c9e2222440c73511011f8e06082ed2a861f8aabfc0d12b41559606a9564a6970344abf47e98dde1fa2367c6cf26954c2e227930aa503114494050ff83ba43fa87bc44f21ed59b632f80af05c159ae1ea880f222159a612e83d506f5599e3779502accb062c7245627861e589ab31c2f5276959868e688b30e8d587e374961eacbf42b41bd565d828e155a9ddc3c52775596e3be94eaacb3133c8855657a3ae0e02b2ac5572ca7429489356518c12183ca2a51e984a247a2af2c24b0411503e12395e5281d593e28e81148a2f145c08a55f381ba025a2dec6cd0b7913ee22d95f289db13b427d86b0ab4301b4a2c865f016148e6018803b024259340cb92390f421eac04e800d2b41593601b81210f1d4e6e104939b0415592e36185baa517035405a95652515592613782d32515591e2e78430ac8b194433b564381b65822b20c0d525c958fe312862f096905360a681c8ac7b0374a33408f80de023c86f8164ac771eec0e15227830e489ab1cc625054158de3f387beac6b1bb4296563381c24982b18c0d7016958be06e8092a167094c859562d80fa01ec318562b8d9a16eab14d155044d589e186802aac4b038c265546f83ba51bab11c0d7099558860e8881f82b200aa243c63908d215dc24347f586120d2c3fa837a8823207c208561f8ef6466a99fc73d267d1dbe32e83ed0edd5876186830f22c1586e06a90beac33119424356178b4a168c355869f0a46114421856158262072aa46c4fd0da2436a16fc05b29190b5e16f862505ad584e0ff81e8ac230eb44d9560f862200aab06c8af245616cab05c3a706f95826037808e9157098445556079cbe4104249903aac0b19342ea5603a0ce4a4aadfd4e5020114fe8d3884d0a7d51ce21795bf086503e607c9472ac0302f46ea552780ba549a14ac2950c6157fe00d813508ba018aafec45300c557ee03595b2ab8b05a401680cd023a5712afcc451094610baafbc827009957d63d0809eabe716dc30355f18b9a089a40fc81f0a7557be2e78226abdb04ec1b855eb88aa10caaf4c4610a9954a6a9481c2abcf036404845b58da216d2af2c6eb06e1021e0648481010d578e0348086abc31bc4ad555df84aa018aaeec24706d14f6e0cc93daabb717ec33a52318ef648c2aecc453085d575e0788114abab51641f3957eaba7093c86755d181d20452ae7c4d70acd573632d8772ab9711742a65479807651e2ae4c01b00c5571e00c8062ab8b00dc0c291a8ab87100c20c55c184aa181aadfc6570bad56f619990d4ab7703e426b8164ab730ccc86b55b780e201cc31855b58a82213e4278362aa17090ca8555b38926027aad8c1a925c902260338481011156be3648756907b036403144c18886030c2408067107a1302ad6c4a1094a18c2ad5c65b0ee956a61f68222ab4f1ad43a255a5878a51da10bc65b042e1dcaad1c4a7095218c2165c2c1059618c2ad0c50502150d76014842904490a2e119835c85030a04307828aab3f11542e7927ea4070714901853a8b6b16d487a559d8ea21dfaac9c435086e016cac8c023016908be01080b083f308bc0ec81f8aadb095412685ba800720948d38003083d559603b82c1016942ce07190b2a9070b141128021016948e60188445234d489e035809c9a8b1b2c363820c877b0ef40ba816b183934fe15090b9054d348631485a10b4e16c4048805901b608341504d098a0a31ca434c86910e5321e61a858f186d2236128888c98a704d439445b18c5216c2618cc3116b62c6c1e98a469863489c1ea83db144930265a88be787aa2c425b9c3db144111ee05f8c52811b1a5c23d87550efa02322d8c2a7289a0a921fec4810192022a1aec33b06b90de669f8d450886357a18dd5932472333a046c37918620c6c046435f81a201b4058408d8c5211ec150835f040603fc07e958b01190d7e2d085a7041a016402e956c863730c4356862908f60d7c1cf85a50b421a5c3ac837908320ff45f39591053616c4a41831b09e234b46408cc11a3e34942d586f916e6051c2c28c088b6356441af83fd0b620bec6904c3186be0ff45f395910d2e11ec3aa87590c520a9c152824b186234842788d0898630c6c1decc8102d230b21afc47b0c520d7c1de82a704960a921dec35f00b2519a1afcbe703720d7c02794670d2e11ec3aa87590c520a9427886712af225821afc5a50b421a5c23d875906f210641fe8be72b2218a43aa85a704ee2be41af80d501b60a9c106831701d644bc2788065077a) (q (ReplayFast.packedGroup 6 0x5f4abedc65f2e714e762d1939c9497051c52557d98c9a1bcc2f785d4afaf0c241c151a5a59e4692b65c4712d9647e2beac0f302315f4e1bd91c30e955e4e3269792afa304f444056ef8caa1bbcb7757cf8fde0c7abe6d6bb0bb95f2e2cf8645222d5f2612890ecaf8f109c20557c5862605641cd57c3957e1d72215c30d2d2210ac857539d89ba4e72be0c3ab2cd15efe12e966aaf7b086440487f706895eee012815caf73016405192daaf571374bd59074a73322b44538891230a4e62b55d6ab108d5ede3f09292af6b203c1c157b39102480445a57b188be132abd7d0c705b15eb613194aaaab7051caad8382aebf429cbaf88bb0c22224296bc1070282468c96b8554adc71cd412e84652dc55eae379842d299a51f429657a9849208a2a64c157227a5322bd3c6f12ed95e9697b8892af47224c852912caf4358b40b2575f8e661d7445d975f11715e7e03795e6af3b5dec708545587b219241309454af3758b40ae553f827e0f6ca9f9126af331924b525797912221542a9579581320b82bc9c5ef0ce95c3e236970eaf2302bc0da578f8c4a0a92bc6c4b709315a36b45968d0ac95e2e83390ad29715bee2cf96faaf1319042e457878c2a0e02bc2c8b126e94a9e9538746af0709841c0566187525982a41c245290555ce2cf9572af0345ec133873b231e194c17a90ff08ee5a0c15295a101220b6c06e90c72e8e43d287fc2f521fd5dfe6f4977d812a5a84039856aaef757ccb618678aef3055c07757778de21ac2bbace0d0ea23842bb9c7790ea51d7e12e875eaee318f43af576f86561ac2bb6c64f0ee95b3e0ab96cf0a555ca626e873b0a4e069cb949072aed73494bb5475f8c8e11943af576bae5a37caa81c42d0de6195ca81576987421a8c3ba5767a26a19b42dd48858b3e191410c8884aecb02bc16b576382ae5a9abb0c2190b915d7e448914327311a463988690957f192455f575d94024ccc4fd575ba14a4a32a2bc8092eb51a46a2b869111224734badc8bb2971515e30c9456aeb3475c2ad5757836a06c403a80b4957f191c55f5661acc222728c7c653231d4ec632993b0aeab091417f57538e7219748c75751860a2b52ab5c6550dde55aaba7c6f10ee15d362b286a10ee95d2e1f58772a217051c8855723ae460e82b66c3eb02ae5b32ba4c38f0c615d1e2f78676ae8b1bc48b54407880e10ba9b1c63917bd1b1e0f586c726c55d0e1f695aaad6758b4b595741a83e5222b9fc3c326815cf61f492d48f271b6c3c9573b8caa1752b9cc08d27615cde25b84ac802f005c08557358de25cc2b99c6c70b7d5cc632e956aa76f167c9db42838cee0a0c2dd572f8ca60fdab96d5b701295cae25b848aae535a44b93c6270d615c96226853eae47099c1e65691861a5a42b90d6270d615c7e0a4813f13f15c761d0839d06160f32b8dc6c32a01528e34c94a2ae3309b41f3839cae2f0c2cb5357158dd61752b89c69b0d461ca2b88c46510fd453631c864b22995c3e325887eae1b010402185dcae1718bc151570984361f3c3d5570780c20892b82c1dd0449481690281c4adeb167cb7a544780ae511a921c0270052490ab81c4712315005e00b87aaae03193433b56ff810637d2b7ec4dd0d615bee3218882adf3156430d837eadef197c2388630ad6b01bc0b2555da30a42b4aae56b381f2059240ac8150f59185e2ac86171121293e0a38a4ea1ff098cb5a96b321fe0a82b7ac6e311215a161869684ade7195437785d6ad0b0994b4256f184d608840f456ef8426175ab76c023004e05729e2c6db27895bae379922eadd3020c31e8286adcf017402b82feadcb119424656e38c7a21fab70c25105fd5b7e0fe82a68807100c23c56dd9d22062c72a56659e3a599474356db86060c82b6cc26706160efc1cf532f877e4cbab6bc46d0ab55b56136839cada753cc89e839eada3159c2b486af2d9f18bc1cf56cd8742189431787752d971a842b653ed87d24fb278dcec51e3605a46f456c988d21562b63d5b701215b1669f806f054d5b0e06d8096ad8317c4b5fc6eb0bad3ca67298f2903163a3a6eacdd51e0544ee011913a9d7b0f9cb4d4ea99d5205bc6d84dd59baa05a475e56bd8bbe07ac2dd56bb808610ac01556b98c4615b2b5bc0dd2c115ad615287a505ad5ace15287a527655ac601f803d03695abe8aa8224ad5b53cc89e83a0aa0316fca808208ad5721dc2e456a985ea44828c5c65f23155a9e13683e707411876234861d10fe473442b906aad4b44b497ac4cf25ea22e2b51d1490aad5a860378094ad3f1f7c3fc54af8d2652ba994c26526515a762ef834d0df95a6e1368f48ad33029425654f782ae53dab4bc129022d5a5632982f50cea0a842ef81eb2d2718cc35d85aead231abc18791410ad95a3e2b3856909ca5a3623b802aad17138c23a8564a6bb11a42bb935d26655a26a108338ad0f00ac0219666ad0b07f40f451c98e8a470c8e4568384ce0a82b40d67511e955ce13086450e6a55cab3fc6350b3a07cc12d83b111061f4c84151cb8432472cb3ec5e1116959ee329826305ea0b6487a82a0acbf229c30a965ea3234644923567982921d8c3b086150c261a1c885567788aa10ba8bdc47122f559d6010802502bd4b4e234857725a5531e01082651a7d36f604183b11b7901c604a8071298d46f613391bca6234c448935673a93e) (ReplayFast.packedGroup 6 0x1b6cb3e85e1155a52c4b0e93b089a721ac3fb86db068e0d1437f86fd25be140c10985df174e4e0c5ca414b87aa1b6c184814b0d722634571981715c1052e45c908507aa1b6c18484d302962704b058ae289a726fcc0f8ae08297605c4dc88b9210a450c45d886b0fee1fbc1ea86db06124b04c0b929926ee59544c684d109a6052a2cbc5970ebe609c1d7897b0b2e1d7c1d786b507aa1b6c2ea875f075e1cd418486db11760f5410e886b0752263438189c3117a48ac45c8783266615bc35a859d11221334319873b3052261c13182f505420a940f587ad0bbe5a4a381c8c90d6a4a542eac9b9305626fa2cbc8b907aa0c242ea8b9f0b2e2eac98b84cf2785165e2ea8b9f308e22e484289c92f822a144a088bb10d6087436d84d70b2e1adc5de93893096177c1a687030a662ed294ac4d727125a74c25459789ae17545cf88b9210a2724be08a851282611c45f8785117621ac10e83d50eb61b6c37b8375176a1dfc29986ff0df60d342ef984b177a17845e1864d0cea19cc17a84b707e22adc2cb900302d622aa2eac9c90baa2eac18486db07aa605c5da45d589aa611c36888b9210a2724be08a851282087437b85d50d6e2ef4c25956d2841175637b875b0efe1354c2386d1117242144e497c1150a250445d886b117a21dc10e83d50db60c241ba9849069a612c5de85d50df614bca5d929508562f0cb3e90ff156d52ee45d886b0df614bc368894107e65ca435194bb1705175639d89410bbe17845e185a30de65394326830d061e175433a867322825aec1348668b097081c36784152382531c187962709ee450413496c50ad5612643587f70db60d1437e82130bbe4e245de92df2dd62f0ac23c30915d627241a986b9303961162008418a78742148a193c2b0871b3484c41d98d46149a0a5c14b03b161061a98aeab07f177c0f7c65303dd60f63298674b077029407258378ca212bab3cc4d7289d59c62bf88bd105a428c25c88bf0f0a22e484296790b2a05d41be54cb8bbe1be4c1b86768f5b1e94329867705b6037486380910b4656da10ac4b92995076636d983106a659c41a383450dfe048408582350f5a0c8c017821503b15d1e326974686ab1b6c37d83550dfd60e62b9857d15110d5637c85930b2203342258354b06f12dc2c85835ac6e070a9d1c651274560ce2b993a0b06300e401b834ab05f1e94258581d91761fbcc0e560b828e582a9e1d3c30ab55c4631c971090f71f1443d582d8b3a18d4c12582b8c7215dc9d05829b04a118c2b25827875a1d7ac12c7350c92098443f58238d7259c2c10c1fd298d607e45d87ef06120d4c35c981d874e0c82c0dd51d303313dc36742158db60d141a386ff042a048400b435586ae0d548d45817828e15d44039654b02b04f4a27581391724214be057db8e6e5f6ac08c3f10365602e32397fd2eb6602c45e575baeb65ff2b2ac3830c2a186cb2a580b8d165b8ac03c5df27671adc31a85ae8917197cc03421d843a0e8c1ea875f0916429c45c908526da4c5ec0889c8a52b494c98b421da52a0e8c1ea830909ae513c09e821d06f94a561d183d506121b6c94a875f2ca2122c9d98647224e22f445c88bf105a42143c2936d13922e0cb3cc4b92cf14ece1d1875f09162e420fbc65f276507660ec81f6acf315fcc0590a2a52b122c1d1875f1769421e94a90872cf160460a38baab01f098c32982f505b160368e688c1101a45242679127300b184c2ad566b8a4e54f637990f691cf028c26547d18ca60b6a3afc6db0d6a5f7a348c58525d9122e34886b70d020e8c36d87d10ebe122c1e2873707aa25ec53f85a111ce18543099803221629ea473c30928aa295c1ea966b224e22e412c90852dee4db40a38a7a8ebf60143e883a309160f1436d830907aa5944a2a873714ae29dc4bd86530c8e449c45c908526da04f40a38a7b0b0a135c07788e70ebd122ec0287d10d221ae436d848b2a79601e05782dab00b1f44c039804b0131614ae758058d221ae457158038b0a526a348c3a307aa0c2436d94570fde1a44a9fc35306411a461d183d50db60c243e898090d2254f41e2897b14f6051c2ba9804aa7b0e8c1ea830915c2429c4c688b9028e54f2348c3a30fa2602436d83d506121a4426694550e6e161424583c512f6295c32988e714f2423453b8647224e54fc45c48e78db614cc85388b9210a444430a88e7300615fc53a448b87460c241ea965128aa1cdc54b8a5d011a098c9d896f7131a118c56e8adb0c8e12e42bf9127117a22e445f882d210a1e14245936d301705a42ca58098fa22b8cc03c3c514f91f461d187c9acd208768e688c1214d07de3e887c9043a4b7c0fb5805900e0df2bf2c1472d9315e4b64553fa10a5f940774617828e185a473c471061259aca9f825904ba284c31888e72496513ac01c3d52cd6449c12e88bf14ee29d43c2907c8ebf29e45c3875f16ed6006216852cafff159c34c8752affb191c89357df86120f54b2887452fbe5f82760cde11e2205a476057fb84c60b6abfcc6230ce95fde3d282daafeb1bcc32c85d6afe70a3431857f182de36eabf7c64d0bb15fb643b88b49157192445557eb84ce0a929cec09b1c9110ae26e873b0de64e742158522a7af0d4c9eb57e984ce0bfabf3c6a10ed95f9609e936cafc70ebc4e057e1aca24c42befc8a70c2a42b488857dd84c2))) (q (ReplayFast.packedGroup 6 0x2edc5c2830b0a9e1cf436d815f1d7a2ae4a378dd100c617d45e285e12cfa21a49d945f5a9ca19342fa8ba10bb24b04267853308364b626e8cb851396251c03082030496093c0fd8a870056020c6e88bc50c9a176433b8429099537462f082191ba15a56185873d11ea4cacb6c839f0c4a18a431782730d625bdc105806100b2092c127867701fa13dc265802b2d2a102ab7bd32b06161cf41cf86290d6209cc317862511ea0ce407f80fd09ee507ca1095850056102c03082550cee132cb4ac4272d2710a437a52e78d6e215c97388548aa315444e55347a7020ecc0f997cf11594a561369346a443133c9464fe1ad26488499945518aa20a7c5ad8b85176e160437b873f0efe4dc445788b1105a1ed47f08a87076e46ac5c98651252a135cb4a94c1148d5a56238817d027a15b294aca870106161c70a8fed812a4fd4af9807309613f865db9371115e48ac37b873f0efe0efc99796d904ce5b141038bbf2d2a0fdc0ab858720a9154635a966915da0c0c1da8bb70b021d1c45683218fde0c8214fc14b176e052c4e5829f17960ebc35a85810e8e229c85686cb15724a5452388af105a1bdc3bf83090ca61544b348fe110e20df412e83cf150e479c17a80af014619d4bd886789fc3160409e8147175a135ca278b85172618e48d590a3150e0204448c26305ea0a94381c337054515460a589cb053e2f2c1d786b50b021d1c45390ad0d962ae432988ad10d622bc3eb86f70efe0dd436d86fd0bbe19cc33a82e305ea038c54383cb0c7609747eb8871050e52240b48f2c853f052c5db89cb053e2a1c1d5825d0e0616145d68b85028e21c440691490aa11c0e0a589cb053e2a1c5db8703101620344169149170a46ac5c9855129362eb22a8c57f0aa121be0a3882f8aea548a381c14b053e2a1c12e89cb075621c409e814730122eb214fc14b13960a7c40691490e0615bc2c28bad0aa22e12381c29f10121fbc381814b06125694b348aed0d720c8214fc703011a052c39b89cb06120dd437b92950d96291c55c829f0b0a2eb40a3837d079e20bc1b59669276243fc8f3875100f202bc764906302c920be1e290fe853f052c38186cb1572098c4e59295148e02345db86c90e6e251c18486f70eb256943a9836b2cd22bb49d88b850afe20bc5d696f708ea2e4c25c8fe10cd63fb4437912325960a7c0ff8417215e132c0708f1a90df2ae439b808d2762272c52386f72b4a0dac576882f175a11d44a38bbf0bc22f14437837d1d8a0f3c8578221301d21be09e9808905f4ec432983750a9e051cb058ec5079e58b48f38165015e418a381c08d02962edc3648737128e272c18487350db60e8c1d39065298a2bb45c2856f175a606c0a38bbf0b3a1adc31a882f15720984440880b101221dcb8788912cfa2e4c2678bc50e062e82417cb850c6a251c329826305ea4ec4bfb82a1054a4ca486381eb01021eb4adb85df0b9a45b42d786b110de587441790a317254fae2bc93eaafef194c13182f52fee0a92bfec46910fd5e26891950b0bad421e1ed9086a31f1cf48c7573987d653d2b7bc73b2ded005621e8014a7931b7cbfe51bd8dba5e2289cc7372e7118de31b93c88a2f0f0c8de40f581ea145a60dc73d227121b60918c1a874b17841d292de8e0318dc9e481f310d91b1e3f7886b063e1b1c38057bd827a0df2bafc25d14ad5d5618497bd0d95445613091150d955cee5738bc327762a02b4ec3d1142d59c6349951eacd30d4c576565588ba132aab6c6ef2e751f763ee82ba8c33215442d8891239a18641c0555b8d962a5aa65c1e3045552ee1d4898ca9630b0cbaa54a9a286223a287c03b006e143a9bbc1bf013638ba858c0af216121864308590a6af470c365529586120f4c9ab5241a39a0e02432d33310ca59f23afc353152d1b2e18492408bab09841bd45978de66002281c7f728ad0e96a5493b28297052c853435585ea19da10ec2db07e1052e10e8597117242140a583550d021acc8a186db0eb2161428185d50a0626fa1aac597074a1b2c10e87590ade052c18486db07aa22ec3fb9831117e1e1445c9085228621ac45e87350b0a140c462897b138226e44df825d0c7a4b04c059377253211a44de89bb099a1a2c1aa887f0a5e1904a6689c48a070f5418497c114f6605c53e43a5829622e484283a512f6140c52e43a5874a59a2281c30906a66072269c5df096e19da0a5c277043a165c832856f0b0a1b243aa814b117242148a188bd10ee0f5418484d30d021adc281955b0bab26e494c89c08a072e949c485df0bde19b45d397ad116a2ab2269c21d0b2e41942b788b92286134c28189c116f615460a384690aad140e26986db043a165c13b90650ade16140a5981b0e6e22e484288bd24560f541848735302e5d7cb2a89b913861a2c2a88635304a261c13182f505420a940f598070f59134e36d821d117621ac2cb827720ca15bc2c286c90296606c0468737117e1e141ea83090e6a26fc4948b7917462e942ce8635112259c45c4865109a6140c5d38703172a14cc2ea86fb2996515417a8aac8e07194439b86f329ca4f2c21685dd061a58742fb97db0445175618483d51176165c10e90650b0a1b6c43582770ade052cc0d8ba50e6a16744488b79137e2e8c31a96711712194426988bf0f0a14cc37d8593299605ac17a88ab1559140e49488bd10ee) (q (ReplayFast.packedGroup 6 0x52e22ebc5dd0bae1014b3b5887827a21c291ec3d10d96086491e82b8b10b1b44a378223048e0ce2c41c24f041562061888271074161fe19c987d848e5082c3dc77927e160168c290670aae15543098687224d44b68339185099e60148965879883a3f7a88dc643223561de23a840aa643133c36f9320b0eb160c31c92f2a66f4cdc2ab5829877e60a2b7ec73b2df961ce0f99082afc31a3c34383d9101e4822b2fd6512fc2597c3a25871836201d40da53ab8da24eaa2ead1c30ba961be32783ef26a11f1e871822883eb06fc4df4009846e0ba43f287c70f1e00240fa56b9ad721dd29d7c149275e1a3c2aa586d8b064aa2c14d8292db1487636c921cb0d71154218586983be09d2c33c3af139560a6c14932eac4b19ccb12867483c3078458d531f837e4c7ac32c657085a165c0d284b4b0c72d24c30c14b1611617e5a5814b1615616e1ec985a8c031784300585da2ce2c3ac2dc3df15f961668339166b0af1784a1158558ca212aa98cd18526314296852981e8987049406684c2b0a7109c255582d88ca60b2c28c0831b31613e324875cb09b1b7c4f5584b8fc21d8ac24c3d90ec5611e0b094672fd50db612d836ca8771d8c3b0861528755aae303867aac7358e433c4887910e3d9a3d9c82d0f65144eb558512b0631b8458b51c984ba0eb48e4514d8b064532befc6e12fbd41de8c290ad20ed60ae0ab96d8a64b4f2c33593248f2f195c3cb5829872a46ecb6281fd227d609e213852cb04b117c303581f8c8e1d72b29d65311255dfe236977e8d871b0cc0d581d8bf619eac0dc64f0dd216e240dc81b0bd5605e32d84aab017114c21953d580ea05729bdc6ed0e514aae31c85710d0e19f49559298a5fb15c48e8d12927aa1d848a48687253116e62fd95db24e616e433991d10e4921462678850a263218c898937b0ec6452433e860925f9059e03a8166b00f050475a58018c72160c3a455df88be577abf6ce6703163a9a881c57922055f3e2bc96a4aeff191cb5250b188e242c2881c63d0106440a8cbd77b232d5cde2c8841b2e6d5d9e374877723f15c3e2bd9220adef1b543ae56958ae64ccab34c4b705c619e2b0dc1e70629527636a85752939538e09c806308a61174256548b884a12b2a1fc4e102c9216626a8858a76700840128164857b09140f182bd04454b9e37487748f9b20e424e47a98f521f34a4551358d6203e42af81649c6b0354b0d8651016d371608b81110dda5252687c6c10ea5342e1e19064914304c486d45518efe19d20f0c9cb0aa22f2c14f8b5b0dee07845d684d70b0a0a141b5966920ca0f0c5438bb7170a21a6041857f2efd0a162c295ee83c315445e5829f16b6153c39981e1177e16841428aed07824fc48328b8508d2606c543863d01fa13dc96585df0bde19845e2859f0fe62ae412d8645233a22d23f9c30b0e7a09b475e839f2c5a057a3f6c0952d4209cc1cf4285850a2eda3d6c01f0b53015c080428593962e142bc86f7062e0dac35c8353060607845df855117961b6c1428ba10a661f542cf8d0f1a162f1427785ef25950a165c28469139615e437b831706d60d4c1818551179607845df86c9053e2d6c39e86db050a2a1c9f083c304ce5d9c3ac85a90fda0a943d288690f5a1fcc55c946f10565bac3fb8bc504320d147ba82b31c6921a635c83530db6177c2f786610dfa2f1486382db11425fb455c47f3a132103424484b7097219dc3288b928fdb0bd414d866d157251bcb758dc50beb08645e245a981020a9433684f721310a165c286b906a60c0c4e5829f16b60ec4041828503d60c7c3f887f3105a1f5c3da91ab21060a0498a8b9304b60b8c523912115710a165c2863d1396020c35c83530aa22f2c0f08bbf0d921b6c89185bf0bbe10349f5943f1055078639989cb0aa22f2c14f8b5b0db6167435b82852cd22bb41818bb703c22a1c1d881f30bea0c7c2ef85e10fe21fb45e2882d0f26133c5d093cb172646ac5c241e1976e1adc2d4859d0d921cf49f0808d170a1c040f590f5074a2f143ea8ba109aa5bac37985f703c11f5639992c1099e1e52380c267011a0f0c39e91351a7e0a9c33395b68beb0ec438042858aa22f2c14f8b5b07822e1431a8469139615e418585a90d921cf44a386db0dee1d64b4a813d050a0ce485e80ff28422a1cac28255010617d45e285e125ce155a2fad4e50c9a2e8433b84cf096e440a142c55117961b2414f8b5b07821d645c286350b5203f427885f500b20a1413394e2850b1bdc14f8b5b128e15445e586c907821d64b4a854f00b221a49d9912f28de2ae43aa8bb7170a1cf414286310ca219343328b93178a12e410c8f96850b1bdc14f8b5b128e15445e586c907821d64b4a854f00b221a49d9815f1e9206740d381a9079e51bc55c81eb176e2e1423489cb0af20c2c399873d2dee2a1cb50820b0106096c014847909925a64072841b05c60a1444287d5178a2114a72943d17415bde4a3912f2d0a0bf401593a3054a10145c980810a4a12e45d084cf22054ece13981531ba30fdc7a4486987821cf43298ebd2cea057c105808d2c5917d607f86f7053e2d6c4a3855117961b242d483c10eb25a545db8b851396519c0ea85f504e601f40a98f49148e0fdc0df8653231e44e46108083150d17d62a88bcb01fe1bdc14f8b5b128e1b242d483c10eb25a54a3380fd03d6) (ReplayFast.packedGroup 6 0x2f14372864531fe16845df82ab0b4e08ac60c86ab150e096c3be8bcb249e622445787df10ee0aec2e484951726513c5d6846917095086c7f85a3178a16842d382ab0456334c0fc869f0c3e1a5c39287270bbe22d44398783283a2a1cc4186790c0a32ec13d8c2701ba57faa0ec5a1177e189c355808d2db22f2c4e58aed0c664bcc2b7857b0ad62eb2872c6290d5a169c2d2839f02a6053c4a3802a93ff3284a9789fe9aff54bc02796089a93319c19f8cd69a8f086466d455180be01841b441f983f216842d284190aa207e4a0e869f0d2e017c030845906e21df43914ce19a9232a22a8c5a10b4a07e42a8879188b210622a8d41d0f2249f42a894208f2307e42d085a50f22113c20c4cdf99be11342258d5699bf50b46b447918f2225962d18bc48f231dfc37b81f91a7a50742d085a519c2351c3c8954719bd1e4669e941d2b120c6c0fc90e5087e00ec69e941d194e3524092858f019a15044b2879099bf357c2e18cde9aab04dc8794d49993a170c65b4d47ab123314017941d1aa611343bf86f71a7a0c6c0fc8d3d19ba00e4872805b08ae3524a448ca9024a163c06691f2999f35546bf487b8c661aecb06933283f307e443d833108cd21ee2d08bbf03f221ec4b3c133316521ee6678d3d19b6168c4b3887b0b862f124b3c61f283a094433a806103f2168c2d2896708660cccaa4955e9a7b168c2d3950e9a3f63ac5db49678e3e351c3bf487b9a7a16ac66241f9a83a1a7c30f869712ce07e433a87232b0d07e666786290d5a1684c7f877d026656240fc836904a2435c150839f3202347cc828cc083f35624c7f877d0dee333ca0e85a30b4e0c5c1b28227063663ec68f8cc119ae111c2d581f910f617b24b3d41d0c3e56f44b3845d0ce5259e09d8ccf283a187c2d185a70b4a56f4339867504a2038c11395c92b8e00acafe89671aab33b42e18d54ab7b1a5c38f95bd0efd333ea0e86971afe333c38f877f1a8e56f627887589a8f1d446a351bbb2065a9a667d1bb283a18a41268251199e33fcade8d2d054209e454355bda83a35fcade86ab0d2e13f41998751079956f630f941d04a219dc1268629054656f400f9450a377642ca0e861f0c4e1aac31486ad0d2e04ccc598d2d09fa619c1cc839f128e46ec2c3590ba83a35fc3be9420b21302345434d478d561a5c27e83330e3e0daa668cd7f1a8e16ac6685907a21e32dac82c5ab177d640e0a78153225d640690c8bcab1ff07845e458fd8bea2ae2c33cb5b30ce2f2ac7dc629179663a44e582a7076e2a1a2fac5f5163563e630f862905f20b6c06b8678a83b507438e8d7ab1ef2d6c1e88b1aa4371c7412a869f0d2e486cc7358f588c263c2c79c255317d63c61299858b1df16842d392ea9987331c6128481198563b664f8279194563ae0df8a46b1d3251c31486ad2a5e0e7cc338b5a8aa3187c1288550b1cf187c33b871d0cf1348e6168d1f0902348ac72cc21193e09ec64d58e384160cc415258e198be31240c58c74844b092411256f5adea22b291dc6ad0b421a5c19c8bbf24762f2ac6fc46130b1637602d805930b1636e35d92a8b1b333bc65f827b1855635e11c823d1979635634f86970e5219ac39358d3847a032c17758d1976e272c5238581037e166291dc62905422bb491d8a8699eb32f42d58cf4b19f16842d3824b23de082a66dccbb0b56336ac66c639319715f43a458c99a4a1be4681523b876648ea887d10f19355656aca8ca2b18f0c141d4831eb18b07cc54358c399a2340413d8c44b0d7168c2d2986ab18303a403f42998b42169c14c92eb8496082a6a0cccb0b5635022e3c6d70d6e178497585c6aae355c4675578d8ca65e32c5fc45f30b160f617c983cb17b189433a58bbb1763adc0b88dbab17705b40bb8daeb17311a42368b74a3d711748f551bda36a44cc8de58b79e9e413c2c79048ae475c8c1cd50458b1a162c82258b58a8a1c8ac59c33306d14cd62679334b16305840ae84d700425a32c57ca6d010626aac56d0471cc2124c81e58aba09640fc2498e66b01b11c4c0658a980a20154b0f854d0de21354b664861897215cc43091430f064a64340989aa96b1194a5a51798dae45e2c53c6472ded629632a86ef2e19462e23696a4a2d3462c8b4568fad1642bcb4757158be65c521b6c63b06d95e3617a91e70cf20264bc658a388a651ac28d8027085d531e0ff94c6b1430d4c6f056cd807e010c296525ba25e1cec368925aad73055cb6686a30d5e5ae2c32c5051d4d57f602195fcad3f46bcb4f82baa8fb069ca3e57ab89ba11c4c3297aaac170c14b05579584265e52b7ac4cf2de94c9e234932699cf169c1158ce6a47b191491e589f875a09741ec989d8c922012a00c3c304ce50043ac589b8aee4ad2c4cc63b076e1d2aa61d4c3114d625e236922125461272c4ac0b125ca4de2c49c1871cb1603632d84b4a787133cc0693c3070622e4c48c615224d5b5e26796d685e70bcc265588f88a210ca88dc6e322355c86368873b0c4e11dcb9057278e765c9c2b651c98c764722baac6e52ea962362d186f3085a195c2cb86b10bba5254a8c588b828e4d22c44c59d0c66452c927460b914e1d222d6c5ad0701123e345867f0d0a1a343054489891e183424458598b4616843035453b0b2229a402c80531121a0ca295889a24e19f44025677917e203418494b98dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x1694c474965833a073a042c245058a454a034c069018e021247ec0670109227e16395b08beb1d441e545e3887263c41bc421b84660cfc10d449587aa2a821a7cba503e629ea174c0cb306a0ba20fcc249317d076e6338185030e311a035c1f90bea0ffc03583cf03b60d3c24a8ab90bc6259428498ff24760e8c30f8677096e1a7c34b87290a5e16845e58bbf249e22c43c298d08beb01ac1e7834f092a2ae40ed89651636187c31486ad05b2291c1e98b5b24660e6224ac34f03b601ac1e78ab9092a178e30f86290b46431ca2682d8892b25940ed85f5163601ac31485a10b46169c2f1833b092a330466b957d11f912560ed849512ca0f222f1c96503b617d424a81f90792340a24ac34f06a22ae21a7cb1b00d60f3c31486ad069d076e58d806b079e18a435681db069f0f441ee8a4716b6251cc8183a083b72ae403583cf0c3e18a42d181db218e0b6417a98ee83b7076c17a8b1b00d60f3c0ed932f16b60f4c52389470c3e18a42d385a505ba02a414cc0fd0055076e0fc86ad0d2e0ce44b2806b079e187c31481db00820ffc16e8c5107420f2a0edc1f90d5a1a5c19c896500d60f3c30f862905b20b8401e8c51113e0f2a035cb1b31fe076c55c806b069e251c55285e306a2168c5e285a1177e0ffc14c81f90d3e1a5c33682f705f21ca457d813509e64e2cafe8cdb1a0e0cfc24a4afb83f23464675833f271631ca552c5a1177e25945e5806b069e0e8c5ad8309249e229c856837b04ba0bd454345e387fe63e434f869703f21c94393813529310ffe2d185a7048a089a1a8c5e30082187c31483e723da178a035caa506a22bec61383f3030632141a783a303b6187c31485a10b46169c5df8b5b0c661aec18483ff05b6089c284822d19fe316c983806b0fc50ffe5528c270d5a07e45ad835115f60fcc314861f24f21a7c3558697035206ac1ff9727175a051c4e54c27869e272c55286290c3e49e42f18a4706a22bec1c48bb7039e06fc6348c748bc71ab48dd435186a2177c6428aa5069e0e8c0ed81f90d3e187c2d08697177e63fc9278729176e272c458852f0cee16043c284b70b3263441f38c2686a325942ef81f906a20d3c0ed869f0c3e168434b83c9066e2efcc7f8cd30e52178c64e4cd38bbe07e434f85a10d2e2efcc7f8cf509e61ca264ec4f30cee58cc88745e3819608fc2ef81f90d3e16842d1869715da2f145df98ff1286251419b85e30e52485427981231a0d309e0fc85a10b46341467982410246032c5e28bbf128625146134c8592ca2f2a63ec0d32c29319e63081911895312630f867486a30c5c4b2834f154a0d446338c4918d304f434f86ab0d5a1a5c52389cb02825c9c5d64c6786a204f418b8965069e18a435683a107910d4618b86290c3e2a9493c8965069e0d4462482dd18a23212624c3e707910d4618b86290c3e2a9493c8965069e07e42d085a30b4e55241ff82db044e142402c805d045a436c63f8c4918fa325c1a88035079a072c5e28bbf04ee31d42f189432ae90ffe6288c8505a20ffa628c5a70b4a01d460cc0eb0055293e1c483c892ef5c7c527897695f7187c31482d90a1234da564c25d2fa52a960ed8ab892cb25940fc869f0d2e1d4caac98fe92cb1df4c7f45098b46169c1248226869f076c4b28509069e347247ecaed318a2efa1a7c1f91a06306431486ad069e0e7cc8188fd1946347c4e548fd8d5a18a41cf81f91a063064c8181ce869f07e46818c190d3e187c35586290d5a168c34b88fd18ce0d3c19c90c7271603a40c181a7034206ac8978c812e4e328c6288afb00ca048c05f82db013a2a94564879f028e317e3dc81c2869f0d3c5764afb8d5a16842d3869706725064c6048fd869e07e468186ad0b42168c2d38697006e0cfc08f8cd7044e08ac16890c5218e08b41248c5119e20ce469680c111fa2bec613c5e324290d3e0fc8d030b46169c18b834f184e335c113822b05a2431402e8c5119e254546338c5f21b6320262fc06b03221f8a613c1f91a060c5c19f954918cd306601f80411a91142628485f5011a2bb454383b1139517d65768bcb076a272a284c1db03f21ab42d085a70d2e0ce455c8509310602345e598e92cc514264e5869f31fe07e434b87290c521ab42848b5b07320f9c2788a470eb22edca3181cf037e3d32284c37507566424c33449598c631cc2e18c6887ff31ec62f833f18fd076e2d185a7055608ac0ed83f131fa33620edc2ab0c521ab424a83a107ee0ffc1cf85a30b4e08ac2d08bbf128e63fc2fa8c7b1396142464e80df0346313c03581db2dce0752284c29902da05a46718c2709ee036c14e8cdb2dce526467544958b46169c155822b128e17d4c8183f719b10ffe15585a331fa251c2d185a7055608ac66c8cd307ee43941c483a303f21a7c30f85a10b4a1a5cc7f9421005601940ed8a87092a19d433c872708c2620c3028cbb04f6309c06e81352b8d076e2d18bc50dca19144a189450b422efc2d382ab045631ec66c83f7030630640fc8cd5011a5b64a0e8bcb15da22bc45688b30d760c0c0ed835110ee1fdc1a5937f0b92039c28483ff002d50862d18bc50dca1914c7f85a1177e169c155822b19b20fdc8728389074630640fc869f0d2e508424a808d2db250745e58aed115e22b435d830310ee1fdc1a5937f116a172428485df1742151439444958b46) (q (ReplayFast.packedGroup 6 0x1b14c5a55258046009c0b2547581ae51d2a8ac8c523513226090810a829b05a40a68c88a9bb20348e691491166156430687489c5338a477a82af1e01520e07190b323d21c92a35c5fb2c95487e01f921ea8c7146ca358027086551063659433a38641b2a16c3eb24613bce71382b71de53bf612d83ab2dd21e243654e319c620abc77e54218d7a0ea4bee4f6187a259ca6efcfb11bbe09fc7b0541d8dde547a91ec26124794f0e36c87d4a77b086488d461d8e6618729d7c64f0ce94e561ec910b84c2442a9bfc30528a94b4e36092d2a60f15840b252d38efa1d52913c3d9244d49e636f94e6a4771934b8a522784c26272402c3ad100948361ec93bca40f0c0c6de51ed822a06d28ddc2e32241469e37585f30e45454e35d92b6a1d3135ca60509186a60c0c18f5061b14e1f849b84f5daf5641d273ed07d2122629a6dec59d240d35a60f98dbc9ac709f47ae4d598a661b6437f4d4b837e601a6a1d1bf0c364eba684c63925a533de0c88e7899eb54942aa4cdf8de25102564c6b529b923b631d8ac88c031adc30045d38efa343a2e8c041007a18bc31182e085a7113cc2242cd806a387401c8e7d11da31c463785d301aa035c2e882cd05a6029c318959f0ced174601a8e1d0ba6035c06a8059007239f447682290ba2173c33b45d3806a387401c8e7d11da31c463785d319ba568c0f1822311da00e473e8cdf0b9e31c401a8e1d0ba6337425484a3048a19da66fc8ed007239f42e98c71006a387466e8c6f2996568a66ec0b50046008403b807921d25c1c21845d3806a387401c8e7d11da00cc6388c6f059a0b1416996492b4618c4acf84050cee1144940842f0ba6087c1108063026a5092669c14f06265a9a662c0d708a2128cac88430990b0b14ad194830ba24a2a63dcab918f30f6c5504c5d830a0474a944c558e6e1cf41e44c5189d213d43584c4f81f61034aa54c1d8d56189c2b2492d925a3072626c5a70b4a321260ec84d196524b609880bb03a9213642680c5187d21360668d5b109a02fc496867118b927363708309278524b60369450913f5c24084484d819633ea2b5c22d047e090411d856b19dd072606581c881f7350c27980fa909716842d3957b28320c6a2b5c6290b42169c65e98e308cd150606a889e8a7705a4af144bf9a7a337207dcd4309ee03ea257c6f9048247ca23dd8d530b103ee6a18cf501f646ec6ad847b1ac630dc2418c5088f746ec6ad80cd1a8616842d280fb0832113c22d843900be3564092847b0a76213442587bd095e12fc2a0817702da05e46198c1d185a00ec86d8337244d150661c8d4d005a05a40ba803b191e349c8d395b90482344225fc0cd039112be8dd80cd1a8616842d2841908b60154a9881c888f746ec0928d5b1a8616842d280fb0832113c22d843900c2017c02a8d590b4613fc23d95311ae2354c68491532d2e27540c1841d097d11ee34f869708f6090411d84af0a821ca468881770906316c4eb45418b46169cac48227063512be6129589185511ee27f84af1ab216842d3847b005a3314ac4820d18560c5c37c95b4895f5744abb447b824a03346ac91a7109a150437b847b095e0ef4a1b892c895f3564aa0447b95f63564313861f095e1aac2b28c5719e635b4669954081f746ec6a18cf50ad602ec06680cb08f633dc01e806d225e03ec01e806d24f244ba07dc25301f641822b5c56b0f73562ca97456ba3da350c91d937f272a46ec199856b260e05b40b58d268ad74e54ac486ab0c4e15ac6a18cf52476337c8dd8d590c3e19dc12880db18f21ee409292051aae358c01f8bfd21da01b42278c55095e352c24989cd13b51ee630f8d4319ea19dc06d82512b1246ec3dc8c7b0636313401e93f521da0bd42278d68989b31349068c4e98f70944ab04c7984a2168c2d38c97191a31e4092823b241a089c63d520d805e00e49064bfd807e2ff29cad3952476350c67a861f0d5a16842d386970cee506419c93db853a5b0a9cad23b23da350c9bfd27902014c1e6478179190149e600f8cf50c3e18a42d085a70cee43bca0c8d3f2a1147b66a185a10b4a017c20c492da3da05b4496523b9a8616842d2845b0831489e6628c43186e30e461281250b1608eca8d5205824a04746354cdd807600e466e51539abe120c6214d0d82463432662c02f005a30923dcc0352376350c2d18187240a071415587b90f7e1e7ca19849121ee454c8d3802f198e57ec6625153845a454c18d5205830e4814913447b819a11ea6b4c61f0c4e12ac9a54d099ad234246a942578456095a8f6cc8d23da325a919c0d303a947b637c8c7ea377350c659952b0b42169402d8418a1cb0cdcaab4d4f809e07526a4c61f0ce51f8e03387e29a6f187c31384b093c7187c33b41d381c2074a3a5c3ad0e9527364e680970aee02344f145158c661aec28a4d1d80a20752683c57517f5341632094e699eb16842d2954699e7356c2498d4e99b704ac9ed4cd9807e03c4a964cd3979a15e45f94c9d8d3e1aac01f80430a51321601e939498d30a8c1e64c67826a572a5fec0e9225d1f3eb378bfd0f9d316e2d085a32b1931462c6817713a12ff62ba857917c51f3eb3789c886c3047c19f821b06c21f3c40049f793ee15f44e74bdb8afe16045ed4bfb97f6279c2c08bfc988f037404b808d0b0d309e09891f495f700f46284aa58b46) (ReplayFast.packedGroup 6 0x4b02af3c41b2475576e2f79098aac70994b09555d86665522a74c64f0ef219caa4fc339061a088a9ecc0dd2d8d1e8e2b787cf17ae1e8c2c1972ea7a70e7c47a86ad06264e8a9b0c5752cb94cee1d4949ea61b18dc54b489f819a1bfc37d95bd26751ea630986112f2d1256c2d849515351d8e31195b72bcd027698685b8801f16e43b0876322924f62006c2310f521e8404e800d001e227a8b4c3eb26c137fe238963d305d2d161ec93f2966311a42bc85529653092c19c45b98b7222fc458857327a521f622884a32c4516e645f8763166245a42dc88bf0c8e1d8443e86df16512cc62dc88bf22b621f45a243838612051c1c145b9917e21f42dc85d327ce2c5a344c1470d1116e6598916927a21d442dc87d98dd6193494745b996624f443a883a322d215bc45f915b0fb21cc45bf89c51bfe596c9f88a8115ce16e436986ed224e2e6c58a86150c7e133c96083032dd221546de82e32bb62ee22dcc8bf22b624d436087d929d2449c30a863f0b7261cc5dc4dff917e456c5aa8dff0d1153a63708b14a51f1b042f9915d29d25c34947872308ba04eca4153d1a2d24b4c5984689917e20341be868f0d11497e347837ca2d322fc9f3887d162d2cc645f93e7166215bc45887610ec621f433e86090e862d1a598c56f117e22c4598916924be45fc3b087630cfa18243a18b28a4bf22fc9ef5169917e21f2884c6eb247617cc20d87231c0714bc2854b31917e21f445f87630ade22fc458860916624f443b04b31917e456c5a24b299662471c59448f78dd617cc8ae88f724bd37fe5aa814713891a2667a837f0d1262426f1d61f1765250e0a3857b254d24f6234989b0aee4422495c2432e09249639b864d0c6124662649562922756dc04948f784a6091491748c5a582051cb2b48c38e665ff214cc415053121ee0148867a2da102a3f8c02d0062380c6f186f91bfd16ce09e9678891317ec339431d926624ac49b85b3123e219c244893d0efa4b4c36087370dda00c407d891309aa1514933831d0d6249cc19387f1126223dc91586352f8d0c761d186ed006203ec01784d524ce1ac41a6832706020c7447b44898b66247c49588c5122621ec31c893128d617ec461873b006203ec01684892dca123425b891908c6194483a86770962092cbf982cb22d25902462c9251256244cbee8829105a461445792b50d024a62461c82d115e60d22d9c92b118616cc433c56f0ba624f42c088c48b6724c40178031122618d443d893d0ba64b4c3be83a310ce16ccbe388f7221a4fc446289252aba2422433c91310ce461496085851249230e461892b308a24f4c4489430eee1b0ac44d889122615fc46258898ba619042c289251226612e23496a4b08b24acb0f8943236a22e43c18913306b18e42be98350e915f7631c97dcb06b23141d183b5075e0edc47b890911c6081c13396c52db15f862fd9388a7d709341b451338c7a4faa840c8b722664a4a42ec641083a42023f5c85d0fd51ffe1ef87fe90f700bc018887aafbb00b401884690aee1232be3c02f00621afc2d9555d8d061a04016814702fe55743d857ab8fae0a02bbbc6df2eb549b613383bf2db2081cb6251b7a6e246dc93656e5805a00c4b72520f96920ea456d4069818e08c49078068aeab08a41158061005210c2b97c7cf17b63012b8fc73d0e760582b29c6492ca51ffe10c93c885df047c3ff82eeae2b0a94134826702b93dae6fc827b1ed55c46327972eae1301f423c47938f262262b83c7392eed4f2688d913327915bbe307861530961d0a94bc4e309ba10da6a2cd450ea9473e22e91cea20f4a5c0cb818f1cf5042608f8108898711242614c85a20e51ba0a6c0c5029902160428c8498bb039c62e5421860a50821b0c23306c10db6397836caca71b7cb2953478d7a4d1a96bc6e725ad207e03d881ea52b1cf494a4c7987c631e223dc45f08f55ae635e98c68e9718ec3a54bdb8aea2f6ab3bc3d52ced175e31185d699cf168c67356618c925f82b25c3d12ea902ce06b80b2abe30924af8546388a6518a9d7c779275d59261f596b889bf137cbe3533f8da24cfa19cc6d106710b3601b82cca5af133c96b53998e664e628e5c6e52395023e06c808e8f2f1bcc3cb56358e5e5c42b06c6bd2cc11e4e35c8792a78b1ae49e255ff88c2094c8fd55fb83324e2a14dc29b2c8514ee240853aabc7578c52255d1aba23d4aaf1ca2d075a284aae8d027031e399a20fc41f076e0ed452e52a7875e4a9aa4fc783210a0c14a4f860f06f5514ea2992b4aa3b0f0ca8e55cb8d821d629dfc149277e46faadec12502461bfaadac043007e1374b1a4e999d32124c74e559f807a00fcac8c18f031a3872ac6c043007a3d0471784931e7553462c48f40a5474b0495192b0903f09c440f5411853e290a883c653218e1bac2f981ef2a16439c36885b8904b03c4a6892e48bef17dc88347a38f9e15a44f8408b818a05dc045410b830a042a20fd411131900463d18825013e004420f557d87f610ec209557b805a02f43c040b3894602ca40ad2810cd10f96084881507c948b626a86ed2459557e39e830b29c9556620e943c906f171424bc837092d4ba6057865f07ce4ba2aabc7090e2a03e229dc0c50a75552e267857b29c1550643587f70db60d4cc1183450bbe5bbaa96d52d182a15fc507552d8afa160c50155298dda))) (q (ReplayFast.packedGroup 6 0x3d7a7e0c27914fd1e7eabd879f28b9386601c80351c313ede020824500c53c1e2c78fc29de3441c72d8f3103163a5a715c241102d389e01e91fc9baf3f042238fb69b17623c7784d859b0a03140668dd69b0b36c40648f06817b361471380bd1b6136066c58e2b0192030c6c04e2b9b6a02f47154d8b818a033405f8d8aab373adc71981911cf551fe0c58e42a8730fb40da54338b862b02a18c03d01a2018a71fd439286238fa895ca2d07aa291a6c2c0c5017e3612243d12b090d16de2db9882a4172dec2bb8ba288b7116c20082d30be210c28fdc1a10a59437632c970c9f4b1ce432a962d2d0d3e065368a7514ae2a0c13094329af329d453d94b314f135760608e2a889f010c22780629a9f1bcc8634d1784f629fa67ec27b311132d606080c71b0131c6b9880b498bf08dca8d4c5983163a92620c18b1b31241604f879f18bd205e226959a8c4304bc08a421b8e52152c2a281148027004c10d43f5892a2ae2033c067196a35742c7858d1ace13c46b74067994e019a050c031102d019e6be87370e721dfc3108f81120a31c433b86050be61c746ae8d671a2e1124093813119fa345c11e80cf0e7218ac310873d1a9e018c41e80d3188212c462c802d00ce10d401a87811aa21e7c24995b30142060c15582b307ea34d2638c7390d3a1a5439b80df0efe19b4394813721ba2254923803f008635449058d671af231c42e1850512b124166be89050e721cdc2a4877e920b35f47c0869d0c4251fc38d871f1af2345c7d291fb007e0104021970d18e233a46a885c3067e24128fdd1fb32013e966be8fa509e262446b74fa58e721cf4c8082f707e13e066be8f8121e61cdc39c877f1f4a1a9c34e873b0c421a54c8299010cee148c2f984310b0e4762c82c6210cee1a9c34e846108aa148ac48c73b0e721cf439b87cf17b6624469a59018e72188439b877f0e3619dac7ed4f10ced3e9631586210962034c0ea8f818d4e1a7409581390a4d3ace0d3938a9b6f36dc0b78eb29ef736e475a816f1e553d8e368832f0d613d6e7ad8fa5046e3d8a7adc239047a3d6a7bacf7b1eea08fc1188f809eeb3dec7ba82351f4d3dee1198241047a3deac78c24504454de69bc802aa74b4e94b7b58eb86a60864c2d529187ba2a82006c2af001933de8178cf7030a387281cc9ab12da05244df5035859e4cc2817ceb519ee38ba705ca2115c606fc4c64e059c1640bc70a847f1c0940be24084832071382e8178e0b090a41227b5ce11090240d26efcddf25223daac71c7770dd2466a9c9c997313e638c9dd877d0ef24e4ac71d8e3138126264ef88b51311638ec7898eb313e638c180897b25a609741d1832706f620348a49267221a26e4c7dc9bd258226fac78c6a3313e63acc7d951f31e163ee34d87550746627cc71875b31f60a7c3e48982b1f71a6c3a9856f0eaa0e8c1808979134209741bd91cd1182003c886899eb1d71df43bc98eb132d63e64dc8571137d63c64d4829f141963aec4f9393853e271a04dc219083a026a43fc63b04b61cbc236864b31d621fc42b88af251a1a049c958eb8d1619fca7058e3861626acc7186a331d6265c1e89731130d63ae4cb83d5139563a608a81aca86750cc1c058e3b13e63464b683d3132d627e18589aab0ef0594c3b802a9b773d3c0bd8dbaa5b3133c96c9220afbb1bbc44453bfafba629a45bc57108d24efa361c77b0d85126e20e88b709a6126a947c6eb251d5dbe09b80e12bbd5a7e4dc857d1381201612e8804a97342b4833830907aa52e29fbc6d12edd4e1631d989ea35f4e148b347f981d64fda3e6c7792775026e04d864b235e5a7c3fc861b0f9947ae01e91eab18f077c10457d78d361abc27e5203851e568a16ec07500f60b72413c04308aa554a3cec12524050fee21d83fb0926022421088270f395b0632c96c099ef061c67b465f8cbe5f5ac4ec1470702475c44957ff83ca089ab2bc3d1135128ce4bb8a329497017c080455384ba11a4267855310ae292c2cf868d2cae27f2bf2c5852ffd2cb637086dd0dbe2cb2b2bc1472cae5f925f9c3053139292e12e863d2dc6230c5f94a2f92de3ba24f8d87102c925be4f8896f149628ba4f8c9f1136605045b349f1827e05244f858c584ba2312c60d4f9036e06c40698062b16b079c13a801f062962ce42f8592b13b0c0c58257d7815e4b6aa5bc4f1296d37160968dc48d13051c1d396a30d1153f612e97d69b830b4c9164d63a9fa358c13c827f1bb9358e6b18dc0a9235244825589b87be261a3c4c78910e162464fc89b107aa267ac47c27f311316ac53f4dbf844e0b8242cc6ed10b118761d5861c95a300c4017802d1b7d2a8e5518b7116860f445684aa3b1122a8c1ef8b04b1130f641ea8a9eb0e7430c0f4585b8dc20d12b2cc14708d25962ae4c1470139571eae395c902c96116735818b1c41187612e863d0c3950a62d58447285160d616792850c6160bec418338affb1944a8957dd917e1e1485057c78d7a0ea4bef5797874e4dfabb0c56102bd5c862bd9320ae0b11d4b9053b78d6213f420680fa8b8b015c1b445018db2447c43593b70b8a140437d4f178626053c1cd48218c8a5d8237ec0eb02bd16be35b882110d616bc37e81eb069a0ce26f2cde502ea3c5ab72c3530db61bfa8aad155044559762c295a4ac47132417c8678ac270e8ca59c6392966) (q (ReplayFast.packedGroup 6 0x118422e8676b33309742d659978ca212d2ccac0cb018a3772cc9c46108ba19ea6a9c0fb088e10ec6a94fe18bc23f8283ccb5515fa2b5c36b9078b3232c2c1a98adcb31f0d4cb25598d82962d02cc5caa31a65662649791eeb30f0c4c1c593a2b30b193cba2598385ee0be40315981a3de0f2acbfc261128565f6186830f04ea4e8a8f7c2fb23dd65ee2c09374b2f30f841f18a9ab2ef15cc84b5969836a0e240d758f78c72489a455cb6f159e22ac5a0584586ca018ac0dc3d51615425e8a290970e8d5eee98c885e8fc70acc3f155c580425eea979c60f25e5325e09e85ac98e703ec2068379196e357c6218c972b8a31ca604c4f31c0a2dea5b9d27b0595288e6048bb6943f288c5b98a1ea3fb31548fe83c8a4d362ac5c5504ba0aa412c2c68f52857f0afc1648630a0e73d34750818b1cc140bec61897a93cb49a415682b31c7526be4f289e1135e052c4cd43f5892a63dc1fa4cf799ee61148174f59a0e6161a085c23b04823dd487a8f5881cf039c08557edafda3d4a300c6d70c01130e2c784c2adbb5b74795569da6ca65a267bc13d19ed588e1e9969ca60f01f498349198ca224626ffcdff20e9520e3299622990b0104642410b823a042a7afc77b3035249611e8f5e8ec718ac3b148258b46249226fc1a5104911be23784de98370e4c60d486984ee21a2017c45d290500260178008906f190c41b57298da25ca2be6c6f32f9910ae368842a98f7168c2184c7998f631e41eb8b5ab2eb06244b65973836a5ac4078802aac131a5c3a95473b1f227029d3d72f1ae5441e39e93a69e1f1cf41c699030d6100367878e33018200326e4c2af1b9140ae037960907860592775c62f03d24582241c483208e384c24090368473441c77582391e0129cea39963f03d129ae539829f14d5071eb1b81c69c031e94cb544838906380423f8e088907120c242902ab2d765accb9816d02ee36aacb9ceb502e236e2cb8d50d035d65be06680bf1cb965b6cb6996f1d6a05e4772596f82d605cc7a6596d9e563b4c0b690109d0b048c08e8e84aadf55bc659596b9c263b940b48f4ca2c71b7c3ae91630a21320e641816b02f23242641cd2902da320acb4d46f04560c3419c4c8f9a4e05ac647596781d653fc1858164b21f29d453c8a7d258229ea8a0d1410ad162eeaa481ac8f9f1f3c7a64f4f9e9e3d4ac58c0d725c93d3e77481851d4d3b9ec5d8f4f1c2a05a47735445a4325112782c0eb02c93c0ec8798b09b6336c47758f051e06623c78659658d8a1c922bbcaad0aee2adacb1c58732c3135c2b6595f8d821d52caed48f06e1656ea3381ae98b331647a85959b06a42facabd9550d920f22caac753079126264c4899a996b06a496740bd996a02f2ca9d497035d605e1d583af1509508652b8a8514da508452e4effb02e2e0a006cf0f1c66638473d800d1dfd026e1ee809ab2a34a8c5a458e19e4239ec19f8efe9c7f078c11141db83b6638265ac0cb1969357671f8d5cb29f03040064fdb86860cfc7ed4e899d2e39fc19d8e88b29b1b043ab594b9dce05bc70a5949858e478aca3c4f532495cbe905972eb28b0154028854c9cb7061c72d59438da20ccc392559bab36650c711818b1cd9650e0c381851c3d4c3e70289b893ef5c741e547a3a4161e8a3e7cee5030a3a82195c32b261d1e8e3e789f70f45650699f97ae94ab59d492a815f22c22952c9fc5732965188600f862098b33164732593dad1644eab33c11f32593b4618587ec9b5304540db46218c4206ba6d0cf7b1b5236846fa81691da136a60b581791b5117762ee966703ca432ac9dc9bf0ae627029bcd5071e2e4de2c9cc389079564deb938586b26b1ce407c96b307d6057ac99c2652d1d64c613281d0b25f1b6436b8b9ab25b0cfc0065515918e5452c95c96d325328b41d78a44b24f28b40df8b50a91f0184a474da182ee05b46d0592598a20cb4bd75923938e26644c64da982ea36a2c90c7cf1475647e1de991d995e328c0b98c7486e704ec1b9854c9c4b0ab41598e24b2370e9c1da8b58b23303f403f591785526444a38572f8f9e26fa905d72f0b02482ac8ac12321f1091612297feae47436cb9183c89d6318a41534db59b6a05bc758591387125e82148c2910c61644631482a4a8e304d4003947118a1643e00c815cb21b0fac0da445388a610d2149c2930c615ebe09a90fc99c31fa432e97ae87f703ec6708c4b195632a41fd8c20ab7701bcadd590babae06d2c72d8e5150548961ed9224b1cb298c14f8a6ca5230f4c94858178ae22eaa433c8670055496638d95e89e3f49645c84f15825e575a740cad715a62bac5748a9728822b6a6c2cd851d013c4611682291ee93bb678a8f111e3e3bb4c478db29deb10ccc0b4d8581963612740cd85019e031c6da4cff895a114cc484cbdb20e639453f4c2981f60aa46148cf119fe623c65e4a5580ea12c2529ce811e1528a619e83431de928665d98a1914aa28a44328a52a48708f41188ef49d5b16949214c7183263ab2068c0d100da31c4a2c59099dbe061474e5905b08643d270cc0371c31624632d9687896256ce256846f086538fe0658e3eaaf71fa432e92da9cdf0cec7374d5d9aba38faa3fc185031a3b62740d47f1d01517639c876923fb0e143585107846e08f47764d5d819e35727dcc0750165375e6eb844308963ee27afc2390482) (ReplayFast.packedGroup 6 0x498406982df28f2640433d85f308a649a2c80d4f124c2034c16f94792c3e016402d813924b2676c8f2990119b667d4a9295d9247608a455192571fb23a547c7833f164967d6cec998b89ae13c42b25901a4b2676c8f287073202587c362998b318167ce3629497318167c67538ff3204e0cf4588598bb316525a7d3c6230ce52176267885c8c5718ac2584f6582aa0544b4784ef30ed221e4438fa89cd7458443349258d921d52085c92502163d9411b8fa68327064c7358f2e8a6314dc2988b9c821708fc08559efa65a0e82cf6d9111ec60aa2cf5c6970d5a1aac9db59e997062eac9608b9eb3cf093410459e5927214cc4905491973e2d341d48ade9ecf52447a94d178d2e1a7c3944887910e3d9c68b8deeb3c717fc2fe8062b3c3077c97555b39e8e062480f5479ab6651e4b2259d98c4619daad9c651096259142f995b2b3a7542cce941939cd6064a0c8ce591db2064474a56af98f2438624a8a468b6b5e3c15496630cea16d487a81dd2f265aba539d0e114e5624e91d877eabf302cc01195f8a8ff3ebc72a82af1f15388671081893125388676c818f1c4139aecec947f1cd5677e38c870d0d616776bc78676b3b7189433b4e339d6e38cc0ca8f30b3b306240c28e94b2631cec238993122c9675e813818d1d4d29ce13a9869005229ca620cdb91882363acccce591d2a062c7974e15ab863852b08c06f1e0951e622a84aca6c7404479581771bed3c2635e99989403280478483b7075e29c2784ca9307562dba5f1d84b17c5301e3199362939b30146008b6f1682051c4e649a1934225cc603857b16ce052c5994ef982ee3cb25f2cb5d17ca052c58e4a01940258444c04e778d7a0c142d64e2d824238b24c1c24128f125fe4c1853312fd38b60938e70817f02fc7848e2d1e3239dcb338ef89d07048c08e8e8283273ad40c98e7898bb033462e50ed898e132487658c7aa16631cb3646958d2a1a7439459d588ae570a70ac2d3332d36ee6dd817502f238524cec6df0dc22672388c7110e0a1ac2ce9d8c705b539066f38d95067e372a05fd9d3019602fc72059d39e1203047164905817e2412715c1271c55674608f8e76965b2cb43b059cfb0d209d40f38338b39b115c228840ab39707ec19c55b78c6256dcc344ac18eba46d43238649158167261238e3ea2c7192429991628e83313c3a04d219a4201bc2d8516f8dbe1b84595458b8b1645bac7cd8f9316f15fc2ba8b788e8341943a057e3874e2b7292dcb4f25822d2282fcae125822b6a822c3d5132d3d167a298b69dff3bfc82a4741a08a1d048a399c88e831d04bf1905f02b2056c822968b0056496ca0799c9976a2704aba9010a81f2ed44e083b515c5496e188950724b64ca40fe9685295e04cca0759338e7611c4c99916493bb671c31d88050c8e2f342c189dcb38f2a2c2c18980afc74114ce397e32021671e8228bb5138255d62c18b7aa08b41148088741208a55d2ce2c533138d61161b39844b387107c4e48a8507622baac0bd9c3302e29b41db8b58b38726ac4bd83ad13915c4eb898338b383431c0ef82d704e966fea4c8722a8bf5fbc37a542980be517a489c665122508ee11d9428a9432a84a508ab6aaeb1cecaba59bb84ca00aaa68c0eb1e0545be8b7904ca98f4f649b7535d81d65e6a822d045233316042bf8b82a08b26e42be89c89e8b41147a585891e89162e2c594d11e8d410639d91988b17162c2c690408e835cbc80899bb0e82451e5da8a7d076e27023a0d9bb0e822e8c5db8bb516f6451c5c547418e82099ccdd873d22ca11cc39e826727a61bf439e826727a604f40a79161298e2e8c5da8b7b26ba2ebacddd72f33764042489c0dd122566f6472926eb3775cbc3a0873d2aeb41347a69055024a163c82386710cd619947e29053047e1134aba93d91c2555d6016827d02ea231caba5213a28a4e3a77fcf530b1641423a0c7411dfe2d628fbd1490b713bfe3a08eff20222eac5cf9867262e47da77fd2130e823bfa907c0fd01fe00ac8f79328a3ef47dc4e68b188e83484ccd2920f169a2d3c3a094b316911d065ad8b4f169a4e3c35e8ad70d762d4c26786df263220a499a8b570e8221d4bf0840d169211a4c57848ca41f669480883af13960ebc4df99a520aa1dfc90783af137a0ebc1d693210d7625ecbf089c2a41f0ea490791d107aa2b4a909d7e33375301e9098c06b3772e5c5d199b9099e2edc36f8bb52632229c9ee8b7aafc72d44bf18bb4b37366b44e0544997662e5c5d18bb7176a512499a4d89b25a2eca4bacbb516a20ea457149739b122dba4b8c97112ea17844b959b79c5e065c73c59b581ae5952cd9c58d204166c63118678a3f747ec3ba5345a68a629ac96cb11053e2d4259dcb3b053e2db2648c6b5255130ee6488cb102d230ea72ece5d1f7e3f8c7cb992d1d3966be278996ab35b2e8c2bd8bb496e3458448c4b4396e20a7c5a1554384c6194c16d82a30cee0774aa197d8a8232894a088a2cafb343d4bec90c6b31b26ac4e3814b132d3726c7f8b4f161e052c5d441c7b1a6032c0e34d89b31a3052501cbe50af2301a4d0ca031342052c4d94d839b120ab41598d829b1337246c456ab8c9a664cb5559ab8cca18c2cd4c0fb090a11fc61a59a79dfe66962b9857d16f1668e169974721ed6686b8582a304d2219accfc63b3331667697196e4b337)))) (q (q (ReplayFast.packedGroup 6 0x8ec36c86db165508ee2b480c5176608ec1f68bb516a21ad41e7813d16f62abc31c986c847733841e585690c425db45da85690fd2031478a82df328a492c26b8bb3027214bc8a0979108a63d9413586fb0ade08ea37dc6b50fd2193c39c93ef115a21ac37d85df17621784a2490c72012158431854498d2616ec5d75141aeae13c4a4d4ce1976a15a409c80c517660b7c09e8621328a492c88c8f1522820fb4327948f28924c8c3b682290d46558ca4d8ce12081558e26b82df328a523cb2a867308a6118430395631ec9512626b8621027a1ce43b49449257a18c4670c56f04b23382a24d70529fd45065b79757293641042b78259176a33869f788a7215a2d444388b1096df0bd41318ce1054515a64e08b6f32a615a25b7c13916de45049ed99aea2832dbc0628139228215a41e199af05be025a2b4c569018a51228a0cb6f018a04e4cd782df012e450439b82df011a1e94b6396ff8ca660428a0c77f332604d42a6456996de031409c8569298a1dfccfd99010c4115a65b780c505be523c09c97e927b615a4cc483c307820bfc09a8cd3020115a65b780c52fd24f6cb3c873b05be6514a47813933125f942c286672362651c2b482f507e262ea2b4c6a30ad218bc1e382ff066e03f48a096ff03d162ee17a83c5251662eacc4c77f09e23b9abf4cb6f018a0b7cb3c96552fd16606247914cafd304d427899f70ad1536635a94d927dd5aae13697e896df5aac5b7995389e24192b55cb6f2d560f04a7f56ff84421bd2b55c0c51b1124f635a84cf12792dbe06284f116dd3026b55867896df1dfc16f946718ce30224d0c9a116de052c4b996ff16652dbe5b28b6f266a2d9aca0c6150b596406a0796d9228d5bfe99a8b2aa2172e2c5d18b9716a22abc23684cf2215531e4e08ba3176a2d44c808b10a71b1cf4ca052a98ca60bd433c4bff8dbe1b745ff52598efa5f9285dc3c328053be65d18b9716f63a162bc984a92c30f0c3ac4621976a0ebc5a8423b94fa5a845bd85832dfd071e6fc8ef920250316b0f89c112c215242a580c5038e04e4cc48621335d031692c81c70dee04e42a585492176161cb978f4d1c2613cca7f802d02ea031481b99ad1e2a4aa4adc8337059a3a149c68f730476414a954c2fb05fa531c8f75259838e04e4ab792592552270292cc5490a9659e4cb0862324b21c1c3859624a4b3658423b86272cf21b1439d925932a6035416380b4aadf1df488652a982ae071ccfe85490a9604e4ab78157027a071c2a585490ade13bc43a892f176a2d445d79983180e1aec5578aa3255155be4978bb516a266041d7936289cf1aac34f84e6838f071c4b0c4f10ba521764b0996c838f270409c81c710ba161ccb5915d8f4a65c24b0d56f328d2176362854b0e7659e4cb0862733ee66d40d794970e0e1c2cbfc41c7938215242a581390a5e071c3be92d3221a45744b085df0c0a21749289499298f571c1c496b090bb2e5c5db8ba3176221745c54961a5a61df433d86750ca2194ccda89611e2a0fc40da49619e2a65a20e3c961038e451c80b81c712c267c29c6c70b2719071e4b08139030609dccd094c70b0e071c39099ee838f66e40e38f4d02463faacf7c67b317a636eb1e82a4a98f66844b08d7d33fe636c95e8623298e66c2c6dd9ff02ae25846be813d0ade13bc2b0887527622ed45d78a23155e2d4460398dab34325848ae99ef09e653fc0758337077e4ecca9281653016006403799a0b3df35f42a4815709ae67fc1e484f1065a526c95e87170c4658924b0c1390e0e25849c691472d4266b62789362a71b1b14c9c83cb2d621cf4c81992492c31c1c362938d335a67bc39e968328e22584c8159efaa4a53fc0758165003201bca5259ada71a1c1c36284f133de53fa9c6da03271a0f24075833702ca01ec03782a2a71b04f41df99ad172e2edc5d18bb515c61b7c9c65a018ade6802d01c7070d8a1ceccff9924b4032e5c5db8ba316a2288c0b159f18d8a04e41e584e907125ac40a78f0f0e1e593ccf859ff92c2492a310d3f50c4254220e3cfc51fd6071c7a659fd81b64462cfdced51e5a05b42789012915722ac60a59ef89d21cec95e99172b165c12c85d90b0365599e7ec96671d294966b5884d709ce1ceca4b81b0827304e4a425119a8ce02440399960827304e438f87212c6653c433d4ce78d5e67ba273c6ad24965c9a09cc1390306139c0d1819d034253c492c83e724c258cca3d805905be51e4cfb996118de44643be8ce72bb31c2c33d51198b0e5cbc8238e611fd63a847098fc5047a441c08f802d22323e6c81e822300525762673c6c50e7a4fc4bd74c6f9a2a315c67d8c6f220e339a92cd4f1290a139c09c96332c3e4964cfcc65307e1496633b92590cf167decd8925933b11e7e01a879eb3eb39547ea8e911f5e441c7c5590186124da2273d63309cd599e19f8f8ea4d339647ec8fb31d2a3e3c883c0c12ccd3de615982b71ef1139e09c926129e2016c02c804f05be1b14934873d29ea67d433d870b3202054cc8199f725a6174c2739106b3ef1cf4c92950722da4cfccf9c5872e5e503c8085901b3e618a4c8059f5a9e2498406982df009e49a439e86c50176016402d947b0272060c92c87070efa676cc808cdb32066494ced91e533ba541c8a382231f5e3f5472a8e912cce3e2ac80c73d33e61ab41d05269a9e2) (q (ReplayFast.packedGroup 6 0x1ad44b1cb5117622e2c557859f229a2dea4aec37d0c421bea1becbb5018a1bbc327916b06f9175e5cb92211715126e181954086fb0314b0f8bb30d6a18842eb837d12c60314b0f8bb30dde18842eb837d093656ac1e79743114e2d44856918512ba051c2bd925f2df1126e35a86ef09365cc453049638e8e41b42bd8bd686fb1bbc3f483cf0da21ad4c5284d72e0a432ccb092bd060204f42b78747114e42b41be8b508baf031437786212c3e2ecc35a85d7158a56acba183cf12c62a62562c0c52c3e2ecc31085d70d6a126c54c86b5114e46145d18a9f828e15ec549860d0aad2a66b97874689372d945b3849b1589175e35a80c50dde5cc43f483cf12c61d143a3856f29364af42eb8c0728de17bcb154963915a229c8568963153e2a6456c4a9f97e655024b1cb0512c62a7a201c4cf08064a32567d40f265e451a562d54b16c52a4e3a288a7230a051c2bd85570aaa186c34785ac94c32cac885495d958a1b2c59948f3a5d20884a2540c5818a2702201d1492f0903160628bb686ff11b488b9220850b1af468440c588060dfc14280c507823af454940c586fe100c14280c506165cbc2c388f3228e2a4cb53813d176a2e5c5d18b7b225a229c9ee48f3a65e5b641df83cf07ce04f40ce874112aa2574b2988f2850b055cb6c828502ae451cb3c8bb5172e2dec5c585832f6e4f72201c37f14c2100c5678a9295e3020c70b8e130ea237da567cae3172e29f477c8ba316f61b7c26783b10c2a191c2bc931917161f4c5ae440388060dfc1e18acf07ce43fa567ca6115252afe3248e8495272abc3248ef88ba30d4466983e70ba2463a530c37f1686100e201837f14c20f34cf94a61a2de0f340ab9719281e59e455f88b90f0629845da95752811100e5f1837f281e5cbc2018a9318022b3c60286df0c922c72549caf11526229a201c5872e5e099c39e835107ce0bd49d896a923ce603c03c87a508064154151877f10ea43d2549ca93172d2afe55f8b41224d2f8e1bf940f17c655d45da4be397ea2f548b78be297eb055c39e835119a60f9c9d885d1b10217425f1d7c311721e0c5da8af1a7ba4dd45784bd582ae45ec355944e95271b7c833875d0c922b14267931894c32a4c53099c726e92d768dd96e88ba311dc23a85d09687055cc0445d18ba200aa5a0c3cf16792cfe2bd86bd26412cf60ab94f929e92c768cf8be29533258c54c4acd883a20da1bfcb51159a0dfc5a14ad5a402446a566c37f1766052c5884acb828e627430a97a295470c1435c86198e6a186252cc1472dad0dfe1bf8a5907464b4a52cc37f0efa44341bf9a010ba52776642970a939b6554ca649a188da20da4bac877272d25ce34f99ea92c71b2c44e8ad486ff0dfc5a848418d9a105420590990836177c420449b8c722d721bfc37f182a3004062897316822ecc1ea89cd13ba258c4d08c1322b622f445c883910ee4214be08a9304c6126cb3c99ff2081126e17a8c150c82194c24d8c0092c7194c26b897317661b145a08309182a0f5460086df12c603144ba88e72cee515c60991d3223e19048ad97bf11722a4c84282f526da04f4b3c849b97ea126c9e4809904265fea4eecb410612305436f8acf0c4251521bfc37f176d268636285f30dd62cf439448e78e76491c91d85f30dd608843948ead163a154421745018c861b3432988af115a21dc280911b0bbe084c84c867705ae105c473493d8426446a2e6c6b5249e178428088ac86ff0dfc2e68bff079e0ebc4d08acb0d065944bc588a70e925cbc1d783cf17fe1a0cb28978b114e1d242c1856f17aa526c49e49a1879e0ebc5514503a22646d21bfc5cd079e0ebc062916f0a062ecc0a586b513422f9431c906d2622229c30a8647215a0dfc2d98b248a0745bc1e783af0d8a140a2e6cacd0da245bc1d785cd144627745d986f50efe1ad44d08d3b1a72597c26b91c493bb288c2e68acd14b20ebc56586bb13ba2cfcbf083cb0b0e5cbc7fe4b3f9822300c889915a93bb45bc1d78acb0d0659445ea97e128d617ec43a83cb218e46b48008f8521623fdc4ee85c30e922cfca5c88a697ab1aec5d745cd959a1b448b78a59075e03142d18a2317aa2ecc3bf86b5134234ec801965f09ae0f2c180980f03de17343584bd58da245bc1d78503a48e17cc37582130e520d3458883090a06616a59ec6eb0b460ca44514b1da16210a42b44acda2de0ebc5118aa395465f7cba8965e95975f7c5884aa38d7a2b8a52cc3af22de2a8c5ea8a591766052c54f92270c722f9252cc3af167a2c7454f8acd2fbe190435d97bf15965f8452c4b1d875e489ca2a863906122c7259ed24728de51ac557922728aa18cc59e4bd597aa0c141848ad497ab5154b2f86bd15312d0e5a18bb2979b177c8d7493d97aa2f845e68b1d21020f542ef938913b915a6857944e818b03144e0423b87d608ea062c0c50d9215a427897728aa72dec0a384690aa51bee5a88ae316222ec4cc78aae8aa72c4453e8b7b17622abc184863d2ae508ee3bc917c82732e5c5d18b51171629f45bd8bb10c86154a062c5690272031411d83eb0df508ee49e83cf0476531a49ec0c502721beea8681b08477031427895ce818b15a4062813d04766514b9c8bb317462e5c5da893d16f508ee2b4823b0df60fb4a638b5116572abc1e88b108df73c5411d813930e23c1211dc0c51766) (ReplayFast.packedGroup 6 0x419c5a78761165e0f3c05791e695231f54b548a91153a0ed45708adb157e2a5a548c7d52e5e2a44577cae115b652cc5754a91ad521f545484a9d975667a45ae91f695232a445d58b83157e2ada548cbff15de2a723eac6510e7611c47828e6715221b043be92d315be139c318928f17361b7475384710e761f549d88b4d2f2e2aaa548ce6708e23c1439d9679027a055c9258ea894bf297c5484ea9973e2b7c5bb8b4d29221af431c8305244e16b4555825d276229e2733d8031ccd3a9e1e3815729e5399e2388f05123259e409e81572496519c4794bbf9f963e847f98e67220e3a9a479c3c911e6605c6fb8bbf14ea2b6c5c18b490c760c147844bbfb02e62bc0418a8514ba18e435e8305328249e2479c6df08e21cec82093b104b223cc56d8b492f2e2a9a479c8f315ae2bac54b83af31ed23ce36f991b11e62d64bcb8ab691e718e4c3a86bd114e49e4856864926922a82462ccd311e51f56133815729820f0c357839e8d7f15bca4d468ba3ae553a2d9c5b30d1604e45768ba1150e2eb432886bf0efa2e142679103258212dc42b86732456177c2fd8637177d1afe5438aed07623aa45e545b382721a2cc018a8715da0ec44a383cd17962cec2c08b5b27020c1412e88a7215a16cc1c0468b827209dc76a8ef916b62bb45d083a7060a19443be928f178a24f42cf9803175a2e1446287d504c21afc3458ab89df33b5477c46198c32553a796ce531d1e3f4c78dcfad220e3e22782c03d0086665a77cc13930ce2f2c5ad8aed174216041828ef9175a051caa790c122920e0445892f29df32d6c5768305128e2f2cc33806b0e7611c482093b104d22ae4c98813d2f064734459987517093b56b2d8ed517e72fcc5e54ed5a1d22f2c5768ba1175a3aa635e929b17091e563ca8a629bf33ebc785816b1d7d36767638deb02e23faa69dc0950f5a025a69cca5d15060d4c5314d099e3634240bb816d1b3d342675581711b653386754816b02ea3672598d54903611e56370873314ba29e453a8a7f0606133c2ce86bf0f2a2cc260acb8507be2c22609ca8714f23a1453a4c118ca23fb2607c59f0c8a230a603c029086530165708b0f06a62ea233fc6df0cfd2ffe2bd86bd26ea5c845ff4c0387ce5aa489092e9079a0bdc83492d4980315ec990933516c92a7654e916715592a76c2e8a9c97ff229c8338bd7961a459c55546e796361b9c5eb4bf3876a2bb25f1c6c50e512f5e5769207177d2d9e8ec843696cb1af45744b5d956e0f7c58c4a5f876a0edc52f4835906a1e0cc3a4b43a14a548a5a0c3b515bd1276321841d107221dc24e979522352cfe31c8a7495df22e43c18b3f30022bba59fd87516f10dfe399864306fd2a36a0493ef27ba2a32429cb9f1722133c949846d0c8e214a30bcbcb173e2e4423686472f9e2e0a201c57b0c2e2e4c57684031741185e30b8add167e2e1a59dc157227a53da57ad3ef26ea2bd2429c8532d492bce04a809727ea007c02b98e895232bcc1d88a908c3b0974b7487d3230a42b4835455988d218741d58558966753fc7734b2f95c25e5c5564853917205cc4294b2b84ba490211dc3a70475273636089cc8cff1b543708b2e84771b6411d45598cfe156258ec1711d952b667968df902d23b52567c6d1159d18ae32896c70f4a18aa2fcc21f0bf25afa56ac3d9028e594a567d8450e4d1e2612e87892dd12b160969496927b1b7c3718bc48d1b2ab45878ba704322b54365437f883a167c267928d312e0dfc42b809904b221dc49e82e08d172a1c5df85fb03dd1a161ea8b0e8ab31a2c342868d0c3215620b1c49502c52a8ebcb909d15c12a6658c87ff178507fe0ff85ba94c32c340a58b9c94b361845c04963b14e1f849f7495d8d7621c61d7858333011bee09e8099020606da310d38916a5185e2bd90968baf5f7c586455b9676303a1bec8a7230a22b439784cf0af6185a11dc4cf028e2a8c52c413993820316062837d047604e22a9c4052e1104e61be80c50ef204e4bb391f9264652045d986930eaa0e8c2e68b510df62e8c3e68552827304e45a8450185ea479cc0793b10f4a431cb854139818a0df4a0e87790b9a2e5c5c58ba317621404321846d099e051c1f686c9124a156cbb983a310ae15bc41c978d027117363bc910c8a032e5c5a88ba317162c445578147099e11b4bac888086fb2ed406285d70d460df41d1862107d64d048a3437d972e175c06286e917661ad428096491532229c8c288af115a0df4b2483eb0e5e2c445d18bb1099e167c9e28ae3265e29f431d85cd155e463409e96c916f517362cf825b0c8a230c5bd4501818a175c3748bb30d6a0df4280872f16222d445d18bb1172e2a6418496f48a0303142eb86e917661ad43508501211a15bc3a388a7215a1a84a27813d08e21a7c39c8b51162222044388aaf04b25204cd597028a0303142eb86e917660df435a872f16a22ec45cb8b8b12c62c442cf864307da0c245bd85cd20da2ebc45785012dc60bd453e45d7818a29841f58acf018a29841f5923117661ad4a6f895d0bad29864ae80c51bc61ad453095ab2e860f3c5a88ba332fe2aba530c0c512ba18846f186b50baf66e45d192b30bad2576062837d2c925cc46f1976d12ba298423889190da2193c3b697312c921ce426b9679223205540d4980d2a26010c55286710d6265f419699ec94c3))) (q (ReplayFast.packedGroup 6 0xd4c45688a70fde21ac85696b930461b2c0f585df155658ac1f6967a850f0704c8d83c90302005c09c828707cb2f6c2c39010850f11c4c8d83c90d7e59e409e81511a42405c8208f0504b20994c998315050e1fa418c8305070220248e6886b11664dd45e38b1906a314cc1a0c6b92dc90c665ab8b590a661ae483c92e326e90a1e0aa87390ed213e489a41c1802e06041b581390cb61ce41f5964929be099c3f48bdb0d461a7c2c3976918064d048b283a303822e745cf8b0d15562e6c1a9886504322e647bf9125045107062c38bdb038214cca7f904c83db1ae45d58b0f333a2bd20e0cbc7175252cc5c04181ac3e005a038c57500e10516398864904b645420a1c5810aea2bda04ec57f0aea2f72038c4cf060a051c30c4017827201c4143835109a61cdc32898f931fe02745bb8b95173a247c4908adf14f2020c1d88143002e14d41b982df012e06040a28dec83032b7c3a88de9028b0d4c58640178d721b5429c801682872b7c5ce836b161a07041a98d032e59005e0c186510e6e1b2400b80830ea25dec70b40178a5e0ec4041863d08d225ccb968181099a134427e840d2a9212346cb882b10621fbc3db81ed02fe050c0a280168303020c98c91030f62163c0c041c195be2e741b598a11619027609c8071050e0d4426998ff31f21b7c364809d14ba2b845748adb20be14cc234863d1d0a020c42b885522921844320882d108a16e4573848d2346103456995db06822b9435b93c2813b04e4038828706a2134cc7f86df0e6263e425e85b3099e4c6444c8319013a0dcca47994505be025c36f84cf2632217c2c981c10372164444c87b10e6e1944248818309e24194a9c83c706ea1e543188463111e5a9442a91490c92190442285b90a1e468c1f2802d0a16020c5c086b9113d142e52b88c515010f966f4833d07ca050c0bf431987622a0c60986b90dfe0c643d4409db1f21b7c267931910be164c2c884b70e6e194429a808102d2553cbd1809d10aa19041e788450a16106c80783c7209a1d446b586790ce63b8c129962d071a053c86d84f700a25b9c7b58e6b318e5bc45bf45b3827201c4143835109a663fc25e865131f229ec2d983b10a6a0dcc16f80970c2a30146f646158c2a30146f44795ad56666ca2d46158ea230146f045358e6e5dac29a87512f3914d64b9972d1c1912f629885350a66679449b8b8117522a0c960863d1d0a133c1d8808310ae185432491030fae5ba414484bd260116ce53d808316f1134e1e699c30efe2f6c2c3901286a3600c1438071079a670c3bf9016850f0a1c1a880710272134c2d998f90f2a2ddc5a68b95173a2b7c2348305074e051c36a88072f0e4e923cad8f90dbe19fc05797db23ce118c1e7876125ea372233fc67f15c22b5c56a8a968cff19fc5568aa1074e2a8a33fc6df0c925e5c5a48e85169d16cec01828689a7023439b865117aa099cb5483c321be63e433f846309a62e545ce892315564f4c324813d2749134e26985b315c25e6454b45b38a661ae42d986110c922ab45538a9b06064f0a2d9c6b90eba5a9445d8b0f10d65b92269cba92f322ad2244c533117622fc4358785243a134c2c8428780e204e43bf926b06a219442d98bdb0b0e0a1c6b98d7509125b1c299904f24c22cca2d9c73b08e22f54b3c8f05027a519c92588f31d5112265e38c0117510d4603898fe82c71b7c9ba86bd114e4e3c833984f155901c62d98731027219443ea81630f2a01c4360877d25a663e45ca8adf16ee29e449188f707460f1c2348083173619042448aab06a20f9c669912125d24a548b082e32a166204a35813d1732155c0f997ab10ad1226041863d08d2096cb3f914f173212dc24440718f2a1f5452f972f0b0e2e7c5ca8adf16ee29e41e686bd23a218e404183cf152637d40388b4c8f2b1f543ca92d32cb627745ca8b7707462d345558469028e59849ca47958faa0a1e5cf8b9515be2ddc5a086bd0c724aac8cf8a930c922d34b548aaa82c704e42d987d50ca21cc436f8a910efa4b4cc7c83a302c60f1c3e984cf050e2a741a8912125d24a54171950b08c651ac447885710aa1e543eb8af316fa2c249038ada95e75ba430a8e84953b133c52b8aa722064b0425b88570ce648ac2ef85fb261a2ac2143c77d251e0a1c53a8b7f04b6305432486df224e22f443b8b09116a08642ef924d22090a1e26792d307461df4960885722921f5c2dc83df14c618f4041910304b659a414347d3a5a61f540b183c70efa1944bbd83a3251e2b845bc8a7b174e020c54e87d3155a4ba4a858dc28fa7096c84187d320ce456c55fc3df161d2a760f5946b069d058e96983a331f21b7cb2d89dd153a058c5a492c1229212542dc4aa395462afc5504aa38dbe192484e8e8516912a765a78aa31559277604686510e6e1df493596c7015e5f6c17a89dd2ff52a4609c85b30faa2a4454e4aefad424ffc5794a9dae5e670c5778a9d33865cbc59799e916b22a1442d9317060a2caa597c6df0d7a35e49c7863b169e1a149d04a9db3860f34b978587165e2a7457094b315b52cbeb97858717562e0ccf48a85010645246fa85b9079e01c254ec6df0d7a35e49c7863b16f24e8404183cf00e237d2548c1390b661f545488a9d1597646c56b83af15d52a7609c972f15de2a745d58b59157f0c145654a9d8dbe4dd435e88a7271e) (q (ReplayFast.packedGroup 6 0x1b7c0f68b890aea133c1b98b8f0d7214cc98c889933221bfa1b9c01703da2e242678b930dbe04e40b186c10efa2dd496088552292211445f9109080507b60b181ed0d921614bf2875702ae655a0f6c017027207b42bf8b7483db04e400b81ed171e14cc0b186c90b0a1d6426b8437332229dc5ba977d01065dd41b98868886f2e4c1e1985e83db1df40b1c1ed15be07b457581390c2e16040f6816311f6123c57386e3083a10dc570970f25b2452429988b115d24ccc3628f5f15c910de0f68163002e04e4b2483c915ae0ebc8058453252e10dc21a905d201e016c02f99cd03aa1866806858f1e55123e09c86170b0207b40b1848f15c25c3c8a488b126662b9430c8ae9255e2b6a30cc8fb0d85123e37796492e621fa456b8ad3152e0f3c1d782610d96192c247880b2c6a2b6a30bc01703da2b7230ad21d1592226c30694a88c23051c43791d72f0507b600b81ed170e04e45cf85810d7a0ed43088b9d27de22b445387ef230a18545ca928d0d1e54fc586461583da2e7c3088b9d076a058cb2483c90c2a2c32308d61f02c50a1e130988a83db07b409c861102c60a1c1e4991b2c3e2f1c58c861586d60d4c7ea4287ac922eac1788855108a21aca168bc70d725564a1e921d1786106c2ef956c83db058c308813932f6229c0f683c92c3e42b41da86bd06d63f54143853306a64c245844287876a2d5c58b8b810d960a1c55a956b178107b6308813932f6229c8c2970f076a16040b183eb2c9248c45d4853303d9184600b8b91002e04e40b1997b115a21ac35e961f171e66446ac416382c62b7c0b18aeb002e04e40b1858115da2b7456d92930c7222f445c88bf105a1e0c3c290a327ba05d485045f188da4e922edc13d105d175e2bf8e7c8b7b15d48c545b3897252d22d6c5f10bb65b0498599050b790bc62ba922082c7058c00b813931fe0bc45c38b9f173a16045a0896285e3058cc7f801702720bc45c88bc725261ae429988bb10d65b9458c42f18b021af49ba88ad114e21ac8339293171e14ccb728b0a850f20d49584163802e04e40b1919905e20a1c20188bd117220e43c1937517222f0c9588b82880746d49498b8c850f0bc45c98bcb178a4dd4457883925622e120c0c45316cd058e0c0991b02720a1c8cc8162850f2e845cf8b4d0d7a175a0b1c017030204e40b182871722191c94988bd170620e42d642878dbe4dd4453906725261d84c0d8b4a82c7005c1438163030204e45e586bd080516b6af382148807135c362801717261bac86e8b85261214bc4734181827246640b183e704da005c0c08287850e16b45ca8b9f1682100a2d6c5ad17225dfc5d545ad8d7a4dd499088a72c062e22143c287175914d61f3826d0303055c5fa971c82c704e48cc816303020bc2285cb93083a2f12178cba1173e2e6ca619374850f2fcc2018bca8303005c09c9199127a06041789375115e229c43b906715822e4c58d8ab9277a2f120c0c181165a22e43c1937517222a6455b418197262f2c5e29375083a0a1a0b1c1630792646c1f883f51ffd058e0b18180850f22bc453883920ce4f7c5c98ab90c9608545c2418197422e7ca038bd682c7005c09c8181050e409c59e81630a160bc65ae8bca850f005c09c83cf050e058c178850b876a100a178c4cf17225ddc5e54287850e2cec80b83b512810a1e37585a3070a228a0c0c0170272624c0c08163050e2fcc1da8852850f005c201861682c72eb40b18baa8303010c37585a302ae44f4451414396aa01c45d340178272050c0c0980315c215d400b814303022b7cc018ae1050e12f454b428795a6134456b83d104c2051c34583828303005c09c818102860bc4143980331f10bc65ce82f1155612f63bc948085e32c3417884d116990bc61a983a70d960f44b25880909362e6a143c017028612f428580170302050c14386b90db204e41f583c7282a600c269901109e20bc2285c0170302050c14380170286070435c81390db206041b5980309a60d4c3bc8ff289a72c3c57e83a700e10bc6299836b06a63f9a143cb1706060bc454183b109a22d5c12e828706f60e041e7813d028e56ac5d486a1289d13461f584bd8ef25732178cb1703822d5c1d382870d962ad41f680af29025f6c13181f70fd211c4239966d05e22ea48638227028e34fc9d9837d8ea23b92143c80d2292600caa88ba883830faca6f86a32e7d050e09c81c102860a1c56f41438ade526c0a14287802e04e40c081c109a20f34ce18ae915d62b4c52e828727de1b6435a84bd0c762b5c350830904ba0df42d6981515c1134639c8ae915d62b4c36c86b5097a1a8c34f84d115ae0ebc18493ef06fa229c57090ad08e21b2c9d88a9689a30facb24934115c2584c56d44bd95a6537cba18ad7152e0f961d786cb23864fba18cc4cf273107060e081810272670c18c8b9d14f22e7c58686b90b024dd41818353115a4d1c3f7886b17320c7cc1181eb0bbe58aa18cc1c133860f3409c83e5002e04e40c081c133860f34143847109ae513c8468919027a15bc80b84bd0fd20c6426880af2e0619c432f805d03aa642a268c4d1178e2c6455b998f1785134618286bd333e3e0225ec4711e0a492c0aa873907da1da40d4980d2ffa1144cd5866b316a29ca143c017027259241f241c18302005c09c81c10792646c1438b9d173e2c345a6858126ea) (ReplayFast.packedGroup 6 0xab433f48f39f0a3ea41578e4c91cf113422290068c33186480748c58e7a5d2214bc2970c6122960159287304d2276292804328491a6634986990a4d1d7e54d875f1569222636a983090df3014c7f8b430b89214e086836888fb146423e476f8ede214c434ceb502de36e2429c76f0b1e05ac77047d99cf23c2c78e8efb220e38ba3eac7d90faa410c2239028906b20d479e84451e6520d622484431e691f6622487d8906708ac114802100b202d2418c1251c591a36793868d1d9d20ae0148025149610c2403cb4b171e0a7c58547dbb0e60a8a3ecc443089640ca3eac445089a40b235fc6bf1f551f4e5568ba7161e1ec610c91bc8f5300dc01a8e1a8f2b2c645878b0b212e2c6a3b7c3210b1e403a1d3cae3074e2d423abce6f1ce11b9e2248c5e8d8f0ef465146bf9fa23a3472891071f0d1a360b48df28cff0acc71b42f385e636d40b581751b490bce6f88ecd02d20bca32fc08d09a516f6123910081a3005c37899850ef25db4068865f246a03bc23b81a729fe16f232fc77901a2005c37884dd0bb5034632f8017330a2b2c327961f0de25db4b9a80d1002e13541b583c90d1a19fcaa481af014a02ac0488da08d1b060ca9381a30342149c2cb920b29e208a4796468b9ca63c6c74740d1802e1354378976d01a219fe0d394ff0a4d034600b84d507921bc4bb687390cfe005c26a86f10e7255240d7852701a213d4c8f97ae8cff329c0d091fb0a4e13d4bd78ead18f5197e00b86f10c2f13542ed461196ae0d4c57e45dbaa92175e27885268ba32e041a98b088b8b66445c745bd8de2149c66f943e8b5b541c9d944d384ce5e3c9b786308933403c2828e90891f3ddc71e412b825606da244c4f91fe910de613813121e619e21bfd549026248cc0db437380b21712191cb1f09722c9a190c58b0ea23caa179cf3f0ea23c9215ad42923e90a1e0278d1c84775b9c87941ef87e2409a0f6c1570ba1058e2c28143b2ae56ba038d3193165005e062801700e22e1c0b181ed0ef2050cb2483eb0a2e2e54bee888914f215d45cd86a30c862ddc25c863d010646ac8a7882904b246142ed83a08287005c0388b8715be058c0f687790e6e1b248868925172a0f1c0a1808d15561dbc377837283db01c40b18017170e2e840f68b9d25a6100c3be83a3173607bca758b7714f21b74398864715be119425c91ab0c7a020c414883120ce20ccb7d87db224e126412c82b5079e026455591e50ca60b8c17082812a1607cca358b9883df100c5cd86dd25a60e8c3be8adf169a0f1c9bf8aab0ca60bd40f786790c060bca0f6c1630d9207b40388ba1002e2e1cc5388bb0fde22f44168adf0d722ddc8d58a7927c21c0458681eb06a60c0c19141ed80e22e8437b8a611699050e9f08755169a0e8c182861080e304e4038816303da050c1438ae105e2215c42a885b10ee21148e6823b0dd21ddc3b78a9708062b9c9de8ad284772ba4aac8ae70dde22241f58ad70ef224943b78ad30746556a0a1c1ed027201c40b18287028650b437487770ede48c49698403079e0e8c11d82f110b64734b0585ad16a908ee3468b4e82870a1c0f6813900e2058c364814307d61de4bee93e1086e133c1788855108a08ecaac92a3170108ee5bf8a810972440a0a1c28703da04e4038816331f21cdc3bc892507460f1c046837f091214cc36c86b90286134c37791d506a60c0c3b783cf06421ccc26782f1047621543638dbd16a50c8635c8b4f155a2274190880889132d5c5d48bc1060a133c0a391d5079e33d21bfc5c10b5a0dcc34692a304762e021b9c3ed0a010a1e1b981ed827201c40f6837f15da191c14385bd15c10a1e14381ed827201c40f68aed15d214cc2eb8ada83db058c0f686c9091e16143ac98ff02c60f1c2c283a309ae04e403884890afe185a244c6df0c8e1d7445f8785091219fc9bf8b570cbe2d2233fc6df0c8e1d7445f8785154e197c55a44898dbe191c3ae865305ea19fc5ab86b9091119fe36f86470eba22fc3c288b9210a22f441686c90cfe41f452c467f8a5e14cc27e8b81162e103425c91110c1e586232fc53320f9185ec318b80891f07b4038848f175a2f2411d8b5a891f07b409c80710c8e1b7c3ae88b922860bc46e4437f83da058c1bf83c725a50dfe038801702c604e40f6828706fe63e4969877d0746100c247867f307e42022d6d951169d123e04686df0e6e2dfc5d38b5508ca133cbad9395079e140455944038efa1f621bfcb5b175a1cd418283a70aea133c178814710aa216c67a91cd079e622cbc1860f1572100c5e2865306fd100e2d686e6850f55bc0b141ed82c601c409c81ed050e63fc94988bb117221ac8a182f117520d44587428782ae1614a0098ff252622ec435828717020d445844287a52622fc3c288bd105a15fc83e91ab0a662a0a0f6c0710272058c0f682872cb6100c949443796f229ec4528ba6880722f445c882d22860bc4c8791ab16f10a1e0f68bad170a0bc442b882d2356596c54341ed82ae4962038c139002e2b741438b8f0db21ae42018b8903da2d2cbf1807083db058c09c801708062e2456e8287171e1ae40f683eb0ef247545c68b750b3e4f0c1818b0a880707b41b9c5cd02c50a1e0f6801715ba04e40b186e90eee1dbc554837317122dd4960885b239a50b45a597e3050d0dce3bb910c83db005c56e81391726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb4360926482c7076401381628c230f3c0ec8027002e214c95083f12fb6118c01380172542076493381430ade63fc6e488891fe6184499b485390a6005c013919490a7005c01381d924ce050c2b7879592c63fca1a1c3431f051e263c497f11d6d1e260b581751b5d17462e88ada8b6b3c8476481691bd914ae1f3829d84da47920ecd549002e009c93381d92b32005c0ec85b518aa0f241e6996905ea0a74295879532d514ae27886170a4a1a7c901928b0c4614ac2c345b5802e009c3c485b510a65de4437905490a7009c56590168f13005c01381d909e2185c292869d0d3e1bcc80b8acb3386503c13388151ecd16d67908fd702f23fba2d4cbc715d60d4c58c42f385e606740a9950707321a8c44e42f38a4a010c2d441d9802e0764013926683b3009c00b919503b20e8c62a83c9079a099c3c482872a4e0bcc0cc819b02ae640c2da925129c616c48b2849f0a4916d62da8ff285e71e241bf81d907920f9c3c481a30342009c0c18c2705e62efa3c4c1d90792005c62a87890f2b293c0ab954929fe1a642c38a028f1307641e48027002e55240d8996907ce1e94773861709e21bcc2928cc533623d622dad8ff0b8a21bc6029097178e61043ca41d98f12228401388530f120dfc01380170f1213540ec8fb11fae329ca938287030606840d18e931cae441c7c685b5026220f20ecc01715961d34133940328f60e7c0d081d88f13009c3c48853b386405a3c4c01709aa1e2456582672d062b2ca07874d002e1cf4013954910a60e7ca7f963d1ecd214e34d86a30d5a51c42934789804e405a3a7c5a30de63fd22fbc9e51f6a3df415b8e448b9f0eac3c442098412088a2d8c6510cf11096cd897b12ff10bce33c867b0c9a5ea2104c5f7045507fe7518f9d1fde3f1c8838e6281a33b8c0b48e10804f005c068802703fe0944429836b0efa247a0ffc2f311420bcca7f801701a20bcc10485b118aa009c3368667084a1d3caa490db0b9e149498180512ef25a3c16981ff078d173e0758a0312e6644a212c66d0cce1dfc52783c9079a1bb4a518d172d62055c0a990df0a46149c202810d08f210948f74209aa92005c42c84f1002e1494068877f0ea21cdc2e782f3027a009c338866721b603ac30b858509ee017c02e80570d461a7c37997a12d560e6431883cf03520f9c231927f2dce124413b8209127a3f3c7238fcd0982378249ecdeb02ea3c722e7c2f3004e005c06886670cda590c2e78737011a1dba179c0272b320bcc4ee996a85e7009cacc82f28b5352b42d4476f81b65b1a179c0272a92426c0d880d107e2005c0d787a5007a13c434c856f0cda19c448f875105e616a447a876f0d460e7c13395e50b7623ee5bd8ae314fa35a45d7482b85ea023494547e38e6e036cb61808d2d8d173e3bf86ed0a8a2f8a2d8d065127908962e78224859f1cdc2d84027859e005c01387e301dd0b3e47d88a1105623ec1678737004e005c832874f14075ac4aa480eb29fe06d4c3884d5225e149429381650d460e3cad18a58905723ec41582cf0e6e009c0688017033a06a40d390650e9e65a41e383f1011a194cbfd82632d66353c15148fb9056009ccb5837f004e0b3c3be882b06d623ec4378d9c813b02745014a5989aa4edc27e953d0a4923ee1678017004e1df4068882b32d6068483281a32a4e0dac0c18131184e040447d83e729ae36747308fc51d42441c7cd48fb878e550c1f8482bab2e20ac16788fb13b9258ec7f8889152123ee86d80eb00ae40aa437cc050aea042a415c2cf004e41923f1d08f2a92436ca7f94290a4a1a64cd193128e9b2b2cbf599c28bb73f4c7d68e531bea08f43f145b18cca4f622d4c5270d321abc9cf44d39fa63b140b78de8804f16a4013410b976655a45714027802e161c26a877d06d61d4439b8027027a03440c1954909e2228486d80eb09ee176c292805d00a2015c34f86f328ce042c248865108de5e84b169121005608a413895072b4618c41e7846325020824cfa8de51e3a130c7f342098ade3014c7f96a327a1042e01390db00ae519c00b858709aa176c379869f0da6046c02e805f09e2552429284f711421df41b5874d0ea21cdc09e856f01a213fc0c19429105649fc218886f1b0a089c0119525231e134c05a82092a023864568860702161f547768deb02ea1864a8d86be804f009c2d4c585059f005c068893c804f258c3358017004e0b3ca938ca70b0e1df42d884ad085a181caa485a88b63068c1bf45a98ea21b243308a5901a206dc2d884f70b510b3eaa48a5912c619ac01385df0ade034400b81af036202bc1e794430b0e1df43a882f311ea13c43b795030a4a106cc7f94231761009eaa48963004e005c65384f1059d16a62df950133a623ea167c4d50a4e1bcc54940278cc2005caa484f1035e06c4292845530d6462434e86f324fe10c43188023004e0b3c2d480b4924329844908db28b6316c49b78a5e92c7005c4b18a97184e591254bc587194e0ad4cec99db104a2a4eaa484f12a0a4b8429249638b0e258c06880170ea22cc40d584f109aa149c29286a310fa676c33b839f33f12a46602886f0c23051c3088ad694e7163c7914a6182d605d46cf4a5fa272437c1f84a59ab2e27763d28963aa9206ba49ed549123d24860b78eaa923f21643bf48fb91ea0fc247bd0151ed240146b198888cff) (q (ReplayFast.packedGroup 6 0x184419b8333081a00c431485a1125a55dc59582390e3619c41518cbd10ba15ac3c6878b0f9655f242ecc4302ee35c23c6c0fb081a35042d58177184908e61bc884b0c220ccc59585a30b4a1514c059577125a03ec3dc84f1100610ec19b83170dee1a7cca1866f0f1a08e47ad98d702ee30aa401cca9186605dc6a6478d81f600c43c6880306c633bcc6c926e90971ee406e946706f213c434f86a510b91ee61bc86270f72212c27892bd20ca5cbc6938caf02ea30e2425c3790f721844313884b0d3e1aacca184f10aca35b43be920a8f730de434f86ab0d5a1a5c3dc9727154a13c4ae5991d2e5e323a552c61f10964f6c33b4a499a92212e1bc86270e3613c495e8d0f274d1846278953886f30de461386108d8f093c19c461186f21a7c34b86110e52522406f98e68c230de434f86a50d2e184439381cf002e0a1c27389730b0e123e35685a10b4e123a308c3792912016c027921a891f02343a8982e86f3184457d83791a2e635434f86ab2af234dcc358523018a5a5c12f8be286f3184457d83790dee168c2d3958921ae56e41b28bbf2a1e5604425848f06361b1c07d84450d3e1aac293892d17ae2a9412f448f9096168c2d3861121ae543c1bc95b9177e0d94ac486f70e3a19bc24786c7807e54348769616891f123c3638d009097184457d85a30b4e543cac080fb06f256e45df84452b123ac437b80310b4255e46c0884b063647cc09289559936328c610988f196d212e38e995f228e34aa308c3791805123e07d84450d3e1aac2d185a50a4e24b45ea95eb04be2f5a1bcc69f0c3e189c355837915f654bc66c805500865b3412f84b512aa54d4abc43798d3e1a5c1bc87271a2e19ac34f86ab2af201b406285230a4e61ac5fe80ab1a6d01b634f86ab091e2ff4b4b806d0a4634dcc35448faaf21a7c30f86270d56168c2d285272bd612ac12f945919ee29221bcc6ad0d2e1aac34f9727189e311c24786110dee1a7c35585a30b4e55e45f680c509fe149ca878bfd109601b41bc8bdd19652fb631486ad073e1a5c355869f2e4e25bc649448f82661aac34f86270b46169438e8255182655e45f680c50a46123c22a891908612fb69c58bec8c230ccc308945121de639a5f6c6ab0d3e149c30f86270b461694af584ab04be51645f1cbe317d930661278c158672436a5dfcbbf19592f5e07d803127ca04945eb4c1381ba562caef49678d3e1a5c391825512cd049e09381251941300e6598c9302d230fa600d8d719dd2ffe31385a70b4a056cb104bf3a1560f325f1ccf318ad2f760928c8d02d634921bcd58101f610341bc803117ba32b465b8cab1896030cb924bddab0203ec018884d2a3635925edccad17af04846304bd5807200dc6314bbf986e05d469246c7846e08c465d43bd877a1b1c610816f18e918761d5861c852b0a54adb4b7d83fa0a349d14b6796ce3c347158f0096cf3dd490a8e311c5638a25aecc83196231dc0b98ca496872ae45558aad2f4a2aca5a0c16128ca3d22599c3b70fc25022598c16b02ea36b2597ccd1318629fa57bc61f15ee19d2596c05500a66162595cb2b1942047c6304b2b823a048c6324af7b1e619e254ac65325b529ae5358a9495eb193c33c4af38af22f92575c26b05fd2b9e0a0813f169d1eae3d58c8895cb290c51e853314710d0e744833d06852b8e30399da81a303447a54add805a38aa56dc6250c5a4d7256cca252c4628b256ac13b32b91aa635480f72f412b26719818f0312388a551c01706d62a5c6508c7f02d230aa54ecc45197205a464c4a9989f243f2515cce11ba91e263c48ec2944f28ac2998a26924324847604a979442290c1a98a249527494c0df8a171486290451f88651449071e6dd81c6940754e44b949e593ca280c6388e7295233c4c19f8ef694c3008400c801f04d24e8a52cc1471475294632796c701ba5532526c147146128667c88fdb1d2d280e0c681891cd127967918e8b030a3b2a3d6c0b90f5a02da104c1e304112776238942892c719e433d864d0c0d24f650c8a50906320c474199d11e31247eced85cb306d21be2d1873b08e24fe233fc67f14611e5606f96148d1b1a346db817502d6369a3c4cf1902d2379a3a7c78915b119fe0a38a4c8c23007c86a4517a5120e82247c8592a5248b422a921e88234de40a9802a83b319fc24741638daa506c37f40278f4a656a00bc017004e058c0ec88592a520434a99422789ea4e320ecc36b02c5068e44498fe82c7005c0b19527004e068c0ec41638a2e009c00b822702c6076488684d50e6e5524a7f90db01d614942938051084e1a7c2089871036a059401584a9094e09c43184411924a0dfe1c483c6844f104401381d9002e549c0d1c73703065524098837f0d92040487981a30e9e00941138bbe8823009c00b9267004e005c30881631662552426a84108c23145c0d38163004e005c26a926708235a8427f94ff21b61494293805f023650a43798f67086243dc08583f91bda3f947f48fdd0902104228bc027002e499c0b195491a7606bc77387890b6a185c278901702161a8c3798f670a4a0f1cb538cc482c7058c28b837f91420dfa28bc1d9004e44340b185170286005c30896b12a9213dc0d8987108de4ecc60c461182c6009c0ec8517028615bc886801710a65d3c3ca416383b2009c0b183c31249058e0b1861090a7) (ReplayFast.packedGroup 6 0x329ca939858846b067c9c54035824e03ec018840d177e27fc4368c4b196e00d425741c5ab0a0ce2073c02f2b0d01fe01785a10b4627144e489c31fc2271a026ccb91a5e05ac64c40338ad624b41bc802f01f600c4019866d02760ffc5ea8235009a1e3c63988430f7a01fc60180e7030607146558c2109021312073c92d005e03ec01886290b42168c4b880e70922488cc848caa81cf478cca482f513ed01fe01785a10b4601fc67b81af01fa2a8c4b8403386f2187c01986770d561a7c293856b125a03ec01885a30b4a4394af587b92aee097c3c0951b0f4e32b463580e7191904ee128943680670ccc233402f827600cc0279261005d07ce1d688ec827700cc64e8043007e08e43e54033805e07ccb19803280d301a4695403383e600bca7881f3027600ccae5802f0c221c6c07d840d0c4e1aac31485a728f6549c152856527365cbc42e41f3989e04ee01992d30d2e021c017406981f616846bb8c3f311e3332019c02f00d258cc0194069806601a4017808b8c3e63f2043c78d039d01a6019802f0c3e1c6caff8678806700bc34f86970066038403494890e5101a601780332ede549c23d4033805e1a7c34b803300d23554394406980661a7c34b8087005e3554019c61f0cee313c034802f0d2e1a7c01987270d5618a43a881cf0262565c87294990546034c1e58f0f323101a634b869f00661c9c01786a512e6549c3a8959717e500ce199802f026e54ca017c3fd1af619c41fe802f0d5a14240f9833931de09dc2d085a728320c5c0348d7b0e3604ec02082350086354c07d8031006600fc4968b2b0f1647fc01e86f707f613c439299a9011625342c68c3482770ff4017850903e601a42a4813a83e735ec1fe867107fa142442595cb00d204d411c944d020207cc00f90b8846b0c6c120823519a90c6e68c823319d504ee3568339026a633a017c3fd0b4e168ca87825100d21c8409d871f04721a7c34b831b01c600bcafe85a3199e234a1fec50900d214bc11c83fd1096572c2a2843b096e1dec03589b9139227042be859a90bb18a415080fb081a16846938cf91ae2332c6a08fc08e4b03ec0188caf322a344221dc06907fa1c6c4f141db8306044c0ed43fd9096142434f869708761c94ac486970eaa18a41508d7307fa35fc8d8972e8877142434b875500d216842d3872109e2151421d972f23622174c418af92b16644242ed1b1026a1ab460a443b80d232bc21d8cf884f309e413e8c248a13168c0348545074608e42d085090ef61df403589c3138a26f44e486330d761b8c68245099096343c284972f10963072284c84b1ad910ee07d85a30b4a602c6a6843b0076213411c86f700621c84688812321f608f48d485090306338c9b3833f18d9212e27880688b3716842cd85a3236a28144fe89e91412164436f86bb2639166e45c88bf0f061e142c8975c87fb18a415180fb081a1684597431b80d21c8438f8d4884ff1ab402e8c18810f19b4393406980d263542cd40698b46169c034950f15f656e40439589047203ec206861f0c521684b1e827f24fa19c461482db1386261c4e289971a8e55c213fc5a30b4e543c30f86290cd619bc16d8ced0b46261c4e28219132d01a6352806912e507c664d990731da29fa034c0872b1216840f8827f1d6201a438e867118522f5c31486ad073e4b4cc0b4069810e34f4ac4869f0d2e1c8c337823903e209fc03487551d6218a435688ce84ff07c4099833312ce1d4496e846680d303ec0188d25190221746168cc119e2335c222827b007201a20f8c69f0d561ab434b95f3011a64da043c31b15f6168c2d3950f2b0203acadc9589047203ec2d0884b1d6236040438d611492565438e83fc810f3ac407d840d047216842d385a513a227ec46889811986348c01581f104fe01946108c37024a021a425d52f2af2234218dc6a512e6212cac4823901f616845ee871d131e292418d95951d620ff64aa9583311e2f6a18dc3792b1204cc07d80310d5a168c2d383332aba1d44b9183cd08ce24b42b5889704ee0c6c5ea83fc92ab3ac407d85a112a92f7611c884b1ac2259c31486ad073e1a5c3aa95891d6203ec20689d11402348a425cbdd2b1208e407d840d0b42212c38e990713852f76425871d2b1208e407d85a1131e560c5ed85ab13852f6e664858f198d212e6b0869f0d2e212c099823911a266fa5ebc0fb0b4230b46608cfd1a592a964268c9f018e3082233c62908ce31a22cdd579131d0ff63c591ff01f6166c1fe8c8a9493321c610498f847227020f9ceb10c521ab486d81f3119f0e7cc0b408786f208e437b80fb00621e2c8f991ff1aae021c61b41f39d6203ec20685a11a4633044e9898f03e625f242ecca3024a3492425c61f01b619e2401d22512d91f2e12f88ce8f733004c6b8237197d15ae9028bda824f049c6868cac86f303ec22184451aad08e611c8c270ad608e41bc94f10c3e18a452492610e3e073c02c804f01a6060c00b956105b603f403f819918dd1e3627385868c23187c33c456b847251ec1bc423986f203ec206869f0c3e1aac35686a50b46169c2d287b908ba08e44258611077a03ac57d85450ad61c7c38d8671067267b49cd805300b200ac84984ca8ad70de411c884b09e2071a11cc379026a1514425861101fa045407d85a30b4a0de42a2980b0f7213c442588030876))) (q (ReplayFast.packedGroup 6 0xbc3f94843805e38d241fc02f2269205e01793a2900b00bcbc047cb805e463a3dec02f2c591ee601797528f4700bc9d8478d805e45ea276c02f09d91e06017928a811f00bc0474725805e4cfa390c02f2b590b2e01782ca81f300bc07c4717805e568a334c02f0cd11b9e01795108d6300bc9e746ad805e5252259c02f09651aae01787168d4b00bca15469f805e306a34bc02f217d196601788a2800f00bc0034631805e3fd2314c02f21bd189e01786308c3f00bc3584617875e2d5a308c02f0e7a1b149338dc510b117e61ee8b1a8bc7626c4cb45bf8da208042df45178da20c2c28b45a7a36a1b7c4f443fd8c920ff22d2c6d50dc226922d1c6250ce515660a385588b43194c1aa459b957e2ab22c6c415041515ae04191328a27008c014847503a10136347804c8a132b9c52c8a2c812b5a8404a44e7938e13164d5829f132d12fe13c87608823541c20844af87123952089c14126a9025e9979711305102563d28095012e33dc00f80570225123e50983b71489121653c83b7173d08de1f18ab4846308c411b8f5688ff099c035447ba2ea3bc2233c10722ea39e2222c141146510ee7428a3487ff00bc09992f933bd0ff64df89b9309626f21ded1e3005e03545b94379a69e3d1a18dd33313850a3636a984c832b0a347108eb5032a38ba146ce211e5d09feb6c8ed084f325b41f0899684bf44f4b4883c8849f29141da8a208473261c1ec89aa84370f8454d420f96122a9c8d78b7e84131e9467b8117288e04620fcc3cf159107c61d48e7683b715cc909413b809e2dc203fc30300fd01a60118068824f0af41044123824a3a0a07dc6590bf1039e14699e0811b60e46bc408b855236c2043d973036501fe1ef98ea80db1b1410d406b8e7a4f4a034c01d10f501363718512806b18ec40240338aea5722017c04d005e58cc019804d011600ba019c04d005e0ffc930402f806a00cc073802f01f6103431386ab0d4a1684035806900fe3084242808700da15d4501817b19460cdc2b2910f17b101fe073802f00d601a407d807f00da121461f407f82ee30fa035c02f01ce01accd4808700da32cc2c68177186901ae01985df0c3e54bc8d8972f011a5b0c33b402f805e35da034c0332a5e57cc8d8808d2e5d00be017804d006601a463380e707fe19acbd89609211e5cba034c04d01ce32cc01980fb00d254c46af847f0b1a2742034c07f049e08b42d0802f0b461184ae098f500d201ac2c68d5a80d718a415199a9109a03ec018894b13a22a2c0bb98d9186a048c221883f00d501a61ff86272a5e01a404b808d0f45039e0198d6c810f00bc5d985a10b462f7c2f08be080ff00bcc6f406d98b600bc4eb406b88fe1312034c0332362187ca3380db07fe19da026c6a512e600ce0198035805e2cb4021803f0d3e1aac2d085a32d9a651412f895b12ae25642f08d7680670134acc804d006a0234c77803300d61ab403683391a7601a2036c0e7009900d66bd804d0ce200cc03584f1009a00bcabc8bb301ce00d48a398c91a5900d66bd804d006613c4abc80e700da00bc07d840d0bc601ac31386ab0b42169c17a807f289a506418b85870ada2bec6c08d2b006a10ec6bb407f8d3e187c3ba80330c521ab419c8eb10c2e54bc09c839f07dd01b6017877e80670134acc804d006619c46bd4033805e013409d806b09e215bc34f861f0d5616842d195791766346c3a8877f0eea01b41e683cb327245ac9d6938b2dce03f42938033189a076c49e406d805e013409d806b0d3e187c27895791766346c3a8877f0eea1a5c2c3846705ea0efc27383ee80d701343368d7a809b013461389e304720136035804d011a03ec20685a10b4e13c404395f3154a07c43a8807f2b124e6c10790e7024e08b418b81f9118e01b20fcc27901f507c60358c48810f278c035c4f1009a021c34b806b0eaa19ac2d08aa50d3e02342d3988307fe03ec01886ab2af207c42478827097e148c09c969719f6356c6b28ccd0ad6097c37341f18b4e1684c4188fb138101ae026802f0c3e16843a88679317e01740fc80870d3e547c035808d0b4e620c314902f03e20f0454e8afb05b612541f88d3283e3436c6014087811a187caf9831b0ea219e2026c04d0d2e021a03fc629054a01a2036c0fb006235dc68a88171ac90136036862904fe0a940268c490ade00bc07d85a10b4e1dfc27881f103d6562410790e7062e01fc13cc3bd177e2bec222958106f107c631482a5005e1a7c30f85a10b4607c46148bd704f2605c8a3897b230e45ac549427f805e187c0268c490d3e1aac35686970efe1dd413f8337149e64da13fc69f0c3e1dd403686ab0c521ab434b82a3327264da026c06d0c4e1aac31483fd054a0134335858709e215b4abc8bff140234aa026c5a70b4201b431483fd054a620c017861f15ee19e4c5f902f04fe01321fec06d0c4e1aac31490e50546161c2b68bff079501b6acb84f107fa187c33b95792a5e1a7c355806d0272185c29180fd30d6313469b4467811a00bc34f861f0c4e1aac33985870efe15b4527976c887700bcac743fd81ba0ff21ffc02f31b90ff688c858687f7038c22e91e886f3049c55280fb006210341de8bbf15f627fc7158b6710da34b218dc6970eaa023401785a10b4634ec24795c100b6025a11cc02f047107c631482a101f610342d081f08473) (q (ReplayFast.packedGroup 6 0x23604696492e5d0236242865b07d64b9c046836b002e59242c38993134e282c1a98fea890b0fac32d92e7011a005cba296491941029656f8b0d06a62e72046c3eb29be1a84349865b25ce1fa4ba29649265e32747f681390b0e5cbc64f89f7014a328c654808d090a32ac5848b7f04323e6a655c08314f64abc54144859bf6376c1568dcc811b12145bb8a8d0c7222bc0468b9b04b6303c5ca4ca9956a2aac55392af1559029664f83eb265e5b9c87980a4993f44840578c9e9947592432d974507d64b9c6508c9c814b59241f595cd0b0e196cba28139265e4b9c3388c9f0b160294a4782fe994326e44de89bf255e271a64ecc9d1391327e1f595cd0fd2196cba296490ce204e42c3968719fe329c2c54c9d87d64cbcb248c110b0e5cbc64e8e1293ef5a74a65946f045608a4bd489f700520174a93948f0b765234aa3858a993b2e0c0418a84993712d401e886699332b2c62ac9c915963154649cacb1319323e292869909aa59ac981493da71624f42934c8d980a41fa5afc36b1e392c86590829f16bd322e7988e5b1db522de4e589bf135622dc4dc4c89882a2f82643c0752db9320ec46915927960c3497f48c5918a263a640ce91030a3caa63fcb51210e2eda63dc737102d2a667008a9898e30f04a064b6da71633da1d3ceb51da605d46d5938b18f508261d38bed147a073c5b6816118e256941e28c75041131ee3d28cf684130824b4b819319ee0fbc16393b498eb1bc42ebc4d52716175a638cbed16da25bc0b081cf18e23ad2639c6c92ee531c65b68bed174629f4c93896f02c21cdc5bd80830ab218fc4ad8daa96db61ec1d347ad878252fa3c4c3c12d024cbcb6c92550d3d0e9e3bc83a72342042c1b5861b22fa073c39b8a3d07120e141c38c29041234249c584f119ee1e243d68e870e2e2db45cb46ada69a4ff437886ac874f2fb44b78161147a073c1d38c7127163b4c3a88f4e98e3073c5f68161028631c451e81cf0d921cdc9c5800721aa33dc3d2810b1a1131c651e876918df4e2c0c94bed8b0a2fb46858c6c97db2704a628bed078231b25f6ca3d0b0a573ca6281cf257a11c426b977d17da4e2cadc805724f6042cb3245d58baa1d122acc5790ab131b62c294d1301131ae2af815e98d31b3401584152a01319619784ec98c70cd4a854c6181ae128c66e4c5f89fe04e262ec5610b0d1ebe3d7963a98b70cb430f40f581ea593c30f4c5782664faa2cdc59b175931561d489aa98a35144af98a612a69313e12a90ce989b13fcb4b4c4b9d323872624c58f1fcd311e54b8ff2901f005c4c6461bace252fa019c147006616e4343868f22924d8430d86132f690e0e1ea86e10b7245249b0861b0c26203c1c14c45802e272a621c3f72e220b6a61fd4bb139130e61ec9656986f15149bd43d3a2560f841e98b5a867f3a747f1833f1f2d30d671d833f1c3d30ce32d97e721191d0e2b9830904c241643408573029241dc90488a7101a1d0c8a4860d237d30b600394b6985700fc9384c2989aa1b244364c258dda212a610c0171381307639a91149837631ca85824b2ec930662b98d4296cf0674b6c4b2f8eee53aa424c77727751ff69988b2f0171182eb2894b90c151f0e37686c509aa187a3d3c1fd16cd0ade32685ef2f110a2e8a487851092553c2c9859118ba468a084c6e90eee1dc2009c33d023e0a2c15b87fd0f4e1f0c0098108982b0ca427589e298270ca430f4c03b02e34c2600c6670c4d2ffe3d183f097fb18ec3a24bf3851a27bc36c8a0c9533060c54c417982f605e46dc4beda1b665aa5f1c017130d2f8613499ba97bf389477940118186124c0084bdd835e06c41f680b496db14147ef49b78d6a536a4bbcb4f169a4abc5a4444592ee26dc2228b6c967f18ec59f4abf957e3d3a5edc41d25b12f663689688838b5b9c97581c497af4584c29802a97ab192401a46858d0a2d3a5dfcb0f155a22d45d34b7da5521e8c94291e6951318ec31c8a8896e74bac19c4b718db64f5a5b3c6ed250e1c92597c0790c4d29463278a512ef52cb68d0898696574f0412d906e95f70f0cb408267280a5b146a28af980b2092cc234a4d8282293257bc0752c612b9ebf6896c95b7158489d9708893312648054acd879222441e54ac99482289410c8a16958b041cc284abfa5ca5fb2552c6e315992a8eb768512953b5aac3344a99ad2e33da549c9bb137a1ffc4e242d5a54a0b5446942cf81ae4b22017c02f059d29860178a608d5300bc3544a8b805e2a6252fc02f16f929460178a5094b300bc56d4a49805e297a462c02f118911f6017847c891300bc244476f805e1dba14bc02f052d089e0178226946700bc562462b805e18aa504c02f21f92816017938c8a0300bc2804a03805e677a500c02f1ec51c460178710852300bc14849ff805e66aa4fec02f208127ee017916493c700bca7d4295805e0a52489c02f122527460179986931f00bcbcd4981805e47f215fc02f057d25ce017994692e300bccac4967805e49124adc02f2e5925660179934852700bc1494957805e5aca4aac02f28e1252e0179924927b00bcbd7492d805e517247dc02f1f4923b601793f691a700bcc1a48d1805e5e82467c02f27b11d8e0178762914700bcaab4815805e205244bc02f252921ee01797f290db00bcb83485d805e3142426c02f2d8d212e01796fc8fe7) (ReplayFast.packedGroup 6 0x27da0a3c73f011a29b4b0f8b571692000c0f8865b0e722d444c89371115e1f7c0a38b4d2bc25cd41e78aa104b6085c5aa8645270d085e37897352bc2023439c8217056251120a3cb4926e222c43c288a7230a22b442288af0fae1cfc5808b4f08e229b45a4981713565ba412c86268007196c39c82e32c3e051c04680032bc256ac3f486930d421b4c1ab8b3f05ce2d245ab8b51169a26445aa93710a6622b445388b1136e21148c287850bbe17845808b53169e0a2c2dd84710ada189c0aa986885cf0d5c00195ab0d4257840a3961f03e20b9c5c08a83173a51845d983ad04ba64fc5468ba9114e11c42b690ad310d0b9e1ab800305c61ad414581f106120d5c59f80032b561a84af08147011a587c1b182e707a217521b1cb3f242e295c654825d08e2325c2b6428babc20a2a1abc0032b561b4c34987e92bc2051c046961f05c607c45ac8bb5178e2e7c5e1853306ae0a2c55b435785560f4432282190b8e1bec5de88b50bbe16eca378f8e851702bcabd805d0515000e0a3808d302e000a158c6d105610b9e0a3808d302d0b9635a81f10db61b4439c9371115e0c646078a7915021bc4158c6b109aa320a001c3ed079e051c046961f03e2000c55b8ab515422a9c52b8b3f0d6a0c2412e97d30ade526c2bb400387da0f3c0a3808d2c3e000c1728b3f056211c4b3c92bd027a27042b78bb319222d42172c147011a07c432d8a851706078c1e58fed13922f0c00b808304325a746e342b18006051cb0f81f105ca1b2c8e688b3056229d49b88a82856307c436591cd1166202c43b830908e20fb41e7961f03c659e495e81a90ade60340f982b1083619f441042e5967e000c0a3808d14da0b9c12d82e506ae2d342b4887886af02345a4961f16ae4dc4456886b115e1f7c45386b503e21b6c48589090e5e0fb41e78183092214cc90e86ff06ae0d8c0f18b5486c7167c32282190bca220c15d878f08d657d2001c147011a587c0f8800306c6669c1e38a8d114e461485689f0878f2d645c18bab0d96475c960436398be000e0a3808d03e2000c5da8de306c6229c85686cb16a10d8e59f95a680070fb41e78147011a587c0f899a700061bbc10b8a8d150a2d645e38b9f04b6135436d9159085a14b410981030fe9085e37783ed079e0234b0f81f10e7222b445390ad0d962d345ab950322b2126c0f286b11d01000ecd392770306085c0018b5916922d5c5aa8a6d169e2cfc23493710b3e191412d914a80070b8c24883090d9609844058809101a47343ef88770fee1e1445982b10dca191445a82192c960d2c2ef82410b920aec08f84410182000cb228823078e200425b8905062e0d8c37c8598878f1b2c8e688b30b522cfc3a442b197864fbc5e04217b34e005c2c383cb2d3a3e2410c82b116aa2a045d3855916fd051e17181f10cb61cfc3bc861b275e4c8c3b992a1290219e41d185df07d612dc09c83c7062e085c4ca887315562e6c5ca8b4d028e5eca439c87315422a9c52b8aad06126312439ca6710e62efc45a84cf16fe440cb9d4a67a28642144f8c6cb24b526564c389c512f626ac4df89b90b3e191431e84691839085e32d877307d6117ca4092a126461ce423896cb02aa12cc10b8c0704e9177637785dc931727c40d848fb8b123f1216ec58b02710a2ea93990a83e307c41459480850714cc960857110aa4614422885f2e6e50f20f8c65b03e21bc414187790c361dcc1e783eb0746600c57e8a9b161a265c5848b0f04c259620f8c1f12a3e2c6216bcc890d9d0a2e3bc8283963207c639f828b1536587c58b88fb02721cfc1f694812e861bbc36986a303e223ec046865b0e722c3405791e715fa0a0c1d68a62850714cc35a80af23ce1b4439f8a9f115a229c458884510d646143c2921d0dfe0d3416e82830ae62c02141c5df23ce2a7c45787d714ce2cdc544825d0bc22cd42dd8283218e19c416b42dd815e479c23897032cf219c44ff83cb05ba670419c41f191f61cfcb0f808d002e2654ba183ed015e1a8436991e72432269457e8a9f14c62c4412e863b0d6a262c18281f1027a2c34a278319161d262e00b898a953f1ad45fe906d14c9265600b873f0516261a47dc73f05165cd454d48a5ae6a261c2b480168517023414595e1079e23ec4528995002e2c3ca4d856f2c1a262a4cacb0f0ad31ce437886b1061a1354b6695e129365ca42b484ef08dd229637884d52d9a578439c8b032cf205540a881a7132a229400b8943861a1ac247dcafd2bc20f3cb0f8261162e1ad44a1428b811a327458888fb0ae6587c0468aff162e2c3435a93ef0db214cc45388b1230a2a7c1454b018a6650f444785910836118c25b985495ff2c04c9f8afe91f7587c588808d0cb61ce447d8b0f08e2526cb3c856f02aa327458b992f1926177ca6c85331619327657e83af132d324e35a82ab27de22b44358b15161a265c90e80170bc21b4458985bb271261a431348fb85562c3c0f1c7e926461bbc39c84712cf206a40a8942f301a19ac4ff8429245e078c47d4a0ba6ae1d1a4fbc3ad0ba927a636896270c3d26c60109627308a672a4c9d673192617524a1c943132d26460468b590ade16044c843198ae60c624c8c573293626c2440c08d16b121e600b89aa8df70c241e8826110e621e484287870ff6220415d86fb0695121607588d086a326444d1835113d1)))) (q (q (ReplayFast.packedGroup 6 0x64b4847f5803258723cbc0192c4d1e4e00c96208eaf006441e47338032464a37dc01921651a7e00c94a48c430064996461780324caa2f8c0192895179600c92868bab006434f459780324a222c1c019226d134600c8894898300648b043e5803244fa18fc01922d9074600c81d08057006401540638032018a181c6f7147a4dc4456886b06822b9426a8303147a4dc4456886b3046177c1a9857d142e28fc96f8a410de60f94bfa4303947a4dc4456886b3046177c3f7830306a61ae436685bb03d60c7c1da896c850f28f4378857d1592135414343498d720d22257c6f107cb084c143c6b9050e14bc1a0889b0f060d2695a8a34850f0c0c51e8a350db64dc445687f70692040c293418b9e0e3ef202ac7390d61014e0298a291521014e3ab8e7480a33c1c7df404f98923f8a021d01f0b1e4072020cf1d067a39e201fc9a70ae6267a01ec7bd02bd0076aa7855708d22dda00dc6590b0d0066143801d003600640288053007a057c49796b1079e24a497e8916807b232400e803d007e160c2c0894c807b010c01e865108e212d201fc055009e00fc265805300a2010400e873f008600f40c583e50efe62aa1f2c13d119223844a981572d621ad448783cf2dde4a9a0c5c03f119256d40e58053008648ec48e8917124616cc49a403f80a2013c01e803f20e6158478291191192006c00c818302ba013c021803d007e015462084f709960f94625958d09a2062c0ba84ae87cb013c02a84cb119200f44a88949037e020c7178f3709823d02029c041128d014601e803f00a6165a020c051009e075402088df11920074c548c2b0082072c2c0961f007a00fca1c990d1276243448183e511e1072e0628a3c808300f4b0f98a9185600fc1bc893b125e14cc491401d9282006c00e8019008205740278051039600f401f859799ee237a020c0410b0a01040278043007a01542cb908f099624bc2ea98ad12391756464857f122d165e46482870ba6010402880550a9a03142c5859720b5014e01f803d035d010601e804f00a2014c00e80552b8e00fc02045c98c9e189a020c287035d00764648043003a00f401f85c9002e1b441e095ef27e252fc9698287035e5ac40ab839509e213ac61587250dea209402085cf895a5c222e4d55507821b44a5f94c5003600640af8c708b8f0f0c1cf4597809e015423884ca8aef5eec2c84569a1521d72296c2bf07ed010602180410cd65fba243c40d090e4ada268c03d007e6664acf958c8593098c15082a705921dba25ec6470be1126e371853317b511ae9c58f4e88834af4238938b191d0f1e3728820874b1ba43bb93b886c71ba43bb93e281ef03dcb07815c825f3c7474381851d8d029e9e5846122b2092437986572e1a13542cb812f00c60d8c2569699014e1e5a1b1c4d50b2e04bc9e586f30cae5c3423091590492132403142e7a9020d5c046961f03e2196c17382b116ae2ad45e0923d0d960b8c40589750ce90b9e0f8961f06ae0234a4083630cb61dcc1e7876d0d421a8c95080030e720b9c09c83a523320c5c13b84412e7625045cf8ab70c8a08641e3853308e215b40a889fd0b8e0b5c5de4441a7de229c8568441154232a4c0a936c88834fbc45788770d6a282c5aa88b52cfa177c31043a586c60e8c22091c1067252848cc83a516aa2d4c4328b58874b080c93583af12820e92173c1f12c3e0d5c046948106c6196c3b983cf0eda1a8c001926b25421ce44c382e7069a26e446489c9135618e435a830904c25a7cbe983a30672080c1d2c0fd01fe297c03184c70cf10b9e4c383cf05ce261c1b183a32d3a0e9418484412382270c8e589c488835514a138bd926b657b410395c1027219d477f887b08e2161a1d2c3a3135a2d5410c8f832a8a2f640f58207074a270a1b1c01706d60f2410b8c551fad0d5e0f880032c3e1de430d81c10f9a4c8ca4083a3002e261c10b82e79356592c4e242b1938e185c5e34217938e0d4c4c641478a66133c1a08d130f25000e0a382171102085c001865b05622d243bc974a856312f4c0181f10cb6134415842e5a5821ccc234825b2f950ac65368b4f15421de431e873308d2096c991877316aa0f3c4424217828e000c0f8821708e20ac4ba186a10ada04f4c018b83150a173c4e442b1842e051c0019803170607c45428ab71dfa272210bc21705621de495042b1842e12f410b800303e20b941588a7b155a3bf44df42e5954e1de430d9323074648f45bf42b188d207c432d87792a3e186c99187730d260e8c3a983cf0ade0ac44069149111e2e6c91e8aaa85630c24365975f06f5085e0a38003150a2e0c5d5861d1391051e0f8873f011a2cfc0a38309042e0ac435a828b088256ac1e782e706ae5cbc0f98a5714ea29eca10826105c90d5e0f883090e7e0234452856913250b9e39f814703e20c2415886b5088256ac1e7828b167e587c04682e709ae0d5c1b142e7888256ac1e7828b03e2051c15886b5042e0c2439f8b3f2c3e0234b978ca903e609844c982e714e9110614581f1028e0ac435a83090e7e2cfcb0f808d0d421bc41b183d106af605c2ea42e785ca29ea145d7432e6a0fb4a4080af05161bbc338989100be329cc8542b18006051c39f961f17022a0ca3083ad04ba2a3445787d72dd2271a10bd61f1766051c59f86b5042e5cd409c421783e20c245578a7d07a2) (q (ReplayFast.packedGroup 6 0x11fc9768661020216ec02e832a88ff15bc3a8927503890d4636487370c4e01e4170d5490c6206b215bc3c107861b24136865307ce334cb5398810d460d444a382b72c520b821a8d6a70d460f9c4878cd30f960f04364873706a21d4452595c314510d46364875307ce5a9c35187372a9212240d842e181520b8213fc3c1002e297c1e0801713820f0c4e58003137e26e4cc297dd137626f495189c482771b24b8c92d3297e41942b7813b21764df400b898731fe07162d289b9132e26fc4bd989b20e104ee832856f124a1b24969971911ea0f3c54681c522aa04ec171827f130e27042d293f3117e1e141a885ef2e8e5bac25b802f0b225fac4dc8a8912fd0d461e792d3151a09fc2d29719130e4fcc45d87f720ca15bc1a88997138e26e403f8a89131a5b644bd4351938a09fe0e28a8d079e41942b786c92e3223d430b801706165b64392839f0da618bc13984f73086576c2ef80fd10ce106ca118ab327e622f443b8bbf150241c4107413b838a2a341e790650ade249436494bf25a65c6447a86170276005c185872504fe0e7c36986250c5e09cc27b98432bb6177c336866b0dea28ac07e81b910ce24d420d942315664fcc45f878517622dfc8508b8c82771b2447a9719038a455454683cf20ca4b4c30b89871382169432493f3117a20e443b835106160e7c317827309ee610caed85df01fe03f4486802b10ce04ec420841b131208544ea4351879e249496989c120ca1b2447a86170e0219b42dd98432bca105c20a84ef04ce11fc1cf83010d4648bc21889970b4a4fcc45d886b0fee085cc2d83470432040c503852906a11c0649292d30b4a4fcc45d87f71382419447a86c90e6e1c04133847f0cbe0e7c01783012e8e26e41b58997042e616c7d182190972277a380c4f72a0107165469719038a005c38041c5a5a607145334701879e261c49292d30b4a41942b788f50e6e2a441338701073e0834351805d15152a464dc897b151341c44df4a67a0ca1b24a5f92d311ea185c18596d90e4a2a241cf8273150a676c105806100b2132c27b80fd122e299c0154a8d8d9252fc96998fe951323d430b830b2db21c941cf98831509071647a830b2db20712542c2730c5e0c2c83286c9297e4b4c19c941f284e221427b80fd33b6219c01584cb14cf11bcb494a5f87d6272a514c97309f927de13396c52d022be410649f19e9a460c79549b59d7a3082449c1410ade224c9938b7693670504993497789ee5cca497c3910b2d1db62fd86768b3315fc8ed4341a9aa4d9c7a340ad868202b45ac43418ef21db2056cb5112ee5cd44da8b4f015a14bc9c58cde815b25dcb9a89ab324e26d45a7892f09ba2bf44d9937111621e14456886b0d6a1bc42be8739261216641a08b4b096e2b5cbfe80ad129926d64d99371114e46144da857d08d2155c0a089aa92ef25dc5a649b592ee2d34b9a8a2c92ef25dc4d9c76d0ef62d5a4bbcb5126e215f451888b116961e141458a2d263e26aa4b8c4c911c124a6a41888291e324a402f88f08edb197496194810eda2d644fb8c73145a197439c92b90c361a944b8858526a525c60e78c4d19ed1a9635289710cf11db65ab873f0eda25dc4fb84ff290226d45b18b05147a5b2c08391751366073cc938e7a936b27dc29989f1186613c4828476d93ee124427f865d0eda1bbc5aa841d207e10d42299487284e415a4bbc9f7145226d45b584ff12ed28c635a8533261128a65ac89f7255e26d64fb8b07290228c40838b6909fe05844da8a4d2d2e39b24fbd2bb169927c635a853326122d2a3c9c15b0f2527a668f8eb493a338045b649b18d461a84a5789e32b0926b613296de848b5a7486382630542438c1228bd88f3b163c3ce4995a03a66cc7974993890240c2027c04f1e392646312876b1e9125c606b897092eb193c1b14953876e2ff24a8c6532d360c2c368826d0e7a18a417a96632d064ca426085832b42187c6a782da857321dc3ef86510c82096c1ef8219116a0ae42ef82e30ced1ee623187b88f131b4499793bb07d61e22053c42d014d1856cca8f0b018e36e2257c62501ae1a5a220c9870c9261221fdc3f721750dee184837a86c74cbcb6c86d10e721ef404b8958869315cc35a861486071de41b1996529d20fec9d7428786d6507c1e2884d054903de07b856f0606648207bc0f705561bdc1a98349115a229c43590670682608c8b385df146a2b940f082872dd613542574303946a1bdc51e9371115a21ac1a0852f08822b9207bc3031469006600c80f685af006416b494d803227a24a4c0191361251e00c8c689283006463d493b80322f8249ac01917ad24be00c8aa2812f006404b47a780321e9a12fc01904bd11fe00c847e8a2700642894411803210421fdc01907f5145e00c85169253006456749238032297a48ec0191675245e00c8e6a921f0064673490d8032678a484c0192f91241600c90ec9207006490748f1803266fa470c01930891d0600c874091bf00644e848c98032660a452c01923dd226e00c8eea90cf00644334895803261da14cc019053101ae00c806a903f006440f488f8032473a442c0192aa5220e00c949891030064b82487980325ab2439c0192d1d20f600c93aa90470064c1446c380321b0a40bc019102d10ae00c842a90430064b69480d803242ba405c0192d19202600c94c89003) (ReplayFast.packedGroup 6 0x28d41898a39146228f2189c09b2c3e290c0f292bd0b9a291426b86f1110203da0f2c09b03ca2a4c4c941e58136193c2c28a45146a18e451e896d0ade135c51b81e514861ad49b88a31115e28e441686f126a246ac85183cf142602041898a2d06c621c450b43638e761e8cb31888107910c4e3278a4506c603de51280f71441056e4b6815b049d0796b0f809a82b71c94c95409b82b62914c018a3502b6291404d8a3d148e290c51b98a7117a20b4a0886c90b0a25844b691ab1425056e51a809b14861ad439f8a470e76056c3288471147a1dfc2be890f14723d746ff8a4124ba25b470b808314261e343d196ae82b7026c5218a47146e418451e409b948e135cab78a4502b628dc3238a3d146a026c0f28a390dda2a8c4578839042a4e2c9d441e58b664a4c52088b90dd61e0c551409b8c8e14bc51e84b90135056e51a815b14721bb42eb908e82b7291c51e873f08e2135c39d86df153e2904375923b248e196421481e51546229c833875d0ec219241e78a170f4628941e9826d062600ac0ad971c954718e439f92b73196454c35e8a3f14425f8439295e2953f18e45238a3d0e7e11c4328873b236a22f445c88770f064adcc6591530d7a0e8c51f8a2110825f8431395e30616207c99e4a938dd21dec8fc46db8db62892548c27f1481264e238905b148a526c2b7899318ea28e24c9ca3514861ad451e84ff15ca4dc498488b1146e1e14a4d84710b2212dca1787a509e2383c27b8992921f13fc5728a3d14861ad439f86d90eb61dfc98e8591096e243c435921d0bbe3e9ccc5929e921f22b445d931a857b0b0ca5882bd28de0a9a2f6c5ab0bd9210e05780ab04e90b1e91482c7108508de11b8bc88c63099c48796d9073e1a6c39e86a30c61243e54897eb033a243a548d7eb2f3e500a546c6eb218d2a265449664951720c405f86bf02ea39046ec8d951b1a653c6e54a8998b20de456e8c4094cf441c1578d9b02ea261a52fcff11f923a947cf91071cc9294675e946e949b4b9496798b100b63bd20bcd07302f25b721cdd0d721aa03b41cd4a4b8366065451e4a2baa0e57122e4c7390b9116b609a90db0b5a659c5b94a2983062db250cc0431e5d282e4e58a93130d281e0ca81b312d907be1fa81ee8e970ca4276460d865a1f0a1d6c25d075a05248608c190702452434188b10e95182e1ea83090dc2182a304c6df099e4c6445387490c121834b5243c7a36a22f443b91bd078e084c9748986838b04040e24497883a125c9de42e7a3f21bbc1734a0596422faa104c4af0411277e36887528d2f066c0e740b7816e194434b49d593aa0304b0049d59c7a031c6c349499f1e3ecc1578e5891e31b444784655805225222eec6550bb9065e39c8a508027065c009482b8e6e20aa4c7d71f131d1e4e2849038882f1b3420b46ad8d72424232fc6b722f1195e1f2879286071ba418145a58e721ab2127c017049d13a639e865e844f13a411344b589d22812257c5a502710e2e31684ae845f1cf41c541c183820232053d3cb22b2092421680a70cae12d416882230de648dc02b822e91ef0aa447b48878552221a3edc2650fb526764b99916923f18bc48f432186423d9a420c4d91081243661a8e4a8df7412c51e4417882e243484c467f8df6223c395434386862862079c0f32a3104fe33f8a4d027e2da24c4c111022e1384079886c92ff162c4ff8efe8f2f1e5c35848d38f4a25fa252c4a511a612bc390497fb2d604c4919495989aa21b2008c43d0021243e06c91190ff1237e09c8a3c904758acaa3480b866a4bea3c4c73d0e6e0f2c6014035934626a44bc8641006916367cc8e5f1d3e3f0c8838fe68a7f06949c5443f80521632119c4b30b7506f606e8062832328f49c581cf032206eeccc87a51bf906460e7938b03221bdc51e89c11d2a1e242788f2f005a06f40dd81751ffe666480f95b91fb210fc29f823d04663ecc7c782c52c8110fe224843f203a3ee480d453f806e14fc8ab478993821e240bb90208f13073c7974191832228f229fc1070a7d06469c581932c2a034c0c84701976e19f61f08b108b4b270400b97350de21ce45578b112a3e66146f18bb516a21ad41d784d50d62282c187830d0ade202c905456980f215b214cc6d12132080414c45298d8a1bb493383ff2a510fee08083fa8393634cb1b81c889b71ef44ac409b8afa15a433e9308809b026c083841d0099122682289aa88ff0f149dd87891322208a208cf1708210ff61e08ebc86a326ec20e89c486570f1496942b785ea098c151427f814e53320e2c1cf0ba657bc1b581c513a22a5c7f58ec702da3c720e2d5ef0ba60dac0e7896d2a92648c097410182760f0c1e08017138209fc15b89870202174c4df89b90ae20712080c1010d460f0400b82b7130e09fc2b783fd0782005c4c383c30e6e1f0c0e242e1836e06c406980b482030f0400b82b7130e09fc1e181010ade1d440e287370d9230b2080c7370d920d4430f831111be0e141c5832b056e0f04525897309fa04041708057016a008c20c435184fe0f0400b82b7130e192426a890f133a0f3c89388b9228613341a889c08717136c189861e86570f04364827f002e0adc4c3864913821cdc195861f099a1354487899d079e449c45c914306a326fc94c89b886571b241e08017056e261c13f83c306220e141c5894706a2))) (q (ReplayFast.packedGroup 6 0x3d9c09c424b8cf621743858c08840f0c2c1cf800d2c7a5faa094c30b073e054c39e8eb301d60ce452886d1022a081cb4282032fd61e9c01585e50c3e1bccb1e867b1812181c2118524822b3f2c08a901706165b3c19c8a5107ce0fac006923f073e04f4759824b130e04a44cb424b9f964fc42d8824b076e29ec5318a8714ee15ec370914520f5092e55b8b19025324341578fa0822b0c2c19c81a92db20e7c006923f0496504a006c30b07ce0fac0068987022a06a4094400d86160ce41f384591f9629440c1901708c20e7cb5b8eb3033a06a46dd84f1106200340ba8ded1b36374c8838d9088c31cf43128395119e309c3a7411586160ce41f3845914a21b441f5811508c204a61cf88f5025111867e58183202e5adc0ce897b132e09f4c70890d1bda299c6e9412986160ce422c98bd0bbe620cbc989cb132e46bc4e241158e7a069c09480e9022a0e7c47a86e70c5e09ccc5e85b710cd0d0e80b981733860c2c19c843b1d7a11644c386d10f123d249be950704e60d0c0d2831f0c3e17dcaf898bc88b3038ca5e4343a02e605cce1830b067251bc1a189968877405cc0b99c3061625b4a0b938b08b210ec7a4969b07163bc222cc39f2b3609b41c5443ba02e605c9c5941712da5adc21d85412fd910ee1c490171f9625ec13e8e16882f1dfcc0b901687a70f2c80b43a58912272a1b1c5e3139507e60fc8c8a86932704acc81c6868f50041e1951d13ed0c1e00b80f6860705041d3428595da2eb45db80f7028206fc0e783a306062e141428bcb0786058475a430387462a1c5c2828393664fa498a415b81ee2ecc0ad81f3095e64b20f9c1f31746093e2c29779027107ce2a78101027a27042578017176e0f04af781a3162226d42b78b7b155e11a41ef933682b703dc5d98bb50d6a12bc5db86d5325a056c5578535174607cc09e89c10af641ea0f9c0f7176612bcc968bb502b62abcb8b8c2082b72edc35a8b1122ce22e43c1815b1746055c5bd945320da15bc1d196d082b72edc35a8b1122ce22e43c189c1002e15ecc4c933314fa49b45d740f792da0344183809b14760a0c362815b147203dc8d38a410c8210ea07bc15b1472026c51d80d1050603dc3be8a3d148a093c304415b813628ec068828312da03dc26a86ed06061df4522815b212e444c0f98a3686070a0c37684d50d8a499ca948d7d07fd0a0e0688a430daa25b407b8307013628ec1818a39099e4cd4bbf8a45146e28f4572929f00e241343a88a35201e0a0c0ba83138f4a383a181c0d114861b5407b875b013628ec1818a450d6a41ec09e8793068e1dfc1894347948a25b4068809b1476557cb6c8a41091e140a181c30301a21d6ca0893f106270dac623430392da073c51e80f701a21d6c183809b147650441818c712abe04f45208a3525ee4c9a181c73712da0dac54b8feb1e3a013c3a88665119e3f540ba8dea83e7471c8da8a4081ef25b404d8a3b0aea28f2068ca470e720c1c07b8a450d9231cc27580d10dd20c0c1ff83a481a303dc5228779039e25b4183819701361b24a5f917d26a60344a768ae481ef03dc1898a3881ef03dc51b809b147628f439f99210de213540f98a21060e25b40ad997b115a229c3fb9185251a1a1c34783490a4e5db408183cf144a2a5c1a343498de21354362877b2462260480b41f3ac3e290c1e98a3909aa1bc4392976d145a0f3c04d8a3b0da22564180936912d903de39f8739060e026cc9083131472135437895e12542148c1e7877b084e290c35a80f70e4a1ac44a68a2d060229840f98a1281ef1cfc1898a3925421dec07b8a428627587c1e98a42860f28f404d83073242291451d8313148e25b4127860932ee444c51c8a37236a1354548424f92da64ac247824f2db24cbc09e83cf22610c1e1898a47146a14bc04d8a3b0ae20c1c3be8a431cfa28dc328873712da073c278834932d600f6075803c86931b24183877d062613c45238a350a5e026c51d8571148639f451b8737005e1e943158c11095a015c16f95a50a322822183c6c9060d0c4e18984f118e50c4e5228349147e1b0c521831307a628e2189c349147e0c4c522852f013628ec1b18a3710c228d21b1c6c314861ad436684b7013628ec950866b146a121c84c4349862612dc04d9921148a14bc51d929d2d290c4e522864f013628ec1b185df069228fc35d9695115a21ac20b8a39243a290c3bd8312882f026c5228349147e18cc1b185df324214bc2a28a430db626da1a4c3630bbe026cc908a450a5e28ec36185ef148629041a486d71472536426a86f102b50d8e1b18a3f0d9a13cc84c4363948a105c51c854514861ad42a3809b3242193c1b1852f1476237446d86332d2a22b445388b110d646143c2865f14824f2c9c18a3708da53842ab85930b221a1c09e81b92b7a12ec4db86770bd23edc06d99af26e5105e522864f07a6290c3bd86c3147e1aec18943d3813628ec9578a3486c7026c51d805b00be150c22e84610a92105c51c8a3d148628fc1b1930529d2290452285e106910d8e4b685431472026c51d8a3d0a92290c02f805b082e28fc35b8a470db2133c22c845d0a5e237446d85752efe15dc98c8071146e2264315889f09e2120a189c54b0a920c4c2a28a39148a026c51d8a3503ca4a6a189c8a50cf10796247896c8137026c2e68a4503ca526c51b961f1486) (q (ReplayFast.packedGroup 6 0x1dfc338830b0da21cf407584eb0c3e07941388a8483cb01a4185873d13fe507ca13987d1136132a04bc43f00550236185973d0da252fc006824d011a592404b969705860d943b4834331625fb40f24365858609340469649012e0c2c8c0973d001a01a40de8f4926fa541cbe2862f0a4e207c1c5917d0d426734b1786ef0cd65a2c05e96972d3a386436894bf062e13dc433843513265b741bc914708ae0cd4ccc83650a66358c5414365937a146455542c3811a5924a0b408d984e093416187691e9209cc317950726fa4cbc335830b2e7a1bbc35086d1297e0034034808d07160d94263963f227610ca1b2c36501d600aa1b2d9cd0996016421f8bd8811b023478b8af7285247b2161d16905860c2cb9e86d1297e00340de9697068662c42c38eff147a5cbc8394343801a5a5c161830b2e7a1b44a5f81bd073e18bc1c58cf7147a658c77f42c3a2d2505a126c30b0da21cf430f824d0c2e18847a486d10c9e136a126c4e31042207c2b185c88467082c5ec400d86161b444ac800c822b0c2c36886290b0607f4c3f9684801b00341858343073e1cf408a866931b5045608a800d24da0c2c1a1839f1e9203fc03481bd0c4601f4119833901d6080c4a883f7034e11740fe946f2f9a6092119d54506e1045600683430e7a199433888cf054900361858343073e3d2407f8069037a1b4439e800d099204544ff877f0eb215842a98525034e4a0a08ac00d01c601641a18f4901fe01a49f8823306e20452119c0690686003407180d700b23d24185971107ee2f6416182da801b003411981bd06160d0c1cf80ff25061cf4a72836484671cf41a18f492e22189a006c45927e20c2c1a1839f1e9203fc0de86d10e7a069c0ce96b70a4a53942288815202e00349408063228e093412a8eff1c2e08cc6ef84f712f605d479c8d8b1ea911661858343073e3d240de873d13fe11640d385252abe4a0222cc73d06860c2c1cf80ff00d227fc368877f0eb22b6c2638063090e03ac44d81fb12810d0e1a1826d07ee11620f2c1e5202d116607f834326fa4a0c136838b08b114665ef81d902ea11e66c18ddc88b307349be806901d603dc5a094c50efe3bc21a1c0ff23ea0d0a156cf791c720ab472140139b1e37ac6e780131b310d0e13384592be6104418596cf01fe01a423c877f0a4e62f428c83710b0e071c1a145278616038c1f396aa88f309cc13885e50c5e673418586d10b2e099c9f887590ce219ac542843f00b2132c27b846e887f10fc9cd445986165b3c136826700d20e5423c833908b2040408ac77f022912264e189c9138a271c432899688f31b4403480ff2b0a18941b882550cea0c2c126859704e22a143bf42c386160e7c7a486d10e7a0b0c0ee90c72f261bcc10580f912a11176a37938306c90f9639e881704e600aa1b2d2810a4901a607f8068859f282c4cb4069859e0f941b281bd0da218149bd872b0ef60c2c19c82032946018402c84870caa0f9c969873d1226132c034933d298211e2034c2730c5e1b449bd950d062e03ac0158c270e82161c27b8069123a57e470c80bd08af2a2407b43e58c0a06f41b2872b0ef61b449bd806100b21954969830b0e7a3d241cf89ff12ca0f9422e42cf86161cf43e192d3037a0c2c39e961f059e038cb558a9d1e920e7c4b28c5d0e810b3e22b8489039a0cd40de961f0e820c2c99e963d2fd6534c969873d28d624142c382cf0abe13dc50189e311ee5fb40f24489ac3e4b4c0de891d08f3161c613874088bb161c3a04457ac3e4b4c0de830b0672115c07080dd01ae1d04bf5845d08c324742c3445d88ba13dc43a445da1ce082c0ef8c432a0d115e18583392c3e06f439e80631106115c22884c70e5621d422e81cd267a1d0407584bb15b627fa22ec6650e7a247422e820b109a5faa22ec0290042077c23c89fe8877295c5318a8714ee1ffc54041ff887e102a0dec1bd08ba0c2c368873d026a11840ff848900c6037463384f301fa11f44ac97eb097610ec1cf44bb8c5e09cc138886689130c2c09a846103fe1b4439e84890c5e09cc13884bb0a05146612a86c68a0703f427988668977117423e854c89130c2c09a846103fe1174368848912b21532244c1bd1ba20c2c243813508c207fc0de873d0ca609b4b9e82db267a4a143d1843a890f091c12183388877529c27886d12d6e1d643bf90171b7610ea230c3e7111d07fe103830b0e1e0ce43838c850e161ba40ff8135037a62f4bfc839f01d65c441fb82db00ea0b3c05991eb03f613cc64d420786161cf442e41ff86161cf49978f492d362174387870b0e0e0ce422c98bc837b0c2c368873d1d7a06f49978f4926fa1044317827302ae04d442e84f300d251d423e81ff0e1621d438398bd0e1e16b20ffd5d5321506f6230839508ba04d40ff88a52d060a9410181bc83ff1cf4185885d08c213c409a8395029e3af40ff848718ce1c1c387820708b20ce2243c3eb1d7a0c2c368873d2b7e1bb4b4e875903d21dfc19a8459025107fe23084f30e7a0c2c42e84f1029e054c0d381a902ae0fac75e81830da2621401584870dda11bc3ac96552e5e1dfca0f80e303fd121e23084f30e7a0c2c42e839518ce1c1c387887516e6081a230d6331d7a0c2c39e839f11ea18bc139885d01fa13ccb27886728ea06ba1f3c2511651081e185873d10ba319c3878206855f) (ReplayFast.packedGroup 6 0x1c442e597412b321de4c7f92690b360ab41be932710ae004c43b884114b5004e041801286fb2af425e8aba86e30df47744087aa4a021a1b2d9af1dc10d260df8eb48687163c0b58ede85f321a430c42dd8fb2163c72e42c3976629a40a58a708567408c1598e628537179429142559db245c47ff424d8a2665840bdc477005505ce0b98ed71bf605bc7fe417382f637bc0b98da282f705ec58e424b884a15b20dec183039e601a0d1c8a9263d062e55c915b15664f9c3b0917f156a1b7c55491c7155505e60278a8b0df2297a065c6610c4d02fe39e80cb0da20c2c4ac94e50672431c1e786b1028a148420d84f701fe13fc0068183035202fc07295d302f102fe0068d5d1c3202f43bf818310620c2c19c96a128ce09dc936820300b6181c3ea8f7503e6013c52f85e10df202fc0c5893124dd05e67ba87d51aba386441887f102f22704a8d8a8a82f33574418804f31fe508c37c8a8b2a2a02fa0a2c4f701fa12ec0bc8f488277045406584f701fa1b441858959028a06f409d841b09760e7c0bcceb30a4904ee06584f701fa05e45c7846f027623d41f2413b801a04540d18ed10da20c2c4ac8145037a03fc39e94e5218e02f409d865107ee19dc0d4983b2ba612b209dc39501fa3af409d877f298a057a0bcc00d022a068c7688d850da20c2c4ac8335019605140de83cf09ee03fc07e873d29ca431c248824b1d6605e2125c39f0c5e676c25d95d301ca658c0349034837b00347a4969b33b62c5c55a8bcd31fd05e6368830b12b22ecc125873d29ca00340de8178849700e48de896a837b0e5450c4179976602f400683170e7a1494248804f02f2198422a927f0c4d05e641886430faa3dd40bc41a3828a032c5d98115066a13dc07e873d0616539486386d112b2003418b926d265e099cb6c8203054a25440fe83cf1d6601bc40b934b1c323574a33805b0c0e6764433841b0346190c418946700b6181c3ea8f7502f2013a0d1cac3164e1ec45fc417982f225a487c4179a2b622f441c90f9042a253a0a2c73d061653945e04115866a032c27b80fd0e7a0c2ca7290c70d621b4c36889590ade02f400683170cda199c3b7811521321f543138f49073e118c03e8561079e150409e8eb302be1fcc3bf8e191b0220c4292841b0aa6248c0f9804f028a2f04c7f942322b6090445e882d21f200c44a788d511d215ac4af4145b1fe051453f8bb90c82456c9d288bd166a0ae456341458b3a615c5408b7f156618f40a240cb817a0c2c36880cb12b257bc3bf413b8e7a01d40a9807d2e220fdc15f82da822b099c09d40cb817a003418586d10e7a032c08a83390b762f64c3e83e733b63d241cf81e902f213b4169876928bd05e627e831f02a65c4433b4115819602f4006830b0da21d04a5f864f2e7a05e407e84fd2626185c31081152a1a5cbc7a483eb0b16295451e9147196a3ca20bcc30b001a1cf42768769265e3d2409dc27304e2676c14c92ea819702f4006830b0da21cf43308129019613f430b87bd05ba4332094c33904aa2f62065c73d09f631943778740817b03fc185800d017a19ec09d81a301960c2c006923f073e19eccd8926d0cf258e4bc793290c9a13ec037860701fa115443340cb801a04a4065413b80c201640de41298616003405e867b332604d40de805909e613c40949431027504a6185800d017a19eccc98135037a016491f839f1e9251f427881a3336205e4af495ed001a02f491f81291e9106f603188850d8d05e695e86fb15ce1fe40bc41a3801a02f433c800d017a19ec2f98603061648fc1cf8f490ca2068cb8881a70e5a0aba0d1c00d061619ec302981d0e7a092a05ec00d017a04940d185a31e9206f4b888139055e0796278904a837b003433981a3817a1cf407f8125001a0c2c44185fb05f2068c7a4961f07ee0abc385885c83470c2c39e862101ce280c19c412586161cf43e140bd817a13c405e813527e2003409290172096150c4529146824b049405e800d05be519c82583488277071c9874125817a0c2c006873d073e23d431782730b4604d436895e908fa140a05ec00d061602f47a289c1024a5b641cf8da104e65422092c00d017a3d144e0830b07ce071c14d8bd8817b00349f8812525524cbcb6c82fd2b623acc2c381571ece02f2065d3f10196405a092d017001a4fc4065cf67228d02f6bf68a3c801b0d0c006801d27e21182006c0f7003a505c0069697011a5fb2034d4c502750076613866b0ce2003403481bd062e079400e9697011a03dcb32837918b2294c37c8939126e38ac065824c811b1cf494280d70f9602da00ec08d00d224743bf8101011a06f4613800d03461d042b784c70992247475e81830616079419c866b0ce2199403484b70e7a04f43de814f2c7a04e4bf580ff053213dc03190e7045a07ec0158817122e0e5420d887d085206d408180bd168651fc161801d230a217c2ca85910a6211e409281752a290b0e5d68b9522c62ea20d1c6710cca0c2c39e800d184e3af416188cf2fd62bdc09e891d011a01a4a8698ff034606d41e783950ec227fc45e8463105a0d0c2b7933702722de45c48a7b235626fa1a1c00d184e02340de874085870e7c139963132e109360608e2e83cb199404680690efe0794a6280fd0fe60fdc5a0937c83cb0234034877f123a040419a808d037a309c006874100d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2edc33e8113204205dcaa481ba82ff0d6c1d1818700d628f463f8ba2828701ac4e0806b06b60e8c51e83b10282050c1e18b7b14fa15e423480830aae216c3db817e828701ac1d88317030e050c2b78429947a2dec5db8b510e0211a434443b1839e1bdc18b842319190d6e03586c90eb216145d1806b030e270436487590ade28f40a08b7b176e11a436a867d266d0d660e789c1147a1cdc01e8302830f1bdc230806b86b21bdc18b9923062e01ac0e78779124a193c2e6835b0dee1cdc1b5917d0d4a4d4c0c38ec686b725b41acc06b0eb603441ac81bf039e0c5c0358f4d06b61614182435b837e073c37b85850c361d4422e8d4b071245f21acc56f18e601ae03581e086a716147a64103837e3caa035c06b020603dc37b83173246073c0df832198da0c12035c1030dee0c5c035832107865314602432182060d6c1ac80f7039e26640df92ef01860d4c7a386f90a6e3d44336866b1e160c841d888e511c649ba1a9c317039e13c4a7f89d0820703dc37b8317039e040c0df8b5e860b05843c98eb4820703dc08189ab10060c149f388b9210a22dc2c2980908525ef2081c6f7062e648c364806b0daa1ae4081875d11761fbc4df858508dd040e03586410c92191c4c3826d137e271443789ba80d703dc36a86f7062e073c1a981030c261924323848700d611f445d93c7132d01ae2b7898704da0dac13c8ff3266e1d4409e806b1375040e1a980f7039e0c5c0818487837e601c86b8f1c82070d4cb7b88bb0fee03dc37b854f039e0c5cc7c89b908d20dac13c8997274a2dc409e8103025d11f61a986b90fde1b24237c75907465b6c4cb435381ee073c1a9847d132e153c07b81bf25de601ca4e86f908de19847a8447d839e153c31f8997037e11e6c03846f8e6e00f2230c209138111761b58c051e3911662368aa488af203c07b443f8c3a1564171863f0cf110ce1f38bd888530e8c832442790d61fbcc1196bd0d5910963c98ed8864b5694192442381ee06fc5d14411804a007c07c81d0881b1b8c5ed43d38af60504966954e87030f5c57e437db02e0f4a192c01709cd0bceceb8f52843b06bc84d878083331d1c3a486810d06183ca6e8380813b50bc23984710c4618bc0338017194e549c0cc821d074612b4216841b05e60df4001877f2b3a57bc2088423036e0274acc848a813b0f3c0dc86d1218a67642ef9303081a109404e8324884b508c5aa8033166e052c605432594d6156c50283250f6615aa211c19d276636fa208c06707e212140db437d878a1dfc14586f104525a1444e42f38c4610da10ec2f30439066625684270da2147c08686e70a4206644a687570fea1042179c067002e50bc3fa87c2843b005c29284270d32019c10e87590ca250bc23984370efe1bc43cb421dae82549c00b84ad085a522c328942f2ffa18bc3fa837d0b0e0bcc61490c701fa03fc9839599043a63021f2d4cf084e0f92193c3270f851046258862524c50f9626e907502aa25321dcc9df13990bae016808305d502b60568aa086730c34b4281fd0672091c5ec41d983b223ca0c9c19301ed0ab61568948873f005cc91438b86624d940f441879c92061c78e428799ee0a1a1a1c4492c99030e1c583430f4a030a1bec7f506710d0e1a18e2f01820df4785434386860e2a1cac45128d90e2e30a8db901923d041bec6711ea50d0e05d952085f34fd46dc40c3b2de3d040618e2e85bb0cd47774287835e25b207ac0e901e908ce3688c5a80a30144785420b81f231ac39241958466065486c8a18832b162c7b387510466082c0bc87a5079e065407b423384660a1cb888a18850f3d9c07b877d050d0b4e1f185f88437086c55c4287b1fe194ccbc42338c4a162c7b387510cb61ddc3b58991230e0dac1ce804f259e2a5c2e293770ebd082e2c58f670ea253140b041f3931e0e5409141798c321a341a182f882471ef4bb08626822b1c1c42e408f8da660842b7813d0e6e1bd400689410c9a209423185530bb219b42748d5d050e21343ec82df31fe048c99b82dd2c0e2e22045c1a9034e054c0a780171d7a0c2c368831700260dd439f873710b2539423e969d001a3864045827724da608485e82d30056080c211880b0c0e04ec08a88310faa3c4405f8d5d03e624cc30c878f10220ee2045c017034e216400687370da20c2c23e81a900265a84045805901ca04545ec408b8026069c42c808f2d4213dc00b80ff035200346c08ebd06161cdca72969d1c321b4423e84ff0306022c19c883102760454ae987f11516375c0bc8f112a35022e00981a710b2023cb5084f7002e003475e830b0e6e1b4423e8335104e5b844bb808b00a207ca047c08f0efa07cc1718017001a023c3be81a9072a0fac185891d041613ac39286f50c9a2094ba386770252620c2e580290b9d082e00b808f0efa06a41ca83eb079e0c2c39b94e531fe082c00b8ebd123a13c40a2841b0fa5082e18586b10da65394006856f027a16e48a49337264e548c27884f7028a118c20d80cb285e610c5e78bd330ae2f42047d3f1002d004e0e780172bde4fc40e78013033a01a2009c1cf002e0c2ca9387371e92541c9978621002608cc10589e30671004e0e780171e9224741858c27265e4df431786251e2e023ca8384110c421c9434b84b1033204f475e95271c7e15bc18b81830e6e25dc20a939b03fe) (q (ReplayFast.packedGroup 6 0x4eec9928737017e189c13282692272022c3bc83f1065624d4087830f027603ac0d8413b878a329ca93935b2382566457140878e6e01cc05f862704ca09a489c808b27761de41f8824f027658c46138087036504ee39b8073017e189c134913901164eec3bc832b078a093c09d848507e20fd4170851d0a4205144e089af1432067c92b414587e20fd412a413b8e6e01cc05f862704ca09a42f2913901164eec3bc83f107ea0f14368824f12ae187c12a9392817f1894045807327760f1439b80bf0ef21e8c4fd89ff0196199c1f899dd2696565c0d940bf8116093c1e2862500e64eec39b89ff0196199cb0899dc811701cc19593bb078a569439b932f04ce5b643148339029e054c00e88250196199c01585e533ba5a0c0ce9467283e13dc278840b0276022c05f89c480e70cac1e295a5049e01ccb6c8339029e13042a984f1028901ce1e2832b00e60ce437982450de2188cad297f701fa1304983828326de1d8c3d2981085071bc4acc882b302101ce31783c50e6e0a0c03982a709aa2802141c6d10e6e0f144a1862f0bca187c1978d3e849f55bc080828306ea0d5c3ad82ef3006135c2c294c50746093c91a880f1112201c19288810c8e6394379875d2f7e2c5445e8b090b3e5b8a127c283049e0dd4cc68356849f600c1ab875b049e161426b82ef002e597482d977d11021b4c16186470eba22f445f882d0f0a0ec45c0829f16110ec62bf91ab20fa2a0c2998a78858729dc5ba80830afe384a141c24f300604041418b4b06ae55bc5ab98a7117a20b456b89ab2cba29b48d58b4885070a0c177424f849e2d441d8956f05de270400b824f06ae597416143b193820d5c5f3824f0eb6600c1d5825d2ade2ecc14f8be52ee22c92127c24f05dd0d6e7df88fb1f850d5e2e6956f31fd0bbeab780f705de073c5f686c90b0a1734c04875906b606fc1ab435b8b9a1614080898d2bde139a1abd3431e5d0d4e2ae888086971044313898f04de09ac0e842d38202263210dc2d304350a061408a1e85df531482d82ef079e188c1a586930da21dd41a7434b85de0f3c1a583c110f215843a98779069f03dc15d98fe8697188c1e78c310ef21dca1a2c1011c150c162858ba085030a0417142ef879e042461883cf0782042407b82bb05c7040457642bb87c2040456942858dda0f92141c80f07822472140c3db15ad08e6bd3877e84431a145d641c586c65c5c1d241c18e720fb43f4850083771b4499785d52db103061e8830904c21e1c3fd82bb223a0d141a580c1047a0bba0c3c1010782115a0a1c2ed0fd617aa080c06b062e04040a18bb31792271c00b80f7030e2e3c32381bb175205044179149117e42d458b41bb80d6050c5d98317138e005c07b81bf039e0d4c2bf8b80830f600c03581431766271c18b801701ee073c32881bf08f22ea20a1c77d030e4bb42c281bb030e4bb42b783170286005c0e780f7020205843c9936b062e005c2148ba28377050c18b81c1038a061c0dd801701ee2e8c0a094eb14fa4bb42b781cf0c222dec04a889308d2020c31e8dab10ae59d441693912e3507160a18317002e073c97780f683831a440c341bba5da42dc18b8017020206ea0c3c3170286005c08085d325a6061c0ddc5850509061e18b8143002e03dc0c381bb29d64b4c1d184032ade07045d28a7b069e2e9c5bc864101062c3c85a88bd245620b43eb863723560a042ef8b8905c649220e0c0f7037e53ac96983a30806070414189b31502452432088bf216a298a0e0c0f72ade4b4c1d181cf16120f8408941878806174c18b8143002e03dc0808bb7176219042c28ba3030e2dea0ddd2d30746100c2e983170286005c07b810103762edc5d88b510dba19049688585174506ee18b8143002e03dc0df81cf2ade0c120c3c9b3229222fc85a8b10828744340a1817f89aa1cdc2944143937227040bf8143137604044e589bf0e620c5c4de98fb099e1b7c42a91490b720f3c13c8363015e479c60d946b132e481c4e1417f8ade343a0a1c9bf0e6e050c910928d137a133429441438202272c4e08857229248ac43b88bf0b724a4c4de8143080627120a1c6ed079e04044e586c10a8a1c8c93985df138620ec31b821312f6603ca75823882030c5c39b810102861b043748777185a0ee20a1c5cd02021d6c03583171766271c00b850901a2073c0b083488203173408081cf0eb6034403587792c3e2ea44e381410c3645f49a98349176504060358317002e0fac91889c680ff0704001406b862e01ac00b89c102020c5c035807f002e26f436c85330b9a31cc3bc8357137e15bc4dd92d926460d42080d4ed00ff05fc0a1831700d6005c35c86f7324626fc262899702021b2409e814f030e22ec3f7807f137612f42b7846e80ff0c5c035801713821bdc0bf86d532461ae40a184c5132e04040a78187117621ac37f8533137a608c2ef87f7279627142f0807f078e270c4c3841b22465f6497441878e6e629c8b391b51376261c4e292e904da08842f8417f862e311403541638786099cb624143862e01ac00b86f702860dacc9184c502ae5de441087511fe5050e18b806b002e1bdc2738143062e01ac00b89bd0a661bdc4e586b9300626ec3239923132e07b4c4d816282870c5c610806b8dee01ac5f6835b0746061c035831702861d440bf81c526a6073c4e08a3d1746) (ReplayFast.packedGroup 6 0x2063be8a82805f00bc00e897a805f02040178101137a26344e5939318510206080875b005e093c39b89bf137a263426a93930116539427389c72bde27141e0856f0b3e19048da89b9117a11a431e88c3279a4e92018c24f02022b82017c031005e1df44e3402f938214cc04089cb0dbe093c4df84cf0202263401789c109fe26e4c7c98fb08d201c442a96a5108a19242868987031a25b41fe83a481031de4018c24f137e04044c6802f079e270400e89df27e215bc4d5803123aa27143718081138e14cc5ed89bb00066342040c3cf021100c6080898d005e4fc41d2402f849e26fc4e0802f010200c4080898d0da2270442d9149239a16e44e594bf07460f044d5837b132d00c600e897b0202263412e825b1356627c4c383c125a900be4e0802f006216e48a48081a58226e2035c4a505a900c612789be805f093c4df802f139604044c686d10f5a04044c686d1003a133c12789ab0f26000c1f689bb130e265c018856f251a216c8e686cb074652fa018c101131a1b44bb9402f805e15bc63989ca805f00bc267855510b6473400e89ab12f653f44cb402f93960404c3d898c8047093c587401d8046073c00e81010656203a011c101004600c40178017068a02041e1806b05023cba040d2d3003901ae00b80232a6d00f60d8819280632634017c32b0039008e00e8777258a00743bb86e910922cbc043801707de1dc200ec08f007a270405f802f0ae2008c00e81b9137a4b048c2885f338a164a017c01d007a093c39b89f500d62634ad283c52b32565c61384eb01fa67b4c0c814e803b00f44e08023049e1cdc00e87a5011e02fc01889f913ea279c0358533131a1b44ad283c5277660842b7802f1cfa4e4c4ed981914c21944048831f0fc619dc02d80590c3e181c07e891f0be100c601e89c1011e02fc2b88469003a1e940118031131a01ac4f58a0d25825a94bbf91490c7e19244f085b90fc6261c1e781f6806300f404780bf00462fcc00e8081137a271cad283c5272660644e0857108d2133c960853310ae21548c2882d108a217ca1e850f0a1a164c2c8843d023a033425c89c310d618d42d7840f0cbe12342f48421006257da05fc023007a2fcc12789c116ee275c46689d91196273c0358533099e2634ad2856f2efe4c6403885771132606444f86b713a50076047803d138e0074273406f98020a9200ec03d00d626349c983c52cc6093cad2856f2776008c5f989c100de04f413b873f0e6e0dd427481632e7e007417e866710f60f3cad884f108c6360430c83bb10261e6c05f853313ce4cdc4f740bf9cbe23f4707408f807a021e08087cd131901be01e806f078a0b4a037c023007a01bc04389c1049e24944d589b931f645243bc9663117e11044e54087878601a2037c03d004601bc04782672fd6021c1ce97d5058e0a1a047c03d12da270412789c700d626343e688b680df0f141e1806e807b008c127808f0272072c0e7803d153202fc01e810f0046093c04781390412073c0e583a72cc60fec4b7403d821e008c127808f02721cdc0b083c315f65fac333803c821f008c127808f02721e943fc80230272073c51481ca817f0f0c3a88a2e811f02fc12780fd025604ec047810f0046069ea86898a825704ec047810f049e02fc1e280230e6e329ca93812b026203f487981d52f1e034c4688da882571e94bcf812b0ead04ee05f95a509d6023c05f813b0d460f1439b8a0105921f341f8413b811e043c05f95a50da21cdcc0c861f0276309c07e814faa4e329cad283c52b32565c27b936f0d3e5e3c33b9469081504ee9dd87690276053c011915c829f0f14b3183f0828b0e54205413b849e4eec1e2873701fa2344b5a86672f1d023e0878183017e0f14c10824f2b4a4eec011847f06164cbc13396d907fa053c0a98013079e06a40d39885063e023c392410f817e093c39b810f265e5b64b88803c821f093c0b080bf021e03dc0e783c5074d043e1278792817f005c03780bf002e0d140e7824f068e13c47a340bf802e0d140e780bf06d6005c127845d1e3a050454b40bf802e093c05f83470ade043c09d81b302890656332819483670f3c011824f068a073c1b5917508ba5c445248f1d1cf2118c05298ff0a0e4cda0a2c345039e0d3c797413b849e1de457d410f868a073c75a40bf802e01be1a281cf0641008e01180bf00de008c34d86a30d5e1cdc49e406f9852008c03782d281171cdc045406f8046005c1a281cf00de138412787370d921f0c30f86f30276301454b98ff300e0aec0b08f2f0786043c0b1413b86d60d140e78f1c821f0fdc86397f680df008c03780bf8202203a045c6c10dda187a037c06f010e008c0e783f3068a30c412787931d5d021e13385c680df093c39b816102be01f41e1934100de14b4b8a4073849e05842124023817e0f1404593bb0ef201cc39b8023003e298434f83bd0cce1ef404340bf878a022cb3193bb0ef201cc12783f7265e058408780bf099204ea087c0b9010d02fe1e2808b135a194407e8934811701cc3d293bb0ef20f1412787f9010f073c63883f31862281c76c8fff02d63cba039d3bb078a093c39b832b00e6022c05f8627227209a41328779010e0a5414888cf33b604a418786a9126a4d2cacb9810810f01cc9dd83c5010e2464087813b8ce2131c154820301fe018a087c073010e))) (q (ReplayFast.packedGroup 6 0x543427881af055e035cb18807700f21722011c0130c9e008a034c0130ef23d4a019c0310dee00bc0098209003a093c00181cf02c203dc28483488047093c39b8484802700c437b80730306056c011807109e200c437b80730306056c0118071010200cc009802f002e1b443aa801d02f21a3433586710a7214dc30a8df909ee01a437c823f12420cd46b18ad1337901a67a88b31202900ce01886f700e6060c0ad8023010201cc0348032810301c42b78013005e00741d1875106e227c40b48e172be613c47b34071805e01cc00b86d10026007439b947732d64fd4af9832d035e03d42c5402380621bdc039818302b600bc00b8023002600741278737027a01c4a3b89df2bde5494040833701d6234432886610cca0b0c891858b31f212f43c8909517490206127961080e300c437b80730306056c03881870ea200bc0398017002600c4127873709e20ccc0758f6720ae198c46840718ade04f401886f700e6060c0ad8023005e005c009808b010213c4075802d09ee023c1fe800d0c3205d406180871e823cdc7a3883500e212f4240853916ee2454aaf933916fe179c107408f805e01cc00b86d10eaa00c437b818302b6008c36a8013003a093c39b88d10c7e194c32886670cc219943ae80512596186445e827d14fe29b453a8a77305a295a045c01d2d4102060178073002e1b443aa8013049e1cdc6dc84f101d6383c2c78e09001a199446840738062008c36a8731005e0074127807308460d1407b81bf14fa02040b083c106161fb45bd8359010618f4234863f0ca630f45958aae81030074017807301ee06fc53e8023049e108c0a083450026274418187010ade1d441e0980516f62d4441480830c7a11a4b95843e80e7004c017801d01ee01cc75a89d10ade27c4514816f05f101ce009808100e6021e00e824f14f600bcb5092f116f1020607b8013005e00741278ba314fa06f4b5092f116f501ce127802f00263d4c39b85751e9a13c4075819528ca048a019c013003a1cdc9fa96a12dfe256a009c013004707840184013805e073c0118017002606e401886f7003a093c0198a6d169e15d40388b4d09aa2bf4039852f010e2d548da88bd117e1e142ca84b701022d2c04e82b9015e2a82040c02f049e073c00b8013169e15d40dc8080810f00c401781cf004600cc00b80130372093c5a7857500e22d3426a86f704fe201c040d3bf169101ce017824f039e005c0098b4f0aea06e4a4e93450c8201cc5a540718daa133c299807080e709fc5aa4033839e060c01886f702b5008e018802f039e005c0098023006600749ff814b0dee00bc00e98e516120eac5784033805e15d457940238062052c0114031806601cc01887791791004e009802e806301cc0198bc900e600c49f8801d0c9e53b48be80810116021c00183ed04760abc33780e305fe0184b12408b80e600c499194ed27e200749d78af50bbe12dc0438003049e2ea45e08b9d08b22e3a03bc01d000654340d7807717b9021e017824f02c204fc7744081806213c44ef4073b1c600c43be80870102174c2b784030066093c04780730a5e2eb45e28b93081a2e82039c03125a61df4043808100e60f041d18403006602fc04588830cea1cac329834d178a2d6c58d964b157102fe33c865303dd022e3be803106ce1cac2ef808711e21b4c1278081011e100c01984b7175a2f145c9830513410206376854511e101ce018808700e6022c07f808125a60f043be85d303aa02fc27882ae817f642cab2824f0e6e19a483181a6811700c404392d307821df41f8865305ee022c4418673066619fa045c0ff0061020600e808b01025b9a043c03125a60f043be805b00b2015c04398e3017e03344648e2721e60fc4c8540cd880600c496983c1010e638c3be8091017e00cc1279251019a0fc4329983d0cf2177c25b8b93175a2f141828b1b31721b9441b40cd80b610d4182901a8123015c02d83cf012102fe39b832710a502461fa865311925ee2043d61f00e7093c017803125a60f040b081cf006611144f4403380621d6c04392d3078200cc1f992d3078230c4039408f81fe022e3be91b90ba6238444184f10e5502063be80ff2372232449492488067021c201824f00662e9c01892d307822d3c3ad8081005e0884587981322b500ce018808725a60f042e9856f0efa00bc045817f027200cc2dc8b49169a452495f408b8062021c96983c10efa1d6c040802f003a125451186530116465c5a4408b880600bc1c18b150c82156458440879766093c5d4875b00620204017808707460eac5ab808b039e03dc0df808f079e16e48a489b31701023eb4d82371e5d022e018802f0102021c1d58b5707fa2ad432483a31766093c5d4857501164df47a4813d2f462e7441e8b17299645cc5e0408b805e00c4040808707562d5c1fe8ab51766093c5d485750121021e5d9824f175200bc2ba80310102022c4f881bf01ee021c5ab83c107fa2ad40478091879e22248388b80811f3ffc1ef8b16811700bc0438b5700270f0400940879766093c5d4802f07062c5a018c031060e00ba018c03102020b8cb0f8ae8806300bc00b8345039e093c080803115d24b4c1d182bb02250206040801d02022972040c01d0102007453e801d049e29ec00e808715060074b0f8a86810302049f84087805e0074536838314c5) (q (ReplayFast.packedGroup 6 0x414474f87690b4a45d4ad98ee085130fac9978016850f06fc23342718c7a0b9203bc0770de22e5a0f5d7a921865fe2080c271259e0e8203bc1010de21ba45ce828714f21ad4351807715565cf41d18bfd11621ed4457882d27da04f44de8b77235605f45c3828b01ed01de08086f1050e29e431d86e9173a1ad43778b9b161a1a4c12d807707462ff445787d710ee22d4b3e85df173216ec0f5828916ee020c4de40778de20a1c08082950de22c343778b9b04320aac1438a7902021a8c3b4839929960a4407b964900fe01dc5ca887f170d0a461ee82911f090a5653c901705230edc4de428782021bc43748b9d0dde2e6c58686a30d26099c1438aab04320a449a087690f8e3e82148c3a3077e2b7c4de997b0b0222b4432842717310a1e1f491e70f4a2dba080c6f10201089e32992a9119e0ada0bcc5812815013610c8645009903b639480070e45038675093592099037e5b3932e81b354ac27884f301b2038424180ed2a56038427882df01be2ddc38d961f02f22dec5c299d92c8a4af45ba81db16f103b6a95805b02621534278952b01b2038427984f501be0a1c1138e0501da1cec0de8d7481db26744b98955202e377c4be8a6f075e03b2143d52b01be0384aec4283ab9e06f2140c62d054605ea139c185202d09c6136933084df08844d541118356044211cc997137626fc4e586e108da1d92003c0070e1208e212fc17b017e1862128c4c712e1093e6408ed284730ca432c4013802608e2122c013091108fe00984168477004c3a6403f802600fa11bc01332c508860098c3e8423004c64c420f802616a2104c013159907de00982b083cf004c12f41e18026123a0ecc0131595075e00988aa83a7004c8a341d18026670a0e5c0131e3d06f6009972e8373004cc9c41b3802664a20d6c0132415069e0098a4e832f004ca9641958026619a0c9c01324a5061e00991f0830b004c3bf417f80262ef20bdc013079505e60098b8282e3004c49f416d80262c620b1c013156d056e0098bee829f004c5f4414b80262fda09fc013130904ee00989a6826f004c4e4412b80263032090c0131785046e0098a0e8227004c60b410f80262d1a084c013172104060098b9e81db004c54740078e1203b40038101070a1962080c0ed000e56e443c40ed80260f2400340cf9b7236640c28daa8127031c908402980260f2200dcc8702b900462828010800f435c410873b0e12006c38a800680370dcc076871d0052194c067802100360d54049401b821e033c01481010212598c32980ed0eda524c16c8211048e5ffc00d410f819e008401486530aa20dcc076877b0e761c2438f83f32e06043c26882bf05ea542415e888d248e49fca6787410ac20872087c0290ca603b438e86768037004c3bd87090e2a1c7c42581e92bba04dc00d8740819f1c2418a86588053004c0808c990aa203b43bd873b0e121c5438f871d0dee0fc41fa8ff920023fec22481091f52033c11f8029062a278c4258a331d1600dc09086770ca219342de91e11f0a3fdc2e18933103500a68008ff90aa20dcc0148021021e044c328864d016a4d942188e4d1f0a07647fb84932865044e3b6809308320844443410f98ae0a82084c55106e62422080c37301da1c74ced8251021204041328aea8213004c076871d33b64b74096811b0aa21344317862519321dec39d87090e2a1c7c07c84e513c604241f883f5316a27947fc8ffb1d963c8c13b82910b1e54ec6f741098c5e0afc16089e5035a28f46188ff914e63fea080c25106e61cec18a89e309c624ec015826f05fd03b63bd873b0e121c5438f86650202189c1b980ed0212043c089815102aa52243a0961b107d044e26b81010ad9043e332810102121cec313815704e609c40e84109802619940808109193218a4ce141098ef6042461883f31ffd0426009871f01da1dec0e987410ade1c54384873b1466199408086270ce20d3431487cb04e609c404699e707ee6724a3597c503b200ac27189e306020e5c4f28a15143628449a38a1c81db1cec33281010c4e1c2438a8c2503ce03b4497839a81db03b418a4101820211c41b984ca82031c54384805f0e76282205cc88b017213742b440cd830631ba061c40909ca05ea05fc013302d02760098bb4802b004c5e34011802200543d5408f811e31dc0b88c22811f05b4047409580260f32047c177183d022ea0493dd14c9021e99796d9077e067405e408188660aa203bc0131a0e2fec2b989ec80e7004c1be407180262d341d78b9e80671bacb0284070e4900c6b6c856f005e00c41859763039e1964375873d0f8603dc04a803301ee59e403481bf16f62e5c5888a7d27162b12034c9bd139627044dd89c50b6626e2019c0132db20c2c017856f00625d8c0e7940d01ee09b4b8e86f727160aac67b80fd1cf20b441268efb03ae07a41b08331025d00c618586590dd61b4c39e87c32db200c41fb8878806304e4b3c82cf006200cc5d08b8517262ae458d8bc50972119432584968067004c0198b91173e2e0c2d98bc280672ccc5604031887629e2017c0130b0d008e0e795d0803b33dc07b401380261de40cb80310dee00bc009877900464fc400e917d0c360dfc00b81cf06d616d42358a968047004c3278779086e004c01886f7005e547c3499773006653b4104877900d206fc07b94810046) (ReplayFast.packedGroup 6 0x28c44dd409d807e04dc045896d135626fc3c989c131f2553c1d6914912f622c417a93330332026e4e183a32f5a088201fc08b130e00fc4e089bf12da26ac1eb81370e86265a01fc08b12da1ce427f81cf0136027403b82df016e0fbc01f409d938225b43bd89c709ae26e44d58987026e46dc9b889bb114e513c85697d1132d026e4d58987011627044b683d701361dec4e3853307de407a04dc9c100ee4a7c4e3408b81160b9c09b89ab0e6a26ec4cb89b90c721194a409323130e2714130864b277a167c8ce408b826e27043bd89c7011626ec51889b8811727043bd89c70a661b6409b86b5135607c414580030612261c4dc94410afa18e49b88221136e0c642ef89bf2712078c12240778dd2022a01ac08b0ef626ac1d28137013600d404e8c9d1352268c28a807716265f844c6409d81161dec09b809b006a27044d581072f8e429c4c688b92fc21e0c4e19153137100d61d289c1135602fc01a809d0afa25ec12e837b239a230485389d8813b182c4e5409b81161dec04d89870be648ec06182630b4202744fe849f0f4651cc068409d820e48ec045877b0136261c2f980c30b42114407d8137074a26ac03b898d013a043c44880dd00c6238409a8694821f1b442d084510ca61e8c4678405056e10bc1988c36820f022c3bd89ca81a300bc6b740c381161dec060c9cb017e26ac4cb87c912f5027617a82630542080c36896630be648ec2d0845101ba23846298062813704dc04d82770dee26ac4cb809d0752065432486e122ce230406082130432491c4e2409d8d96473445988c122ce27640cb93dc81370e944d580bf013602744d48bd512f1027636591cd1182459c4e5409b823604fc09d86492f7d022e039961f04ee26ac045898704c21bdc61c8137132e272c37091670c925f1c45e88c10fbe03048c882191389022e6be865300e60bd495487a304c6089c25b88cf2cc600a447681fd01863214bfd980f01321c841e7961f0471020e18b826e80ef4cec45c83a92876470c844404d802a4eb2020c25b06da1f7201fc47b03f10056378801511be060c00a86f10d461a4c0e7803f0082262408c917500ae007c9f680b11495010600a803f00ee2c440838183039e270474a8e7907ba063c5578e1d0f4a2dbc6cc8a7d01062dea01fc077002a2c4408386ef1762060c0e7803f0de21da41f48aaf04325434c328abf1cfe434c74d403f8dd200545d98077007e02749578b7a807f00543778bb1007e060c00a80770de21a8439c80410cb62e8c5888471289e041c4e0815922ea2dec3c68c1114fa074c04188c51b25010600a8b11007e005403b86d3020e2e2c026841d155e144432e83e904da211c3dc849c807f005437888de802b01dc37780150082022c04d80d112da268cb24807f007e267c206899a81a3010404580d12c9262dc017904c81a30054020808b01a1026e0c180d08117005404d8a6300ee1ba43788533134a043c1db85810116229c45891850f0a1ed40898b392c92289c8ee83230dd2043c1db86a1289e04f40be8b1e822714cc087858105e2553c593814103e2289a04dc01500ee1ba404d8533162d026e00a8041013603464cb81cf26be289204dc0770dde1ba4b24807f051200fc4cf899b1346126c4d24041802a01dc377852f01360104b24807f051200fc4cf899b081a268a020c6a301361ba437882df24c2010456a82670a5e005403b93670c9e18a40688769265e0e8451289970b0206fc7a68f1d0ac2214460240d1a2fa0fa455f8a248137005453186e900ee010404d8a25162e265c2c081a32815026e00a80410a5e01dc377964900fe669458a8b0f081a2c2a020c16d002b005439780770dde1ba437880410a66034404d81132c920fac03f932f06d6085c4c681471fce27cc4ed845330f1044e04d8077008214cc08980148137034403b80410a661bc414481cf013603da068c077008214cc00a86e90de21d6c095858101a259241f5807f15de00bc826802f15aa0b7c9309655132a66bc7f58f15067a3a82095c077008214cc00a86ef0de2044cb24807f334a00bc826845306a240f2089c6f112da0a449b389b90afa13c4a7740d18a66073c068809b837e0d02020c12b0226026c2b7801500ee1ba4541940b114e4614020964900fe2ea4b878b8e808304ac08980150dd22a0c1db863b008201dc37881cf14860a1c0df83d31ea62ea43b48878825701dc37486f10d46099c4e38289039e290c14381bf1ea61da41d0409b8082005403b86e90226026c5d492ad1701026e03b86f10d4259242b3809b039e0a1a089c6e9138d010600a86e90d6a271c03b86f10eb604ac08981cf0081044e00a86e9029616043b4811300ee1bbc378869300fe40840c0950d1d42038419e8ad51fd504ae0a587690ece04ac08986f10e72234c4ad814f2a1a06da0a7c1cf32d5052e08986e90de245f41f581cf1dfe319c825412b802a1ad437486bd15d21aec9368bba82271a84349802f2c92073c089882110f224b43ad846b01a1044e00a86b50dd200bcb2481cf00ee1bc43ad89c700830a1c068401580ee1bbc37486f1052a1da400a964900fe0104299802f037a413422981cb2079010603f964900ee1bbc37481130256052c951814e802b073c0c98f2f002a14cc7a38ad526ce010214ad17d07d6073c0c98f5285231bc4349896d020e)))) (q (q (ReplayFast.packedGroup 6 0xd7c00580cd15b209544b6400ba7160d7cc58964125ca03dc004800b25220e0454d400b81ee015c02d8615000a3a546fe8f2f203a3ecc08e802d02ea09f4ceb800b1fb208f40098083003d004e0e48a190026153200fc6f7322a1124225901f0e364092005c0c1283d00267488fff031a3caa002c0250042007c16681a5035600e400480052a1a5cd400598a30a3e148480f8d6704660172005c039059a00ec0d2802103560024002950d2e6a1b446a8901b207603d4196805c800b005c0048021059a06ac00581a5007603a40208d511dba406c81d80052c9e21741ba80f280830b3401080390556060c023800b0082012400b82e904ee542c004801f31463dc413d83128013010401c800b0556060c02280470092002400b81c30f7e1f9c1764009804200e4054852f059a03a4a86805f0082002c15581a503060114023804b00920c5c03b808500120ba475c816b1ed1021603b82cd2a1a008401c80a90a5e03a402f82c504ee4fd46b14077859a543418b80770a42147c01c97350356002c0d282331a6a026c64a4077804200e4054852f059a03a4a86805f00820aac0228047009600ec7b7800904f609dc089405fa18e077437996bb05350176087890b12020f544a2404180420b340d58039058a002c0d2803b1f763ecc75f80a72a19002e166819f00763cec0108039058a3c2c05182ab00160114025804900ba091c0968c4f089e3d4479b82ed0fca206402086f706de104c2d582dc8083011402482ed0fca20740258077008217aa02ec2cd033e007c01d8f3b31463d1c0108039058a3c2c15581ab034a011402580491e3a021402f805d0186434487585c11ea21be40a14085859a067c00f803b1e76628c7a3802100720b140518045009601240424077808a012403b40859e160aac042821f0492090c87b8f511dde3cdc37c807785da1fac03b40859e16433c2278f511e6e1be417687e5103a17ac03b80418b82431c7774039810a007c9a582cd0356069401088330fd200e4020809880730084a378085003e4d2c16681ab033e06940c180470076406c76c8d351bfa3db4c5180391f6609eca9d8c611431026601d8edd2036381c0b4800506ea03ea042c2cd003e00840cf803b1e7606ac7978041835623bcbaa89010fd20f7c4a24039aaca0212010c01f059a02ac010819f27f5008601c8efb004200e4166801f0156026475d92a50082222a04cc1a5259d010601c8efb003e02ac9a58dcf02d20b3401d8f950a363e6427f8f970b1e01040c180ae808300e477d801f01564d2c6e78169027a0b3404c80b932ea00e4672804711de05c448d814d124e192c2368040804300e400f80ab2696373c01d8f95059a01140238183034a06ac75d8f8f02d200840e183750f7647fc07d87e910fa43dc7cb853b1f2502be022804b0f3902ae166950d00720b3401281ab1f1e067c77d81a51d7600ec7ca80a78a425cd404dc901128a0f544858517002e0012010c1690009007e01c801f01560374010809b1d7602bc05340ab8072007c16680ab01a63bea055c039003e041c7c580ab1f1e00ec7ca84a70952026c75d802103120434002811101f607c41e888ee8223235c1e888d8821b33a40b4812b1b9d041e01c801f01563e3c04d8ebb059a0ddc0698efb02d60012055c2cd035600841f7401f859a02ac168801e8157009405780ab0e721fa432d94cb21865ea439086768157008401280af059a067c0c18491007603ec80d8f2f0946407405594630986407a055c42d2a19029e4858927029203da010c021015e00969c582cc80430b340558107003f06ac01280b10042007c239822b014e0462012c05900ae088c0128110820f02ac08683870e7a00e401d87171f2902ae086873d06ea026c16680390076620406981071f1e3e5475d8efb01560012083c09b3102041cc788225094612a433b40ab894e128c254812b023603a49c58169015624d409c83650b1e3b7a095c29727e9046e25184a9335e383c70480e92716163c05589350271041e04d8375059a00ec76e901b01a63cec002811b265e5522069c0d3033e041a002c045008e06243d78004823705a4089d3f51c0d043e16896d4821b026c06e82cd124e05c4086810f035602bc03f937d280623bc480894511f223941ef83b31ffd043e46e8303118d043611a82cc820f4d3400f80b08137037416681a5013503c603a80f1034a541c49a917481bb0b3423880dc81f723ac07d88ff07b2241a07dc8eb07be0f4448840dd8a7e6582068c01507d65db2063c26d19a61cf440b40c3821a06c2034c0690c0e6772060c0071146059a000c0c704fa00b4000409d8b020ebc305409b80ea45da049c17b0e4a0252000c78b01261f14000408b802a0e24bb6403f807e26f203bc4470bd901a69c486cf295617f420a8269120500fe01f89ab026e272c034898700ee4e144bd407780d2261c4d58137007e272c36f8b4511724214906898d0f0622ec43580772666270c9c485df1382026c90e808a813704dc35a808bafc2271a03bd69f026d01a601f80c105ea270401f8069137e272c09b89ab31f24e3c30486bb013501a601f84ff1382030413180c313fa271c03486eb006900fe4e0809d007e022c03b89c7018601ca045c08b12da027401f813713561dec4e386b5018625ec8e48996818704dc13189b913fa) (q (ReplayFast.packedGroup 6 0x70410480bf26c5011e02280150035011632787750e72135c02286cd0c3e1b0c327804700362204186830f0b920b5c03882752e620d2a038c04509ae1ce432786c3008e006c44085c90d9a187c03d8800808f135c366861f0e4a013411783110722251c23b8626808b011c32787752c3e006cb24806f009a069c1b5804503a23f52023c4d7110215b403c80830e72135c368861f061e2204392864f257a13c4023898f0e721b4430f830d0c9e1dd48788233061e220439284af2b52021402c94670031011e26b87250e72193c44086d10c3e0c3c04187751d664af42788cdf007e466c2b783cf2c3e08cc09e8077061a021c0c1880d035212bc20580850836172412c808b0ce219b430c84b12de607dc0388533008d022e392803f04660064b1e861903ee01c4299858c810f193c4c74085a336193c39c825f13fe1ef44c79731339d011e023817f16a61ad49534047808e048408486430c01011e35b92a715fa2d54432804681071ce426b86d1182501e60e7819d2ed901de26b888109ee4af2037d38b00de03dc0e7802f037a1f3a037d9612716073c03b806f08e2188c39d80f7007a33dc3d299490ffa01e40f3808327da0614cec84d70e21020e317801b0e0605ea03cc24f10424ed405f407788d603da037c471250a50a407b81cd16d9017602e8389039e00ec02fd38b01ee0146028999880bb4e2c026805d0e0e1c4c25a405d809a073c3bd80f70dee099c39e827700ba1d04166802f000e05642b08831024627fc065806f0c9a199cabf8c591aba294c1bc96650482113418e926e80bb2164026403b87120e341df804d04ce1cf404687a500ba188c02f80b72c824b3c02c876d054627f401d405f85ea0adcc07876d21e9015e03c84a12c61013602b805f002e073c02b805f003f0dac022801701ee3c740c9801f037e0ed47ea804d1fb2069caa4812e809b2c441ee83e1155e0134c7f405f80ae099c02f89fd008a0dac01781bd1fd5017e02f807701a2061203bc05700db0dac0228ff280bf073c07b805706d6011439e8ff31e3a0614327804d00be1ff49ce898680bf26ec0df8b8a80bb099c39e89fb0f46040202bc057077e017499481bb0309017602b8267077e3d2417a805d07d6061202ec267077e3d2401083f680af015c06f8795077e18c402bc3bf01790146ac899b6809718b400c404987120032014c6ed0a8a48b4362806d00524c0c22a85fb1c2900a637685450f8648b4362806d2fae4764b23924721ed006e02481cf0035002e07b800b01d64f5200dc05103b200a4024804b01ee5524075801a809700a4025804901ee0844aa4824e80a300d44d5898d026e0ea4014836b008a3f52025c049039d00d601a803e8093005c40789ab007e012cb9a89870092265a025c017026e26ac40789cb2f8e265a024c1371ec218e44dc40358dda00d2023c0ad1691011602499230216083c02580450b8a174495b84b911621e142cc40458216060c0e7820f00a2017402284d7289e015c081808b005101160c181cf021601446028d4b008a011c0b0405d821606fc0c181cf041e160402e802f1e99017626a818300a2083c025944f08e204f42e892b711621ed402b817d1a72193c39c87a30c5261ba02bc1d90f1a107a028c39f152e648c0858185039e4bba025c6b516c901261cf8a96808f2a5c08580153246073cbb681030712352a022c20f014a01145748ad3073e2a5c08585730a664b5cc914045841e0ed4c914041955e0104a1681630e7a261c00b858106160124453906703160f3c0228a57076e011c3e18aaa80932abc0b189870b02005c0bc933314ae49b45584047808250b455c81630c122cf4556400f8ae6003a020c04101a22ae2020c0470eb60f3c59e8185008200bc82a4047808e261c0b1875b156a295c35a89530fc2062a023c75b130e005c0c28086808b4cbc5f14041930e2ab42bd8162807759d410640398e760a1201bc4d903fd009614c962a804300544ba401d8e32007200fc80f1c15007638683fe803308cccf64013835e0072005cf2b1caa063c7ff4009801206c432793512a19002606680f6800b1ba4378948e80031e941d1800118fa00249c580050366033c0ba8f7a800b2084017400180120e8c3d2807501d61bf40ae85610abe0004c5880b309ee09b4205801907321504006823a800301d4075815d001231f41d187a5000a002c11d969b0001002e03a80eb0dfa15840ae91b3112e5902002c00900ea03ac0ae80050162015c86d84f9041600541fb400598fa1e942a08d85074601d4075815d2fd60e4c00486fd0abe13c4002803727160aac02682d103c208ec0e986d1041606fc7b38051030a1bdc60a87110dd620c49218f43063a4852004cc7d07461e946d0993d038e01d407580190056057451585412fd60024005885d022a1da40c2400b8b16074a004cc7d07461e946d0807501d6057c94292bc800b31f49c587a51b3205d473c400180021cf439c8d3521c2000469a87390e7a31e2000c35f00166254a83805900ae035c06a97eb01ee033496780130002137c111821b0012599c6fe8fb304fa298a000c013019a01d4bf59507000a0da47a486250c5e03c4255833500120c5c0668d6301d6295c543802b126a0f8c1ae840114f237f47978fb3203a3a547b69019020a05d411884430001004e00a95aa8017) (ReplayFast.packedGroup 6 0x614ca5827280af005c368832d10da061482a401180da234c00b81392a1a03640db801100e2309c033805701a206140354057984e0cdc09890f302f6082402b82a307e21da41348265063e08ca008c8d3027201b400b8183002201c68088e1302de3b92008c0d92a1a04c4879833706663d6c61381d506b651e405d8e131d42411c8268e611ee600b413d834300221e6481e8089334640da036d5cf035901ae827806b184e4122035c58920a901a60478c3a80c303f412640598e522a34b89405782f6549c653813121e601563ab923f213e258a029d6790495013e6c484af00de000c0b0404783ca3d9a022cbff017d00feb8b82088077286412f87a307e900d65ff825e80472d840ad8b23013a2fc2010cf0b1e3a36e473c8eef067a09ec531400f826e00d40e78021001e008c037813d138203dcc9d802f1e9a07d44de88630dbe12fa011c03501ee008c1d1800f007e073c01d878d137601bc02e80bd100a46944c3403b806a003c01f8021004626f436f84bf11721e0c0e783a30e7a1d6c20f830b017a061408a874109ee15bc43a831a804700d40078021004601144539067007501164e098cd1371008e007803500422704011863b008e12fc45d88b9108a1e0c3a298cd0d661a0435a8b7713ae48ec2f986eb0836380c076403b8b4e12fa011c03501ee003c01f897b00de017480b83890076008a01ac045006a011431d804f0d6a271a027c9c10042013c007803f008a1d6c0c2806d06160a349c789bf2ec6261c32494e707462472027c00f1379011600789bd00422704007803f0eb60114027993b137e18241d1841f1d7a0d8c97e89b8809f003c01f815721d20114010875b12f626ec94988b90f06422c4c6830b2e2e196437582ce808b270401086df001e00fc3ad804530562fd41b1898d0ec21af445c8783256e26e2022c00f007e099c01089c10e7a01144dd89fb2d52118c0de89870c925a944df40458042076c4df4035801e00fc026897a801f003c4df89c109ba008402289c7006a1bb436285450e4a03b44cb898d137217cc35e86390afa514c4e2915f130e07b413c4045801e26fc4e080210eb61bdc35a818500da139caaf89c5137249741e7880904f1003e010875b008a013c4e08573001e1bdc36a86b5009a061483d897b00da04f431d81c53065003e022873d0042265c4e387c30622014c370800e80a744a44dc400f9382011402780210eb6003cc0f8363018e26ea027c0212cde011c25f8863027a01ba023c0210dc2265a022c021006a6632010c9b9004200d44e389cb000626fc0de801b0da200fc4d589c10c7211a49b888af114e20e48c291bf01ee5cd44c38261181e13544e2827f0bba26ec20d864b0429008602289cb008e271400189bf138226e402789bd31f64a8c8a489bb116201fc9b8802112f6271c138877b1659013e4e5801506ea627c02a4047808a557c4e5800313722704c7d914911624dc4b0f89c6808b272cb0f89cb000606f40268095005e074480840058e76162c002948c8087405c05e81d0806f098c11382f525522df403587d107e63214026400593ba189a001c64f008a1ba400a86f10dde000c3b4803707da0b9c00d81390086001416f94852caa2bd482582ff09de1b3cab386728087011400a801b01fe0114378803700061da417383ed09ae010c2b68047056a43cc57a4047855e015ccb8404389ae000c0228769006e1bc409c8043002a006c17383ed0dde1ba439c856102aa06740a882af2c7a13dc027804712565a7409382a30371013e349866f2b0a19a484c80e7295e0a3c0dc40478c9e011c22f8674808f006c21a88952d0a01ca021c567033a3bfa01bc04500061bc400a84d70c9e1ce401b8117008601dc2b3404387de03dc00d806f039e15843d181b9017e5b7407e93d4806f011400a800b81fe006a001c003008a1bc4023806f0012329ca93950d01fe6302001c045002a1bbc327873900e215840218003039e002c05f85010f7a01e2001c0450de2543402286a30dd2005437886ef008e01c42b080370086013c0a8815522fa06d43d284af0dde005437486a30c9e1ce407f84f109ee17240298bd9025202044d8806100b219dc00184ca80a7039c0ef886710fa097c33b82032a2d013e0c1864f290a336c65386972f3e549cba08c270c0e2f6425880ff09ee5664863843500c601a47ba80bb017e3ffc748858d200a0ab472a92392015010e01b807122fa158402286ef0de20054374864f0e7217d44b3950d0086329ca938607184e19da021c0710ac21ce4327917d008a00542fa82930dde140435182970fb61ef403c880d095e1bc426b81b5009e3cbc27884f7028a010a027c1830e72193c8be85f505260a5c3ed822b09e213dc0c3840b2b2621f424881f1009e0cfc029833b09863e6203cc0150de21bbc07b92c72dda073c5268050806f01c42b08045002a172452c80710ac2172439c864f0f7a011c02286ef0de2005437486a30d26054416b817b000601e410282010056025ca43803680f304a42dd4071808e011437780150dd21a8c349864f2d1601c403b880d2e9a080431785bb03d204a42ff8229038205ea03bc0eb131d01c6b458047008a1a4c03880fd26261bc400a84192a8e329c2c581391e0501c602286f12a1a477c00a803f008e1ba4327948505be446407e898f2eae))) (q (ReplayFast.packedGroup 6 0xc2c39e87c30e81000e3688007000a1cf400480f70002000c00a9675227603e401781ad005601d4bb68eb320e5001e0048965000e002409880050f82073c0ab80d1002243cc0c2829d1f9601040d682b2802300140e7800b8012055c0174007801204c400288a106161cf43e181cf0336329ca9390f3184e14aca3c8041055a08a42f98032800b0024002979f00120014b08873b2b76004400e801b027a4464b1e87a52d42036cbfe97e1004615943d184f107ea0fc450c81d717162dec5d78aaf12ba2d42002c0090016006426b801d00361b4400380052bf6259434b8c272a4e43cc0ea8013004217cc37580ec804300440108183152a0244114926880472204cec87053361001e00c80090046135c008802102aa1cec00e801b09e21524439968b257a0c344a686230d561c1cb1240058032002400584d70e760044010801d00361b4400281390dda14a442c888101da001c0d288830cda0392002c019001203ac26b80110042007400d80270c5e188c9838475110200144398eff0b161c1441182012a8d009e00c873b0022009c00e800901d6002c00c84d70aca13dc43a8023002200840aa873b0036001c0f78891041202fc014888309961cac22890c910ce09ac33488f68053006c008800703de224405f82090ca6002400c80eb09ae1cec00e85290da2469c2b284f710ea008c010815500b6035c071843510ce09ac25982db0e56318c47b4007801203ac005801909ae159427b8023002200840aa873b003a006c36880070cd627fc394937b0dd600a4265843501ae219ca1a990a8053006c22899cd10ce24ec135817b339d008e00c873b00160044010801d00361b44238949b123213c40ea8883007203b406286a30dd6009c26382510046018c0bd8209066e0bec3ed8256804f00d401d402380361b4400c800900220084005949b09e200742388919110603b435180392bae075427b849102aa1cec0c184c704a2018c39580592e2620c411681fb07ce27fc101880d017e09d442183f90f521afc4ea8faf0556239c6fb82eb0f3e02847274019835a008c00480eb02ca01f403d801913fe12cc017800b003a54a4aeb8c27002200844c583f1008a082480840198046309c00d869d0d4e35f43388019009602fc6528c2f02ee00bc6944019866e0062011c00901d6059403a807d285e00c4017801d00361b44011869d0d4e009c2a2930326f6116c29140278022008403380c4804700c400480eb02ca01f401781ad00ea01ec032800b002200840c1801d00361b4401b95d7018a384c7f590471d42398401680c9023e009c3758181315a40f4011809f01c21e84385898320a5009e00d86d1003a0024075816500fa01ec018802f035a009c4aa894b0051009e0138726806f1bb49338545004d00c600480eb02ca00bc0d6807b2b724324014c2a7017e4042010c1cf00010076008801d0262006c6539527030a309c879805500e5007600d8009002206140278073008e58f444881ee8023193c0018739090a0022000c00107e6000400480eb27aa017a000c01d00220614004805d2e3e03dc075938b0052014403a87a50002057c003803109e2158401b808d037e186450c8095066e008201bc0092e3e0b2cb204031801203ac07b938b003a014403a815f00220614014805d2e3e64f439986571456025436880310e0e12d2018c58b250a25fa014c0f70e020642013c0cb0e5100769c5800901d65c441c983890022061402e971f01ee0074b6e81d103a6012408a81f30b15007600483892e3e1e940009363001203acb88971f03e50046004971f003a0044004801d0712010a00ec0f727160bca008c03707ed0026037801d002e009c19480110da200242759727005d002600886a1002e009c1948335066604cc004961f0dda00c4384950d005200f41f8802f2136014a004c69d2b0a509c094803f18a20034040823f0e9e1da4004403fb3b208da013c01109e2005c00e80570006200403486a10ada018427b86230b7e009c0c2803f055e011ccd886730856013c1298607009a5a9c02d82fe807f15b423b862f289e005c40094510e9e0cdc01f81e92c6207ac0d7842b2a19009e02b80690d4215b423b8623002e03fca27880100061cec00e801109e21b4418b86f7184a1bac018950d20ba00a40d7803d1062009c10e8883016a67641688891007e132c7ba80bf09321a344908439109e14f2034c01700ae200400886d109d65c9a02bc02f002100a60d7803d01460fc200ec011005e04c48798c27002e0044001996106a666c4cec87050309004e39d8007003a19ea008c0112b2e00a4a8688d3002500a602b8029030a415407781bc80531bb403780170da2004403484d50a8a03fc981860d14021d2cb8986050c0650c4014406980de2d7400b86d1066e51ac2a28dc12605015e008806f22ba65b403780170da20cb44ac401180de0a0c00880171b420ccc469806900ae00a60d7950d01d200a202bc017065a1b440d7950d20aa25640c2403f807e005a00cc73d05010046036813111a6005c879801109aa00643768057066e024c119862d0545015e00b84d50dda1c94368804b017e34a460980568097012c15240578306176c0b981a110b10066098952709aa43cc00b81832e82015c269806b0e72193ccc286f12e6a4d4400c8a01293e068405f868a80d7) (q (ReplayFast.packedGroup 3 0xbc002800902ae06f482a400b8006002c0068671002204e400286d1096a00240028157000e00bc2c54011824a0012006c00506161cf43e18003000a04e40058725000e0034335871b09d6162a006c00b001a5c0400280110006002c00699db1e926764392800902a60c2c368831f00261ca43e5838a802700140058206801b001436884b5000a003436880092b721ca2005c007000a000c068800902a61b4439e86a10dda1c14383813900161d041c784fd004a162ccea897e8017001400580028023001c002800301a200240ab830b0e7a0e2408a80110dda00bc3a04011800a1c942758003000a00241c4800701a2) (ReplayFast.packedGroup 1 0x78001000e000c00f80048003001c00180172c3e0002001c003000a0344005818500120012005c003000a002c004c00902ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40293 : (runProg 6 (evenMask 217) (s40293,get4 s40293 0) p40293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h91 h96 h102 h106 h111 h112 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s40293 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,Z7739,(R u1 Z4 1)⟩,⟨Z899,(R (R Z4887 u78 78) u112 112),Z899,Z899⟩,⟨(R u65 Z1689 65),(R Z5800 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2706,(R (R Z6860 u47 47) u111 111),Z2706,Z2706⟩⟩,⟨⟨Z228,Z3800,Z228,Z228⟩,⟨Z1097,(R (R Z5122 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1937,Z6254,Z1937,Z1937⟩,⟨(R u57 Z2917 57),(R (R Z7235 u47 47) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1235,(R Z5422 u91 91),Z1235,Z1235⟩,⟨Z2191,(R Z6490 u64 64),Z2191,Z2191⟩,⟨Z3076,Z7423,Z3076,Z3076⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z4761 u78 78) u112 112),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1472,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1472,Z1472⟩,⟨Z2364,Z6716,Z2364,Z2364⟩,⟨Z3323,Z7586,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R (R Z7791 u47 47) u111 111),(R u65 Z29 65)⟩,⟨Z956,(R (R Z4939 u32 32) u96 96),Z956,Z956⟩,⟨Z1788,Z5970,Z1788,Z1788⟩,⟨(R u117 Z2743 117),(R (R Z6929 u47 47) u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z304,Z3862,Z304,Z304⟩,⟨(R Z1124 u118 118),(R (R Z5222 u32 32) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2007,Z6306,Z2007,Z2007⟩,⟨(R u121 Z2937 121),(R (R Z7287 u47 47) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4435 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1311 u10 10),(R (R Z5453 u91 91) u102 102),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2235,Z6542,Z2235,Z2235⟩,⟨Z3098,(R Z7443 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z737,(R (R (R Z4806 u78 78) u91 91) u112 112),Z737,Z737⟩,⟨Z1499,(R (R Z5624 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6769,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R (R (R Z7631 u47 47) u64 64) u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3692,(R (R Z7834 u47 47) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4986 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),(R (R Z6020 u47 47) u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),Z6977,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1158,Z5263,Z1158,Z1158⟩,⟨(R Z2053 u56 56),Z6362,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2973 121),Z7343,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z603,(R (R Z4464 u32 32) u96 96),Z603,Z603⟩,⟨Z1353,(R (R Z5492 u91 91) u112 112),Z1353,Z1353⟩,⟨(R Z2268 u42 42),Z6614,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3176,(R (R Z7476 u47 47) u111 111),Z3176,Z3176⟩⟩,⟨⟨Z771,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z771,Z771⟩,⟨Z1533,(R (R Z5644 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2613,(R (R Z6803 u47 47) u111 111),Z2613,Z2613⟩,⟨Z3475,Z7676,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3759,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1038 53),(R Z5081 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z6174,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2890 120),(R (R Z7031 u47 47) u111 111),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4080,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1181,(R (R Z5344 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z6430,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),(R (R Z7389 u47 47) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4656 u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1419 u32 32),Z5533,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2330,(R Z6670 u64 64),Z2330,Z2330⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7511 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4856 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1572,(R (R Z5688 u102 102) u112 112),Z1572,Z1572⟩,⟨Z2668,Z6829,Z2668,Z2668⟩,⟨Z3543,Z7719,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,Z7750,(R u1 Z10 1)⟩,⟨(R Z911 u66 66),(R Z4896 u78 78),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u65 Z1703 65),Z5825,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),(R (R Z6871 u47 47) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z3809,Z251,Z251⟩,⟨Z1101,(R Z5130 u102 102),Z1101,Z1101⟩,⟨Z1946,Z6266,Z1946,Z1946⟩,⟨(R u57 Z2922 57),(R Z7247 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z514,(R (R Z4369 u32 32) u96 96),Z514,Z514⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,Z6510,Z2204,Z2204⟩,⟨Z3085,Z7429,Z3085,Z3085⟩⟩,⟨⟨Z708,(R Z4773 u78 78),Z708,Z708⟩,⟨Z1476,(R (R Z5600 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2465,Z6722,Z2465,Z2465⟩,⟨Z3341,Z7593,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,Z7803,(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R (R Z4959 u91 91) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1803,Z5982,Z1803,Z1803⟩,⟨(R u117 Z2748 117),Z6935,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z321,Z3874,Z321,Z321⟩,⟨(R Z1128 u118 118),(R (R Z5236 u32 32) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2022,Z6322,Z2022,Z2022⟩,⟨(R u121 Z2941 121),Z7295,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4440 u32 32) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u74 Z1317 74),(R Z5462 u91 91),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2239,Z6556,Z2239,Z2239⟩,⟨Z3102,Z7449,Z3102,Z3102⟩⟩,⟨⟨Z745,(R (R Z4812 u78 78) u91 91),Z745,Z745⟩,⟨Z1507,(R (R Z5629 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2560,Z6775,Z2560,Z2560⟩,⟨Z3425,Z7643,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3722,(R Z7839 u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1006 68),(R Z5022 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z6038,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),(R (R Z6989 u47 47) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1164,Z5291,Z1164,Z1164⟩,⟨(R u120 Z2066 120),Z6382,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7352 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z615,(R Z4472 u102 102),Z615,Z615⟩,⟨Z1365,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1365,Z1365⟩,⟨(R u106 Z2282 106),Z6630,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3182 u64 64),Z7481,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5651 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2639,Z6809,Z2639,Z2639⟩,⟨Z3495,(R (R Z7685 u47 47) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3776,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1059 117),(R (R Z5095 u91 91) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),Z6206,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2895 120),Z7178,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4177,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1203 u32 32),(R (R Z5349 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R (R Z6440 u47 47) u111 111),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z3026 121),(R (R (R Z7396 u47 47) u64 64) u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z654,Z4725,Z654,Z654⟩,⟨(R (R Z1441 u91 91) u96 96),Z5563,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2345 u111 111),Z6682,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3244,(R (R Z7528 u47 47) u111 111),Z3244,Z3244⟩⟩,⟨⟨Z859,(R Z4871 u78 78),Z859,Z859⟩,⟨Z1594,(R Z5705 u102 102),Z1594,Z1594⟩,⟨Z2681,Z6835,Z2681,Z2681⟩,⟨Z3550,(R Z7726 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3601,(R (R Z7763 u47 47) u111 111),(R u1 Z14 1)⟩,⟨(R Z916 u66 66),Z4904,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R Z1734 u42 42),(R Z5838 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2726 53),(R Z6877 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R (R Z276 u66 66) u78 78) u102 102),Z3837,(R (R (R Z276 u66 66) u78 78) u102 102),(R (R (R Z276 u66 66) u78 78) u102 102)⟩,⟨Z1105,Z5163,Z1105,Z1105⟩,⟨Z1977,Z6280,Z1977,Z1977⟩,⟨(R u57 Z2929 57),(R (R Z7254 u47 47) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4419,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2214 u47 47),Z6518,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3089,Z7434,Z3089,Z3089⟩⟩,⟨⟨Z716,(R Z4794 u78 78),Z716,Z716⟩,⟨Z1484,(R (R Z5606 u32 32) u96 96),Z1484,Z1484⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6730 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3355,(R Z7604 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3679,(R (R Z7809 u47 47) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z4976,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,Z5998,Z1814,Z1814⟩,⟨(R (R u117 Z2752 117) u118 118),Z6944,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨Z1136,(R (R Z5241 u32 32) u96 96),Z1136,Z1136⟩,⟨(R Z2027 u111 111),Z6336,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2945 121),Z7301,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R Z4445 u32 32) u96 96),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1325,(R Z5479 u91 91),Z1325,Z1325⟩,⟨Z2247,(R Z6568 u64 64),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7460 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4818 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1517,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1517,Z1517⟩,⟨Z2584,Z6781,Z2584,Z2584⟩,⟨Z3451,(R Z7651 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R (R (R Z7847 u47 47) u64 64) u111 111),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z5036 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),Z6062,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6996,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4024 u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1172,(R Z5297 u112 112),Z1172,Z1172⟩,⟨(R u57 Z2100 57),(R Z6398 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7358,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z638,(R Z4528 u112 112),Z638,Z638⟩,⟨Z1397,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1397,Z1397⟩,⟨Z2313,(R (R Z6644 u47 47) u111 111),Z2313,Z2313⟩,⟨Z3200,(R (R Z7486 u47 47) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4842 u78 78) u102 102) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1564,(R Z5658 u102 102),Z1564,Z1564⟩,⟨Z2658,Z6816,Z2658,Z2658⟩,⟨Z3505,Z7692,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3784,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),(R Z5108 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),(R (R Z6224 u47 47) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2905 120),Z7191,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4204 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,(R (R Z5356 u102 102) u112 112),Z1209,Z1209⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6454,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u121 Z3037 121),(R Z7410 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z661,(R Z4745 u78 78),Z661,Z661⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5571 u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2350,Z6694,Z2350,Z2350⟩,⟨(R Z3260 u111 111),(R (R Z7558 u47 47) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z877,(R (R Z4876 u78 78) u112 112),Z877,Z877⟩,⟨(R (R Z1601 u91 91) u96 96),Z5724,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2694,Z6842,Z2694,Z2694⟩,⟨Z3568,(R (R Z7730 u47 47) u111 111),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z7773 u47 47) u111 111),(R u65 Z24 65)⟩,⟨Z935,(R Z4930 u112 112),Z935,Z935⟩,⟨(R (R Z1761 u66 66) u102 102),Z5903,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u53 Z2732 53),Z6904,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨Z1113,(R Z5201 u112 112),Z1113,Z1113⟩,⟨(R Z2001 u47 47),(R Z6290 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2933 121),(R (R Z7275 u47 47) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4425 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1289,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1289,Z1289⟩,⟨Z2223,Z6526,Z2223,Z2223⟩,⟨Z3093,Z7439,Z3093,Z3093⟩⟩,⟨⟨Z732,(R (R (R Z4801 u78 78) u91 91) u102 102),Z732,Z732⟩,⟨Z1495,(R (R Z5619 u32 32) u96 96),Z1495,Z1495⟩,⟨(R Z2480 u64 64),(R (R Z6761 u47 47) u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3375,(R (R Z7624 u47 47) u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R Z7814 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4982 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨(R u53 Z2761 53),(R (R Z6968 u47 47) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z333,Z3882,Z333,Z333⟩,⟨Z1151,(R (R Z5246 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2032,(R Z6346 u64 64),Z2032,Z2032⟩,⟨(R u57 Z2950 57),(R (R Z7317 u47 47) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4459 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1336,(R Z5485 u91 91),Z1336,Z1336⟩,⟨Z2261,(R Z6598 u64 64),Z2261,Z2261⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7467 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),Z758,Z758⟩,⟨(R Z1522 u32 32),(R (R Z5638 u32 32) u96 96),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R Z2607 u118 118),(R (R Z6790 u47 47) u111 111),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3469,Z7665,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3739,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1023,(R Z5066 u112 112),Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R (R Z6092 u47 47) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),(R (R Z7006 u47 47) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4063 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1177,(R Z5333 u112 112),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6414,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3002 57),(R (R Z7367 u47 47) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z644,Z4604,Z644,Z644⟩,⟨Z1409,(R (R Z5519 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2320,Z6658,Z2320,Z2320⟩,⟨(R Z3209 u118 118),Z7501,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4848 u78 78) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R Z5681 u102 102),Z1568,Z1568⟩,⟨Z2662,Z6824,Z2662,Z2662⟩,⟨Z3533,(R (R Z7702 u47 47) u111 111),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3792,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1087,(R (R Z5118 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1919 u102 102),Z6238,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R Z2909 u118 118) 120),(R (R Z7199 u47 47) u111 111),(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4263 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1218 120),Z5405,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6478,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3072,Z7418,Z3072,Z3072⟩⟩,⟨⟨Z668,(R (R Z4753 u78 78) u91 91),Z668,Z668⟩,⟨Z1453,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1453,Z1453⟩,⟨Z2357,(R (R Z6704 u47 47) u111 111),Z2357,Z2357⟩,⟨(R u120 Z3292 120),(R (R Z7575 u47 47) u111 111),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z888,(R Z4882 u78 78),Z888,Z888⟩,⟨Z1659,Z5751,Z1659,Z1659⟩,⟨Z2701,(R Z6847 u64 64),Z2701,Z2701⟩,⟨Z3577,Z7735,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R Z7740 u64 64),(R u1 Z7 1)⟩,⟨Z901,(R (R Z4888 u78 78) u112 112),Z901,Z901⟩,⟨(R u65 Z1692 65),(R Z5817 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2709 120),Z6861,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z248,Z3801,Z248,Z248⟩,⟨Z1098,(R (R Z5124 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1939,Z6256,Z1939,Z1939⟩,⟨(R u57 Z2918 57),Z7243,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,(R (R (R Z4320 u32 32) u91 91) u96 96),Z493,Z493⟩,⟨(R u57 Z1239 57),(R Z5423 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z6494,Z2193,Z2193⟩,⟨(R Z3077 u64 64),Z7424,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z705,(R Z4765 u78 78),Z705,Z705⟩,⟨Z1473,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1473,Z1473⟩,⟨Z2368,Z6718,Z2368,Z2368⟩,⟨Z3331,(R Z7587 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7793 u64 64),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z4951,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1793,Z5972,Z1793,Z1793⟩,⟨(R u117 Z2744 117),(R Z6931 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,⟨(R Z1125 u118 118),(R Z5228 u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2010,Z6310,Z2010,Z2010⟩,⟨(R u121 Z2938 121),(R Z7289 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4436 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1312 u10 10),(R Z5455 u91 91),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R Z2236 u111 111),Z6546,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3099,Z7444,Z3099,Z3099⟩⟩,⟨⟨Z739,(R (R Z4808 u78 78) u91 91),Z739,Z739⟩,⟨Z1500,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6770,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,Z7637,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,Z7835,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4988 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z6022,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2818 53),(R (R Z6979 u47 47) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3922 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1160,Z5265,Z1160,Z1160⟩,⟨(R Z2055 u56 56),Z6370,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2974 121),Z7348,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z606,(R (R Z4465 u32 32) u96 96),Z606,Z606⟩,⟨Z1358,(R (R Z5493 u91 91) u112 112),Z1358,Z1358⟩,⟨(R u106 Z2270 106),(R (R Z6618 u47 47) u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3179 u64 64),Z7477,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1535,(R (R Z5645 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2623,(R Z6805 u64 64),Z2623,Z2623⟩,⟨Z3486,(R (R Z7679 u47 47) u111 111),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3762,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R u120 Z2891 120),(R Z7033 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4137 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1182,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6434,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),(R Z7391 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4668 u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1420 u32 32),(R Z5535 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2339,Z6674,Z2339,Z2339⟩,⟨(R (R Z3235 u47 47) u64 64),Z7518,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4857 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1573,(R (R Z5691 u102 102) u112 112),Z1573,Z1573⟩,⟨Z2669,Z6831,Z2669,Z2669⟩,⟨Z3545,(R (R Z7720 u47 47) u111 111),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R (R Z7751 u47 47) u111 111),(R u1 Z11 1)⟩,⟨(R Z913 u66 66),(R Z4901 u78 78),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1706,Z5829,Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R Z6873 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z254,Z3823,Z254,Z254⟩,⟨Z1102,(R (R Z5131 u102 102) u112 112),Z1102,Z1102⟩,⟨Z1948,Z6270,Z1948,Z1948⟩,⟨(R u57 Z2926 57),Z7248,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z515,(R (R Z4371 u32 32) u96 96),Z515,Z515⟩,⟨(R u121 Z1268 121),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u47 47),Z6513,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3086,(R (R Z7431 u47 47) u111 111),Z3086,Z3086⟩⟩,⟨⟨Z710,(R (R Z4784 u78 78) u91 91),Z710,Z710⟩,⟨Z1478,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1478,Z1478⟩,⟨Z2467,Z6725,Z2467,Z2467⟩,⟨Z3351,(R (R Z7594 u47 47) u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3674,(R (R Z7805 u47 47) u111 111),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z969 u91 91),(R Z4963 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1805,Z5986,Z1805,Z1805⟩,⟨(R u117 Z2749 117),Z6940,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z322,Z3875,Z322,Z322⟩,⟨Z1129,(R (R Z5238 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2024 u111 111),Z6326,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2942 121),Z7296,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1319,(R (R Z5474 u91 91) u112 112),Z1319,Z1319⟩,⟨(R Z2240 u111 111),(R (R Z6558 u47 47) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3103,(R (R Z7450 u47 47) u111 111),Z3103,Z3103⟩⟩,⟨⟨Z748,(R (R (R Z4813 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨Z1508,(R (R Z5630 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2576,(R (R Z6776 u47 47) u111 111),Z2576,Z2576⟩,⟨Z3427,Z7647,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3727,(R (R (R Z7841 u47 47) u64 64) u111 111),(R u4 Z147 4)⟩,⟨(R u68 Z1008 68),(R Z5029 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z6042,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),(R Z6991 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4001 u78 78) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1165,(R Z5292 u112 112),Z1165,Z1165⟩,⟨(R (R Z2078 u102 102) u112 112),Z6386,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2979 121),Z7353,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z619,(R (R Z4487 u102 102) u112 112),Z619,Z619⟩,⟨Z1367,(R (R Z5510 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u106 Z2284 106),Z6634,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3183,(R Z7482 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5652 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2647,Z6813,Z2647,Z2647⟩,⟨Z3498,(R (R (R Z7686 u47 47) u64 64) u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3778,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1062 117),(R Z5101 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1881 53),Z6214,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 Z2902 120),(R (R Z7185 u47 47) u111 111),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4195 u91 91),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1205 u56 56),(R (R Z5350 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6442,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u121 Z3027 121),Z7399,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z655,Z4727,Z655,Z655⟩,⟨(R (R Z1442 u91 91) u96 96),Z5564,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2346,(R Z6686 u64 64),Z2346,Z2346⟩,⟨Z3246,(R Z7530 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z864,(R Z4873 u78 78),Z864,Z864⟩,⟨Z1595,(R Z5706 u102 102),Z1595,Z1595⟩,⟨(R Z2691 u56 56),(R (R Z6836 u47 47) u111 111),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3551,(R (R Z7727 u47 47) u111 111),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3602,(R Z7765 u64 64),(R u1 Z15 1)⟩,⟨Z917,(R (R Z4908 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1736 u42 42),(R Z5845 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2728 53),(R (R Z6878 u47 47) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z277 u66 66) u102 102),Z3840,(R (R Z277 u66 66) u102 102),(R (R Z277 u66 66) u102 102)⟩,⟨Z1107,(R Z5176 u112 112),Z1107,Z1107⟩,⟨Z1984,(R (R Z6282 u47 47) u111 111),Z1984,Z1984⟩,⟨(R u121 Z2930 121),(R Z7256 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z541,(R (R (R Z4421 u32 32) u96 96) u102 102),Z541,Z541⟩,⟨(R u121 Z1280 121),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2215 u47 47),(R (R Z6521 u47 47) u111 111),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3090,Z7435,Z3090,Z3090⟩⟩,⟨⟨Z717,(R Z4797 u78 78),Z717,Z717⟩,⟨Z1485,(R (R Z5607 u32 32) u96 96),Z1485,Z1485⟩,⟨(R (R Z2477 u47 47) u64 64),Z6754,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3357,(R (R Z7609 u47 47) u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7810,Z88⟩,⟨(R u4 Z978 4),Z4978,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z6002,Z1815,Z1815⟩,⟨(R u53 Z2758 53),(R Z6945 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨Z1137,(R (R Z5242 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2028 u111 111),(R (R Z6338 u47 47) u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2946,Z7302,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z4449 u32 32) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R u74 Z1326 74),(R (R Z5481 u91 91) u112 112),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2248,(R (R Z6590 u47 47) u111 111),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7462,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4819 u78 78) u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1518,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1518,Z1518⟩,⟨Z2585,Z6782,Z2585,Z2585⟩,⟨Z3455,(R (R Z7657 u47 47) u111 111),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R (R Z7849 u47 47) u111 111),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z5037 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z6078,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6997,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4032 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1174,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1174,Z1174⟩,⟨(R u57 Z2102 57),Z6402,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2999,(R (R Z7359 u47 47) u111 111),Z2999,Z2999⟩⟩,⟨⟨Z639,Z4544,Z639,Z639⟩,⟨Z1398,(R (R Z5515 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2316 u47 47),Z6646,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3205 u118 118),(R (R (R Z7487 u47 47) u64 64) u111 111),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4843 u78 78) u102 102),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1565,(R Z5660 u102 102),Z1565,Z1565⟩,⟨Z2659,(R Z6817 u64 64),Z2659,Z2659⟩,⟨Z3527,Z7693,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3786,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),Z5114,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z6226,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R Z2906 u118 118) 120),Z7192,(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4228 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1211,Z5388,Z1211,Z1211⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6458,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z3039 121),Z7411,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z662,(R Z4746 u78 78),Z662,Z662⟩,⟨(R Z1446 u96 96),Z5574,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2351,(R Z6698 u64 64),Z2351,Z2351⟩,⟨(R Z3261 u111 111),(R (R Z7561 u47 47) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z882,(R Z4878 u78 78),Z882,Z882⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5725 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u120 Z2697 120),Z6843,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3569,(R (R (R Z7731 u47 47) u64 64) u111 111),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R Z7779 u47 47) u111 111),(R u65 Z25 65)⟩,⟨Z938,Z4931,Z938,Z938⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z6907,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z301,Z3859,Z301,Z301⟩,⟨Z1114,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1114,Z1114⟩,⟨(R Z2002 u47 47),Z6294,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2934 121),(R Z7277 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,(R (R Z4427 u32 32) u96 96),Z546,Z546⟩,⟨Z1299,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1299,Z1299⟩,⟨Z2224,(R Z6530 u64 64),Z2224,Z2224⟩,⟨Z3095,Z7440,Z3095,Z3095⟩⟩,⟨⟨Z733,(R (R Z4802 u78 78) u91 91),Z733,Z733⟩,⟨Z1496,(R (R Z5620 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2507,(R Z6763 u64 64),Z2507,Z2507⟩,⟨Z3376,(R (R Z7627 u47 47) u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,(R (R Z7824 u47 47) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4983 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z6016,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),(R Z6970 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨Z1155,(R Z5247 u102 102),Z1155,Z1155⟩,⟨Z2035,Z6350,Z2035,Z2035⟩,⟨(R u57 Z2951 57),(R (R Z7329 u47 47) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4460 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1346,(R Z5487 u91 91),Z1346,Z1346⟩,⟨(R Z2264 u42 42),(R Z6600 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7471 u47 47) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z759,(R (R (R Z4827 u32 32) u78 78) u96 96),Z759,Z759⟩,⟨Z1525,(R (R Z5640 u32 32) u96 96),Z1525,Z1525⟩,⟨(R Z2608 u118 118),(R Z6792 u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3470,(R (R Z7670 u47 47) u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3741,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1027 53),Z5068,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),Z6094,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2846 117),(R Z7008 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4069 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1178,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6418,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3003 57),(R Z7369 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z645,Z4612,Z645,Z645⟩,⟨Z1410,(R (R Z5520 u32 32) u96 96),Z1410,Z1410⟩,⟨(R Z2321 u47 47),(R (R Z6662 u47 47) u111 111),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3211,Z7508,Z3211,Z3211⟩⟩,⟨⟨Z833,(R Z4851 u78 78),Z833,Z833⟩,⟨Z1569,(R Z5685 u102 102),Z1569,Z1569⟩,⟨Z2663,Z6825,Z2663,Z2663⟩,⟨Z3534,(R Z7704 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3794,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1088,(R (R Z5119 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1925,Z6242,Z1925,Z1925⟩,⟨(R u120 (R Z2911 u118 118) 120),(R Z7201 u64 64),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z4264 u32 32) u96 96),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u120 Z1221 120),Z5407,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z6482 u47 47) u111 111),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z3073 u64 64),(R (R Z7420 u47 47) u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z672,(R (R (R Z4755 u32 32) u78 78) u96 96),Z672,Z672⟩,⟨Z1469,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1469,Z1469⟩,⟨Z2358,(R (R (R Z6706 u47 47) u64 64) u111 111),Z2358,Z2358⟩,⟨(R u120 Z3295 120),Z7576,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z892,(R (R Z4883 u78 78) u112 112),Z892,Z892⟩,⟨(R u1 Z1663 1),(R Z5789 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2703 120),Z6852,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3579,Z7736,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R (R Z7745 u47 47) u111 111),(R u1 Z8 1)⟩,⟨Z905,(R Z4889 u78 78),Z905,Z905⟩,⟨(R u65 Z1698 65),(R Z5821 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2710 120),(R Z6862 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z249,Z3803,Z249,Z249⟩,⟨Z1099,(R (R Z5125 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1942,Z6258,Z1942,Z1942⟩,⟨(R u57 Z2920 57),Z7244,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z500,(R Z4352 u91 91),Z500,Z500⟩,⟨(R u57 Z1242 57),(R (R Z5424 u91 91) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6498,Z2198,Z2198⟩,⟨Z3083,Z7426,Z3083,Z3083⟩⟩,⟨⟨Z706,(R Z4766 u78 78),Z706,Z706⟩,⟨Z1474,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1474,Z1474⟩,⟨(R u106 Z2380 106),Z6719,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3337,Z7588,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R (R Z7794 u47 47) u111 111),(R u65 Z31 65)⟩,⟨Z966,(R (R (R Z4953 u32 32) u91 91) u96 96),Z966,Z966⟩,⟨Z1796,Z5974,Z1796,Z1796⟩,⟨(R u117 Z2745 117),Z6933,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z316,Z3868,Z316,Z316⟩,⟨(R Z1126 u118 118),Z5234,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2013,Z6312,Z2013,Z2013⟩,⟨(R u121 Z2939 121),(R (R Z7290 u47 47) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4437 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1313 u10 10),(R (R Z5457 u91 91) u112 112),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2237 u111 111),Z6550,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3100,Z7447,Z3100,Z3100⟩⟩,⟨⟨Z742,(R (R Z4810 u78 78) u91 91),Z742,Z742⟩,⟨Z1505,(R (R Z5626 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6773,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,Z7639,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3719,(R Z7836 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z1002 68),(R (R Z4989 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R Z6026 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2819 53),(R Z6981 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1161,(R Z5285 u112 112),Z1161,Z1161⟩,⟨(R Z2056 u56 56),Z6374,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7349,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z608,(R (R Z4467 u32 32) u96 96),Z608,Z608⟩,⟨Z1363,(R Z5501 u91 91),Z1363,Z1363⟩,⟨(R u106 Z2271 106),Z6622,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3180 u64 64),(R Z7478 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z780,(R (R (R Z4833 u32 32) u78 78) u96 96),Z780,Z780⟩,⟨Z1544,(R (R Z5646 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2634,Z6807,Z2634,Z2634⟩,⟨Z3489,(R (R Z7682 u47 47) u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨(R u117 Z1056 117),(R (R Z5090 u91 91) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z6190,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2893 120),(R (R Z7034 u47 47) u111 111),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z384,(R (R Z4139 u32 32) u96 96),Z384,Z384⟩,⟨Z1183,(R (R Z5346 u32 32) u96 96),Z1183,Z1183⟩,⟨(R u121 Z2128 121),(R (R Z6437 u47 47) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3014 57),(R (R Z7392 u47 47) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4669 u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1435,(R Z5552 u112 112),Z1435,Z1435⟩,⟨(R Z2342 u111 111),(R (R Z6678 u47 47) u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3237 u47 47),Z7520,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4858 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1574 u32 32),(R (R Z5692 u102 102) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2674,Z6833,Z2674,Z2674⟩,⟨Z3547,(R Z7722 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R (R Z7756 u47 47) u111 111),(R u1 Z12 1)⟩,⟨(R Z914 u66 66),(R Z4902 u78 78),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1712,Z5835,Z1712,Z1712⟩,⟨(R u53 Z2724 53),Z6874,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z257,Z3830,Z257,Z257⟩,⟨Z1103,(R Z5135 u102 102),Z1103,Z1103⟩,⟨Z1949,Z6274,Z1949,Z1949⟩,⟨(R u57 Z2927 57),Z7252,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z526,(R (R Z4372 u32 32) u96 96),Z526,Z526⟩,⟨(R u121 Z1270 121),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u47 47),Z6514,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3087,Z7432,Z3087,Z3087⟩⟩,⟨⟨Z711,(R (R (R Z4786 u32 32) u78 78) u96 96),Z711,Z711⟩,⟨Z1479,(R (R Z5603 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2469,Z6726,Z2469,Z2469⟩,⟨Z3352,(R Z7596 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3675,Z7806,(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R Z4966 u32 32) u96 96),Z970,Z970⟩,⟨Z1808,Z5990,Z1808,Z1808⟩,⟨(R u117 Z2750 117),Z6941,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z323,Z3876,Z323,Z323⟩,⟨Z1134,(R (R Z5239 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z2025 u111 111),Z6330,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2943 121),Z7297,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u74 Z1320 74),(R Z5476 u91 91),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2241 u111 111),Z6562,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3104,(R Z7452 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z752,(R (R Z4814 u78 78) u102 102),Z752,Z752⟩,⟨Z1509,(R (R Z5631 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2581,Z6777,Z2581,Z2581⟩,⟨Z3428,Z7648,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3729,(R (R Z7843 u47 47) u111 111),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z5033,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z6046,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6992,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4003 u78 78) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1167,(R Z5293 u112 112),Z1167,Z1167⟩,⟨Z2083,(R (R Z6390 u47 47) u111 111),Z2083,Z2083⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7356,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z620,(R (R Z4488 u102 102) u112 112),Z620,Z620⟩,⟨Z1394,(R (R Z5512 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2293 u112 112),Z6638,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3196,(R (R Z7483 u47 47) u111 111),Z3196,Z3196⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4838 u78 78) u102 102),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5656 u102 102) u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2648,Z6814,Z2648,Z2648⟩,⟨Z3501,Z7689,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3780,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),(R (R Z5102 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z6218,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2903 120),(R Z7187 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4199,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5351 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6446 u64 64),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z3028 121),Z7400,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z656,(R (R (R Z4738 u32 32) u78 78) u96 96),Z656,Z656⟩,⟨(R (R Z1443 u91 91) u96 96),Z5565,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R Z2347 u111 111),(R (R Z6690 u47 47) u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3258 u111 111),(R (R Z7536 u47 47) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z869,(R Z4874 u78 78),Z869,Z869⟩,⟨Z1599,(R Z5718 u112 112),Z1599,Z1599⟩,⟨(R Z2692 u56 56),(R Z6838 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3563,Z7728,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R (R Z7766 u47 47) u111 111),(R u1 Z16 1)⟩,⟨Z928,Z4921,Z928,Z928⟩,⟨(R u106 Z1746 106),(R Z5852 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2729 53),(R Z6880 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R (R Z279 u66 66) u78 78) u102 102),Z3841,(R (R (R Z279 u66 66) u78 78) u102 102),(R (R (R Z279 u66 66) u78 78) u102 102)⟩,⟨Z1108,Z5191,Z1108,Z1108⟩,⟨Z1990,(R (R Z6284 u47 47) u111 111),Z1990,Z1990⟩,⟨(R u121 Z2931 121),(R (R Z7262 u47 47) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4423 u32 32) u96 96) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1282 u91 91),(R (R (R Z5438 u32 32) u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2217,(R (R Z6522 u47 47) u111 111),Z2217,Z2217⟩,⟨Z3091,Z7436,Z3091,Z3091⟩⟩,⟨⟨Z719,(R (R Z4799 u78 78) u91 91),Z719,Z719⟩,⟨Z1487,(R (R Z5617 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R Z2478 u47 47) u64 64),Z6759,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3359,(R (R Z7615 u47 47) u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,(R Z7811 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4979 u32 32) u96 96) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,Z6006,Z1816,Z1816⟩,⟨(R u53 Z2759 53),Z6960,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z330,Z3880,Z330,Z330⟩,⟨Z1143,(R (R Z5244 u32 32) u96 96),Z1143,Z1143⟩,⟨(R Z2029 u111 111),(R (R Z6340 u47 47) u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2947 57),(R (R Z7304 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z4452 u32 32) u96 96),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R u74 Z1328 74),(R Z5482 u91 91),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2249,(R (R Z6592 u47 47) u111 111),Z2249,Z2249⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7463,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4823 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1519,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1519,Z1519⟩,⟨Z2601,Z6787,Z2601,Z2601⟩,⟨Z3456,(R Z7659 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R (R (R Z7850 u47 47) u64 64) u111 111),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R Z5040 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z6082,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2843 117),(R (R Z6998 u47 47) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4037 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1175,(R (R Z5320 u91 91) u112 112),Z1175,Z1175⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6406,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7361 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z640,(R Z4596 u112 112),Z640,Z640⟩,⟨Z1403,(R (R Z5516 u32 32) u96 96),Z1403,Z1403⟩,⟨(R Z2318 u47 47),(R Z6650 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3206 u118 118),(R Z7488 u64 64),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4844 u78 78) u102 102),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1566,(R (R Z5673 u102 102) u112 112),Z1566,Z1566⟩,⟨Z2660,Z6819,Z2660,Z2660⟩,⟨Z3530,(R (R Z7694 u47 47) u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3787,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1070,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1070,Z1070⟩,⟨(R u117 Z1914 117),Z6234,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R Z2907 u118 118) 120),Z7193,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4251,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),Z5394,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6462,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R Z3050 u91 91),Z7412,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z666,(R Z4748 u78 78),Z666,Z666⟩,⟨Z1447,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1447,Z1447⟩,⟨Z2352,(R Z6700 u64 64),Z2352,Z2352⟩,⟨(R Z3263 u111 111),Z7567,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z885,(R Z4880 u78 78),Z885,Z885⟩,⟨(R Z1603 u96 96),(R Z5736 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u120 Z2698 120),Z6844,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3574,Z7733,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R (R Z7784 u47 47) u111 111),(R u65 Z27 65)⟩,⟨Z940,Z4935,Z940,Z940⟩,⟨Z1782,Z5966,Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R (R Z6914 u47 47) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z302,Z3860,Z302,Z302⟩,⟨Z1116,(R Z5214 u91 91),Z1116,Z1116⟩,⟨(R Z2003 u47 47),Z6298,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2935 121),(R (R Z7280 u47 47) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4428 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1309 u10 10),(R (R (R Z5447 u91 91) u102 102) u112 112),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2225,Z6534,Z2225,Z2225⟩,⟨Z3096,(R (R Z7441 u47 47) u111 111),Z3096,Z3096⟩⟩,⟨⟨Z734,(R (R Z4804 u78 78) u91 91),Z734,Z734⟩,⟨Z1497,(R (R Z5622 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6767,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,(R Z7629 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R (R Z7827 u47 47) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R (R Z6017 u47 47) u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2763 53),Z6972,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3884,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1156,(R Z5255 u102 102),Z1156,Z1156⟩,⟨Z2045,Z6354,Z2045,Z2045⟩,⟨(R u57 Z2953 57),Z7333,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z599,(R (R Z4461 u32 32) u96 96),Z599,Z599⟩,⟨Z1347,(R (R Z5488 u91 91) u112 112),Z1347,Z1347⟩,⟨(R Z2266 u42 42),Z6602,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7474,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z760,(R (R (R Z4829 u32 32) u78 78) u96 96),Z760,Z760⟩,⟨(R Z1526 u32 32),(R (R Z5641 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2610,Z6796,Z2610,Z2610⟩,⟨Z3471,Z7673,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3756,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R (R Z5075 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R Z6098 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),(R (R Z7024 u47 47) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4071 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1179,(R (R Z5341 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 Z2121 121),Z6422,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),(R (R Z7380 u47 47) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4624 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1415 u32 32),(R (R Z5525 u102 102) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2326,(R (R Z6664 u47 47) u111 111),Z2326,Z2326⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7509 u47 47) u111 111),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4852 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1570,(R Z5686 u102 102),Z1570,Z1570⟩,⟨Z2665,(R (R Z6826 u47 47) u111 111),Z2665,Z2665⟩,⟨Z3538,(R Z7711 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3795,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1090,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1090,Z1090⟩,⟨Z1931,Z6246,Z1931,Z1931⟩,⟨(R u57 Z2914 57),(R (R Z7224 u47 47) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4309,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u120 Z1224 120),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2183 106),(R (R Z6484 u47 47) u111 111),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3074 u64 64),Z7421,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z676,(R (R Z4756 u78 78) u102 102),Z676,Z676⟩,⟨Z1470,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1470,Z1470⟩,⟨Z2362,(R (R (R Z6708 u47 47) u64 64) u111 111),Z2362,Z2362⟩,⟨(R u120 Z3301 120),(R Z7577 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z895,(R (R Z4884 u78 78) u112 112),Z895,Z895⟩,⟨(R u1 Z1668 1),Z5794,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2704 120),(R (R Z6853 u47 47) u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3581,Z7737,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7746,(R u1 Z9 1)⟩,⟨Z908,(R Z4895 u78 78),Z908,Z908⟩,⟨(R u65 Z1700 65),(R Z5822 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2716,(R (R Z6866 u47 47) u111 111),Z2716,Z2716⟩⟩,⟨⟨Z250,Z3806,Z250,Z250⟩,⟨Z1100,(R (R Z5126 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1945,Z6262,Z1945,Z1945⟩,⟨(R u57 Z2921 57),(R (R Z7245 u47 47) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z512,(R Z4367 u91 91),Z512,Z512⟩,⟨(R u57 Z1244 57),(R Z5428 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2199,Z6502,Z2199,Z2199⟩,⟨Z3084,Z7428,Z3084,Z3084⟩⟩,⟨⟨Z707,(R (R (R Z4771 u32 32) u78 78) u96 96),Z707,Z707⟩,⟨Z1475,(R (R Z5599 u32 32) u96 96),Z1475,Z1475⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),Z6721,(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3339,Z7592,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R (R Z7795 u47 47) u64 64) u111 111),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z4957 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1802,Z5978,Z1802,Z1802⟩,⟨(R u117 Z2747 117),Z6934,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z317,Z3873,Z317,Z317⟩,⟨(R Z1127 u118 118),(R (R (R Z5235 u32 32) u96 96) u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2016,Z6318,Z2016,Z2016⟩,⟨(R u121 Z2940 121),(R (R (R Z7291 u47 47) u64 64) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4439 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1315,(R Z5461 u91 91),Z1315,Z1315⟩,⟨(R Z2238 u111 111),Z6554,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3101,Z7448,Z3101,Z3101⟩⟩,⟨⟨Z743,(R (R Z4811 u78 78) u91 91),Z743,Z743⟩,⟨Z1506,(R (R Z5627 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6774,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z7641,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3721,(R (R Z7837 u47 47) u111 111),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),(R (R Z4990 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z6034,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),Z6982,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1163,Z5286,Z1163,Z1163⟩,⟨(R u120 Z2062 120),Z6378,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2977 121),(R (R Z7350 u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z609,(R (R Z4468 u32 32) u96 96),Z609,Z609⟩,⟨Z1364,(R Z5506 u91 91),Z1364,Z1364⟩,⟨(R u106 Z2272 106),(R Z6626 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3181 u64 64),(R (R Z7480 u47 47) u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5650 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2635,Z6808,Z2635,Z2635⟩,⟨Z3491,(R Z7684 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3775,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),(R Z5094 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1877 53),Z6194,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2894 120),(R (R (R Z7035 u47 47) u64 64) u111 111),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4140 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1185,(R (R Z5347 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u106 Z2163 106),(R (R Z6438 u47 47) u111 111),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3015 57),(R Z7394 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z651,Z4708,Z651,Z651⟩,⟨Z1436,(R Z5559 u112 112),Z1436,Z1436⟩,⟨(R Z2344 u111 111),(R (R Z6680 u47 47) u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3242,Z7522,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z854 65),(R Z4868 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1593,(R Z5699 u102 102),Z1593,Z1593⟩,⟨Z2675,Z6834,Z2675,Z2675⟩,⟨Z3548,(R (R Z7724 u47 47) u111 111),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R (R Z7760 u47 47) u111 111),(R u1 Z13 1)⟩,⟨(R Z915 u66 66),(R Z4903 u78 78),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1718,Z5836,Z1718,Z1718⟩,⟨(R u53 Z2725 53),(R (R Z6875 u47 47) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3833,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1104,(R Z5136 u102 102),Z1104,Z1104⟩,⟨Z1950,Z6278,Z1950,Z1950⟩,⟨(R u57 Z2928 57),Z7253,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z532,Z4380,Z532,Z532⟩,⟨(R u121 Z1271 121),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,Z6517,Z2213,Z2213⟩,⟨Z3088,(R Z7433 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z713,(R (R Z4787 u78 78) u102 102),Z713,Z713⟩,⟨Z1481,(R (R Z5605 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2472,(R (R Z6728 u47 47) u111 111),Z2472,Z2472⟩,⟨Z3353,(R (R Z7602 u47 47) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,(R Z7807 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z4972 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,Z5992,Z1813,Z1813⟩,⟨(R u117 Z2751 117),(R (R Z6943 u47 47) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z327,Z3877,Z327,Z327⟩,⟨Z1135,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1135,Z1135⟩,⟨Z2026,Z6334,Z2026,Z2026⟩,⟨(R u121 Z2944 121),Z7298,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u74 Z1322 74),(R Z5478 u91 91),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2242,(R Z6566 u64 64),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7458 u47 47) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4815 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1510,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1510,Z1510⟩,⟨Z2582,(R Z6778 u64 64),Z2582,Z2582⟩,⟨Z3443,(R (R Z7649 u47 47) u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3730,(R Z7845 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),Z5035,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z6050,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6993,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4016 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1169,(R Z5296 u112 112),Z1169,Z1169⟩,⟨(R u57 Z2095 57),Z6394,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),Z7357,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z637,(R Z4501 u102 102),Z637,Z637⟩,⟨Z1396,(R (R Z5513 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2295,(R (R Z6642 u47 47) u111 111),Z2295,Z2295⟩,⟨Z3197,(R Z7485 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4841 u78 78) u102 102),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1553,(R Z5657 u102 102),Z1553,Z1553⟩,⟨Z2649,(R (R Z6815 u47 47) u111 111),Z2649,Z2649⟩,⟨Z3503,Z7691,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3782,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),(R Z5103 u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R (R Z6222 u47 47) u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2904 120),Z7189,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4203 u32 32) u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5355 u102 102),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2173 106),Z6450,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3036 121),(R (R Z7408 u47 47) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z660,(R (R Z4744 u78 78) u112 112),Z660,Z660⟩,⟨(R Z1444 u91 91),(R Z5570 u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2348,(R (R Z6692 u47 47) u111 111),Z2348,Z2348⟩,⟨Z3259,(R (R Z7549 u47 47) u111 111),Z3259,Z3259⟩⟩,⟨⟨Z873,(R Z4875 u78 78),Z873,Z873⟩,⟨(R (R Z1600 u91 91) u96 96),Z5723,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u120 Z2693 120),Z6839,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3566,(R Z7729 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R (R (R Z7767 u47 47) u64 64) u111 111),(R u1 Z18 1)⟩,⟨Z930,(R (R Z4924 u32 32) u96 96),Z930,Z930⟩,⟨(R u106 Z1752 106),Z5866,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2731 53),(R (R (R Z6882 u47 47) u64 64) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R (R Z280 u66 66) u78 78) u102 102),Z3854,(R (R (R Z280 u66 66) u78 78) u102 102),(R (R (R Z280 u66 66) u78 78) u102 102)⟩,⟨Z1110,(R (R Z5195 u32 32) u96 96),Z1110,Z1110⟩,⟨(R Z1998 u47 47),Z6286,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2932 121),(R Z7264 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4424 u32 32) u96 96) u102 102),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1288,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1288,Z1288⟩,⟨Z2219,(R (R Z6524 u47 47) u111 111),Z2219,Z2219⟩,⟨Z3092,Z7438,Z3092,Z3092⟩⟩,⟨⟨Z722,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z722,Z722⟩,⟨Z1490,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1490,Z1490⟩,⟨(R (R Z2479 u47 47) u64 64),Z6760,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3373,(R (R Z7620 u47 47) u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,(R (R Z7812 u47 47) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4980 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,Z6010,Z1817,Z1817⟩,⟨(R u53 Z2760 53),Z6961,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨Z1146,(R (R Z5245 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2030,Z6342,Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R Z7306 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4457 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u74 Z1331 74),(R Z5483 u91 91),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2259,Z6594,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7465 u47 47) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4825 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1520,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1520,Z1520⟩,⟨Z2602,Z6788,Z2602,Z2602⟩,⟨Z3458,Z7661,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3738,(R (R (R Z7852 u47 47) u64 64) u111 111),(R u68 Z168 68)⟩,⟨Z1018,(R (R Z5060 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u68 Z1857 68),(R (R Z6090 u47 47) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2844 117),(R Z7000 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4055,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1176,(R (R Z5327 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6410,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3001 57),Z7366,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z641,Z4600,Z641,Z641⟩,⟨Z1404,(R (R Z5518 u32 32) u96 96),Z1404,Z1404⟩,⟨(R Z2319 u47 47),Z6654,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3207,Z7492,Z3207,Z3207⟩⟩,⟨⟨Z811,(R (R Z4846 u78 78) u102 102),Z811,Z811⟩,⟨Z1567,(R (R Z5680 u102 102) u112 112),Z1567,Z1567⟩,⟨Z2661,Z6823,Z2661,Z2661⟩,⟨Z3531,(R Z7696 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3789,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1076,(R (R Z5116 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1917 117),Z6236,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R Z2908 u118 118) 120),Z7197,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4261 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1215 120),Z5395,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6470,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3052,Z7414,Z3052,Z3052⟩⟩,⟨⟨Z667,(R Z4750 u78 78),Z667,Z667⟩,⟨Z1450,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1450,Z1450⟩,⟨Z2356,(R (R Z6702 u47 47) u111 111),Z2356,Z2356⟩,⟨Z3291,Z7568,Z3291,Z3291⟩⟩,⟨⟨Z887,(R Z4881 u78 78),Z887,Z887⟩,⟨(R (R Z1604 u91 91) u96 96),Z5750,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u120 Z2699 120),(R (R Z6845 u47 47) u111 111),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3575,Z7734,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7788 u47 47) u111 111),(R u65 Z28 65)⟩,⟨Z950,Z4938,Z950,Z950⟩,⟨Z1787,Z5968,Z1787,Z1787⟩,⟨(R u117 Z2742 117),(R Z6916 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z303,Z3861,Z303,Z303⟩,⟨Z1119,(R (R Z5215 u91 91) u112 112),Z1119,Z1119⟩,⟨Z2004,Z6302,Z2004,Z2004⟩,⟨(R u121 Z2936 121),(R (R Z7284 u47 47) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4433 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1310,(R (R Z5451 u91 91) u102 102),Z1310,Z1310⟩,⟨Z2230,Z6538,Z2230,Z2230⟩,⟨Z3097,Z7442,Z3097,Z3097⟩⟩,⟨⟨Z736,(R (R Z4805 u78 78) u91 91),Z736,Z736⟩,⟨Z1498,(R (R Z5623 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6768,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R (R Z7630 u47 47) u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,(R (R (R Z7831 u47 47) u64 64) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4985 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R (R Z6018 u47 47) u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,Z6976,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),Z3885,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1157,(R Z5261 u112 112),Z1157,Z1157⟩,⟨Z2052,Z6358,Z2052,Z2052⟩,⟨(R u57 Z2955 57),(R (R Z7340 u47 47) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z602,(R (R Z4463 u32 32) u96 96),Z602,Z602⟩,⟨Z1349,(R (R Z5489 u91 91) u112 112),Z1349,Z1349⟩,⟨Z2267,Z6606,Z2267,Z2267⟩,⟨Z3158,Z7475,Z3158,Z3158⟩⟩,⟨⟨Z762,(R (R (R Z4830 u32 32) u78 78) u96 96),Z762,Z762⟩,⟨Z1531,(R (R Z5642 u32 32) u96 96),Z1531,Z1531⟩,⟨(R Z2611 u118 118),Z6798,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3472,(R (R Z7675 u47 47) u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3758,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1036 53),Z5079,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1863 68),Z6170,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2848 117),(R (R Z7028 u47 47) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4072 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1180,(R (R Z5343 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2123 121),Z6426,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),(R (R Z7385 u47 47) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4637,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1418,(R Z5531 u102 102),Z1418,Z1418⟩,⟨Z2328,Z6666,Z2328,Z2328⟩,⟨(R Z3233 u64 64),Z7510,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4854 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,(R (R Z5687 u102 102) u112 112),Z1571,Z1571⟩,⟨Z2666,(R Z6828 u64 64),Z2666,Z2666⟩,⟨Z3540,(R (R Z7715 u47 47) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z225,Z3799,Z225,Z225⟩,⟨Z1093,(R (R Z5121 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1935,Z6250,Z1935,Z1935⟩,⟨(R u57 Z2916 57),(R Z7226 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4315 u91 91),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R Z1229 u96 96),(R (R Z5419 u91 91) u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,Z6486,Z2189,Z2189⟩,⟨(R Z3075 u64 64),(R Z7422 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4759 u78 78),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1471,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1471,Z1471⟩,⟨Z2363,(R Z6710 u64 64),Z2363,Z2363⟩,⟨(R (R Z3313 u96 96) u112 112),Z7584,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z897,(R (R Z4886 u78 78) u112 112),Z897,Z897⟩,⟨(R u1 Z1674 1),(R Z5797 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2705 120),Z6858,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3583,(R (R Z7738 u47 47) u111 111),Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40293 ok40293)
