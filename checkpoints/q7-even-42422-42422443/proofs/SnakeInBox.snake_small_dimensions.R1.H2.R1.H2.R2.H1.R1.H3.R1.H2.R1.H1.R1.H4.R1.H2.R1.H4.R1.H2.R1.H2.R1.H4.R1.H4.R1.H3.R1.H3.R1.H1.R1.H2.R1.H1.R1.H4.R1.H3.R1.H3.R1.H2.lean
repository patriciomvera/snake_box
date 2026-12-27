import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s28591 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 1035922479141044268) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1022405085738827788) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 7969714098252183502870) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 837764097616855084) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 9372026949020989390894) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 1022425977802244128) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 101166076067876) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161207443) (lf 1026922978682372154) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1135039055815114806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 1044959922616074328) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466164280) (lf 8560262135479863541828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 172045) (lf 1135030259721961477) (lf 172045) (lf 172045)) (node (lf 12685090977) (lf 8412724221582542372950) (lf 12685090977) (lf 12685090977)) (node (lf 1859747) (lf 84671925010446) (lf 1859747) (lf 1859747)) (lf 3211559))) (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 810743596478529582) (lf 15637815465) (lf 15637815465)) (node (lf 1062963874826322060) (lf 1022425976594284558) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8389501029) (lf 127553416003606) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 1008901982968873006) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 963869284357554228) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443449493) (lf 1022413883576811558) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 103365233573926) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 1026933973664432206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136281) (lf 1035930175722438714) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034767) (lf 6789068428839538032652) (lf 53332690034767) (lf 53332690034767)) (lf 2089087)) (node (node (lf 122056529363086) (lf 126451891093511) (lf 122056529363086) (lf 122056529363086)) (node (lf 1613893) (lf 1080987063388209242) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 8560136005003482988558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565))) (node (node (node (lf 1351813) (lf 3506547) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 9297996778346138517550) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 1022405086409916438) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 127553684439066) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 1026919677798285319) (lf 13892968591) (lf 13892968591)) (node (lf 8855234388183685070992) (lf 9372080995515052818484) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215052822) (lf 16845766704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056518695862450) (lf 11811668016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 117656670634070) (lf 10805780629) (lf 10805780629)) (node (lf 1126003273486450858) (lf 8265105228598277226574) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14967038159) (lf 7231862344203410636812) (lf 14967038159) (lf 14967038159)) (lf 3514795)) (node (node (lf 12013854883) (lf 783720899202629676) (lf 12013854883) (lf 12013854883)) (node (lf 118211393167559) (lf 138546787582042) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 6789095454835348815892) (lf 66528037642343) (lf 66528037642343)) (lf 3309887))) (node (node (node (lf 204817) (lf 3539325) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 95665565417518) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 1130506870898262042) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718383) (lf 1044923081460006944) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 131950321729590) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 123151745499190) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 124809065988158) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 999902477678002236) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813709) (lf 8053800965) (lf 2214813709) (lf 2214813709)) (node (lf 12685107381) (lf 8855464089352839921742) (lf 12685107381) (lf 12685107381)) (node (lf 123710025179345) (lf 1044912086343729164) (lf 123710025179345) (lf 123710025179345)) (lf 3277077)) (node (node (lf 8412526040113757855876) (lf 7600896322462261133356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 9372026978707803340900) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 96766955749396) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1144008871808548908) (lf 7046766629) (lf 7046766629)) (node (lf 1663171) (lf 1022420478901846028) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 96767089967126) (lf 1958091) (lf 1958091))) (node (node (lf 1138699) (lf 1080958477495304236) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 837768490630168628) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 1044959918857977888) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367919390896) (lf 114360215797796) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1220629) (lf 102262634921991) (lf 1220629) (lf 1220629)) (node (lf 34638441930803) (lf 927843783860142138) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509721) (lf 15235530846) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 118760544075846) (lf 1040507) (lf 1040507))) (node (node (lf 10805797007) (lf 1144037459580928096) (lf 10805797007) (lf 10805797007)) (node (lf 12617973936) (lf 1026938370838528086) (lf 12617973936) (lf 12617973936)) (node (lf 107598678076773038304280612) (lf 87970459942926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375405))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 1008901980485500974) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 15234875406) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 747682204699901978) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988683) (lf 95666438078510) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914795094032) (lf 1026919677798596660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134154915823764) (lf 1022425978204897318) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007251) (lf 7969930279830390702118) (lf 2007251) (lf 2007251))) (node (node (lf 3825410071) (lf 1135020364721520718) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 1144016568389943354) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701903) (lf 7969669056758351577100) (lf 69825498701903) (lf 69825498701903)) (lf 14093884496544365527102)) (node (node (lf 6509830169) (lf 1135039056419192944) (lf 6509830169) (lf 6509830169)) (node (lf 15369543875) (lf 1035953265466703962) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 107761669537806) (lf 135805324288167) (lf 135805324288167)) (lf 3522871))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 8265069182209072152622) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609439662223) (lf 1022431474689376278) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927727) (lf 7674593220167616217120) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731791) (lf 98964099989511) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 1135009369000722486) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 1022439173552586808) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 114361021104176) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563942553) (lf 1135024762902249558) (lf 14563942553) (lf 14563942553)) (node (lf 1126002723126591642) (lf 9298122896727891165262) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 8560036924712169029644) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 9297942734051098345516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 8855464099248444571744) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 84672327663636) (lf 66527500738633) (lf 66527500738633)) (lf 3195205))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 8486511175887282241582) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206735) (lf 1022435873004388378) (lf 15101206735) (lf 15101206735)) (node (lf 62129722695761) (lf 114359947362336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879587985) (lf 138546787041285) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447603) (lf 8053801014) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076770979996205891734) (lf 1859646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 114361826410556) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093861909) (lf 138546787336197) (lf 4093861909) (lf 4093861909)) (node (lf 139100906021045) (lf 9298239990318203011150) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709958062288) (lf 118756651761676) (lf 123709958062288) (lf 123709958062288)) (lf 3277079)) (node (node (lf 88859811084653856798556166) (lf 837764096744439852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 9298240003512342544486) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 101165002326036) (lf 909421) (lf 909421)) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 9371954890327439704108) (lf 11342766245) (lf 11342766245)) (node (lf 14027415693) (lf 1022435872064864268) (lf 14027415693) (lf 14027415693)) (node (lf 2056395) (lf 936831191234363414) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 1144008872278605868) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 837768492777685044) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 1022408385884373028) (lf 1728659) (lf 1728659)) (node (lf 958547) (lf 8191147093527231856678) (lf 958547) (lf 958547))) (node (node (lf 12147957909) (lf 1144016568860000314) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 9298086856935755857978) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376087579) (lf 6124958620587021942796) (lf 6376087579) (lf 6376087579)) (node (lf 2089211) (lf 118761215164496) (lf 2089211) (lf 2089211))) (node (node (lf 14966595727) (lf 125353252028516) (lf 14966595727) (lf 14966595727)) (node (lf 103366442483872) (lf 9298194958719975735382) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108474179749) (lf 8560036925811680657422) (lf 128108474179749) (lf 128108474179749)) (lf 3440943))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 1135002771930923054) (lf 3959775243) (lf 3959775243)) (node (lf 52232104501263) (lf 1022420479438716948) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941733) (lf 101165404979226) (lf 1941733) (lf 1941733))) (node (node (lf 9961448974183116652550) (lf 1144009971790233646) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 1135006070466101300) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1044959919260631078) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 6936804530807277813808) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 1144027563506122759) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 9371954898024021098554) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 8191048000041778364428) (lf 69825364418639) (lf 69825364418639)) (lf 140204511772910)) (node (node (lf 1843361) (lf 139646903238776) (lf 1843361) (lf 1843361)) (node (lf 1876165) (lf 1144039658134208602) (lf 1876165) (lf 1876165)) (node (lf 9076870068535266394310) (lf 118756785979406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277113))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 963865983809404974) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 15234940950) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 96767761055776) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 113258623778870) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1080977167783411766) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1022431477239513148) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 103366441533496) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644179) (lf 123154228576346) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 1035941170838716494) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690018385) (lf 96766418878476) (lf 53332690018385) (lf 53332690018385)) (lf 3326217)) (node (node (lf 125905692565667) (lf 8264952087519248678956) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 9298194964217533874272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 7969714097152671875092) (lf 132506789404901) (lf 132506789404901)) (lf 3211591))) (node (node (node (lf 1646727) (lf 113258757996549) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 8486529190285791756334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206729) (lf 16845586458) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992432) (lf 127554087092256) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 139646903238710) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 1035951066443415606) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 1022439174492110918) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 13288128574) (lf 7986667575) (lf 7986667575))) (node (node (lf 499739) (lf 139646433181701) (lf 499739) (lf 499739)) (node (lf 139100905971885) (lf 9372081009808703979598) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709555343520) (lf 666610814337318926) (lf 123709555343520) (lf 123709555343520)) (lf 3211553)) (node (node (lf 783718705347707014) (lf 8412643133699505373228) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 9372081023002843512934) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 936830091722735636) (lf 909387) (lf 909387)) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 1135001672419835948) (lf 11879653541) (lf 11879653541)) (node (lf 15906513037) (lf 1022398488803180558) (lf 15906513037) (lf 15906513037)) (node (lf 1941613) (lf 7969930271034297679894) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 837765197128482862) (lf 10403045515) (lf 10403045515)) (node (lf 1071953480082866318) (lf 927840485325258804) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14564352149) (lf 1022431475628900388) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 7674674288259443916838) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 113258623877198) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730988573316399126) (lf 9298122885732774887482) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1024091) (lf 78074720927756) (lf 1024091) (lf 1024091)) (node (lf 1139548161054703804) (lf 127557845188696) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14966513807) (lf 1144039658604183652) (lf 14966513807) (lf 14966513807)) (node (lf 13356277955) (lf 1135024762164019286) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 96766553096206) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211569))) (node (node (node (lf 303109) (lf 3359091) (lf 303109) (lf 303109)) (node (lf 11611234443) (lf 8264979110216524578862) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300559) (lf 1022439171136667668) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941677) (lf 10335272986) (lf 1941677) (lf 1941677))) (node (node (lf 11745239183) (lf 927840488210939956) (lf 11745239183) (lf 11745239183)) (node (lf 11879686289) (lf 9298167918430513791028) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 1022439173015715888) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056371) (lf 8191201142220318539824) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 1026938371710943318) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 1135009369001230394) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321431) (lf 720652910354235404) (lf 15101321431) (lf 15101321431)) (lf 3162371)) (node (node (lf 11208532131) (lf 1144052852743716988) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1144040757645852762) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 6789077440436839301140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955))) (node (node (node (lf 204807) (lf 3391869) (lf 204807) (lf 204807)) (node (lf 97318390292645) (lf 1008901980485795886) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 1022408385213284378) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 103364830920736) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 125353251864630) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579237) (lf 1008923970718318646) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 15235252284) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 118759604551736) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627475) (lf 125353386082394) (lf 12550627475) (lf 12550627475)) (node (lf 4094074925) (lf 1144027563506221134) (lf 4094074925) (lf 4094074925)) (node (lf 6510288929) (lf 8191201122429109239820) (lf 6510288929) (lf 6510288929)) (lf 3244303)) (node (node (lf 6641602578041397330052) (lf 94564040228908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 9372081019704308629600) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 90169885884436) (lf 132506789388489) (lf 132506789388489)) (lf 3342663))) (node (node (node (lf 1646725) (lf 8926461959) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 8855473078959908634670) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 1022418281220735008) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 8560081973902582349860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 102263641817146) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1135032458745249846) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438467608) (lf 1022439175163199568) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139654554501334) (lf 14898937918) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 4093911053) (lf 1026943869269082208) (lf 4093911053) (lf 4093911053)) (node (lf 69823216705583) (lf 1080981565830021206) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 82472901722126) (lf 811043) (lf 811043)) (lf 3195173)) (node (node (lf 1035923583015338118) (lf 9298122878036193493036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012101) (lf 1022395190134030348) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 114359142055956) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 1080958476085837868) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1022407284762116108) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 7305658333195195957270) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 94566926204972) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 1135002771931463726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 1022431475360464928) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587536) (lf 8191201135623248773156) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013756563) (lf 1080966174076698682) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 138546787582006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 15235481688) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466033208) (lf 122058944790596) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 499733) (lf 1135030260326170720) (lf 499733) (lf 499733)) (node (lf 12685025441) (lf 8855446079352376918102) (lf 12685025441) (lf 12685025441)) (node (lf 1876069) (lf 720654009865863182) (lf 1876069) (lf 1876069)) (lf 3227943))) (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 9297969756748374245422) (lf 15637881001) (lf 15637881001)) (node (lf 129756332376204) (lf 1022431474152505358) (lf 129756332376204) (lf 129756332376204)) (node (lf 7315693613) (lf 720660606935629850) (lf 7315693613) (lf 7315693613))) (node (node (lf 7453250302387237781643) (lf 1026916381478387758) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 9298122882434240004148) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443285653) (lf 1022418281623388198) (lf 16443285653) (lf 16443285653)) (node (lf 2023669) (lf 891803990382592038) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 1080977169192976462) (lf 1253401) (lf 1253401)) (node (lf 11511025036863824265240) (lf 1080966172667232314) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701915) (lf 8191020978444014092300) (lf 69825498701915) (lf 69825498701915)) (lf 14093884496544902529118)) (node (node (lf 122056529330318) (lf 1135033558861054054) (lf 122056529330318) (lf 122056529330318)) (node (lf 1459205866317692932) (lf 123153356161114) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108203214782563847118798886) (lf 103363622961166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473717))) (node (node (node (lf 1613957) (lf 3539315) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 9371783754641110941742) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 1022407285433204758) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 7969732118148251156512) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 1035926879268028468) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 102260621656118) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 124806918291512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 117656804851798) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450842) (lf 8412679181188222074958) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17114587351) (lf 90169349013516) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 8264925065921484406828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 139646433427546) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 6936669407425293664276) (lf 62129454243881) (lf 62129454243881)) (lf 3350935))) (node (node (node (lf 335889) (lf 3359103) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 1135002771931217966) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540187664) (lf 124804905025562) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040714415) (lf 10737926176) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 8926462006) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 125351037190198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 122052435230782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 12616974396) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093911067) (lf 8926462042) (lf 4093911067) (lf 4093911067)) (node (lf 12685107373) (lf 9298185947122674466894) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179297) (lf 9395748876) (lf 123710025179297) (lf 123710025179297)) (lf 3162391)) (node (node (lf 1368103) (lf 837764094731173932) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1135032458745413732) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 7674674278363839266836) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 8486511174787770613804) (lf 3825606697) (lf 3825606697)) (node (lf 1663115) (lf 124803965501452) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 7674674279463350894614) (lf 1958059) (lf 1958059))) (node (node (lf 1006739467) (lf 94566926450732) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 98962086740020) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 10738229280) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367650955440) (lf 122056797306916) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3556974613) (lf 102263642062906) (lf 3556974613) (lf 3556974613)) (node (lf 31339772796967) (lf 8265069188806141919290) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 15571116136) (lf 15101272265) (lf 15101272265)) (node (lf 1007707) (lf 122059079008326) (lf 1007707) (lf 1007707))) (node (node (lf 14966595739) (lf 1035953267547095140) (lf 14966595739) (lf 14966595739)) (node (lf 12617973920) (lf 9298185951520720978006) (lf 12617973920) (lf 12617973920)) (node (lf 107598678076771388835266596) (lf 8560027918612425900046) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440941))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 1026916379263418414) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 16845488142) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974509) (lf 91269800181786) (lf 1974509) (lf 1974509))) (node (node (lf 11611021453) (lf 1135002771930857477) (lf 11611021453) (lf 11611021453)) (node (lf 11879702701) (lf 1035926877187555380) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070428668052) (lf 1022431475763118118) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007219) (lf 114360350015526) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 1135020364855738446) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 8412724206189379584058) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938767) (lf 8559964867118130970636) (lf 52232909938767) (lf 52232909938767)) (lf 115457101795695841518534718)) (node (node (lf 1297089471455625232) (lf 1144046255673950320) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15369543875) (lf 1080989262411497562) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 108861181181966) (lf 128108608413863) (lf 128108608413863)) (lf 3178809))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 8486430111093989425198) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 1022435872735952918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 7969741125347505913888) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 1135006071070359604) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 1144016568389681206) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 12348842040) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 118759067680816) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 1144031962022789206) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 9371909873022863589454) (lf 1548349) (lf 1548349)) (node (lf 6510338137) (lf 6789194529629104635916) (lf 6510338137) (lf 6510338137)) (lf 3227913)) (node (node (lf 88255274378863047984037892) (lf 9371729710346070769708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 9298185957018279116896) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 6789122476433113088020) (lf 66527500738601) (lf 66527500738601)) (lf 3227973))) (node (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 8855446057362144362542) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 1022439171539320858) (lf 16174948559) (lf 16174948559)) (node (lf 62129722499121) (lf 8191327234213792120864) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14027071633) (lf 138547391594550) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 138546787336246) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 15235317828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 118759872987196) (lf 8523800631) (lf 8523800631))) (node (node (lf 221205) (lf 138547391594586) (lf 221205) (lf 221205)) (node (lf 12685058221) (lf 9372026966613175435342) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976446263456) (lf 122055186694156) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293463)) (node (node (lf 88859811120685952419553286) (lf 9297996777246626889772) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 9372026979807314968678) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 846758097967349780) (lf 893003) (lf 893003)) (lf 3473751)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 9298185928430976794668) (lf 11879653543) (lf 11879653543)) (node (lf 13624713357) (lf 1022439170599796748) (lf 13624713357) (lf 13624713357)) (node (lf 2056363) (lf 972859988790198294) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 810743599364210734) (lf 10403029131) (lf 10403029131)) (node (lf 792729753094504590) (lf 8264979113515059462196) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14430134467) (lf 1022420480512458788) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 8560081975002093977638) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 1144016568994218042) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 9371873833230728282170) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 639588117061419020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 122059750096976) (lf 2056379) (lf 2056379))) (node (node (lf 10403111055) (lf 125352379449351) (lf 10403111055) (lf 10403111055)) (node (lf 1597507) (lf 1080981566367072342) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 91268994875406) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457327))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1144009971319881774) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465414) (lf 1022425976996937748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 103364428267546) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593089371192508422) (lf 1144009971924451374) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686383) (lf 1144013269855060020) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587207) (lf 15235072038) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 7231952435987167510576) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 117656670388310) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 9298185936127558189114) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12913153249393756520526) (lf 8559982881516640485388) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 140204511772894)) (node (node (lf 1335331) (lf 139646433427463) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1080990361923141722) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 122055320911886) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309881))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 8265105211006091182126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125265038) (lf 1022405086678351898) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114734831) (lf 7969822190140798730272) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957261) (lf 117656804573238) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1135020364117164086) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1022435875286089788) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 936849882932035640) (lf 2072821) (lf 2072821))) (node (node (lf 3959644171) (lf 123151745499143) (lf 3959644171) (lf 3959644171)) (node (lf 4094124077) (lf 1080977167783510094) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018337) (lf 7231952416195958210572) (lf 53332690018337) (lf 53332690018337)) (lf 3244301)) (node (node (lf 125906229436579) (lf 9297969755648862617644) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 9298240000213807661152) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608659657) (lf 87970862596116) (lf 128108608659657) (lf 128108608659657)) (lf 3227975))) (node (node (node (lf 1187973) (lf 125353386082309) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486540) (lf 1026916380605972526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948553) (lf 1022407286104293408) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 8560036937906308562980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812127763) (lf 139647037456438) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 1080987063388209206) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 1044959921408114758) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783975) (lf 972891874627551294) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214764557) (lf 139646903238746) (lf 2214764557) (lf 2214764557)) (node (lf 1135011022429913260) (lf 1008923970718351446) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 8191020979543525720078) (lf 827491) (lf 827491)) (lf 3244321)) (node (node (lf 8486285992611741450374) (lf 9298086849239174463532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 1135039055815180400) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 1044916484390240276) (lf 909355) (lf 909355)) (lf 3227993)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 9372080991117006307372) (lf 12416524453) (lf 12416524453)) (node (lf 15906414733) (lf 1022401787338113038) (lf 15906414733) (lf 15906414733)) (node (lf 7584194661) (lf 114359276273686) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 927837189676056622) (lf 11476787339) (lf 11476787339)) (node (lf 1071953480082833550) (lf 9298086853637220974644) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14161584277) (lf 1022439172210409508) (lf 14161584277) (lf 14161584277)) (node (lf 811091) (lf 8560118003799113007142) (lf 811091) (lf 811091))) (node (node (lf 84023517546404981246148614) (lf 113258758094926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 9371909862027747311674) (lf 1515577) (lf 1515577)) (node (lf 1024097) (lf 5903624713299868942348) (lf 1024097) (lf 1024097)) (node (lf 139105000128700) (lf 127558247841886) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 87971266216078) (lf 1144039658738401380) (lf 87971266216078) (lf 87971266216078)) (node (lf 13624729795) (lf 9372081014206750490710) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 8560117990604973473806) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873))) (node (node (node (lf 565253) (lf 3391859) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 8412553062806469427246) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945543) (lf 1044959918052671508) (lf 122609573945543) (lf 122609573945543)) (node (lf 1957999) (lf 114359544709146) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 98964972716084) (lf 13892722831) (lf 13892722831)) (node (lf 16174686381) (lf 9371954894725486215220) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1044959919931719728) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 8560136023695180660784) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 1026938371845161046) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648939) (lf 1144016568390189114) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202833862863) (lf 7674566187574735667212) (lf 140202833862863) (lf 140202833862863)) (lf 3195139)) (node (node (lf 11476967587) (lf 1144052852877934716) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 131949449314394) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 7969669061156398088212) (lf 1908841) (lf 1908841)) (lf 3473723))) (node (node (node (lf 335879) (lf 3416479) (lf 335879) (lf 335879)) (node (lf 97318390292621) (lf 1026916379263713326) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 1022413882771505178) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 891800691847708704) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956877) (lf 125353386082358) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 1035945568885194806) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068487) (lf 16845865020) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007221) (lf 122058139484216) (lf 2007221) (lf 2007221))) (node (node (lf 12550627467) (lf 126452897726554) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 8855446074954330406990) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 103363488743436) (lf 6510223393) (lf 6510223393)) (lf 3260687)) (node (node (lf 8412490009117514285188) (lf 1008900880973873196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 9298194966416557129828) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388457) (lf 747678906165018644) (lf 132506789388457) (lf 132506789388457)) (lf 3440975))) (node (node (node (lf 1253521) (lf 783720902088310828) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 9298194936729743179822) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353737) (lf 1022420480244023328) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 96768029491236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 1008908580038639674) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1144039658134208566) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 1044959922079203408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528306077785) (lf 15570108478) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270349) (lf 1026943869403299936) (lf 270349) (lf 270349)) (node (lf 69823216672815) (lf 117655797973078) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 6125012664882062114830) (lf 1876195) (lf 1876195)) (lf 3227941)) (node (node (lf 1384489) (lf 9371909854331165917228) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 1022398488668962828) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 122055723565076) (lf 1958125) (lf 1958125)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 94566053789740) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 1022408384273760268) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 7674593214670058078230) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 1008900883457245228) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 1144009971320422446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151171) (lf 1022435873407041568) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919587504) (lf 103365099356196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161240211) (lf 1080966174210916410) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 139646433427510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 1044959923018727518) (lf 14564384921) (lf 14564384921)) (node (lf 113643491687329514818043960) (lf 127556503011396) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 499725) (lf 1135030259721961479) (lf 499725) (lf 499725)) (node (lf 12416589985) (lf 9298167937122211463254) (lf 12416589985) (lf 12416589985)) (node (lf 57731139018789) (lf 7674566188674247294990) (lf 57731139018789) (lf 57731139018789)) (lf 3260711))) (node (node (node (lf 1204363) (lf 3260777) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 9371756733043346669614) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129755929673868) (lf 1022435872199081998) (lf 129755929673868) (lf 129755929673868)) (node (lf 8389500973) (lf 87971265249306) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 1035923580733145134) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 9371909858729212428340) (lf 62125695688721) (lf 62125695688721)) (node (lf 134154915823812) (lf 1022420480646676518) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056437) (lf 936839987327385638) (lf 2056437) (lf 2056437))) (node (node (lf 1677910037) (lf 1080977169327194190) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289750265880) (lf 102262635184186) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690001999) (lf 8559955859918876213260) (lf 53332690001999) (lf 53332690001999)) (lf 14093884496544902529086)) (node (node (lf 122056126677134) (lf 1135033558995271782) (lf 122056126677134) (lf 122056126677134)) (node (lf 13490495683) (lf 1135030259721961562) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563297027211302) (lf 1044913185855356942) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 7896134300734210031662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609439695047) (lf 1022408384944848918) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 90170691190816) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 1080962875541815348) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1008908577555300406) (lf 3691421747) (lf 3691421747)) (node (lf 122610110882003) (lf 1022425979412856888) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389599349) (lf 108863462883376) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563877013) (lf 1135024762163740677) (lf 14563877013) (lf 14563877013)) (node (lf 1126003273486385306) (lf 8486466157483194499150) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17114587343) (lf 747674508118507532) (lf 17114587343) (lf 17114587343)) (lf 3383707)) (node (node (lf 1351717) (lf 8855220876281263800364) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1144052852273938522) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500754985) (lf 8191048004439824875540) (lf 66527500754985) (lf 66527500754985)) (lf 3547567))) (node (node (node (lf 598033) (lf 3383707) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 1144009971320176686) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078722576) (lf 1022425977399590938) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1974385) (lf 7969930276531855818784) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 8053506055) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 126450683035702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 124809468690494) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 107764756545596) (lf 8121147447) (lf 8121147447))) (node (node (lf 270363) (lf 8053800967) (lf 270363) (lf 270363)) (node (lf 16980091067) (lf 9298194954321929224270) (lf 16980091067) (lf 16980091067)) (node (lf 123710025113761) (lf 8560181039900245147660) (lf 123710025113761) (lf 123710025113761)) (lf 3211543)) (node (node (lf 56628540203047) (lf 8264979109117012951084) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 1144039658134372452) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110232232) (lf 7969822183543728963604) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3260753)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 8855446056262632734764) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1022425976460066828) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 101165136543766) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 1135001673023848492) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 1135006070465806388) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761491) (lf 15235022880) (lf 1761491) (lf 1761491)) (node (lf 1085497268139327664) (lf 127554355527716) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10182836929063844724740) (lf 1135009369605242938) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 8412643141396086767674) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272217) (lf 16846225512) (lf 15101272217) (lf 15101272217)) (node (lf 1007675) (lf 127556637229126) (lf 1007675) (lf 1007675))) (node (node (lf 10805764239) (lf 1035953267681312868) (lf 10805764239) (lf 10805764239)) (node (lf 12617908384) (lf 9371972927815693402198) (lf 12617908384) (lf 12617908384)) (node (lf 130307766132901) (lf 90169483231246) (lf 130307766132901) (lf 130307766132901)) (lf 3457325))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 1035923578652377134) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1022401787740766228) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 8191147086930162090010) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 1135002772535476270) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 1080962874132348980) (lf 132503030849709) (lf 132503030849709)) (node (lf 134154513055892) (lf 1022435873809694758) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056439) (lf 122056931524646) (lf 2056439) (lf 2056439))) (node (node (lf 2214797333) (lf 1144027563506122757) (lf 2214797333) (lf 2214797333)) (node (lf 101716906541208) (lf 8855446063959214129210) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364451415) (lf 82472767504396) (lf 69825364451415) (lf 69825364451415)) (lf 140204310388959)) (node (node (lf 1319065) (lf 138546787581957) (lf 1319065) (lf 1319065)) (node (lf 1646789) (lf 125352379449434) (lf 1646789) (lf 1646789)) (node (lf 131407143297191) (lf 7969930266636251168782) (lf 131407143297191) (lf 131407143297191)) (lf 3211577))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9298086850338686091310) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 1022439171270885398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735087) (lf 7674638256163890004000) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 1144013270325116980) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 113255738097718) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 15235219512) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 122057602613296) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822190145161576596) (lf 1144031962157006934) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504365) (lf 1008919572671840334) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 8191147079233580695564) (lf 6510338129) (lf 6510338129)) (lf 3260681)) (node (node (lf 125905424130211) (lf 6862999537914772619308) (lf 125905424130211) (lf 125905424130211)) (node (lf 7896134315035445444742) (lf 9371972933313251541088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 6936696429023057936404) (lf 66528037642281) (lf 66528037642281)) (lf 3260741))) (node (node (node (lf 1253511) (lf 3506559) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 9298167915131978907694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448465) (lf 1044959918455324698) (lf 14027448465) (lf 14027448465)) (node (lf 62129454063665) (lf 118757993938976) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 138546787041287) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 139646433181750) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1022431477910601798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 122058407919676) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093861901) (lf 138546787336199) (lf 4093861901) (lf 4093861901)) (node (lf 16980091061) (lf 1135020364117508174) (lf 16980091061) (lf 16980091061)) (node (lf 123709958062240) (lf 127552744914956) (lf 123709958062240) (lf 123709958062240)) (lf 3326231)) (node (node (lf 127005338443943) (lf 9371783753541599313964) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 1135033558257041510) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 8560136008302017871892) (lf 892971) (lf 892971)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 9298194935630231552044) (lf 12416524455) (lf 12416524455)) (node (lf 15906513093) (lf 1044959917515800588) (lf 15906513093) (lf 15906513093)) (node (lf 1663147) (lf 10066837526) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 95666437537838) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866342) (lf 9297996781644673400884) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134419) (lf 124805576114212) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 96768163708966) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 963883578881130574) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 963872580879171642) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402715) (lf 7674485122781442850828) (lf 8389402715) (lf 8389402715)) (node (lf 14020088513050675347516) (lf 127557308317776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966546583) (lf 1135032459349426276) (lf 14966546583) (lf 14966546583)) (node (lf 4765294659) (lf 9298239994716249522262) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 8191147080333092323342) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522863))) (node (node (node (lf 106501) (lf 3457393) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 7600896323561772761134) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644899552838074382) (lf 1022431474555158548) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2072813) (lf 999883785980330010) (lf 2072813) (lf 2072813))) (node (node (lf 81605370723237347941498886) (lf 98964972421172) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 8486511179185817124916) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587159) (lf 1022425978875985968) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056419) (lf 8560118009296671146032) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 117656804606038) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 9298194943326812946490) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025162959) (lf 84671790792716) (lf 123710025162959) (lf 123710025162959)) (lf 140204511707358)) (node (node (lf 2617548835) (lf 139647037456504) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 126451891093594) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 127552879132686) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 9298122879135705120814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092016033906830) (lf 1130491477735243802) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 101165807632416) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288604689) (lf 8926216246) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 1144027563506122806) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 1022439173821022268) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 12348538936) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107389979) (lf 123154362794074) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 113257751461966) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 7969822179145682452492) (lf 53332689952801) (lf 53332689952801)) (lf 3162383)) (node (node (lf 99517413531813) (lf 9371756731943835041836) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 9372026976508780085344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 6789140490831622602772) (lf 132506789404873) (lf 132506789404873)) (lf 3260743))) (node (node (node (lf 1253509) (lf 126452897726469) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 9298185929530488422446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16175079633) (lf 1022408385615937568) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488242360368) (lf 91270471270436) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 927843786880041018) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 1135030259721961526) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882073) (lf 15235334214) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783959) (lf 13959299134) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093911061) (lf 139646433181703) (lf 4093911061) (lf 4093911061)) (node (lf 34638576148527) (lf 1026938369496268886) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 8559955861018387841038) (lf 843875) (lf 843875)) (lf 3359011)) (node (node (lf 1035920284480454790) (lf 963864884297777196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 9372081028500401651824) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 9932619796) (lf 811051) (lf 811051)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 810743594062610478) (lf 15637749925) (lf 15637749925)) (node (lf 129756332376260) (lf 1022413881966198798) (lf 129756332376260) (lf 129756332376260)) (node (lf 8389533805) (lf 118757322850326) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 963865986829303854) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 963869282344288308) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443449541) (lf 1044959919126413348) (lf 16443449541) (lf 16443449541)) (node (lf 811059) (lf 101166210285606) (lf 811059) (lf 811059))) (node (node (lf 10256777044238889312262) (lf 1008919575154917454) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 66524279136309) (lf 1008908577555562554) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (lf 139105000063164)) (node (node (lf 999887088542466190) (lf 1080990363332509798) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14161600707) (lf 1026943867054456922) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 101164599672846) (lf 1892455) (lf 1892455)) (lf 3375413))) (node (node (node (lf 1155205) (lf 3424627) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 8855274920576303972398) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 15234924564) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 118757591285786) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 1008905281503756340) (lf 11745222795) (lf 11745222795)) (node (lf 16174686377) (lf 9298185932829023305780) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 11811971120) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 103365904662576) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 1035945571099918422) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 9372080998813587701818) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321423) (lf 87970325725196) (lf 15101321423) (lf 15101321423)) (lf 3260675)) (node (node (lf 12013838499) (lf 783720896786710572) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 1135039055815114842) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 8559964871516177481748) (lf 62129454243941) (lf 62129454243941)) (lf 3506491))) (node (node (node (lf 598023) (lf 3441021) (lf 598023) (lf 598023)) (node (lf 95119232770189) (lf 1035923578652672046) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 1022418280818081818) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 936836688792502304) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715087) (lf 126452763508790) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286613) (lf 117655797940278) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 124807857881150) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 131950321729626) (lf 102264984453258) (lf 102264984453258)) (node (lf 8389107765) (lf 9298167932724164952142) (lf 8389107765) (lf 8389107765)) (node (lf 53332287299617) (lf 936825693676224524) (lf 53332287299617) (lf 53332287299617)) (lf 3326223)) (node (node (lf 8412526037914533249156) (lf 1135001672419295276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 9371981942711529554020) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461640) (lf 91269397528596) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457359))) (node (node (node (lf 1384593) (lf 810742499852582956) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 9371981913024715604014) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353681) (lf 1130506871300915232) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 6936804524210208047140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 1008908580172857402) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 1135033558256894006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297584074776) (lf 15235416144) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 7969930296323065118788) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 499745) (lf 1035951068658057312) (lf 499745) (lf 499745)) (node (lf 1432179320012849198) (lf 1135024762163773526) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1892579) (lf 693632412101591054) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 2751782949) (lf 1008900880974168108) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 1022399588180606988) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 127553281785876) (lf 1941731) (lf 1941731)) (lf 3440987))))) (node (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 1135001672419590188) (lf 3825541157) (lf 3825541157)) (node (lf 1695947) (lf 1022418279878557708) (lf 1695947) (lf 1695947)) (node (lf 2056431) (lf 91269531746326) (lf 2056431) (lf 2056431))) (node (node (lf 7379454317793767374980) (lf 1026915281966759980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 9372080992216517935150) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151123) (lf 1022439171941974048) (lf 5839151123) (lf 5839151123)) (node (lf 8892402629997261095088) (lf 11006361636) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7748434236364146507923) (lf 102263507845178) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1144052852273938486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 14898978910) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 114362497499206) (lf 1024123) (lf 1024123))) (node (node (lf 10805797015) (lf 1135030260460388448) (lf 10805797015) (lf 10805797015)) (node (lf 103366442483872) (lf 9371954913417183887446) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076773038304280644) (lf 7969714093854136991758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 95663551856686) (lf 1400875) (lf 1400875)) (node (lf 129756332327052) (lf 1044959917650018318) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175177957) (lf 90170288537626) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652990688889487364) (lf 1080959577006932014) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 1008905279020679220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761350267028) (lf 124805710331942) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007267) (lf 11140579366) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 113257751363591) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 1135009369000984634) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701911) (lf 81373255860236) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902398014)) (node (node (lf 1318945) (lf 1144040758250029158) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 1144037459110920282) (lf 1614019) (lf 1614019)) (node (lf 131407277777063) (lf 9529966606) (lf 131407277777063) (lf 131407277777063)) (lf 3473719))) (node (node (node (lf 122887) (lf 3375481) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 927837186790375470) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 1022425977131155478) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 7305658338692754096160) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 98964972961844) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 102262634922038) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 1022435875017654328) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131109) (lf 7969930285327948841008) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 1135024762768031830) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 963883578008715342) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621446862) (lf 7305658327697637818380) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3178761)) (node (node (lf 55528894341157) (lf 783720901215895596) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 8486529217773582450784) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642341) (lf 8559982885914686996500) (lf 66528037642341) (lf 66528037642341)) (lf 3178821))) (node (node (node (lf 598057) (lf 3408255) (lf 598057) (lf 598057)) (node (lf 103915728511117) (lf 8412724199592309817390) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 1022431474957811738) (lf 14027448521) (lf 14027448521)) (node (lf 62129856716849) (lf 8191291205416773091360) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940557) (lf 9060679734) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 131948912263222) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 127558583386174) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 108864268189756) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111373) (lf 9060679770) (lf 1812111373) (lf 1812111373)) (node (lf 103916399665325) (lf 9371981930616901648462) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709622460577) (lf 114358605185036) (lf 123709622460577) (lf 123709622460577)) (lf 3227927)) (node (node (lf 88858040197222780681601030) (lf 8855274919476792344620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 9372081021903331885156) (lf 5973352521) (lf 5973352521)) (node (lf 1080992018976014504) (lf 8560117993903508357140) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 9298167914032467279916) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 103364159832086) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 1135001673158066220) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 1144013269854765108) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 16845635616) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 6789194543922755797030) (lf 974965) (lf 974965))) (node (node (lf 12147925139) (lf 1135009369739460666) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 927843785873408058) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905540248) (lf 5903597691702104670220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 8560262142076933308496) (lf 2072827) (lf 2072827))) (node (node (lf 14966595735) (lf 1080989263820882020) (lf 14966595735) (lf 14966595735)) (node (lf 12349472928) (lf 1035945570093285462) (lf 12349472928) (lf 12349472928)) (node (lf 134705812644005) (lf 8191102044336818536462) (lf 134705812644005) (lf 134705812644005)) (lf 3522861))) (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 95665565122606) (lf 3959775267) (lf 3959775267)) (node (lf 52232238784527) (lf 1022405086275698708) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 96767358402586) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 1135002772669693998) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 98964100300852) (lf 11879702697) (lf 11879702697)) (node (lf 134154915709076) (lf 1022439172344627238) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023651) (lf 127554489745446) (lf 2023651) (lf 2023651))) (node (node (lf 3825410069) (lf 1144027563976278094) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 9298167921729048674362) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451407) (lf 6789095450437302304780) (lf 69825364451407) (lf 69825364451407)) (lf 1148555360443678942)) (node (node (lf 1319057) (lf 138547391594616) (lf 1319057) (lf 1319057)) (node (lf 15369576645) (lf 1135032458745249882) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 114358739402766) (lf 135805189808295) (lf 135805189808295)) (lf 3227961))) (node (node (node (lf 1171591) (lf 3473785) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 9371873826633658515502) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781587041621250719886) (lf 1044959918186889238) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449731119) (lf 7969786161343779700768) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 102263507337270) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 1008919572671742006) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1022425979681292348) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 127555160834096) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 123151745499141) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 1026933971449757774) (lf 4094124085) (lf 4094124085)) (node (lf 6510338081) (lf 8560081960708442816524) (lf 6510338081) (lf 6510338081)) (lf 3293449)) (node (node (lf 99517413499043) (lf 810742496966901804) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 8855473106447699329120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 720657308400746516) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342661))) (node (node (node (lf 1384583) (lf 3539327) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 9371954891426951331886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 15234973722) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 122056528871456) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 138547525812278) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 1026943867054456886) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 1022435875957178438) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 127555966140476) (lf 7986798647) (lf 7986798647))) (node (node (lf 221197) (lf 138547525812314) (lf 221197) (lf 221197)) (node (lf 16980091053) (lf 1144027563506466894) (lf 16980091053) (lf 16980091053)) (node (lf 123709957996704) (lf 6124985643284297842702) (lf 123709957996704) (lf 123709957996704)) (lf 3178785)) (node (node (lf 127005338427555) (lf 927836087278747692) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 1144040757646000230) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 103364025614356) (lf 909411) (lf 909411)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 9298239971626505338924) (lf 15637749927) (lf 15637749927)) (node (lf 14027366541) (lf 15234859020) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023323630321834) (lf 108861718052886) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 95666571755566) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 9371783757939645825076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 1022424878559035428) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 7305739406784581795878) (lf 974931) (lf 974931))) (node (node (lf 10256632912558071889926) (lf 963883579015348302) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 8265105217603160948794) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794715) (lf 8190993956846249820172) (lf 794715) (lf 794715)) (node (lf 139105000128748) (lf 122060286967896) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14966546575) (lf 1135032459483644004) (lf 14966546575) (lf 14966546575)) (node (lf 5570601027) (lf 9372026971011221946454) (lf 5570601027) (lf 5570601027)) (node (lf 8707908163813707907236) (lf 8560081961807954444302) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178801))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (node (lf 12550774955) (lf 837765194242801710) (lf 12550774955) (lf 12550774955)) (node (lf 122609573945547) (lf 1022435872601735188) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484269) (lf 1044919782925123610) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961593105863866925062) (lf 837768495663366196) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030833321) (lf 8855446060660679245876) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775721031) (lf 1022431476434206768) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 101166881374256) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 1008923973335646294) (lf 5973155865) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 9298239979323086733370) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202833862871) (lf 6936696424625011425292) (lf 140202833862871) (lf 140202833862871)) (lf 1148555360443678942)) (node (node (lf 87650737709102135901454371) (lf 1144052852273938437) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630687948871) (lf 1135033558256894042) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 5903633724897170210836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391803))) (node (node (node (lf 139271) (lf 3375485) (lf 139271) (lf 139271)) (node (lf 90673421238057828838834188) (lf 9371909855430677545006) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1022407285701640218) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 846764695037116448) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 9060433974) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 117653784674358) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 12617277500) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007269) (lf 114361557975096) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707979) (lf 125353251864666) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 1135020364117262414) (lf 8389107771) (lf 8389107771)) (node (lf 6510288977) (lf 101164465455116) (lf 6510288977) (lf 6510288977)) (lf 3211535)) (node (node (lf 125906229502117) (lf 837764092583657516) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1135030259722158176) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 8560027921910960783380) (lf 132506789404841) (lf 132506789404841)) (lf 3293511))) (node (node (node (lf 1384581) (lf 131950455947269) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488437388) (lf 9371972905825460846638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206673) (lf 1022413883174158368) (lf 15101206673) (lf 15101206673)) (node (lf 13577312604388730732592) (lf 6789194542823244169252) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 963872583899070522) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1144037459110920246) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769369) (lf 1022435876628267088) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 14496235582) (lf 16577781975) (lf 16577781975))) (node (node (lf 270357) (lf 139647037456474) (lf 270357) (lf 270357)) (node (lf 69823216705591) (lf 1035945568885227606) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 81373390077966) (lf 811075) (lf 811075)) (lf 3178789)) (node (node (lf 1035923583082487942) (lf 8265105209906579554348) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270277) (lf 1144052852273938552) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 8560181044298291658772) (lf 614443) (lf 614443)) (lf 3342681)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 6862999539014284247086) (lf 12416589993) (lf 12416589993)) (node (lf 114362766885004) (lf 1022418280012775438) (lf 114362766885004) (lf 114362766885004)) (node (lf 7584194605) (lf 122055857782806) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 95666572050478) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 8265105214304626065460) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 15235055652) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 7305757421183091310630) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 1008919575289135182) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 1026922976333479994) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (lf 1139548161054703804)) (node (node (lf 122056529363094) (lf 126452763656294) (lf 122056529363094) (lf 122056529363094)) (node (lf 8338874188302428700867) (lf 1035951066443415642) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 8191201123528620867598) (lf 57731273252903) (lf 57731273252903)) (lf 3391797))) (node (node (node (lf 1220741) (lf 3473779) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 837765196256067630) (lf 11745452171) (lf 11745452171)) (node (lf 131406606508239) (lf 1022401787874983958) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523751535) (lf 122056126218266) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892706443) (lf 1026919680013271092) (lf 13892706443) (lf 13892706443)) (node (lf 16174686353) (lf 9298194940028278063156) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 15235153968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 999895880608235568) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 1080981567239487574) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 963883575995449422) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114603743) (lf 6789140486433576091660) (lf 17114603743) (lf 17114603743)) (lf 3416479)) (node (node (lf 11476983971) (lf 6862972516317008347180) (lf 11476983971) (lf 11476983971)) (node (lf 118210990497987) (lf 1144046255204073562) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500755045) (lf 82473304375316) (lf 66527500755045) (lf 66527500755045)) (lf 3522875))) (node (node (node (lf 139269) (lf 3473789) (lf 139269) (lf 139269)) (node (lf 103915460059277) (lf 1080959575597465646) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192721) (lf 1022420479841370138) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718415) (lf 972865486348337184) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456911) (lf 126452897726518) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 1135024762163740726) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 124808529051710) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523817079) (lf 972880879511126076) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214813717) (lf 131950455947354) (lf 2214813717) (lf 2214813717)) (node (lf 8389107757) (lf 9371954909019137376334) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738332016672) (lf 999876089398935564) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195157)) (node (node (lf 8412526040113556504708) (lf 1144008871808253996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 9298240002412830916708) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461608) (lf 8191147083631627206676) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490127))) (node (node (node (lf 1646737) (lf 94566925910060) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 9298239972726016966702) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855446076609906933904) (lf 1022424878290599968) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 7231952429390097743908) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1144040757645852726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987383320) (lf 1022439175700070488) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496543863466164312) (lf 8560226106682844512324) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4093812749) (lf 1080987064797626464) (lf 4093812749) (lf 4093812749)) (node (lf 12685090993) (lf 1144031961552732246) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 8191048001141289992206) (lf 1859779) (lf 1859779)) (lf 3162407)) (node (node (lf 3288670247) (lf 1026915279752085548) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1022401787203895308) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 6789122477532624715798) (lf 2056429) (lf 2056429)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p28591 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x418e0f285a291f7146c47d5061857609da82fc64d0e4b1c1c3924f8d825e3e323c8c7910505417636586210e2b1c1c38a505b857608dc138478d906e1e3282cce851bde0b7c7685057807a010c23a84269e5f08b479750559a7a059c7124f958caa11bc3444e618ca21a12392c7151f2a1c923eec8370fb937ce29687229ac337cc6b081731cc1131e26386c0902f1c34116837506611e8e1718817106e1e8a829c03d00820ab41198270a0a32054426878aa09f182c344504d8f261eea41ec84d090220f2825c1fd19610d261448348a09319542378682a08f194c398481d8cae0acc34247db903a21343ed5045906e205a821c6450b411d2e422874b00d11d2603487490391410640a884d10b940fe09e8086a07b132c26981a2a0771fbc3b1c8530ec540660a390189077216c41d86a0a07310b425d8916a04340843b3475f90aa1d7a5c3c0f102312d2e5c3851f0a42148c5a54b87a0722d7c2958b86a07314b42978b40a06f2d342988b72a06b2dfc2928b58a067149c2948b3ea0632f64817cba50a5a2e1223ec47d010d40b61bd8a40a02b2b2480a8b06a0570b1c1648a8ca05321a43d2c84d0f49409e3679025909a20f641e86a0a047219c171879f90b61e7a3f9c8450fe51d564298754a04321143b94ffda0423ff45be50218a5a14c45ab501f903e1eea80ec375160d1fae37684bf0fd6168280dc149203303a4043501786ee40561bc8a30a02703ac04350118a462dd24acc95912ae021a807c97912f6021a3a4c7790e91403627f874d80d21d343fa500b87ce04d42ae84ff08ca40263f988450fc5401e021803d084140161bf8684a007013c14e477b908a1dea4cdc9991336021a800c0e1010d3ffe0a580869ffb14bc5a44ffb857e0af40434ff9855a3fde32b8298895f08140e444a7894e1aa42574ff5873a0e642524ff385a60b447dc4f538e223d4a7f8c7bf0f8a200a7f7c7110de6196439847278e1a0ddc3934f978e1e3e5a7eacfd50e611fa642687e88fbf203c3ef4fed9e06161474548278c7e14b437488269fd703b40434fe98f8a1efa7cdc2ab0531207e41b881e90c714fc79047b58e1a0ddc7cd472590c61ed438487250d320cc27f3cf4b10ad1c6e1b2871a9f3b15d47ce4fe5876e16827f1c6ab05a212941d380308e3318a438c4fe188d6113a7efc40708393cf61fc8086868b1c4c1a2471b8e261c6c38e86ab1e793f763a680688f5f21143d74fdb843a17923d9c8090f653f662d585e29faf18ac3414fd58d660d0242cc63f0e4520ae32b86888bf320ac2fc472f8dea1cba39fc73f10b13f4e389823d06893f4611e86169f9f03042284fcd87621072406c6ab0d7e12a23fcc8650ff11ca638487288e6b194c39a47278dd61c9a3a0c7411019357e0b68d5e9f97123c24880309f931c4c1a444eb8e261cda272c4eb0d6213927e3c64d0e121bac1bd8724881b103c20680309f8b1c2437386450e4916962ba85a49f8715f432d83cb0dee16e27e0c4071ef53efe10b82110b293c8e2be858103e5209e79187228e8b1d1441385f890031d044004fbd8a1a021a7ddc85b0ff53ee6205840900613d1e7a387fa9f6f3e8c4344fb58afe16040184fb38dd214c43914fb18c6a1c727d7c85910b620c27d6cf1d105d3dee31c8f7a9f5718fc7d4c7090e493e9e0608fa5847a0a623cacf9510c51d0e3a187948f231e447d1c84d10393e8611682829f3f08a41508282905320a42fc4f9d876e16923f5c81f106e1faa79fcf3f0e553d060aa8f409f370b241984f99845a0b2419c47238e121c8a7cbc6d30e2d3e5643288568f2720dc3c94f9383e219740fa4f9180a607c432e8f589f1f00f407d81129f1b0c9403487b10e9b20b43a64f8b87320f3a2d3c0530b4e0a340f94307808208440dc81dc85fb0bf43558306815b00f413380ac81f703ec07c86c09f130b2c1a04f87898a13343604f85807e050c0434f838372076a7c0c6310c5617827bfcc8107b6320a222c44507360f322efc5df1efa0f4c1e8843b073210727bec3ed07de10722efc4450bbd3dee38982370c2d3de632d8f77880e185a7b7c0531edd3dd60298215010d3dce07b81129ee3082c191479981ee050c0894001840a002c000824b03921e641534f6f83ea00bc1e84f6d89b6135c3604f6b87de10ec23f4f6980aa0fcc0434f679ce219b47344f65807a3d7a7b1c57d0e221bcc3604f6184d63d6a7afc0f705ee044a7aecf5b0c7209ba7adc03d01591e663cc877990aa1de27acc21100a606e40fa4f5780a6084c0fb4f5588e2021a7a9c6610e613d46387862f0da21c627a7c3fd010d3d3633184549e9721943da4f498e120b2437583391e6a1c927a3c73f10cd3d161e280309e871c4c11b836306893d0638483790c9a08b43948f3f9e6a0cd2795c5730d9e188c7954f3d8c060d0279dc70f0c6e1b4c1b787189e730b2c18245938af6164a79bc70f0e353cc62bd83b10b353ca6366862506b61c523dbc7091e621d1442b8f290f6e1cfc43387270e521a3c2f487149e530ccc3498f289e6b219c799c85b0f6d3cc638487b510c60ccc34c87269e5f0b1c1984f2d8a2e2eca38fc70f0e3d3cae0e3858a9e530cd42f687149e4f0fe42f24f258eaa214c3f04f238bf2219c414c85b10513c8638887349e3f0b2419b4f1d90ca218a2efc39b07a917762ee80850bbd) (q (ReplayFast.packedGroup 6 0x44ee1b7871ea27307142c451378cb61bdc1e585b0a26b0ffc2f35133838e1b3c2c45131858a4092897c5f7067144b61a88844a2570d8c87851298daa1c7a893c6e12049449636a836d0e3d448e1198298a2430b2c84a8f88a1ff1ccc79086b321fd439623484070cb6439288fc6d90b2544760488030a237198439b511986c23c843058f8894f3193453c511785560e3288ac1d70b29444e7db9062a2231bdc2d9510f85960d0a886c2430689442e2dd85b2a21308f48715107873212aa882c2c90665440e0718420a20308540fb50ff8c160d0287ec48d095143ee1d384a4a1f30b2c18050f783ae43d6319859aa1e7198c30b50f1846e0d02877c2cb0d8143b611b90e2a1d709041218fcaa1d302547ad50e7839e09ba872c3cb0895438e1b08f88a1c31bcc32c8736a1bf009c16a50dd89de1bfa86dc7950e29436632e85b0a1af06f40ec50d387320f32868cae721a2434a86ac6590de60fc41ff85b0a1a72b9c28c90431601434636985191601433e24684a4a19b085c0f850cb8bf6180422550c987461f3c03450c790aa431637f90c3901e211a1d7c631075e164a860c83b10cd42fe18d82fea17b1cfc42450bb8296143a85cc2230bc142de36385bf0e0142d614c829b047607d23cdc79b0e8d42ce0a1811281f703ec0894e559ce239b437e8e54a1631d1c3cd82a8a15f11a42b74f499e923c6a856c3b109491d5e39d8756a1571d8c39e50a98dae164a853c469214b101c7e6c6311f990ac6234840708950abe15882af010d428e330872ea1431984790508d8c621b5c1d88592a0c31bd47a9505b89e23c5a821c6350e2d4066265850ea0170ecc2d04fe58da218bc38b41e1843207827f1c2210bc13f5615c82b5010d3e7e27886fe9f3308b419c4f8f844217927afc65f0e6d1136304844c9e933b6c37e8f169e5f0e641e84f1f8b7e1bfa5c3c2d31fc5209e38488268fd715d43f5486582823e3a42dc0d7201521563768fe490a71c447ea45df80aa177a426c3771e91212e2ba908c86931c4c1a448458e1a3cba421c049170d21062ba9042907f18b483048398c5a416a41bc21f203112be01c84ae906b190c7cf482d86ea3e62412c1431ebd0cd638683348b0f15cc2c345a18aea16820e5c0390395072601c81c8874700ec1d140a7806a029a08dc049023504660248118823b012408e41178092045a086c037021902c602380b0816b011c05a40b3808e02ca05bc047016d07a602581e883cf012c0f341eb809607aa40cc70d1e3d0eee02683ba877b01341de43b9809a0ee22d1c5750b45204e42d88128e9f21943a741b790ca06da407c8651031004e41680128f9b20b43e64785905a1e123f2c82d10491d6e416875a8fab20b43f247d3905a1f523e5c8450f951e0e42287828ecf21143b347c5908a1f4a3d4c7c50f511e3e3e2878e8fdb203c3f645f9906e17e240ac8371069202e426884a8f4321343d04809909a20523e1c7c310151f3e3e187ce8fef1f0c3fb47e78f861f9a3ecc7c30fb11f0640487c08f3720243cd478790121e1a3bec8090ef91cee42a873a8f9321543e4473990a61ce23bfc8530efd1a8642186a08eeb21043504751907e1a823a7c8390d4106de3ba81b680d31d4403447478e9e01a239ec74700d1004e39e80128e771cec0094f3f86f219343848155045a3cfa3dfc7bf0f8a21bc39547fb90ce216c3fd851286631c3419843398e1a0ce2199c70d06650cde38683368e571c2439545138e16144a2c4c5730b11162e2b9858aa117015484550718afe41c2823c711208d41be235906ea0db18ac83650578c56415a7fcc2331ff11cd638887348e331c3c38c472f8e221cba2d3c2130b4d3e461088f909f27014c7c940ad81ca02b27dfc57b1f7d3e2e02a8f8a9f4f198c7d34fb18e1e3ec27d9c64b1f653e263898f88888b01542224f8384223e0a3ccc03f0f313dce01f8f729ecb050c7b241f180a607c20f9c05303e507d602981f483f3014c0fc43d180aa0f421eac05507a90f3e02a83ce879b01541e643d380aa0f4a399c7110e651cc638887308e6f1c4439b41f780a607da0edc04103b5070e2c081c2873f15fc1cf4113807e044a061c04f018516e62be85b88243014409045958af616522ccc57b0b3116de2be85b68b6b15f42da45b38afa16ca2d8c57d0b61076602081d883c301040f041dd808207720efc04103bd0d06389834086871c4c1a143478e260d1a794c7071e51165e2bd85968b3715ec2cd471d8e1e1c7238bc70f0e2d42163839084a0a718b48294f2380a63c8a84fc24f0496350a39cc739002542762038422813b027430b509b83ca170475750999d9e3b2c37e8eb6a12f1b04083908ea12b183c12182410d82424e24984950061424672c8ee90aba3baa847c60f0c1a028c7da508d8c8a168a845c39b079d42260278053052d421e31181c704a5421638587091789420e02a84e4a1031b9c3748b90a0ff369c13e8ea6a0e741dc839507d9c5e05846a8507b8c9a191453d5079891a12aa83bc52920eb148c5ab507396ba14bc5d2440f881e02fc051507187e20fdc1cf506f8caa396e20384509b07396c6c1842d1cb935ce2b8818b0ad1345e6bf8d7302ce345a836c65508d61a22835c15512e541a61bc837511e1419e43f887b06ea2202831c5750c921bbc831505f86f2417a832c1b1071d) (ReplayFast.packedGroup 6 0x30ac0268dab09ba16bc3f8810109f91fc60268dab0096364c26e85ab1b6a16bc02c8c2b18521aac36b91a7060e36746c687f11b62125c2508da9118235da43cc6330b2513760258d93009a36ac6158c2909ba07d401581c110f213647b7812090f301346d5804b1b2613740fa802b09fa36c47ac8d8d00b21b5c8d38d9d0fe236d41f985e28fe31b5c4c986fd1b52232425182df1aed13f609f916e89bb012c6c98f591b1a01346d58085010213746d884d307a200b409044dd8096364c10a8d9d042e36d404080590dfa232416f8d77027b03d408940598096364c0268dab022a30ac61486db00b2137426984d91b620b0c0e082cb027a07d40fc8217042a428c6da8d9d0dfa239448489b313421bac1bb831920523f1209ec04d1b5601640258d9309a636c426e8db30b560f2c8708db5027a08546ce86fd124e26cc2978964827b01346d580590db604f426984fd1b1236046ce81af10f104f60258d93185230ac0268dab0db6016426c81c109a6020409d81f509fa362202cc04b1b2601346d58059245204f409f8f6f1b3a36c42d586fd1b69016616b800700b248a408884451aee1fc43af810ca45348a436d804b1b2601346d58c2b185248aa222c05900ba04ec09f8d891b62111427f522d809a36ac02c805d0962134c27d8db0a45348a40268dab07e20fb404186db095612342488120a453020c36d804d1b5630ac61480f5245a36741769228a45b01346d583f1010a020c03f86db10f13f6610b8fd893271bf42c289928f9b1f343fa48c185be1614460522b824200b408085af07a136060258d93009a36ac6158c2909b2061c6c091a707020bb46d181691aed21e60258d93009a36ac6158c2910f207d401581c12453136409048799b62012c6c9804d1b5601446158c290b5616bc6da81010dfa048443c83c3010d136626c84e10d8113f60268dab185230ac27084d90d8212c46d884450096364c2d58db509fa1bf46ce91a705d20bb46d181751aed13f602b805900ba13f43f992278ee606aa7b7c08301023dba8b6c21503e916b607a8139024111160258d93009a36ac6158c290a9215742a98daf1b660fbc21d916d09ba11141e9802d005e16ac2d68121010201ec0f88f6b0c561a14143867ea44b04e409e8d7705be3672911c1b903b148860728f5a8b6f084c11085b6a43f0b441208340a43b0504089521b8b7243342d852198b3608742c952178c7209d290ac1451ee5470636391c09d0703ac076838c9ab33564741824d1d71440e0759102874b18ac23983a5084119fe33f867d0c2d484e028804f034948463758fa8a37746ec423520f8dae42b2906c62906ca1c72905c57d0dee44fa894c62906d244a289fc48d227d4826314871ca40f436c39152058c523e5a346cffb0d171a342fd868aa40718ac23a868290ab15d442a52018cbe1514275453b8a763c828ffc6f50e65431e32085750b82431a8fec80f10ad47ee42f88150cdd47e628091f4a3ef0f2c37b84e2a3eb06c42b64df38dd237ca8f9c4570b7619ba8f8c5c70dfd47be2e387009ef315f47bc51ed9fd221bc7d44f318dae3cc28f5d1bf0dfd47a637f90c30b41410e3699042a3cf3ea42f98330a3cb1c048f1c80b106547863148716a3bf14ec87051dd858a1d3a8edc22b066118d631a9124a3b316ec8ebc29f0ce147562dd908ca36b18fc36f85c7236a3ea28e9c4690362474629e856e9fbf11a47ef50bf90d621a4822880b0b121c040e290bea39f1b6c0eb86331e61473635982fea37b46f443551cb85f6129a8e4c1d70c6609ba8e3d16310d147162e38589237e1c028e1c48d0a1d47062e38586a37f204c4245139a08a44e28dec8150ce146ee78e8722a3731b341a88714a2c3149c8b051b7876212b288ac633222944863899120a36b3eb43374f2d9e5a2f3a8d9c28103cd46c60908101820203fc36047d98fb21d728d7c65d052946b6078810c884f17ec3048420883f109c300841ea3570b441208346a353167c0f451a7827a085419651a58ec6045a8d1c60323431854211519f8056009c0ae4f818db2166a7bbc3f30b563e047bb83cea33b1f643b64453872a0e8a226c44d08a5466e2ae8f16a33317948cbc0810a1d465603d850ea327039c23f5191822e003c0f34e5b8cbe396a8c7c6a30d6212a28c6c5fb0c12108a8c5c4bd1c3946260a4850e971f16f45c74a45948a147c2928a46948b29442908a44a30f19b478d5185810a01f423f518386520e1a8c0c637225145fe20884190c2d45f61038039009204a47ee517b844644d224bc497093a1b028bcc29d058145de21e80c28207040c049833d02b91d4640f8750a2eb040c3605173842207c28b8c5910bcd45be2698120a2db10ec26e83cc8d2b1a5434e916b9f5245a679a83309e8b424c8ab84e3023e3d128b3c21903b93cf60218f3ca2cb3f7403487690fb2046c00883b8a2c7202c38051618a4629428afc5270a5a2e728aec6e50dc62b7a820d0410b0d456e04780b2a2b30f9c67d5157a126139a797c3ed1e5d45564058868a02306d40e44b8d84c6076a5c0cb8d20222e028a9c237068945463af8764a29f1934395514d8daa0da4165871f0c060d1a8a5c2091fb9452611e8f530d663f228a3c343068a1acc3058730a28b08f47e451438c9a29aa84ad095068145063058fc8a27f1b6c360513d8c6e))) (q (q (ReplayFast.packedGroup 6 0x3d162a08f44a12b1c4c84a4b878d7e2e1a964c61d25a14aa611092a8a583158480c47cd87c61f32925c3d9249500160268004a18f1bb486351ed8dd647b295bc13725814ad61f392b6a50f0fac95a522b824e48aa91ec6df250d16be047923c89bb16bc26e519987fe466234ac5ef0d294ac616492d2a42318fc908524187d64ac2809c051202509de0668276814f0344053523f819a48fa91dc0cd248148be1f2923aa35304ac9174b8f83fa2e3a61bc135186d35e63168d78a22f080c8d450b786c6445a2bcc6e1216d06de2bc81b6a57304fc964529f843a4ae294ac3fd253d4a161b49294a4ab052492a526f88164a128b8c21d22e148e61119270a383085c93743a588120e927b7c61b238121563238854971b08645c6484b8dce212a421c125108521063738840905b1c344164825807e2092154c0cb05521e5e7b78796a1ef024491c409b81be026a02cc04700b132ee06d8cba8db31b6487b50d387da434a7c8c1b91f213e2e1f68f8a9f0701047c152d58cc6030414e51ed86ee47b43da52d384560ddc198529d859e4a72968d0db24214b3e2f485ed22d53ffe10f8ffea59b08640ec52cb8442179a964c4d502414b1e1f380d90e794b1636b8598a5870fbc21d83d28937126c25186c0a5831bf41925165a2ca0014001876902354afe042808303e200ac09052bd809204ac3a5511f83b2447c0ed4291847e0a4404e52bb8cc6113a95cc59103b94ade2a8842f08c14ad610781370e954ace3168686a56304dc37e84fea55f039494652ad9e4a1182955c60b0c2a1152954c6811e62179a953c5fb0c1609ba952c0e101853d3e1108f4ea547028404f8616a54303b4110868105814a7e3408f8ea53b0b340185173837245ca94dc655080e18ac30b50138276404a3e6c7cd07454a6637a9046a1df1c4c87752978afe15f435d86af09c646561f783ce853701fc8ca42938536182c14942858c860a1294acf890daa180c38f5281a5021072949c2b31fed4a461a78332a51f038c946c0931eb54a2e31582210d023cf420e52898c3a46e2943c6c5240d4a16054823901454a0e116884ca50318e47ad841ea4ff0edc2df87eaa4b30f841ca842b24b145d69058112820b04148ba527d8dfa13ea798c6311e6114ce2a685110a6549ee0da81e6a4f3007c00b814507f6021a93bc3f1010d09de047923e84db09b43018276a4eb46741de52738b3a07d23e6c7cd09f149c60a5832ca4df16ac0fa526d83b221e40ee526b81c63d6a934c223010d499e094820f022e499619292638f661daa930c08b24bf031c059525d81fa04823b8c7710355496e1ca9259897a0ee292bc65f1e4149561fd85670a1d494e0498f5ca4a3005c00f808685ab06f416a42f9802a007404342eb85f20bac360524f87b610ac230524d87f610ec26583cca49701341ca90c8a4930bd48595247820a0572922c2f50f31490e04a80970c2d490621780b2a4470a0405842118422488a91fc42d016548f613e80b0a4770e542cf83baa473036c7ad5237891a13b291ac03d01c6021a919c4390886185a918c3d9072a0ee41d187c90fa146063628714a0930dc48c0428f8c4e4122144c289051e185a917c4bb0231029e12680a6a45b020404185ab0bc932461008c90a2e30fe48b8458f8b1e0c1a3a3c7470f660c8a8a5c039025601241f5914aa457081c1878322a45300a406140058fa63f7400283b8936703544d9522788fe18ac212409b81360a240614f4f81da3d3a912c03b07c63f728dac08f016144ee31b86a72275412e25d8c4e9027204c40d4d059a02154c682501181323ed2611c0c9184532763368c82992f0494078811699230c341914b939922412c64e41c9801e07225c7c2e120211ec6020803d04e90c9e7ee86fd0f620c9a5c4c57b0afa2e4c5c78b88992308241018c90986300ec01c8c9682eb30c40ba8163185930c6618815f18bd303e06780d7181d268617b89a0997702440614ca1994232ec0ff8cb0994308341018ca09b130fc46c451a78ed2046285cc681217145be0b28c6aa22b186c8da4c37824e04b4625813d186d428e09584b9206f046481d84f8a053031c7ee4fd98fea13fa09ec13902793dbe3aa80b0934315ec2c089a0979f3dbc5e385c7179d3dbe2df85c1179131fe2c28c7e9b63049c08c4da9804a044a6cec6af0d7615f42bf84e909ce10ec1e74d8d8ab6156467b4d898afa15fc26583d09b03340c67e855d191935e615b82230d09232601f88c89aef15142a183fb232a11fa626c57b0afa01c403785e0985732240b28177121231b461d806d1ee524260b2890893671d2c913479b8f360a9a4d0c21b03b9264e3908b4b206d249e6788cff09763132484cc6d02ee05ec61d8c15119303dc0498fb4918315ec2be8083010217823f8c0ed08fd1f9631f86df1f51173e36c91148b5f14b42918b1689bb2c542938b1c888b0fcc7ec4059809201646bc405d8e9a13e202dc5fb0c060a6202ccc291856012c6c9804d1b5613742d787f10202016427e8db080b323042c180590096364c8d38d9d185230ac0268dab09ba16bc3f881010b5636d42ce805d00b61bf42e787e50fea48b42228120918301640258d93234e36746148c2b009a36ac26e85af0fe204042d58db5060e36344608db10dfa232491282df022635da472c1c105a923060258d931852) (ReplayFast.packedGroup 6 0x41ec5f480c10566016c9c053d594aa4f545ca53c5869608ac8f6863b048e4f3c37282c922d6410c53193c527ab0304159846f00b61a229e8c34b0dca4f3c9e6904327b20d2c1bb93d50c963ea49e1c8671e6644149e193d0a7b30d2c1bb82c90dca1a843d293cf208608ac95891ed1fd218fc322864b274e21bc5b48b650e4e14747fe848d0a021bdc2738115062e0c6c9ebc2b320c94f5654d836b13e50ab61198657055a0a52147c5d1051d17c67f4886f0f7a2004241852d0e5617c428953c386960dac9e153b788ea4eda9e9c4e70dee3e2a2f7cfe910de1ee4241852d0bde40929e8c15515614f3e37286c527494f3636493cc8efb170442a41cb8f0e1df40f4857903954f361a586e506ee0b2434a86a110161e943d0831d25a20b94381831701e204941f584b5206d4f2e1e584eca7931f947d4864b16d14e1e32a9386a78f18b440e53c5940e2ef49dec22b27794f0e1bb91052562055450353c18c9614bc39553bfa47241929dac64b0a621caa9d3c64d27694e961648377259e1c549d293a6a77b18fc8f653bb8c02182434253b980fa01ec19653b78c564da2132c6f70786138a12cc25904ca185a9dac64b14994ece0d88390a5af0aac96b50638ca216d23a8c5750ea2418a2eac5bb08f61a2a2d8c5d50dee19441e185b0a7630b2437293af14c64e548b5886906a6202c503870105760c6c1c853af85664b5a9d6d391140d4a0e3269282a1cb373c0be8dea8a6b14d4872532b8dfe19bc277932aa757184c14c53a98b8221029d3d2cf08f94e9642b85f31e961ed236ac6d51e6d4e8e3168684a6bb19449ae52c98c7e4b2298bc6590de64c5a9d0c7a105c5401e3158043007a4ce4803539f8bf64e7a7cdc6611f354e7e8c6842507ea11fa9cec07b05814e6e1e2839ea73318fc3258b5aa72f010c01e8424a72b0dec9a3539385564df299fc6f5267d4d7e9af87e4a7230d4c958538f845647b26bcc21b254e35e29c6c1e50f721e9418a538b8b821b947d1880b26460c3438053898a8203049c2538788d63f5a9c2c3cb080e3d328ecc23b23b14e0e2e0882d203e418a9c0c81d0526085c85a537f86b611f29aec62726b94df611991c88bdf17bc39551eb8b8e47ac7b7537b842e07da9bcc1e526454dde2e085a0a6eb1b7c42c4f479e8e37ca9b9c63f1be54dc615d906ca5474a8c0ae469d86a608ac30f869ca6df15f42ee8d0aa0a3186c150913320a2421a9b6c29f26d70c6c1c75369856620aa8b5c3790c9a08b48b55367854246f29b2c58905b21c029b1c0c10cc63f3c9b0c61505314d7e4338f3323b54d762e88684a653100c994535b85760e329acc0c103454d5e326923c8b27189c2c95355997606829a9c5bf2265169632285a4a0bf0d54115862520bd2f1e2e38bc6a6a33bac77786fd1da14d3e17786c0a69b010401f8304a6970f2c37b865b24354d2632a846b0d0d1a563848694a68f19347d4532d88d64cb499d50c38c7e187423e46a18f72430a34ac6950d4240947f490c390d2479a34ac5f50d29212e2df85792186212a9a2c1a3033e02640614fd18cae3f42971c65725c54d0e35484eca68332ec0ce533f8a861cca99ec33f0c2d4be623592f8a00f01e4021803d00e6489c803533b8c5611ac84e533988d6101c2104ec78ab63b1a855d0ab02314cde2a28f5ea3bb1b948ee53358cb216c2999c54521c14cc602180410b354cbe0dc82708bf315d432384030bf1449e2ba9126a65b43dc227456b88d215aa34ec69d066d4c3629e930ca657115c2b551d983de4762986c46926194ca632785f8a64f014c02a85b8a64b1854138478583ce1e143b4483583ca20d2991c63d0b821b842d153218b821b84380531f8c8219c298ec5752639204601783a925f51e8e049815c8d33187c0e385c71022162434c87a28f831f043b5531d8dda4092805c81f2015442e3c98815050619c40f1910aa637196437985b284eb180430a8274a633010401e826ca62f078c2d9531587ee15aa989c46921391a7634e85f8a2631b948985311a1ee0682987c23705960d9c1a351c58806144a5efcbf317be16fc5f4441b8b8e2fb2209c4130836185a339c457102a19ca408c61b23891d3e3a78810a61b101c7e7530b8bf64c26304841ca60f0e8420e53058c8619c21e4c055079200c2417c0e72519203e407882e97bb17045ee53038142024c211530180a2013c0d152ffa43217942c94f279f7e16562ca8f270b354bf629e80c103414bee2cd921903b13f3e3318fcea5f3101c315906f21ee108a89cc5c70d8e186c8de87e5053e21ac89c826ea5ef0aec97ac62d0d114bce11682c90f4f079418a82830f261e9a743ce8704a2358a8e6c6a32399439e11a90e6a3b3197414a91d90b654bc62dd8670a5df08f47c452ed8c7210927aac4771ea94bae2e392d9a38e1f923c8c1e50f224b62974c2230bcd46f631f861b0fca171c8de52e78452421a972c5bf20c54b8e119862d0c2d4b8636785c725a1459e31c921722ce09ca96fc5fb0d461cc296ec38d07160a7c18d91e5a3ca19c28dfc6230d9e171c96891bf22654b6e2e390db86f64b448aa87e48f1f0d6c11482a11e52421c3c7886088fb436c7d4447b88f611f27f3d1b91fce44b296cc5bd20c54b5e0d8838ca3b70b1c1a691daa5a70c6c1c452d1863a1b943804f77842e3dda8b2c04922c9)) (q (ReplayFast.packedGroup 6 0x18e413781d504e602ac98c86db0bde13bc37f85bb2566105c147488f8a2e2eba350c517177917b69e881cb0b9217b435087e5239e1a5241ec51714c51f96434880b0f4a072c1bb86e505920c7436492d1062a080c8e846a18b92072c9e883770dca1f947d48727272a29fc9d3907b0a4e174489b8a548bdb17240e593d110de4e4c2f686958a2e2ac22f6c63310de08cc155826f038a0ddc37282c9063a17b436487a1069e0b8a2f6c34f0d411756393907520ed0c8639393950a46298a147c4ad08e64f0a0e7c6d7211a0ec42dd90dd0949072e9e88377051e1f94434886710161cfc0e581cf0d924b8496885bb251208be8468bca839f072c1bb828f0fca219c79993d1039e08bc9c88a0e839f4f440e5822f174a4f440e5822f1572260416486e506ee0a3c3f288690f4a073c437832117964e4c4b58a6c845f0ddc117828e890f04ac81b431988ba10ca0e7c04b00920c620e5c377051e08bc24381cb039e0a3a190c3770fca21a4405886b208a1b94164870d0ae61b1c8de92eb222a3dbc8f8902501b20c8418f83e3090601720e7c3770fca219c799886b208a21a49e8886f0dca0b2438681550baa4a0c19c82270bee17b436d883d0c72473c3d88a75132e0aac137827303aa073c05480ab1f9617bc2858fbc8bdf1b6c25284a9075a4f0a2f6c7e510ce3eec51185ed0a2612042418aa30c72140489c920f157917b629790751535121e1bb828f045e072c14783770fca219c7998fbb10d62054822886927a21b94164870d02aa4e442ea833913a617b42fb86db111e223431f883d142618c41d8908d1e623f7c2dd81d313e619bc29784570a2610742408fb9021e12b20e5c377051e072c117c6c506ae4b220e5c5ef051e072c36d83770fca21a4435904527a221bc37282c90e1a08bc1cb8a63272620f45d7439782e245aa117c5ef051e072c1bb87e510ce3ccc434880b10d641149e8886f0dca0b243869283067217d4118822f12da25a45319393175e1b1c8de92eb222a3dbc8f8902501b20c8418f839707c6017496384870e7117be14783770fca219c79993d12759072e1bb87e510ce3ccc9c885ef0d920ddc3f288690f4a0b24372831d062a0c5c40592d10b9a21a440587030f420d3c8b582e30d2a0b940e584b5256117be9e88ab08bab0554948428f851e17261ab93ce8a6b44bc289448b83724a7a147d3d1051e2f4c9e88bbd02aa4a0c53f886f06ee1b9416481b10916285c155823320ea0e1c9e488671e660ccc0c1817d0c724f148728e231eca09ba245c15506ee08ac9c8884d0be219143258b9517d214d45b4428f8baa0a3c9e8886f0dca0b240aa928314da0acc2458bcb0c4e1724507937d04663e5455c826f0e4e0c74364834f142917260aa928314da0ddc1159391109a17c44e4448ba7a205549418a6d056626144c0886f06ee1b94164870d0ae61b1c2f78a0f0c5a08cc13781c51f2a1c9c435886910ce41148128f330916122419c85ed046208bc2e44f95a0ea41ca2f7c155250629b41bb82c90e1a08ac9c8884d0bde2726322864b170a2f449c48b5c851f17549e8886f06ee1b9414789c9057618b47ca93af274e408c7d488671e6625ac882834f239e288a811c62d05763e549e8886f06ee1b949d993a706363ea4434880b12d629d42bc8a7b08ea194497b496b82aa4a0a147c5d527a20ddc372896b27aa0a3a4e4c15525064ebc4e4496ba7a221bc9d7896b045621bc1bb86e514ea05549c8835323b617c44268cdb144629548fb93a692d71b94164835322d517569e893d9174a1b941bb93d10baa0a3c4338f3310de281c882834f239e2ac22ead3d110de408c4338f33175e25ac4b781b1140e1b1c88282bb069e0e445588d79065617549d8428f8c4e3ea47e2864b051e0acc9ae53d9a7a22e9481193d590ce3ccc9c85023a7a221bc372939520454d769ae8f9516c90a3e9d3828f20f520f6405883ca743182421251db8d8e0b2418e81c723b60d349d087b8907b15cc363883d27994d2e36492d0a3a3219c799939110d2202c3d287a106ee1b94164831d0d920d3c8e882e5062a0c5c8b5934b05c54f464378fb0a79b3dbc8f883a109de12929e2c18502fa34e28f8c6c723e147461bb86e505920c74364834f0e06202c350446f88de4742984c3f70959480e315847507fe0fdc9849202a787044404345c98e7216242c587c70b920e8a882c377220a1ed40aa822d20474ebc5314a15838a408a437c34b142a4f3c821837710de4f149ec852327861c9a9e2c34b06ee0b243728a150d42202c3d287a122d60c7436492d105ca0b8c18b83150e06080c9a5c4f103964ac63b58842a0eb030415586632245072e0da81ca90df0d2c50a93cf0dca0b248b5904304564ac48f68fe90c8a192c43787270a4e148c83a8b7d14c64e245db51f7a0f64d2c166920a942b410c1a586e5279a4f3c50a8ab906960b248b58a6d06d6283c11592b123da3fa4322864b10de2f445ae8727174a14b49c48b84942b0d2c9e793cd20864f149ec815514292afe0d892fc942b410c9e6834b279e4f449e293d90dca0b248b5837706663fa42f8886f0fca3ea43938fc50c7614749ea848d0a0247dc55f836b14294f66558836b140d4f161a592b11fd221bc393851d045647b4322863f0c764f449e786e5059245ac82193c50a5a4f54246850123ee) (ReplayFast.packedGroup 6 0x39417c8f5aa7ff0ffc9fd53fd84464f929fdc2210d254fe630285fd06fe1a22802c6050bfa40129fbc57b0afa088c1fc85e2a7eb300463b824d18e54ed69da8700a7e7085c0f953f18afa160415e82b303e54fbe1fd86bd0d4e0c040a280410c1e17f413981d501ce021a4dac9a70b7e26d263fcc7f18e54fb687b8298a7d718f43208b66a51320cc40486bb0d4e1b2c944858697df085c7914bdd8afa2f725f2c51f17612f765ee85c70b7a2fba5eec57b0afa2f745f242618af6160413093e98432076a64ecc89193a31da862c5bf2209404607e90108b471b8436385bf218a168a658cc2719ce0a0465853e787f611fa828c22920a14f961fe8692a7c7180c3058684a2431b6c9a69120a7c314dc39953dfa7be38940b78d3ca7bf05940bd8d349c8b39146e9817b1a4d39160bb8e44a0030fec80051db9d163b341268d6aa2c7458c42e4e45830234f2480c03f007a01046ec8d4302e6391247bc359119523d62ad85591e211fae02780551202476c47e93df11ea1fac9f088f70a5623e29f0d1db0a0223f23f5d1db11fa013c02a890127be23d43f588f8a7bf11a4226539b9b5e10c4783527f9e263c2c2168db2a3b7145c47c4fe18cbe101c22a490191f2240428b88fc9e3f195402a804f080e3f82489cd671c76059c6fc490b8dc23c7a482c64b23b5240647c853d11ea14743f5c50112160154029806f00e213bc47b84830fd6243c7f292051f2e24042f385fb24fe16d459047eb89062414489906316420edc323927f0fd6475448050638cb21bcc99349058d8a1b8c241805500a6192c6f988690fd2202c25f86ff076e16ec5909063211a24148aa8900886f195430084370d054e5e1f883fb089521e67e78abd10f14b4e1ae93dca5630fc427e84d3005a0f325c1cb830a4e14b45d04b839706148c5bc492580a201542764923924a248c018527788d2107a202c4050a2545a625b84bb1c3d3e862a0819e9f1b0bb49054bf380aa49da5ddc6150c064e5a3dac0e501da468a324d3b9070d162e20383a727350d3616592b081a3219c79988690f4221ac3c690450c4608ac163834d0d9e071c81187b504a60b8c06882e70b160f941068f8c8507192414147b786aa08ac1bc85f38c9a1a3a2f8cbbb208614645f9453586ae1eda19cc52d090617c429a833910ce17cc3954bd786ea0b247d085ed062a0a7c1a592d29747120c8e24abd87de0f42392c7251745214e376885291cb1bbc55e43cb8afa1bdc1e5865b0baa1b042dc810111c91c9628c904317ad1a6e34d85128d2715f42bd85e28d1f1c94347869322d11a3e7d4868f0e494f7630e8714a3cf1bac8f3504d87561b5c0ec92fb258a180431385e507e60e7a141c3750bda07948268282a7b71b6c8b981f1042a0bfa9ecc21d03b53e7616882411f91214e3238f9c8f7f194c429469f812600c234bc69f0d2e0de43df8f98a7ab067c04c81a2a7a31b6c020803f060540d65a59034a4ff191c93f52b38a864aca7ebc6531fad446e29f911aa3d31b8c1db864723d13e7e3718f9ea79f194490d53cb8a7215b29e4c36107154f0e30a841ca76b42f48c053b381562b7a9d8c5bf10814ebe56680ab161147a62df91e8a75b0de48de40d184ae034412953a59e26159c737539588ea15c29c9cb27272302ac575538d966e02ac58053898c96193451a537d86a627728aac6df26ea45548f8536f86aa4e929aeca2f06ee28fa237c1b108dd4d4e1169328a673178c345533586f62ba2968c5bd10a94b1e0a785128b4b0ecc2d252b78dd64e9295ac3c509d94ace871860b0e6d4ac61b08342a53f0ff42f152918c9614bc391528b8a7e1cca8e3c6df238e4dd25f1c5c10b7a2f8a944c3a1094949a61fe92689643410c590520f8cbe218a8fbc52710b31ba442c51e38ca6218a8edc6df0e452cd60a4808707e20fec2264b21966a1464590472f8a861cba8c8c7670f0646428e8c08b0161472e13392aea27305047b951338ec20432897c40708d610726a4c5bf03ca35227e8c62b228a1af47f98fd0a1e708f48794d799e620ec48e549978c56265a15bc2b71af144563119352a20b15ec9b74fd18e263f42408c6311021437606692b4a17f083c95b45af819616ba83dc36b272541ce37493b4a00f415c80345a58dce169281bc62b2671408e3119132a03f18a48924fc58d8e42fa7dec07d0bcd3e56315868497c316fc5f04f6594aa29ec1db8a4c9c474d1406f81a297d317b480f9378957b0b249c685ec944b1ccc79086a3142b17ec38f49c98de64cd24cbc4750d1117d63fe8803204a3fa42fa8336930b18ac341928b0d112606330886292db194c97b496b84320e424b4c57d0ca21a1c92182bb244118be317933083af0aec1b586d903ae4a9c41f841725ed223e2e8859690f303047a6486f8b8e47c48f188178c82116c33747e586ea2892393c3291f0917b616488168bab1bdc9e545c9846a07c229acf331f7614d2190c6d710f1072e2dd85cf175d02ae1bb86e527a2072c2e480ab0e4e3f14190852320ee149c5db938916f902ae05585c903964f444338f330a2e4eb21cbc655089d0a3e31f866e81570b2437293d103961724055883d072e4a0a055c5c903964f442ea82c90dca0ddc9e881cb0b9217b444786c70ae60aac119886f0e1a21a43f2880b0d2a4094240863922721a8411986572112)))) (q (q (q (ReplayFast.packedGroup 6 0x15f467586050c1a02bc20b84511f1613b4071928f2276264c4c2891b27e1261635784eb0d7613b4947913b187233c40c18cd5239632e405786050c1e15f4672829904fe3d9428c8a4692371ba42be8ceb1f16118c0a484ef0d5e1aec276860d0c0a15ec7fe852d169e246c365898516aa47ac5a949938c0a18340578451167e14645a4492786f2012a460cc3d0302305a3eac04b0d5e1aec2be8f8b09da2d2c3b0d03313251d4e61c818118251a7e9c38cf9085a33c227dccfd1a1215446814463924e118c25b84b9188d118e67784bd1895001608d806b015e33ac302860d190e30bc231845119060334217857d1f16320461784631906321c0c081830a9a300463d91cb09f613ac62084bd262a15f47c58f7f190230bc35d86a70952140400244eb80a213aa27dc6af0d764fe448f84ed09d703f434f4463882e0604600411b83163232002c57d168a15ec5a180f1024a2d1c00285bf0ec21da4644810d02364fdc18e8c78800b320c2bd857d0faa001423181fb0bc63272053c6bb0d4e12a2035cceb008617f424f80f709d6029c035818b09f64c0c7da44fb9906321405786050c1a014402a911d1882113c81c8c8080d7029c64381411ee603dc30685fd08464c0c03580b5a1da0572053c49f008e15f41fa8417016a3e2c27d8cff1826321c67880350116031c0c2814107ba33547b9924505f6332464d8137040e1d2c3a980a7070632e227dc0470af616040c58c851802320404580c7030a0f7463d924518f204dc27d8081027204440ee8c4118e612ec8be86930fea49f464444fb8316491463c813707ba00d47b9819505f6310463984bb040e45f43a587f50ea613ec05386fd18ee4aa464440b5882e127c057842908d6270c21d8541031632146008c81006a022c063818518f6491463c80b5027223046208c8909761bf45c440b5a48a31e409b83dd008e15f42c08f73032a0bec6208c730976081c3a591650eb20c4405a8c7504f207e24e1c49f0d5e181430686bb0afa321c22a818709ce3cba275c51d01ee33ac35786050c1a1aec4e188c901260154492841702ba112c9c384eb122e246c296804a938733ac24f85fd0afa4f944e1931308ea3e2c28e929708ae1abc302857b0bfa15f435387170e6e012c7fe851919b22d4c5a88b4f0c3618f42de92890cdd33662188cf493870fd428e849f0d5e15f44e18f8b252e33642188c8119de03ac2a5847f1326411c02549c387ea147424f8047015e010c35786050c1a1aec30785fd0afa115423680551e5e12c42738139027a021c0fd8187190a30042a58035018e061463d924505f631e409b805d07d632247a78f8518ee09c49fa829718ea09f44e14cd98a3a03dc94b93f90a96336490e8c84a7f31474357860513264fc639b804a99b317f428d851719b14f9630685fd08454e1e217843119d9447635786bb00a2015427450c592b625f428a89a4912f0c4c44b5005809e44727ecd14b1fb10aa613f82a8a00705147d7c3fb0a1d3c8e2bd857d179d360607a8fb499d32dcc28d8b7c99b344945ab4bef809e401255ec57d0afe2af25eec6050c1e15f42c08189053207e234fc5810afe00f434f428b84260a2c7914aff84d643da57dc0910159079e100831103cd2a0630285fd27e22a045f78684950317f440e9369042e4f92479c6050c1e22ce02780530539012e0258ccd11e633a4186857d0b022a044594a8f8ce23ebc9ee4a8197ba342c302860f0af615f47c2829505661772479cafb15022a3c801838311e223cc57f868127f60ffc6c0857115ed2bfe4848c8895f715f457f857b15f616fc5824a818afa160466c81f9150228ca66cc6050c1e17f414a8f850d0a400a547c6a70bfa1c7c583857b00961af42c08cd920060aec15e89df03b60d6c17f8a8ea00715f457f857b15f643145824acb9596014c302860f20062b2e35e8acaa00b00fc2c0857f013203dc0184bdd8bfa16ec40e8bdc9f0b15f42c0821703e932961ae834f167929f66228c4f0b3e311a4dacc59187e0c4462e406b919201ac94648b383f232ca025c04b1a16012c30285fd194a3e1410f8a7d1166052c02586050d7a15ec2fe857d0d4e4d345ee8683057e0fec7fd89b513353e1610f9271116532963428bdc94fb012c68593f91f0a0dfc025900514fa2a066598ca519d129f62bd857d14fa2a042de8a769167012c45994029f0b1814307837f052922ce02585fd0c0a1a1434180ed057a1a9c40e86bb270e12ac23993f91f0a01544595387809617f430286830d0a03b415e881d27f21aec2be857f0d4e0fd425493871f0a0f3c459540397ba342a7cbc5fd1f2d2faea028cec97c3500c6404bdd97ba15ec2be85f117c22faa8acd15907d60fa467b5159a2b23402a02ccfb0b3e32aaa01cc750b3e32229ecd3d91a154fe62be858122d94f66659859f19e92b2e4d39144952f342c6758585193d269e0ac815b1f691f963f28a96929b2c1c5478351159522ce2be805111e6269c4598d9d03ca25346568c45097632a285cc605132d334e2bd857d07fa42e2652c27b197d012e2be857b0bba088c9f285e301064fe4196901f07fe0f5c33293f70b0207d4302860f0d7a17f497b868927b20e146c08341009630c66188a1b06ae27b2618c35306be2cf2025cc3118f6334c6688c93194a04d406b804b03fa01a43f38464a803) (ReplayFast.packedGroup 6 0x32845c68b92808b00140bd8045182d01761118f3c808b00146758417008a035c06a8717196e0244056817d19a1011635d86a709521f546758417000a1814306805d17de13ac4648055223a113c0228c270d6a046c48b404580aa13ac3bd91591b1a103c27f80450fce1fdc2328cf719da312425d84f8808b01142bd85cb0b7e171443980688b9701142bd857d131a21d42e5806889ff15ec2be85c70b822632207c05509d61dec8ac8d8d081e1f9c3fb84ff19ee3094677842d08c1103e306860500aa113c029804509d61dec8ac85fd0afa103c3438ca100d221c443b88750eba2faa207c4eb0ef615ec2c08b8d23962e4c034817d0072324a02ecceb082e1f5420789a10fc604f40028c3722b236340d38ceb008630ac0b2857d18d2315c61f80390412012402e84b109763cbc63247e3881e001417a875382ca234a3a6c0511b01103e3ea8ceb082e0014207866502ca216a207c00502ca1f8c00287530faa33ac20b91591b1a31b46348c6718ba103c0be820f0be2317c33682fb18b6315c05680390122306c023874d24811f8e00287530faa33ac20b91591b1a15ec2c0813d0fd61f8c0ef826b11a705f462f485b98d2319c207885a8fd700140d38ceb008630ac3f5816518d2315c7ec8c3e8fd7059420747d599d6029c00284171b1a15f43ea81350fd601547c58f2f119210a425888c102ca319a460c3e708c2402427c47eb800a33ac1fc80a70fd61a4c03788c902ca31923f5c7d519d60fe40538005082e36343f1869307ba013409a806f03f6087411088c918b6315c01c89b28fc7059400247d599d6029c00284171b1a069c3ea88c902ca31a23eaccf7009e01546268f1f184a33bc2168571123d1dee09a812718951d763368c1d085a32d23a9c1350266331a38bc0d718451ad6680904b19e513ee0fc8224881f31a463686fd18b901ae0798486800b00146468ceb0d6a103c0358569032230a2035c06b1852064427d46b599d61aec20786a70952105c6148bef182e05bc637440f80861abc302860f093e1c5c20b85670eba013c0c8818d03121ad439b8753081e3ed23aecc1903022fe238bc49f008618342fe84230b0215fc614804f012200c435ac6bb0d7a06340c4810680d70fe403544fb8bfa18143418d0b09f61a7e7918724823733ec2168cf282172d8c4f88355161902262bd857d0d023f8a002cceb000a0224629810b082e320c066816b185e127c642855707ce046c640842d1385046e066857d1f1610a448d410b98a605bc6004089800a33ac044810b07ea4f92085c7170236183405780430d5e183c35e85fd084603ac085849f0ace1a7c23f904700961ad40438fc90fd6055446b80ab12cd1d4e3ea87528d6b1abc35d86bd0d6a1a9c037908f212e047c92a410b8afa046c7c586bb008e02bc02186a70952042c03781fb211e03bc07a875d18d22ffc6328c3f07ba00d4063812b0e7a1d8c8d4475d82de305a085c6bb0d4e12a42fe860d084603ac38b857d02363e2c02190130216021c6ce875d00a605c40b78c0917fa30346088c0505ea12ec603831111a51d760238c6917fe319461f83dd006a031c0c2812b0976317c49a82f505f6145c62e8c57040e017238bc0430d760204036807b02921d7208dc0af0c0a183408d844f01d61c5c0a4877a8e2f183430280af0236113c1fa933b08aa03ac214818f11821c5c6348bff18ca30fc1ee80350116031c0c2925f18be1d641c08383257a31741058c5a8e2f02bc30686050236113c1fa80eb267611542b2818f1182183c35e8fc90a82010c2fe86a70fc6423c077816f17fa303460884bb07ba121c38b88f38a2e33a23f1c5fd00de042c89287e302aa23f428a890e8fc723cc626805300de15ec2be87e29183183c35e8fc90d76010c35786b50af615f4353849f212e01bc0298c4d11e61fac34f81550fc7257c44f895912b616f4658469f97fe0604616411b8c1e183405180430d5e1aec35e86b50afa160435380551e5e423c08f8f45093e425a044c0af19d61814306857d082e02247c58f2f0a821142044cceb000a046c20b808919da3194066816b1866127c67783e713090226002808919d6183420b8605015e113c08d85fd0d4e1a7c2b187170fc312bc5a6851916b91a7e35d860d082e1814057844f02361abc34f80cd07b6063c27488c10a9211843f187e10ece1d5413b923f18d230fc00491a891831abc30287310a8d1dee02186bb010201b43aec5ef021512be28d851716ad042e35d86a7075a12a40a092510225022667584170236264c044849f02161aec35784e30c1a1814057844f095e33b467788c11e4a4372257c4af19ee12dc2888b3e895f033413b875d0fce1534927410b8d761abc271860d0c0a02bc2278c6918ca319c25b854d0ad22d02044cceb1326105c08d80e3008e2d0c6328c67185a03342a683db0306118462f87e30fc21f9c3bd8755247e00dc044800b1eb602b4123826b18b6315c10284af021601a25a1c16b186a30cc066854d07b6270e9568276932731ac4c9816b1871264e6358cf1082e33e41ed80cd0236127c67f89858aae246e95688c1819a456a08dc417023633f234fc41719f9046e2be84291f1610b467a406b8c0a15ec2fe857d0bba4fec3444005815e33ac302860d0afa01ac08d80051182105c2288f8b0d3e1abc46084eb0d76)) (q (ReplayFast.packedGroup 6 0x944275887c91fb01d403b832d1db9234e36282e105be4ed23f5c03f008201dc03c87eb1362234c4d588d71e6226642f386c711fa410c4dc89150db623346fe8e8d05c20b7c8b1905c922b26ac4d880411e6201dc03c85e711ae00fc01e804310ea103c253841f0ac211a44b985cb1e3521d603a803f008601e443a48fd8fd626c437288f091af01d40398041008601dc03c85bb0b8e4b144cd48d38fd622e643b86d31372415c4b98515131121de03a803f008601e425384ad20ae470a43ac4a7238612b2439c04100861b5c313859a8f0b1e1421248718ae6409a3f3c075007e010c03c86a30fcd216e27886e30e051fae3ea8f528fcf1ac437a850f09551f8e01f80430db64f443ebc6bf09591f5601f80430f8f1a8c35884ac8f0b101c23f4781826637923bdc25110f91dde47f834912191d7646c834911d51d463108625110d1cde47588cb063a26ba393c9390a5a255a38bc5730e8a1e2484346a78d4e254429489188da322e429788ba8d6b233445e852311751a9e291852f12391a1e4cd8531124118be49985311231172e2e5852d0a5624ba2e5c94b0a5e2452275c2ab2631103e01f80430a02129a1a4c6d10c5d0a2e0ac82d3228909be07083ef087a48a41e74199806a011c814417580fa02046d48f5a82c73e4c89181f082af126425086c0818b0b7c6f640658dde1d42030c4570ad1007e628800507421aec353817503d2007c2b384a4803f07a40ba8163018a007c87b928d009606946c49255018a058c00f826f0962055c94690f700c21814307857d0b0201943e382990ec607e408c811d01e626d20abc16303d2007c0628f5b003a4a3487b8175007a00141d086bb0d4e12941fd81491ff611fc0d2854124a9007e13781e902ea058c01e800507421aec35e857b0b021a9c02583fb029212b40ab8b8d04ce3f5417f801f0225055e00283a10d4e1aec2568175009607a4137816300c24954258819902321d943e4806500aa055c6c488c9034901960ba8065000a1abc35d84ed0322114c1454199a4aa05241fd86bb22761abc35e857d0d4e03bc079819902260dac17f93ef03aa3d6402a90c5124a1a4c145818b18da167c62c428b996a032c610426f82ea0a2c00283a10d76183c2fe86a707020e1413789a109590a2e0ba814703d2058c062800507421aec3538f5b003a009425684a502260fec3934261800a0e8435d86a7095907a62fe860d260e00120ccc03d0b0215fc8024175808a32320b1c0050742022630685fd0849012e00283a10d761a9c252404580ca031400280cf019201140258c0f17f202241458c15180a055c60683950b3e058c5fe817517fe03cc0cc83bd233a36c20ccc157181a00141d0860d097a12ec6098c11088215841fd922682eb00140ab8c0d072a2fbc0cb8bfb182612f493a884282c7033c0258045181e022460a80c917f20a2c6028157181a167c0ba804f2022058a0bac0050af615f402081751315058e02580cf008a03245fc828b180a303c0448c1502ae30342cf860f0d7a15f45ff816318120d1c590832f181505d62c28c0282c7058c01f874d0096033c02280c917f20a2c6028c0f011230540ab8c0d0b3e00141308c030b0a1abc302860f0d7a15ec2be8c0b1f922c840cc80bd0e6e249c5384163819e012c5ff815f17f5012e02280d700961c5c57d804f05163344655817502c616042bd8b8d1932232461a8b8f048e4aba0b1c0d70096011438b8afb19a2058c633417581ae012c0228717051632ac027803d01223ed40778afb0eee05d462481e919bd05d601e84eb0e9a05d20f4c06106264692025c0c9009630a20abc43d0d0d012e02586a7000a0e8402788c90d7612b202bc6eb05920ce2025c04f007a02447da8045051602242c0857b171a015c06286bd03d2012c06182790692103c34385cb01de00142be8c3f188631146238a7d036a0e5488b8b2102ae1e02343c57d0afe46522e5c091008a00f43a680ad02e9103e02280891a15012e0f4803d01220114044804b189e31b43a6815f1875012e2c080450af62e342148441087a103c14580050d5e181430786bd0afa316462b8c65245e06d42cf87d70e6e3f246318b210f0e012c1bc91168b8b14445d4440f8182024401e8429088210f435e86af034e18143078737033e3f24025874d081e057c619440f809e00f40488fb501de011414585810af62e3402b8cb3000a0e542be859f245e2c843e88157192a0de41bb8a2c82af001401d857b0afa06d42c2873b02ae2ea2044c3fd011107a60228091009e00f47da80ef0516018403280c5000a07a40618429088210f42e28caf19520e5425e840f0231171635d86bd022a041c077804500c203142e28db1022e118c1889279043e332425e8cc48b8b01943b487d302ca0014635925b18c913fe1ca83b883d31604022857b171a0244027803d1f6a1aec35e8115020e0a2c031827909fe1dac0b2878718b2315c0f4927a89ff03bc022828b009e01840628db1022e12c455e84ff06260c4466e8cc32352087c0a1900119c113fe0778ca719520c3c8d48ca3195a087c93c41e98b0215ec5c6803d00c603141898311192a330c0da821f19a6050c0f4808719ce0fbc2cf8cdc88cb1e1408b440f8ed21f4c1dc404581aa32fa002c00519d6011424f8c3c87bf0f7c7ee400582ee001208dc57b0b02) (ReplayFast.packedGroup 6 0x193449c88b68d4f0da41228629880201047428365007a01046a1803f1bb2005c00a816702ba389a200c03d0082427a122c2450c52100480f807500ee1ad419686a68d6b00fc02082db05ba3762353c03f00823a041708de88c530914200901f0c5e0da401e8041116a0dec7434401848a0d2c019803f0082100446586db1e7223ac48680ab135d1006019824506d20b5c47b42458c5e0da411480330d4e09142008995111e18a44d1467f858e45aa314c033135e1b7c465864d11d61cdc1bd82c50f4d100601982450d4e232c1b48041038e100473d8383120110060208e84848b482431786a7069200cc1b28245117e1ddc163916b0dbe2642122c4eb003200541b482470e1218bc32682290d4e18a41b282450e1e00f40219037080222dc45d86d11e811006311803d0082010c0e387171cf6327c200867f08411a9e80f868f8c5e0da411486878c9a00cc4ac88eb23da24322c2c6c700821a1c73b85850e010da60198369241200f4020883f11190da60198369111a26bc019803d00820dc441c890c86e31b7c1a5862f006645ac163836b11950da61b78369069618bc43e836511020b1c8b586df11150da61a5862f0c9a0dc41b48881045a47b443f462f89d600cc82188ac8be70dbc98c40c585b603122e6c04100864b122e5c03d008208dc1b1921686b70de42f9427586c609b2019c03304ea18fc332872100ea01cc01e8041008601dc03c8f31083e115c23f835b10ea179c36186db0d6a172c43b89190b8e403a2e5c61d007e01043378dfd1d1a20c4170873f27b90d6e039807904ea19940198043007a107c23f842900823cc401f84a709de01d403b850f0bce12c41ad8f1b1e0a3dac9188f0c86b70104798803304ea01d4039807700f221dc48c9155201d00ce13a8665007e00f4019801b0082010c03b807906b618bc25385cb1e62107c2f3845708d215849d283cd1e363a2c6b58dfb1e0604b47858209019e492a1adc6d70db61b0c13a803f007a010402184a7081e13bc1ad93dd0696172c2e688c717763ca490b888a8b9b45542e645cb807a010c93b85ca86b709d442e885710163c741ad86df23e21c9c9ba435b84ea18fc4a08df312c509d61ad868f110a09d482b888284eb09d482b86a706f2225447d46a789d61a9a44ac03d008220e213ac2750bd218844ae803d008640dc275807500e6010403b807910e6415c4518921201e14a439488671e66256c41c88fe84eb09d482b88bd0a2b145445d4275807a010436688951136219c39f8715069609d480348958dbe2342442c68f06b6010446288891e6218e44c78621112a221436f85f0912b13ac453837b11c1221636684eb114e19347f3847d12060d2c43dc2370f611a3e1ad804100861a3c3158f8110f5220e4418515110921ee2758959112a0d2c1b589570ea221ec83385f3845a17ca44ac03d008220fc4a8887e8d1f0d6c4a888e086b713ac020835b0d1e229c798898f0d96417c4ac89028d4f146c450468f90e613ac4ac868f1146226444a86cb125d1a3e31287210c9a08a482b88fb20d20d54347435b8c4a13ac35386eb06b6229c462837b0c9a1b349bf435b89d60104021895f11a2259c79482c5063a0d6c42e88570f42202c78e82e326963f1c0e385bb258a228a468d05710ed1a9e470896720ae3ca442b8f1d007a010c81b887711a21a9c48249678c4a1c842758893118e193482b86b506be48f24afc6c50d9a231a4aec873117d223e313888e913713ac01e8043268e3ea432590371135256e1bc912c92b300fc02086db06c23ce2447c0410086223a4a8c6db007e00f402089510156255c79c8881107e240a4abc36b06c222024a8c03d008217c4445836b107d251e162887092734e3c45a49358ac2107a499c88d0692221a497c6eb26dd24a602080430c62166a493c63f0ce1247e0208f30923b08f496a47eb8c3a481a343c03d0082010c73f8d53049a3aca317c03f0086123428084aa89d713ac3f5803f007a0104021807700f21a1c798862f13211a1e27587eb123a1736390807500e600fc01e803300360104021807700f23cc4253841f20ae103c22b856108d2179c4c78939079a1a1c6b593a51e3637ec7818f0b025a033c2e6924a923b13ac3f5803f007a0104021807700f2160c317c4a7083e415c207856108d2179c2e58fed1e35172e39085cb0c5d246e1598fa691fb148c9ba44eba086010479884eb0b7621dc47e89950b8e246c4d448fd89d621dc2dd80411e6223f44bc85c7123625fa47ec4eb10ee16ec28a891b00823cc447e491b8c56207248cc87700823cc401e8043206e145447e49178b82262a47ec95d0b8e255a43bd04311f913ae3f5904309d6414c47e803d008640dc82180411e62245c3a88919123a221432588770db622f4353835b247924660208f31208600f40219037122e1b1436f803f12321bfc27784a6923300f40219037108e3c7428a86a7120a246248bc6df007e010c4c18995111a24a43638529120a21ac43490451016408c37f8f9f119613bc4a386db20f113ae82184eb11fb1c944d7851512c513ae020807700f23cc42f38e8d007e37f482187eb0dbe13ac4d4898f0c42234c48a88c489d70104746803f1bfa00f46b6904309d621d436d873711f913ae3f5863f0dbe187446984eb122b1b6c43a44eb8fd61c8435a923d0696))) (q (q (ReplayFast.packedGroup 6 0x1c5436288e286a3005436d84eb1252228a170c017002a010402186191f021d4216ec041008600547c08627002e1b142f84275859223c2128c9590029006e13a8014802f410c01989b9002a1b6c494807900ee005c7f785e2802f410c01989b9002a1b6c4948017135218ac00d89af0ca6265427588ad007a006402080770d0a0dbc0f989a30b7e256415d890d11d6223414181e51a920944739401b853e00f40219043002a1b6c4948017135240dc31580331372194c275803f0032006c03b80791f2a1a242f186f3279e43841e684d7249a12aa00bd04309d622b400a8017053e0a84446827586d64c6200bd043132a199403b80790bce410c27588ad0c8600cc4dc8015003201dc4ac890d03e223ac116837526361e444d1401586a2145482184eb007e010400b8fef05c20b7413a8015115a229430e88a90dc237f44698e8c85bb0104021859925be165a00ac2e1003201dc27583511fde07cc16e801485c30d447f7858500ee01e42f242dd9df60a04757427586a23fbc00b85850692267c2de8990802b005403984eb04ea030c6d2801900ee13ac1a88fef03e6005403982750186145401f80411b22362c6ba827b05c20b7c6cb8da106fe366a00bc585002e247c4c783510b760dbc16e85f0848b17ec9d040178b0a247c00c8015002e09d400d892306a201dc03c85cb048a0f3c2f0899d0b9a4cfc49f45cd807e00f41db8d65030237da2e5c58504ea01cc03c85ca86a309d42c2807300f20d442e5c47f007a010c20f440f8c2a10821a8c0330b0a26ac28a835110ba202c207453b85424b9a207d043006626e43668033007e010c20784a71362252c27788d70dc61bfa1a8c0330b0a26ac82189b90a2a0cde36692d284eb00cc275853b116209d4488822d208626e428a8351058e16144d5861d066e46e213ac0330b0a14ec4d5851504ea17342e588908b9b410c01989b90c3a13ac45886431e521e3c42f8999102a19c42dd85cc84eb00cc27588b1053e0a84448803d008209d229dc65f0a761f9c99b459b8dde4bca28ac59b117a410c28a88ca8b37166c019928b1199166e2c288c509d6224c01988cd003201dc03c86f303e6230c46385e5213622d2122c4eb0032006c03c82448b0b16143ea90468b0b00cc45c45378de6411a19bc8571e9641ac19b4401806613ac45885bb0b7e4c6c45243719d7a35441288e7a86df13ac00c807703e24c6a141c22d05050d2648b82dd8b8e16fc4ce42db89d6006400d807923be091632c86f321c214dc1e6921a818b188c38b403386e203140198401118e0dbc31b87b1046e241c1a7862f06e20314019836f0c6e1ec411b890706f20d244c882450be2186c305822726320a7c20088c70c9a19fc42286dd0dce1eec885899e818b00cc445862f048a100416d82dd06e203140e3862885bb2314150887c85b7091403984eb00ee0b0401f803d049f37840c08d50818b01cc275807705820d2401f803d0082263c44388bf054239ec6f08d510d6a0b7c75e8eb7070205cc728403388020dc41a482450c5e13ac03a8073007a010403b80c5065a00cc160859b06ca093c4c78887117e0a8418e8eb11cee09446a5424f848a18bc36382db049e0a8496d887c849f01dc03a832d007a01044628889038e0c7473e824f1a7d0b6e039824509d601dc160862f1f8e21a44058075065a0dec36f91bd118a222418e858480670314055862f06f610041b880330c6e0dbc98c87b1053e08dc34391bd0eed03161b880c506ca0b6c31b887a85b703141b880330c5e193420086df00ee091403c83490bce0d9416e807309d60b042f982db0eb91ad601f803d04a20b8468f42db807a0104363861b0b8e39e48f28d4f1d760b6c3bd45f3848a238216ec24511c20dc414f85f30c5e0a8443f40c580ee091403c83710692179c36f84010c5e00cc01f80410d0e031414f82a10be624cc440887d0d8e171c1bc867f25b20b6c16e8dd68d0f1b7c122862f12061a9c46240c586e20d2436f84010c5e00cc343836f018a1ddc45f86a7869e19fa062c077048a01e41b883490bce1b7c317864d007e1b1c30d85c7237a19c48f28379106622dc40480c50b111a1e122862f006613ac039807705821a1c49993ad11011a1e03b824500f20dc41a485e70c5e00cc3438777117e0de49af46878082171c8de8e7906f2071c45b440186e20914317864d006600fc020836d2092256417e831b08021b7c2cd88e10eba21fc363861b0b8e0a848f2459b848a18bc019837b0156240c44093670eed10061b88959209218bc326888b11c6241c1a9938e86e310040198245135218bc2cd829f05420dc4446463382ce38ba2cdc033048a26a4317864d007e00f40208043135e1b7c2cd8de11aa21a9c319888d0452094434388cb0d920b7c0e391e5132a16ec96246878d0e18ba319c03306e30dc44d7459b806609144d4862f0b36265435a91bc8b3701cc12284eb00ee0b0401989a90c5e010402186330db2166c2cb88cb0d8616ec86d88ea8d4f00cc12289a90c3e22341b8d3190b960dc4486468f8082010c99885990c324bc21b4c6db1e71091601983690d4e091434788cb0802071c43989948d6b0dec4754401807e00f40208dd90302350a122c24508020da2353c24506d218bc019803d203e1004353824d1ab60d9435a81c70eee0de46b146b58c5e) (ReplayFast.packedGroup 6 0x230a491c1c103e924866c28e4904fa3932478c721123223c44fe491f94a614b452c49199232148c29389f49233282428f89fa922f066c0cf80c10a8d230e46189ec922b2c6c28f8b28922306b40a6490d81be021a0b0cdd31b9205846934909a7aa0572483c9071a4605ac698490782de06046e2490381ba037c1c7490180a6085c04348ff818242d2032c2c500c923ee0de81de918b0b1c4624105820a1b0486f815c91ef190c320863d149523c629689f691d706241c648e591ca148c2938a9c91cb2a9c2968a9e91c72aec559851f154923868cd8f1291bb151c0c8858291b305b46b548d783ea0a7246ac2a71511234e03f8085058123466ac909f1d99233e7178e3b0cda3902459c6030bf622ca461c9bf06f6275a45fc8bf1185233601d8039006a3502465c8cb16622bdc1ba8a6e9197232c51c837b1589232e1bc83771451231e09f819a8e4f2d2c393476185f249440ae47278ec21c9c5d348c595220b1456148c393be0dd44e548bf86f20ddc4de48bd9976066a45dc343068a090c40448b9917227fa19ac22d06f20cd245cc5192086284a45bc5bd204512ce3718fa31016449c2d084b30dfd22d61698159068522c618e86e50e051f9698484a88f2f10ec2a346458a021c92125c6450c7e29e2000c24b00010a9e3f2837706f6287a000c0cb040a09fc15380010f2d172611985c8915b0bfc16681f0915309748bf4737861e06ac810875c88cb0d8439b400b83fe46443ac80b10012002c23248a7861e0472452c379229d228e1c4821905fd16a62d48f58914306bc0d6808691370a84982440988120e7a44cc02f112b1f8c1cf489390aa3edc7d94891836214f42b6477b86f61dea447c129061e1d749318f708e9b07dc0fc8085005e0f3a00ac0150e99223600a9000911700545654889802a269a443c01517e51a3600a868c910b00547e84883802a2cd22f7c0150bdd0f2600a83c8910300547aa447b802a11ea43fc015202521f600a929c90f700547ff4877802a3d3a43ac015121121ce00a90ea90df00548ab4861802a4252423c01521250abe00a82ae908b00547ea483f802a406a41bc015106d20e600a8ff2906300547fd4809802a2e1a206c01508191f9e00a8fb88fc700547e547db802a3ed23eac0151ee91f0600a8f68806300540184087802a021a3bdc1e50ef51ec64f0835713e509366ad824d1d091e9e9ae837b06f22b1a3c8d34b0c5e211a3bdc8531f6e41ca367c5730d9e0b1441d4777802a0fec7f5475d8252045a230c42f0a9a118479292608ea31bd4959403387ce00ca39bc2cb22410ce637483388e4f152481a47178d8e47a2382c70b26a51a1e32a86868ddf1c4c87946978c9a1a5a373c37511c91866363861889ff0f6427f458b83fa49ea244c6f527c1101624484048927124c2c546d1818e4742361c6db21f11ad636d90ee85ff1b6c17f43058db60c12180c6db06011a7636d8fc48d331c3434e468f8c124e7a343c407265919fe36486988633190418c46378e164ca2317c6c923b918a636491308c331b7c97545f387fa4b022f0c3fd2551173601d924a8b9708cc7cd459b802a0ffc110901a8b1f1b6c2c7459984c64aba2cbc12501e212f400691a6806715440194585802a0ec42488fcb1f7202a421245838bf6180422745798aae399a181c6db060514562eb8e6089d7005493444d79aae35b437e8d68801b1d6c3e980b3001a0ee2200c12f05be0c8a1bec417094d0dbe06780d71acd0d4608b87c106f90d2638982cb24150c9603f807d0bc90c562d087db08650b8636f86e717690b76298915485b7186c37184f110dd09d640587a50dca0c749a583150b764c5a129c32504a3498c08e40b78556448c1498f91254d01e630f82290542094a03bcdef02e6356a03ac029005a0572039c0e122ed010e1f183a2808302640ae403f8db60b3c182403d82560462019c131097213e481d884280370a048d9800b016d006600a8051207d005e1878c96802b00cc128803f002a09d44884015802a00fc16193d10db64d341bf807709d600640f8801b0b06094401e804100f23fbc2f18017059222644838957164216fc0f28d491ce609347494017802e146446a403f807e010c1a4831b0036005c019905d10ba215c4058f4b00e601d42bc82dd05c20b6c47842e18086006c00b905d10ae3d2c03a885d10160d2418d807709d600640f886cb0bda1b94200870085bb13ac45285ed11b901d627588a90bda238a039c9150029010e00d801700e6417401fc0150db600fc021834b0fae4d32039c01504a2233c48386e509d62264019891106920c6c03b801903e2005c00d86cb0ae61c1c36d803f0086217c42e881f10164094972848116424c6c2dd870509de12aa00dc251002a1b6c00d892911fd006e00a803309d601d4039803f007a0064020804300ee01e41a882dd0db2266c1b5801b03e2236417e883f053e0dd418d92e9131e4c6c321859b13150b761a88017002a010402182e105ba3e04443835511b217b47f488611322460400b42dd802a1b6c16e8929110d0b7617082dc86931f8c00a42dd802e0d541a884eb003201dc0f8836f10620d2426b85ed1fd2218438a86c505ba264226bc8d90c4e23821a4c0150db600cc03a807300ee01e43328643054219c434785bb1336264498d834886df005c799873f0bda)) (q (ReplayFast.packedGroup 6 0xe2a499c60b0bf609c449982d4981b056c16880309813472c1c74bfd97fa3972133c53f04cd1cc6398816102ca3722600c1bf03e12ea631c825f0c2d2a9620392ba943f30bc7674991a006235e24f841e911730040b0473182ee05864458e2482bf05840af90548e5b059c0b48d5a875f4c2c6064267875e099c3328d770a8a410c7f79199211a1cb424f930b083e16b439886b311ae066c52582ab21ed235e24f814507a619948cc8bc703220e144c8811300562a944da8e8d1e2a3c3476e8f051b6a38841038129019a1732396c2671fde19948cc908d208626d46fe8e4102d23bba213cdc702fe34ca1d7d0430e5a051428790d50cea12841d78267178e0e341c48191065a0b5c17b84268e5b099c39686a30d620e343f28c0884e718e4139472d8cca099c6bb8731071a30d46044427936a3bbc7678efb1b6a000474642678cca35dc5e38427093e128424c8a2d2616107c5d4872d015a099c013809111ae287a396c427094219946bb849f2616051433a850f075e12642d68ba9083e29c45e39043136a1cb485a819121ee0e3c1b5832c8e5b19946bb81f71496066c1c0898b17f1109e21386f3186e1cb20afc16102be05cc69a4c378cca466484690430706303e4da8dfd1ce2057c720472d884e1cb435886a3181e0e3c0a58c038fca143a5fccedd1d9e3c547868f051c4204a406c85cc884f30dc7a986651aee2f1c14d85450e621a3c525819b027e109c5fc838f04ce0b02213c6db0c0a1c4428783f7084e292c6014c378cca35dc6048731186b0fdc9854c339c4238243368e1a985f3a542cf8ec4985b19b477d4c2b80de256a2e4c5c922e609c2614c0eb01c64632611cec91d563b5c70d8c231b5d309e73a8ddd1d4e3a747038c2585be005a005c0cb0015308e0658129001530866fc816b1c75307618983111da9306e70a8e07061a383260cc1450ce9305e2d6819a982b12845c94c139aa235b43368d66982301c4036850e980f301c6f04c0f98120fdc606c7c70e61302e287814b071d30262b19188980f37f43368df8980b3d9c7284c03a362066a5c3c261170d30060bb817d02ca370a177c2ef21ad2ffe35a8b4a97fb35740b98df097c704a45f1440f8c06103a205c40b01452fee7ac892306052fe65e3927097e717f4306841c92b71f9c4ad889492f3487c45a897897d7487c0184be38622002a5edc34f06ba2b225e3c085232d2eee09985cc926717ec3058605126609c25c9cb9302ad2ea6388857d0de63d8c5c9c2f116952e3e110890c971b101c97649b58836146c4da49f184b609a430b407780ee27c40c181851a3501de0be807693e334dc0c08dcc937326e44f84b89827e46c21e9c3f107a52e1e24b841e9697051407d4b478126491a5a2c63908452d0e92e81a2966b18fc9f5444f881a113a58dc2d300612c3657a845b15a52b2e3009324957b00ac0fc4895912a00c2552d26d0dae0772547c13f24b9106e5f1841b17b529f636693dc94f30ffc7ed49f193e236dc0948dca8f7300dc01c80351a3909d613a87b894e30fc480c4a5394a63b4c70883111d49294e5298e0b061a3812529c30f06263a62525c54519751f5e35587d6945b180c9e14a1f91a622dc2874a1584220c841834a13a1c2198485a49b9825a26e24ffc0530426021a4fdc9fb1bce08246ea49fb840e083c6eb47798ef213a24fbc603047608cc88f4327841e0c9a3c0c5910f0126d64da872493e304bc09681251bfd2436027890c93db014c04341e7836a079a0eac1d506520bf24efc219043e0bf24e1c40d1e9926fe4df89c301a6033468749c39a76031c6c249bf819e035c0648d14937b1f8c256810712b526e609981271b71036e02780db010d26d62e08bc68cef1564763467587fe143a2f4c6770bd219d24d9c55b1d9126c630e86c5151d26be53682a1141d26ae2ff8611084526a682e86cb2081027611f809d052d269e02a83ed010d268e07990a287bf134489f439da1a60f341ce84ac809b01341ef432787d60c9a4cfc27b04fe35ba447c0f3111d267600781e6933718ac89748e5903a0acc02d48e391ca238a4ccc03b21912656291852913274ebc5aa4991870a0bfc5c68263004e49aa451c3291145263e35b86ad07fe0fcc27148d191a222fa3ecc42d04ee1f6427f42f38db60bcc360498b9316263c10681ff1d35263e4c58e8f04063ad24c5c201041e082c74949899d3a07fc75b498581ee4a8a4c1cf5b0c62490a3d6c88707fe43623bcc19509c50726103830f24561eac3d687630ef2072408b4017824a0c3c00b9263064525fe45a818b12f3443401849738dee13a24b3caf306f629aa005c27d0015165e218859692c70f6c215859692bf36642168ec492bb49fc217842b1b550dc6103820b1cf509361b8909f049918ce3198d5092b70e9c018495985da0e2a419c6b30d560db450a8730902f20cc40b49578bba0fcc7c592fe92a30bb43cc494b830a34f2445c16b1ba51bbe44586ee9283051c07584ea927f0b2431e85c1096524e67a58f1d05920ddc8f349338db64d3a3dbc6250f6d0d56115835523d924be8898fc6911b013c44649298376076247fc3e700d516460988135026e372a1ddc42d04ee1f641dd42598372169c02985911f061f9c12c48b781024e723a7c573058e1c34376874f116d0ce60aa83389187198c47f48bf917e) (ReplayFast.packedGroup 6 0x13540d242d58942140c20891930a820b540d245ff936a2fe224ec2d1082b128424f8c6085ab1354269813d18ee0b5422a8605227d0b460dd838f05a2140c24680a10cca2cec24e8091031a064487b825f18821054582449d814231b405082d1071e06ec64a848d01c6410c59d933f0a06141433284ef069630843f08c73188219ac333845b1202179c322829303f6087424e8c750bfe063c269895c8bff0694613851d04f6455491e8a74893b0d8c46544158baa1772168c2610a06141424681bb0142199425880e7082e464c25687d71676106482184290a821a9436d82d118be06941b984d3023e09ac12f926f18563de44da8f0d24623c12168d0f704be48ca0ddc2d111ae06ea16ac6070c221152168c3fb037602843329043091a127c122872f05a2013c64e80bb0a82124c06080bf171a1e143018631071e063458d85d51f92177450586650bba26d428b851b06763b3c1508a0685a306ec24f80890142410c33282d11266321a168c0a127bd093e2ff8611084906ee33280a1071e06bc0dd85030a0a468c8c682d1009e06440c68087190a07ec6208c731226093c2a68901043a309c14a827b14520c4c60d42d18cca02841c781af0376107c1d389ab2346123459d904304c2140c282840b093a014426a84d3023e021c1688b8718a2105443e82d50449127633280a1071e06bc0dd91a30816107c1d3849d208626ac2468b3b04c2140c0d28f871852105641e85e700de2c6a0ddc2610a0614142468c870a82410c59d9213010e24cc21e818d017e48dc2ea86a30d5a1acc3e385dd137a105491981bf03760892499c5412426124c203848d034a1354269811f255611542058607048a125c1688933163532562a0844d09a60692643c3fb09f703ac23f44518336133c0d040a1814206241c743df8d464d0a1b3c9010529028682180a10126040c2828c870a8213ec07b8f7302ba0d9c389844d08a20f7a27dcc870a82028404985030a0a1234332838f030e4a3c07185d504d62cec1b190750bba057401584fb24a1321e05080930a0a321c07b8f7306c20572643c6650a0602848c980930a0a0e3c0c3818b251e038c99f826b06c601d40ae925103f6321c65087e112ba32541e7865d224532866fc8e891dae3bd46128e1a992b116c6514c878016240463c4a539bf6321c76d40a1a086294c64a85051ee6150420383610942127c050824509a2115264aca530a821234332838f030e175459d85dd136a37f40c08d6c94a74cfc5294c6b80ea0f3a529c5030cca294c24f838f035e11fc20f4a539c8a06bc6508e45030e140c332847f0a0a1234347841f23460a6424e87e118d631a44ae890100aa13445298c950a9a328e21788cb1b4d32860c5838e993f3b04704830f1d6d1d362d5874c993b03849f34c9b86c60572228c60d0c0a114264cc4cd09aa068a64ac713067a22243604acb8c722b2c2124a4f949e14a42918a46949f29942908a4e992709f46a24367812620bc1b3815c990f0b7c7454c859c7e05ac6fd4c838d5e1ab4640cba91eb531ee203928098f33c4c8c38ecc98ef1ae435e8b929417232c7608a0b1df5002e70f8dfb1db636cc77c8ecd1d5a0494187800a98eb28441508a6e98af098420b8c57095a1adc5d44c739bea05ac71c4c6d9c5e05ac6f046638cc64d8495d4c2b9e62240489a81c3185531ae6038181182531a66fd81811ad52f96478891914212cee36b91b6814303dc24f808902ba2e4c05085ff08492c162f385dd00fa085c8d780c28f4f1e9c5f28b3b06ea2c125f2c7a715092e065c0915f17ca2f32633c0ab15c5249e7d58fad124d318e2fd8603052920f631c841f234645c4138433b8a3620f2168c3a7092e0b44169833b081600c2630cbf3172617fc308841c98bf3d0c8748fc898bb05f40b28c6098b745cc0fc82cd05fd160e20385830839316607b92150596057262bc2610832105c7ad84ad0d6e490a629c13d0335314602981c112b52c6e43e83731f3a2c6a533c8b5069a044a505ca670542282a625c027037e3d7232fcf4321d20d12133c65f04ce495a61cd0a12681197e625865f04ce428465d85ad1872068a626c09301ee057261cd2550cbe099c24f930b1e412fe661c8bf89897197c24f8267048a3c8261bc4250c2a070c3f34c29982605bc467465f84ce30dc09f90e118523d7c32f8407189a4e5c158850e985330a41338c3718964284547935492bb25749cd927e989b3cbc3e34c379852099c62590a124ae32ec0d14c35986a30dc6e94c3582ee30d2624cb2f069e2ae2611c0cd01b23662529ca5318453106603816b119d30a662482670cca391492a818d1cb63c846208c290d1d312613390a1189a495c6244c4d84ce19940d881af1e42495c3474c45988a1cca624d3451892068a625c2670e661ac435181490362300a624c0e10ade0a6a623d28b188b3c843599140988734b40b98dbe9883159c8c6493580fa1a3a1d7c605092e0912133c71104ce0ebc49a853f093e051407b811301260a6c608900325024a34464930b0c0243b49514935875e127c49a8990987f0fec20f4a0b917216f45054c3d843e49c261dc36307190ebe1338665031614fc6bb83af04ce30ec1fb850f0296302261dc2670316391261cc3711db930de0be8dee986b060c72c4c2f8192033c68c4a6794d216f45334c099812))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e3fe85128a6b24541ae835f13a1037e06f835f06ae279206fca0f06a62cba03bcc4906ae0d745494057803201dc06f85351176119c44585ad122e232c02b8519163a27f45d08ae106ae4ef229ac54713360e9c4bc845188a21c9206fc4670a8e3d0c83a80df1196015c28c8b1d174229641ab824e80af2e945c28b2f15ea055402b446798422f62228c9131842146458e80ab15c1037e15d846b1336114439290a5074216ec48986a10a321e141ab8b1c80ef01dc0ad80de829b05ec72c40df82b21e5a03bc07701be053c28e801908ce05346108519163a2b841bb853488cf4cec2a3414d941e2cbc1158b2f17b22f4c57a863f109901de06f80770a8e06545c683ad071a21141958111029901de06f8547171a101c5a283b1087e3dec8cf9167013e311c03b435b86ae0d6a06fc0190126151c50e8797187e22d483a88cb08ce037a48aca0f06b22ae2233c18321c9037e72b81771bd500667d88018817f039c06f4019985223841c68547017e03b4233838b043e006205fc0bf1851037e874917e817f151c1c68915122e066c22080df017e29dc63d83a712f219de28b851b06762f141bc8b2684fb19dc490855b0aae361c13e8e4a922b24546144c4781ee1e5a50ec0f701261e5a48ac91501ee1e5c049815b0a2e287428d8bc5164e0ddc575479782ba487c5ed880912b60e9c1a08797145930fe25383b1074e024c957928d070e01f403d8bdb233e05740ed803f06592f6e90f88b5006124562538077082e23820a6c387029a211226ec4dd122924a6108892925a9129635884a495130de47cc494b82fa252a33bc677188e393250ed3c5187d25364a68bdb15120de450e4a8997b62a22490c9210cee1564754827d1b59311e2ab8e4e988301fc7de4a7794ee155c2ac8e5c864f04dc1934c3f9cae156476f4c2b847a4a4a600c3f507de0e7a53bcef30ab6397a14bc1ef052d29ce10a8c00939b0d7c4e64a2b94ee28ac51d80ab14e52b6636f91bb0e0123d637486eb15b115e661f857888f311e42398086846b08d401848e191ea39b42ab8e688af323842bc8e6a985330a46154c3f8a96153c2a68e64985b147497c87268ff71fec9e04c2b9cde156478b4c298a96153c7364c218a322e9a607c4dd1661244e4898b2e981b18043048688980f183c35e88891f912e3e28b851b171d2f36543901d16792bbe8bf86888d432f3459580ab15dd08ce28d86a081730aec05c82329227244c5ec4c0597aa2cb40558af2933f267c602827b04fe3442602cc931a25267e4cf8167180a09ec13f8d7a980b35f413e8e28933f267c6ed827d1ae12aee3288aba97f3417428c8b9c959f2b3c2978ae097532bd45e8892f14d92e4e57a831d15712bde31892fa957726d499c43678cae4e02119c233278e195c1b34a1197b22aec5088af70d8a3ca485e88b0971f2f049c98bc4936b0ffc1fd868a926b0fdc61f491381562bd2481c04f00aa1132462cb2314be17b457340b98cae02e489145b396222b4c9418a4c88a318ac9a44415a7b22632020c0410af615f433291051f2e26d217cd0f7033501068218040849f18741ad40a1861e37a2020c24f01421414228838305f202fc0568541080e463422584d30082067a17cc54112250abe281850505f1093e28180a108a20e0c127804f0b6613340cb8505055e32ec20a815e8b6702841bf8383049e240c02786650a0a0abc4ff8b8f121a32ec0618e23211a24d404c84d50b66231460744cf899e39a42a78f12899f15342ad8e6e849f2e4c26684cf01420e0c0cd91cb1752127c1278c14975302841c191cb1c892e4e05083830346134c2288b8792ba1f82228c505170e0284228866507f61fc42a080a123960e0c020c1a31c8a03dc7b9836100812e1e82180a1027e01443bb84d509a616dc43b845123960e0c4628e4488a3028433283fb0fe20e0c7d09043014204fc028877709aa134c2db887708a2231626a84a1172642344624451814204fc028877704320fec422838306fe19943f88ba906e63e74269805108a2047c5c34ba989a6014418182cf059a11445c3c0bf12b52c1616f8e7a9493293c5244a75a0fe09ec13f8d9294673adc7048de1002e3b021ddc3db0775282e6fa8d6302ce38e2319c6331bc126f61ca83d907790bbe10e826b05dd26ae7838f0d0cda3b124d4d0f7251a0692499c843001a1da2489d03d0899235e5138523146523164da8d0c914f1b1423e489ba202316a41ec15918191e0629f8c46825b04b43c045f98e1617e23c2c62113511cbe16b88c48cd7049c45346678c3e226a200c2070801184609291ac83ab0dac0ea45ff8c86442a24ec48f20990f2e2a083ca862b191c18a44438ec6210a21ccb210b7a2cca168cc2d1de903f69218c808143028407e838105ea128424f813d248a1994228819f0a82133464e8c6081fb02841c086650142123416880fd093a19941308c9d087203842218e4521ee315c3528ba881fb02841c080fd091a028433282d1093b30140bb8c0685ab4ee494640fd8cca140c72291930a8211440d1882f012603f464d42d1967645ea0ddc1a3260203f401840a18cca06ec246850305a2127c250838f01c6410c0508091031a064487b8f6104be43d416a849d18f61bdc2688b050bfd0b5604884112326110c21e8c8309d902860dd82d10142199416a849d099a) (ReplayFast.packedGroup 6 0x217c7e7829f0ce51ca647a85350e1220ac3948af5157229b45d28a0f1f8e0dec15084830c3e219c49386cf045f16ec117472992aa1ca429688e3123e2a945704bdb922e43b45ed4be39dd6383c25c8eec97b7245c04d8f4306c6056489586ab0d7e12a408990b3035a0e2a5eacba506ba2a9a18ac3b706292f1e0b2851297130b1c36485f58e1a17d25c0cb73173e1df45a64b3182aa2e8a48bd04308a1234e159885310aa078c2dd8c631039231e374905d0c42217c42e9207103e202c2df88c72761210630e86c50c7e4f74903885f10ba207c40585c11082231e25b86fe8ceb1b3495b424f86ae245204dc09b240a234c598409b9662093c33a88c7122e2e24329904717021acc04d8fc8922f245c5984b898a8a3d7c0cf86a30d6204fc2d68c0288273d6c05f84130c56025c20e4b43974a14ac5ae467596620a6c5e3824f118e245c39a8653032e06542a28b431fde2e0461583d314d62e241a587bf0716180c0a5867497133d5c5c4851916ba2bd45e88a6d076e07946a3817b1c8d2e267ab8b4d14b22b845cf81e5076e380c7518e9f061e0dfc74b491784ce20aa463cb3104ce093c4158fef17020a7c15d82b301be245c463851915ea2f441418a6c918f29645708283173d026e301809b118e19d66088bc70cea1ddc3414b81936a302a55dcabb0d112d7e0a28a709663410c5af8451053630441278f4316624f7a5afc24f053611445e38b43132239125a3c13d0e612d0e9468c0921da49c25a0ce631dc605940bb817b1c7237d46b1924518112cc687b871318be066c60386ab0d662e22596c71317fd2cae7c98298962f41f47284b0b8d6646c2544c8670a321cfc5444aa586f61b3496449558c7e450a394c72910ce1cfc4aa896794fa216628c8aa68e5321644b3872883db07b48d74335866a41ca544d05d173929ae5b98519170905360a68d5a941b229479a8a88866b3cd419a49ab9c6623760b28e58919f43dc9ef4663968e12b221bcb430341103645a921f22561034595803086430dec579424f82920c8492a8675070a1a2c46981490cea0c8492a83850d1646241fb83f1178e1c94277824f0a3a06440c582dd0a8e237433190a9086d093e190824f070a2f1c0a489ab05bb0d34196424f86420e144d58321070a0e048c483f1029219d492a84ef05ba093c865871c849f30445e3829b09de49540a4867523120c841c0838505ba220c0c693630d161c945068c050d16304c63c88cf02da093a506d3630d160fdc63089a885bb1a2c393904305b926ae0a4867524aa1a2c14d8c11178e06240c388831355255628c8ba08643495419049038a322552304c0cb17c5180613f82811d210e5e7168d4d02ce377a190c39702920c8439a86090cea19544818601272e1a32304c1490cea06bc1908609072e28340ac815b02921a2c3008383057a487c443918918220fdc44a4a0d8292484c33a81490d161804346838312f22cac1a14609a3120c841cb89b507060aec3938eed2412037a300c6010c121a0a190c14911a619d41904917965e245628c8b1c91a7099c5ed4321835e0e5c5528903064224548c48bc7110606240c680c11e860d347ce89a911a6076463c91db14192456552839712060c840d789170e4a46245e383f7110606240608f43069a3e745f288e303b20d649628b810b8e414448a4321872e2a9448181af0e4a46245e38883031206340608b0b06420d2c1c18c7917aa2cb45358ba10dbe3cfa585d18907e2303c48b8b0b0706233c6198c4702aa247c5b98379097a3bc2585d18906430fdc1c488d30642316c392424f981e245c4678c4702aa247c1278ba4954b2a9458b8b0b116a487c0ad918918220fc44ad4b0b962e061c0c48aa5072e46241f88fb10e4a25745a08b5f16162d6c5ae86e327320d5c362861d240e3b9c25e8e0e96571afc8384b17954a0e5c0a48389162e22d41a281210136069258bcaa5072e3ec4277872705bb1c947768e3f1df201dc06f832f0b9e2c5c5988b2d16160b7459549aba3120fc44ae8b4116b630cc63c84bd13552a961c1839720861c9c63c882b974214645e94397a4aa0e5a350c05b105510de60286a1119645542e38c471c6d0e5e61f818b0322052463b854523122f1c538867507ee0e5c0d78aa518e90e5e21b839698ef052433a854704ce3f5c5ed4c758e4a0e241608f4318c30c8462dcc050d42232c2e38efa98af3bbc6f78ed11c1e41641078016987f495461f4c4992aa14644c34bcf979e1c92623cba702aa2cc2168c2d11d8130fe61f81910a8e05248c48a7107ee160a61fc26707062f6c610c9b523112f6e5d0851917b3410c5e94b8d8402082c74a4b4585764e8a549c3f3245a240253bc8731f91028e12180a2943b086c0ec49e5955e13c454e45db810601ec23f45d98bb6176404342a9811e0aa24e8d1ab068a090c4ad43f9875a129a139c3f91201015e187875c8033012c7d880570032067c2d6888a803300644e886db243e09cc07b815b06d31f8c87d803084e71b6c25386c306d212a41d683b106520cac43987e303b62114049827293a300644e887990715274625383a702b62f6a490c6cd0c9a481a48bcb8317a9245648f8a6e8033006422849139e5240ba34ec869101621ac82285c70d3a1afc9e640579f62015a45dc6c70b8e18fc9ba91c710d60c6c40a91d7070d)) (q (ReplayFast.packedGroup 6 0x6c419986370a322c8c31f861d0a3206c49d78531247a0d2c1af88bb13c6473c58f46378a322c92199c0ab05920d5c1bb85f12422219c7998333029e05ac0b2816f1b9e395c69c85ad06d60be20dbc2950de206dc31b8b71167a2b045fb8ca5178a120c0aa852b17122cc231bc33916222cdc54a8b390c9614c4364831d15b216ec2e3908d16650ce605582c906ee0ce45e041b7852a06dc1858295036e0fe429b83570a321b149ee885d1016188e55992e1269647545d843f98a322f0a0dbc3f90a3206dc7d988670e7e2c8c19b8a90836f14640db43f98de202ac164835712720ddc28c92cf10ae46e45574295852a0fe4583457789060554295857687f30fe456445858c7216122fac80b0d92186c2e3936510e115de2fa8b3087f32b4c7d9853110ce3eec5988aea852b0fe414a45378a322efa1fcc3f90a322b0a1fcc3f9096b146457343f986ae187431f8519159a14c491e8ae8862f04f445e430b8a322ca214ac51915d9095e3258531240d071e1bb8b40836f2a645ac8b0906ba19d20a9c77d23fa4602084cba114b22a9c4fe90511739026e2a2925680ef410c0e3810902a606dc5e8807706162bd40e38b8501362d748238735052a1a8c3588a0f04ae14dc53642578c8e2e94201870b0aea07941148853103620a431190ad179501de0a98109038e095c03b86b3208d095e0db8b2f02a62f4408481c7174a055457a82c90e4a0c2c5c28ba509061bb43938b5d04ae0edc3ff87fd0bea207c3f488550df612fa117c6ed0f4a202c98e8317096a1c0a0dbc1530212071c0db86b3045e0d2c1af807721e21b3a03bc34b0ca601dc06f88a305762d140eb929f25e908be0e38109061606dc35886a302a6042404d822f10be207c1fc8a6a8a6f30ac0cb914887f314645cf8ae1169a214c46981e50e190c2e2a28734845f42b45fc41b78212411c0e34153838e14dc084c82b0e4a054c0db810917a2170411790ed141e2bd48848a6d26f2203c333422f8e4a17042ba8ba50e162e142418ab90f222bd2084c1b70e4a071c0a9822f24021acc89583f9038e480430e87250d8a1c1c04d85350e2a217c42e881f0f42202c2bb8109156a2a7c31e85c126464c8418584b28aef205440f8af113b61704991866703c6247451441098e4a0b1418e82e50212463a117c22f10b243b41fcd1090a32195c5cf89fd14b217041af82a1136108be1fc8336836f1c940e381530afa1bcc8319333049e06dc5c28ba515721b8c241870b15ea2e4c1178257029e05c47a18f9d141e19fc5e582758c621e52117c2c50ffa202c438822f2695093e87188730d6906de42c833710ba202c28c8ae1110a4d2a0a9c2750c6e071c0a98b85165e2f4c5d2848302aa1c943718af5059206dc06f824f14da41d483d8257179620042b986c70ee9093e41687bb0f7a207c400937904ae4ccc5e841b7970a1c943718ba502aa2f4c0db8a6d049e151499980c120ea2f44507863d0b8208ac40c87bb20163f82127c2c9170a1b8c5d2815509062d7412b864108061ffc40185f51fd21b1c34c8bcb20f6283a0dbc72517a617b45f487bd17a22004870854504ad054e0e3867304f2093c4158637122a187439286c50e2a21740a993330a322dcc5cf893f15c1054e30e87250d8a1c5442b885d10be14647a5880b102a41145b9894f12a62b845a686e30592190444286710cde1bfc38080d90416116427a879b0e7a08ac40c833102a6054418684850e7243240db8f6f038a2022242c577090a40921fcc85f103e0fe2339c24f122a20ac39286c50c3a1c5442b8f4b11c50fe628c8b80873b043c0834275838e1c9403b827510560e745c28b2f15722e948ae848320561b240aa85f504ae151499b933320ea101c351887917a2283c408874f1795095e3938256873b1c94415851900ee1b149ee885d10161e840e3809b154e2b84397831d26964b8499082e50b762e745cf810913921b5c99983f9073909d6392827511e220aa13acb2f157229b457a8b930ce640ac1ba82750bd923c636293dd10ae3d2c48a88e38a3229642f68ae0910b16ec2e3908d173920267988b9c8e4f2d0c5c2470d8a322962339cb2f14da2f443738af48caf190c31e8a688c6f1c1c3868b2e838f245c38d81c708cd163611e8657056642244424295a1da0aec1b1838d071206b415b832c838f16340e3901f038e19cc48b4257970a2e945d18b5c838f163448b920d14d6245c2c6880911c6071c11e865718560acc7d3829521ee1c9c2a3821123b5071e37489170b1a2024471862b0a6a30b44788987157229b45d28c070c9a08a42418df310d6219c822878d1f7623d47ce8795179615cc0e386231e5618dc12b83a116ba029481b479587621e5247acba5130e30b4389809b029e144c2018b5d25364be419f818b003123c63128519154e248452c48e38d9e283a404c9170b1a1c4c04d823722563d0c1b186bd02b64a6c39385471dda2f5428c898710111e5636b92fa8b1b163438d89168e53171c811458d922e19cc2c646cf8a3227f2339c6db01360d84871921f116a090c62483688b1b29ac4158bdb0e5214d448b863f11ea1c243398af5157240c45d287230906219c3678fbb17961b5c1d88f31211a163457b92191f3a24a40a791c516b919ce31f861d0ce61c8c3ca89668ce718fc28e872711c623c448984071f4e) (ReplayFast.packedGroup 6 0x27d45bd8b7914fa21744058ad7237e4d2c8ea8b7484af095c1bc8bc517862acc53e885d1016195c9a58aec86f30de42988fb310d2219c405873f076a281c5e08ab115d646fc279934a876b18fc30e8337247a2aba1bcc63f0dd22d5c5aa8a9913de189491e86c514fa147442f885d102a202c99585bb0b8e42345a7433996ae0d7c4f7433595460d644fc431f8cba0a6212bc5f114062ef45df8b530dc61b14312825685730ae432443199c8a48549ef43178c3e0a841148254861704f472243098a7e47d2163c0ab15cd0ac68218060852f1b7c3758adc847708ec14b4295a31a107c79782b0851f2fdc5f885c117e90a0e20d8bde8493405c5e64231869e0d4c4e9406180c2474c03b41d1957e4d645478890817b1ba452e884114c1018603b806123c6018403b93b70179071e6338bac817b01dc03080bd038e2cf458c8a41162206c4564877b164219444cb8475121e15c4901850d1061072e201848320e6219c7dd8513178e053c0b5816f1b9e0c5c69c41c7817a071c5438b9b16e22f14124815510063fa44168b06838f01dc7fe828f02aa071c5a48a551732100c1bc86970dbe1fea0e3cffd0dd2071c124880110da41cc45283771461071e52684851e7d06de2dd85d110aa2eda05ec07700c202f4185851927122c545848a37164a1ba42988475038e0d7c4f192f70ca206da0e3c6c50e46219c39f8869101623e491e905d0c4a2c7c0e389e2817b146405e8bc30d8a25dc5ac8b7f03624e5423a92030a1a20c43468997181a16ec328930b1f9a2ee41d08bb110aa18844098586817b146405e41c79e62073c0e88584817b264c14a864b06ae14c405e8a61247a189431089c114b611d415d8c0d1f9902f629886e903620d5c05e88a5029e219c799873f0bda41743db816527be2b8c4ec8e5904d63cc20dbcb210ef62b0a06cca3101562a0a05ec379066902c604388310a29018603b80bd0a7e03640588b1916222cdc593864104ce120c295840300c2290488d90e10dba2c8459c83b70efa206c4108fbb0fbe1fb428984350986053c057811503490186201852b166e190429f90e116422b241db81e510a620843ef8061086502c60588b69172a2ef412488031fd206dc4c08a7e836f05544168b008163260429f90e101622e645be8a551722071c56f40b191ee06dc0e580b104621b8c3be881b10463eec79987430f52092457581e517ad08c65db8afd02aa09247f8882c816326b45e080b117d9072e5b68b5716ca2b4c0e3c155270506de5318a4d115602c453d40d980ee02f406c81530665036603b80bd01b206dc0a9c53f0362054a06cc077017a0d5c29f81b110c64a2c32c86610dba054c2f886c5096a0b2418480d9038e15dc52f41c785064db4373415384ce15b206cc519176502f606c833901b202f40a98b49172a2c645c8908116fa3ff40aa840317321704482886b10d2219c822880b1f76101428984810d22073c99086ff171604dc3e68f6e82a7036403b831f06ae06c40e3851915ad036605e81cb01b22fc45b889b7167a2fd45e280b1876e191c3768575090614ac20182490ffe1ff43ee881f0fd210d4219831910aa12fc261866908b2170c95e87050bf21d6411880b081b3072c05e853706160d5c06c82c70c3a14640a98bc2858f14645dc40d98c3a2cd43838b67126224b45b786ed0d8a17044d8871510be217440f8815101612cc99185a10cde4c8437f82c7059208041da80d909ea1d1a0e5c45d03962da43258b37177a3d1c12441cb80ee02f422e81cb16222c8444985bb211a10e20e5cb35039512161a9834b16ae1ec40aa92d7149a2b4c1648a0c83973ff4374872310d6219c40f8fbb090a0d3c1a9858904922edc5588a0711264b440e5458986a60d2c5ab87b102aa4b5c2d944859ffa1ba439188671f7621ac40f848504922edc44992d109e716ec8468bae890b1ba439188671f762d5c24181550a2617dc8f68ad288bb02f422e85f10d8a14645918b5317660d5c3258893118e16ec8468baa88bb2cd42798b21090a1172279c61d0dd20d5c28c84f30a6248f49038bb50d96224c8ea8bac89e71ba45aa884116a1121644985c10c6d117628c8b08861314645a940bd817a0c2419ccb9b0a322dfa184c30916324ecc5cc43338a322de2184c309063f146458a43098a320a565bd80ab15ad02f605e8076851f4e445e042498a562cc2113cab10d4e298a0dbc519164502f614a81b7063e02f459e8bf716e22fd432086f103622f140aa84030a562cc43ff87fd1006202c7f4882d0d322a1c50d82ab06d641ec1c38be706361b1c8f740bd8de206c419c8b11166e2ce432585310e4621ac43388151f762c9c2418403178e322c1248827017a089c3638b33239e42341d889eb0b7608a4147931f1482115c14f865d27da107a124c61f0c3627ac8e78b32817b1c2437884831622192c298872310ce20ec2018869101621ac40a890f104e092459991cf211a3cc40e789eb0b76174c0e9848f04520a3c38083cd0fc6290422b8309017a360a124c86b102a411436d85c70d3a162498f836b049227aa18fc33306160ccc1fc85370de20b24362835727ba1464383885d090a202c42f88150c3a06c44b8897516b2190432b89b10dfe19bc380829f09de13d4279845d06360c7c86483870f0a35e45d846578b76171c8468bb08667))) (q (q (ReplayFast.packedGroup 6 0x29545188a6314fe2a0c241852d058a4dcc3648d07218101e612a864d039a01e42f88b01172a1b24162837b090614b43958ce3218101e612a81cf0d9206ec1ac82a100f22b7c0e2837b039501e615084830a5a4dcc6838eed1d9a21ac434837f0f1a409403c8eda839f193412a8b9916062864296837b04520a843958ebf10d622dc3c98437015e0a120e6cbbd17822bac503831d06f60d6415081cb9dc63b041bf8ed4838b2e6418e8ade837719344fc8a1913ba120c2968df306f6338c0dd4065a61a2c1c2378ac117ee1b245cd8bc50906421454381c5051e01945f841c5950e2b045fb8b07063a11bc5fa8b9b178a120c84281cb08b2286c15081c519ae332c1bf8cbc80f30b6403c41c58c521e2c21a41bb8c5221a2060c02f07a102f603b82b1018a11bc12b80bd066617c436287070a322ab4573835d058a0c740608bb303764c340e741bb86f63f1c1178868818317c436280c10396297c0e68a02817b01dc15880c508de095c05e8519037609545bd8ad7153a0d7419b90c310ba0dec9c58a5101822dda05ec077018a11bc12b863f0c3a09540d88519038a02f45578aab0d8a1704420834b25b902f603b82b1036214f42b5835d0a3214f40d8930105160a5410f80bc852b06c429e8abf151e4d62145cf4306c6056c15c838b071a103443d42578a32095a0e2c0c50562071403b425780ee0ac40d880c5177e2dfc5598bc3096a2bb4366831d10ba202c9908bb9038b03040e242558dd20a5a10fc2e10966217c40a9045043e095412b8a03222a429c5d542578b82210433389f484ab17c4502878f214e2eb210fc4b310be1e345d98a010c3a08a41508255014a11a414a41cf94be02f452841cd86f61934312845c83771b143668aa0818314f40d893010516030448e92fd03de056c0dd83c71385071603b80c50562072c0e285190d8a1874202871510ba202c0e68a27144227048df934b23aa296a0e6c61d0d8a101438a88571e3a217440581cd1f8e188a0e6c61d0d8a101438a885f0f1a2a2c4ec878f062e2b8c05286312625071628c81c48397196c2be8fc0838b18745e18a61155e18fc1ae86cd266a11720b0cff507a903160628077130201dc15880c502c214fc88c41618a7e311429f81b10ada2a3c711934527720e3a062c2b100ee095c26180c502c244245cd8b711582120c38584f308b22fdc37186c9160e0b1418e81c50ffa1e844a3843305c50716560831d058a1b2422c852b0806120c3858513029e05ac7ce82e504ea1e745f385730c5d058615880c522120ac4062807702c20a2c0d884f318564f5c87b90b31c89058626182571ffa0ac4062807702c22a8c5a48b950806252427989f917321b7c364937510d621a4433904510163eec3948b8b039e120435f92c714ed058626182570562031403b84f30dd23ff40d88161153624ac5b489f30c7e187c5b686c926ea21ac4349045102a202c3948b63039e09d4798908d0d7e1ac453b91d9039a29e42f284711ae503161588077018a071416581b121c60d841a68379071a228c95784be838b0b2c0d890e306c244ac451838d0f6a0b02062c4c304ae0ac403b81c5137612145fa8b71150e193c5cd852b0806120c560870b0396116450d843504520a843c480c50ff22f9c2898275029e3e720e5cb9b16e214ac20184831e86072c0a78796839706c45cd848313762b043858f4322560d8c0ac86ab05861afc41e8b0707160e34378821f216649c443884ab07562f9a0e2c4c304ae0ac403b81cb129212145a4840314aa2a8c9d38ffd0e162e5423e833513f2187c11482a1018a2e2c13a8f311f3a07140a780790f121fe434d87448397130c12b8ffd00ee0be40d8841b039613d4242441b925612121bcc1b106f10be612b84c3056201dc23e841b08fa3ff40d881618806120c7d988671f76144c5e3814f02c24f7c09e82f888372a6c52689f308722da437484830e162db49b9886b10d241143c685f5083511f60d8847c8837106c5b144f5915e0dec47744f3836242da261c51904ad0de61b1935a84af0ac403b825706f20b2c4b781b121c60d8489593c90486228c1c6832b244222048d14379836225bc242847d06f1095e03b82b104ae0b2c0d890e306c24424895824311460e3491084bf8f6a468c23a82c0890b06c423a9395240614343468831277d095e12b807705622bb40d88485096b2acc794847d1411121655986cd10ba202c0d88ab308fa2f0c1bc88b109de4e5223ec3631e860e2c19cc7991869095e1588077067211f40d8848504ae29449db81b108fa12141bc42579f66219c39f8257276e288479489c084af101412b44b39e5229f450144858c960d8c85b8a27071a294451086eb057614c41ae86cd0fd6297a23ec48509662a744fa8f2910ae3c7423e44b3890a10140d88fb310ce1cfc5a0837b13b23ca4545448583620d8c7a190f10716254461a447d9f8e2b5a19cc077056206c423e8339167e121452393b704ad121603b82b1036211f432689ef0c4a2cfc54c86cd067211741bd8acc88fb0d8c85b8a99159a0e34523835d0d9a0dec15d92c916a51176374847c88b32b041ac8a1a88732a6c1ac89f2886b01e429d8433838a3cc45f342e78d920b94173831d038a3cc457c441b80f20714798437986f210145038359156110161af835d139d0de612b8a9d16fa) (ReplayFast.packedGroup 6 0x1c4c14981ad27c6262c7e486ab0d661af407d8316837b3e740ec81df058601bc21c93bb27c609140518fc907522c6a00ec079071e03f41c481b1035e06b499f801d2426069408f837f0e263d0c7ce8c5f180e43a43f384130c5606f41128679083a3e2c5c34225844a1a2a07ec651066a444200ec079267e0e3c0d881af071214740c7837f0e26317c35986bd0d5621947a1926b012e00740d6862b01fa06f41778679044b089423c42ef8c5601e499f838f036206bc1c4834b052606b4345841d0bb23cf40fd8c27038a31cc3f0827b074d06f635582ef037a105c3454439843a1a145a2862703bd0c5e5058c27038a059c13d830d062d10d64838633133e0f220e2ca33038a3782219c4330d1106fe31681be88671a2c328937a884f4cfc1bf41bf837e1724211c51503f110865f5815c8837106c0b6817f1b81106e69081691a5d103e213816902da34920dfc1bf265d10362d593f2880b12342564403899a2d2a1e8d33b0fc20de439284670a5e2b8418e8aa6879329245278a590a5e29ba1e3c2d921f90ed62828910874f0cec3928a6d14de2a2448242538dfa094a1cfc21502c5036606c8a86864b0d0c359834504863f4c90981a5064a030a1bfcb8f08a10de629480ba86cb17648464359a346108c41c8fc8869f3fe48748ff6839b07342284341861e1bf493341cd844e146c28b80bb0dbe0732172c2e51f16274219ac6f70b624c9c2eb88a0854f1e9c153894c855b0a4c15690f6814f029c25586a524850a9e18e82a6808f011c19a43378e264cf219ac27f2161072e29a81cb20ee148c20242d3a28a08f4149831f1245041e24a82d3020d0c9690f88b506490cce9098979068a0f1495543258062211c95a42d98d461aa42734253861e094a070c0e103260b6218bca310a32289a084c1090a3226bc5e942f989a2131a16cc28f09c90a56070828e83cb068c0d0811f0f4505ce98081a327aa43dc1b1912b243e1acc437412f825e0b6478783e51df904b632f928d046e494a003c12d03561dbc3b98763000e0be41f483e71ac205cc3358294800f1fcc09687b90e9613e40248007052a079470942f997fa0be433588431bc50be60b983eb1c3105ce69581731b790b8654985ab0649087e1e481f8825f0f9c170412d825a164409741e583ca1cdc6dd81731a5107966e88e43184a38020e8c21f03a20792173c02f00560f3c041811285cb103c210834110721acc35f8924820b467c5ee81f90dee0412171c2e3117d0a3e21e828e85c70d4c1ac88d4825f394c09781331ba10b861f083e91e010b661f183eb1dfd0b1e037806d065906f647d81bd15ed0b160dc8c4a858708740ec42b9842a3e4a14bc55d11fd08be1178ab6852b394c6f281731aa90a3e1f7847e84fb01dc3c082b082cf37a471881671aad095e0dd8e32838f062c45a921f22a60d144bc89d10fce180c12183a724d610848818f6a83771cb46f741b7961a2c020b0c13b024103467d185eb102d01e68218078818b13c4458407984ae01e40e3816100f206ec06880c50a2e2f0436484f104fa2edc38b90c7175e2ef457588b1109e207c0db908c84fb1bcc8238bbd05b6116c27886c90a4a2bac16288b1109221443cf87410abe05dc0be82e6837701e40dd416182c2095e06880790d2a03120b0c07902c2071e12a80c481730acc1c78389035a02e41b9416180f203140b080d10376145c5e086c91f6621a440584f11162145c57541bb895e03120b0c07901760312068c0790a36031205ec3d302c101e604d904300f2095403c80bd0376095c29380d10a2e273c55789e50da64784556863f23ee455430f886b051e2aa2068c0bd0376095c90280790a2e034438d81c681a31b4c7d891e106ca17c406891f6838f08c436484f10a4e1ba48fb915510d2202c37f85bb211a071c58f4231858e2c8a068c86b102a18fc4b28961140a2c94068861f04622eb212bc079171e02f40dd825700f21524389851b0a2e25bc5038c07052a08cc32a891b0d0e4be499d846b0c564a6c19d84490bbe43a4921926b244225a42d5829b04f90a5627885270c7e47dc8aa861f10d62ebc147c81504610a2e1bd8aea84af01e4113c51b0a2e2f020f2c357139902f69b880bc81b3036452040bd9e7602f403c81e520ea095411985270dd247dc433873f044e145c54881cd06ae0ed2113d1f710ce1cfc11341e5817a18e420380790e2608dc3778f7904ae092c1b18f43243e22d40ad823303ca08ba05ecf3b01790a16389862b1e3e19542038c0720da185c15f82431eb64cea12bc07904ab15244794231a11a47cc852422f8a361a52113c6e9066e145c0e641e58a2e1ba4293872310ce1cfc435881f066e298c5db8aeb12de07942d2895a843f07441188a9482f335ac0bc817f1cde48746fd41d186b20d3c1ae89ea839f3ab476d8db30c12387a0e6c227164d072e22c835f06ba27520e2cb051d6d06ee82180bd80f202ee28d8517178901e603c871b056101e603b80c5241e019603b82b1018a019429e81b126020d8445a90e30486090401886150c1e182c165912b22124f6c03c86f9049d01e698083c70b7216d422a844b0d6202ec950839f23060e1c1958f3c80cb03141588077017a11bc0d8853d03a2019429e81b1260206ec03c828b0ad506ee5518a8d14462ac4296837b1df101e612a908500f2)) (q (ReplayFast.packedGroup 6 0x126c1d886f725962f3c13880351ad900862a0853901da1fc47b585db022600820f6c221188217743e0897283bf0ec436b84aa8387028c03c848d27be03e61c583631812039487b8c5304e9030e03c933f0a720dfa051d043071e028c0c381b1001601e41c480f901860f1c02081b1021308cc41540a3871e002c03c838901f2030c90981c3014645147d3823d0d7e1acc35581b1101a1f5c3f284ef0082321c45085f103da3cb47c59237031a0a4c02d829912ba078c7df863b043d028e07c921300f2070c1c781b1267e030c084811f031a028c03c81c30212047c99f838f036206bc06180f90016484c0c6827309fa0e24020848d1f3a3d0c62f87d71676105c0ef8c9512ba08bc5ad8b6b16a6148c5294273901a317c051410980f2123407c81c31e860e3c0d8800b07120d2c06181af078e26a402089070c66059c1398233167617545e78108843f168c5b040a39f3a1f9c051803112b6124c10f843484eb317c35584a884e717c4117831d15ce2bcc2908ad0803b06c400e41778aa2041e3368f1881f30e3c0c581c300f20e240c880c30362002c07c91451f4a0b4c149805b0d5618ec32e8fbf03c6203427780410be208cc79685a3179103e61c781b1001601e40c5818f0186070c0838f9d1e8606442a080f90c66059c105827504e6077c7e4840b062e087c62840f9871e06c40058079267e062c0e18f9d1e860e241a585410a3a030c0d78c5f04ea203402082330fc231cc2338321074d02e605c8ec88187410c03c838f035a044c07c8025227204f40d781b1001605dc0e191451f92180c30a8285034a030c84e8425051e127c2724285871e01e42a09139038606b408980f91f9205dc0d8800b04e7185430191a3084a0eb427d424583a2356c0b78e32838701e41c781b1084d05de03c838f03624cfc0d68113004a44e4112926a814f28141508a6080db37840bb8e50803b109c03c400b803a002c0c38c09030e0c2a010c48d0a060912005d205003a01e40e19215001601541f88021076a20c2010c01d071e01b40e1800b00f213441c4805507e222840c4862b20de14541e7908b014e00a42bf83370e260cf41b1926b075d002e0058079003a070c90a83b50a060af4486806d246e32641c186f7057601e400e81c3242a0ed4281883100424b3415e82bf24a22434280806d20de09d42f1801d05764abc0e1921500da01e499f810518ae05e60e58178820b37d46b1817f1dc5002e0e18079071e0e2483282730c8a00740c4806d246e1bdc315836720de1ab424683df242a13bc99f800b020a10cc1b1882f142231a41e883c9159e0dec76a4273803a0e3c0c4807900da0e240e1906520de485499f827302b60d8c9358c6906f21f82139c01d071e062403c806d0386419491b86f70c560d9c83786ad091a0f7c90a933f020a002e00583c904df29d47608e95050236620e1c06d003a01e41e384e500aa44e407b838f0716068c9ea848d05660aec7118bef09ce0dcc32a85d5088e0f14359833f066e3d5c018862703c2070a036d205003a062c1c7806d057e01e41598f570b6227fc0ca83b5003a062c1c7806d057e01e4159838b05760dcc7ab85b113fe048c37b917315020cf43898c09032e065429c9215091a126c7988973119a1114137872504e3016472a8c2f035605ec3b98d571ad24a1c6b6426f803a062c1c7807905664cfc1c5834b16820cec28b80bb0a360a2a122d18f0ef101b6036801d031603f66048e4480db00740c5838b071e0aec1b9833d02b605643898c0900f23dcc03687db0c5603f426d8f6d09361b5c0f08c3681fb01e400e848d032a48544b98f7300da062c1c5838f05760dcc19f833d02b60564604895b0386078484683b1252a107a053d06d18d5007603c801d057a0acc15d82bf014e013c87b80fd070606b40c8818d11420c940ec920904dd07660898503004a13941e080c281fb007405382bb119d029e00e82bf056601e40df81ad03b200740df80a707064822053c079003a06fc07e81ad07060aec15e8245014e09bc14288b50c5601e41388051031e11e417242719f3a4b34798862b04e6095c20d827118360c3c5054273a3420d12138c68108f2103c47388db0b7e237a137c1d104ad029e1228079003a06fc0d68383057e0aec15982bd267e197c935940103a218ac24682af075a029c33d8ee326a21e9a122c079003a06fc0d681b1070607e699f8a6706fd07667ab85b113fd06fe5a3819a81f714a429193ae803b481400e40b99d8a366476187d91c5d007600e81d9071218ac07d862b20da3d0c05c8cbb037d02e640e80b926d107661c7801d00f203f40d8933f20da07641bf862b031a064402781af0b1a0d64061826f04863f24359923683b30ab465d401d871201e41c781b1035e4cfc00e8a8103f20d3c0ec82259e860dfa0fcc01d00a60e241c781af035a18ac1b2830703f203ee1b98f9d0b1a03ea0fcc62b04e22b2c13993e281730ff405c41d986e643a43898f9d082619440fc40fb884607c200ec079003a1504837401d80f20e3c0d8933f003a03ec0d2813d120e0f440b341bd8c06413a07dc0fb0b760e3c0d88389003a01e499f834b0a3a0dfc7a181bd01fa0a4c79887e103b21c94233890515122ea20ecc33b0a2e02ec28d8bb7125e2baa07dc38f03620e2400e8079267e063c1bf8f43037a) (ReplayFast.packedGroup 6 0x137c4ac913e82b305342d6814d032a0074445414d82e6072c0a6801d0ca61c442a180770c56490c0ac922104b6222c8bf8fd7183223820acc1730396001c00e814d0c561c440ac804f149643dc87392e30fce043c4454159839605cc0cd814d800e007432981d1029a194c0e6815883a3194c3888c4d0f4600fc2cc8159115220ba0e5c1cb02e6007400381d903a20b2c98783470c16025405f92210379076662e8c5502e231f20e8c01d000e1b6c38c837e839705cc0e581cd85764aba0e5c01d0719070e392897b0b7e25f20b9c01d023d01c6038806f0d25007600e800702e60db42bd857d220a06fe34f851b050505ce00e86af208e05ca0b1c6050bfa1a141c793fd0d11007600e854302e503b60fb81f1005645d203dc36106fd007600e817307020e0c003836d0316063c03b8163000e0b5c076851700f633a20c2c05b06cd058e0618c21046503b671e8e1d1dee3b644478eca80c34544308401d80c205d400e407b89e2089a00ec18500c205e400e933f00f64f7a00ec061000e0614178817927be43dc0cd80ed038601dc2a3801d11c103b600386db093e06fc7c38b5f0b06151a03dd0f7182d0186003818505ea01841b08179032e05cc2a18077233e01ec2a2838f1fde1c4407b81cb132223840768163230a07d48bc408b98360c3c04541cb8c560574951867d260506160b98e4502f21cc403dc543251a20bc03d4173800e0d841b6837e80f705cc03b4061800e018417882f502f20614874807b0c16184c30180bf21ee185420e849b1812066c07a84df024103e636d8b0a80c31cc4301860b0c2605e40c280bf0c2a1074874800706c20db436d8c0905d203e447090fd00c1071e15f860b0c0620c42ec868307ea164a0e1c4df227d06160c293de837f3e1c8014185800e391430586130c060d844c2418384a23dc20bcc36b000d05d66388165191d05ce14d88e082c703b421f868e82bf2e344c441598c561a220a6c713105e08dc8bf412d81d20b02091c0eb1ed5047e4a5814c820f3a9c60e8e14820b173466741039dd6155c77440f98742001414d84cd092d030e020826680f33df41e7402d858a058a00ec43f017d001e8218007005a0e0403c801d116a42cc010403192f2056c0184079805a001c1c08fb1005a001c1c2838101c6051c196821b025a007600e802da086001c0168079187a140406183190059030e003807901f24ee408f933f0206030c11290f6818703e403c811f000e4ee406181a102071e8c61d928c81f300b418c80f921ee041439888eb00f2040c8958426820b030c0038799033d03e606181a2805b001c07c8799005a391207cd3df005b00b4061807901f204140c983c6820b00b439840f9800e03e416a81be81fb041c78840f980f2030c01681e506c630d2016c0c3000e01e409e90b30286123427284e7005a0cb437a86f7010a410c0b983cf215e0dfa061c0f9000e030c0c580fc818703e400380c305a90136101804c81fb1e6472240f981f201e400380fd02460b1c26284cd180e0414005838102bd04162508b2c81fb01e400380fd031e0e04082812323560d0c163897f0d561acc35f910709d1048e082800701fa01e41c083850322051c07c80c30a860cb410a829304ae0b8c505410581fa001c1c0814701f2299c0618007216600ac50e807907020e140c881470a860cb410a829320860744771824d117d03f69ef80f9800e03f41c080f9001503f639880f98186001c0a181750659030e07c904300f214e41b180c281f3001c07c818b067103e679d80790a723d0c061c54306fd02b6103820f1d19028e2a88ed681170c4c74e4021804206140c18d268017002c0b881831b9100866ad81811bdd002e719816b1bdd001e003807923f2028c0108383035e01e4003800b267e12c405680fd030e062406192af020a022c07c815902b6487c0918fb102f1048e091806f00a624741604123892600c207cc38300f24cfc0e880f905c622cc38e408b9da2368c7078d5b1bde031c045830f10861dac3b487b30eb610049118e8504223a82061c187014606bc0d68079091a001c15a80c300e22494359912b0ec103f605680a300420e0c0d7800700f24cfc07e818d0246070c32f83450666241c12b86030e3a072a0e1c07902cf4cfc097d04306fd048e0518021015a0e0c03c933f05563d0c09182571416059c79d82a6824709a438e81cc81fb484c1c181af035a01e40d280c321ee095c19280f980f206b40d780c307063ec40e840c3891a0ad4422850305b213944d384aa815b028c0108383035e06b403c8007027a44e49098a67034a02b47d880c281c33be477b85511de9030e87b8244815b04f415581d91089008603c80070146002c1c5802101fa057c57d81a080430e2c24684b1027a4f540d1819f015a03dc90a8f7309ca139c07080830102048c37b85791f1e1c9472a836f03561dcc3f9802106c622dc9ac82e7079e3e2c24e812f179e13e478c40219212067a003d043000e062c0518383035e01e429c800b01863d0c7e982c100de071a003c0790a72002c1c5800700820422003c0c307160d8c3898079091a14e4051800b096203e40e18195032e056419e8021137e23843928c491112087c1da81df03c207b44dc8e55188606ac003876f088627ea10fc1971ee6020c09180790a721c94051800b083e)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc09880568037044c18d81b500350a1624f8de0836b01441c7401b803606ae9b581128037044c70481291d8a0c6c0fd81ab1b320a14717818b1d82327c76684bd086204743b587690f0e1d6c3e99261003613fc6a88e951d86085c20b81b5001a3b22142cec50356366470480f302263b0402b87690eb609dc01a8ec88357044c70481291d8a0c6c0c881891d9a327c71784bd023a1d943b687c90f86073476481ab1aa2105c761826b87b2114a0e6c53303973b144af842b03223b320dacecf07d20f947648117882e3b0a089ceb7014b0ca4003403583f6014418d80351aa20294947838904d60d8c62681c4814b04cc01a8d5101d60144717800702e23af41b5801d135100d608980511c1204a40fd8081010a03ac01a8ecf043a240474a8311014a38bc079811702631dac3d982610645029618d80511c1206246cc8ec1038a041416b9138806b00d418d81fb00a2029471781891b32031c0988261146504c60288e090092127c89c81cd1d95029605280511c123b04079814f06823b2c24f8632822707ec76181131d9e0f9400382d7026206ae0b78e2e826300d40288e0902520c6c02481891b32327c06387468227020404280eb12023a540288e09022603cc0788e2f1bc2062489c8d991d820b5c082411380a23824040808501d6240474a8311043a39ec0da8035025207ec02481170ed61d943c387b30b16100419182791bc20b5c89c81131c5e00940468ec10e760a041ca8d9900e63b12028c051030e31b2086cde107ae0fec1fa83ef1d963b0c7628131072a10c425b83b90fa21d7c130810c82c30874767405180a2061c0998389027a0d341b6810b884e16b2028c0f51d820c6c66081871c5e04ec028818d031e36647668161267e04f424686db05da482c17a82f7221e07440cd8ebd1d8a4ae419784311d962c840d7832903560a4c02d8367016e230c0f1871f0b2a042c589884b161d06ae09981f71196287c2a884eb1d91058607a816082730ff448041338362012a014c02907364a02025c04b1ca1045621d90d280db4ae4142404b82fa3af40b28e2f02f635440d3806d248a3adc1448d990192016409980f71982001c36d82f105f639ec1b88039009638240ca81391d9a153c0d587730e9610dc0e881cb1d8a4ae41ee8eca8097069c03681651c5e05f475e92451d6e001c17d83711cf60b5c0bd8d510512366406481151d6e04cc64f8ec10646012c3d782470ee620bc4d981aa85132bfc87b8007032639ec12382d71c12012c76042858992066a141c0f122fa0b7c899427d81ee02d604980b5251d088e11187c0845308a415085fe844f18ac203865520da07841139220847309f411c427581e60c4c08b425984260962030c061108509ce028908284e30d340034269a67e01da11cc23900c9098616b8006820b0c3c0948c9105021eac3b1877f133a1d72044c105011109668b988ac84af001c29f81592252034a127ca751d8108e6003914d056108d611c8234801b0334216800c849316b4180409981324a92122c6ed062903e61b0838c800b001407c414d800a053211ec00505f108ee0028402846f00142094231800a093a117c00505e5089e00289f0817f001405f4225800a3052110c00515dd087e0028982813b001404e4211800a09620abc00502ad07b600292e283d3001414841e5800a1ad20f0c0052485077e002923283b7001414441d9800a0baa0e8c00509b1072e002913e8203001408041c9800a3dda0e1c00522fd06fe0028f868353001430b419b800a1b020b1c8a30581056e194832b08f5020e04185f082370e541de410586ae0d7c4f440d38a9214e40324031a43e00c2044cb3906a62862041c231177d01e61a6836102b61082038c6e10c7a4dda037c52720b5012e09381c8804700a4011401581060052022c65d0475008e0118898803f034c2304015810a1eb2002c01f000a012c35d86af1822249400a860f0d7a150c7cb818b1f920dfa00fcf97008a1abc002801e808b3e5c02280050af615f40df8d0a808b00142bd857d0bba1abc7cb801f980e411c1bf4005802a00141d08bf30ace012a00ac005074215ec2be858103360054037805300aa01c400f8be1191225f44c68c7f03b644ec28d89a4803f00540298071000a0e840cd80450afa15ec0e180890236014400f81cb00aa05f40d4801d0209011600a8051003e01c402a8053000a0e846278cf3024e022408d85cc802b323400283a117e60224073804b07f6066c0b18261028a400c464808703f600542a781d8802b12c4022800507420224357860d0d7617f42be857f0d3e266c0e8875302ca076403c8c6509da48c42e6801501ea10c409980912492307a0ecc1d122dd058e43a804b0af615f49ff81630bb9074600e8752833700141d081d900a6015403882610112323408d81d11342066a0eccc8d03b2012c0f48005074218342fe857d0afe3f7c03c8477000a0e84044856107f615ec2be82610a1a232444081fb03a226843ea8d0927b231bc54b85c483b315f42bd85dd00964ffc85c41d1808a001467a8bbb1999073616b8326839701c402a805300a21abc35d857b0afa24946088463128624dc49d893d0b7e34145f0419b800a0e842bd857d152e10520b9d015049240b20acc5490a720ac20a6c14d032a00740ec814d032a0074003888b02b2) (ReplayFast.packedGroup 6 0x61602888a082db014411840b180a202c20b0c05113a1057e02883688033014400c413780a211e2099c05111290176028805c826301443bb411d80a2166a08dc05109d5044e0288882821b01442f740ed80a2220206ec05108f5034e028887c8183014443b40b980a22182059c051108d02be0288844810f014441f407d80a220da038c0511061019e02887e680c701443f1405780a2021a029c00700a64a140ac4051a086014202ad1fb23010146028805303624c02029c53f01a501460298051130d014e28d890280a3145c4b7404f8ca606a2025cf1722d23c2a022c5c100e2203c2f4403380661b6201cc51b0e4900d627282d9091a4f4c8674033875608d2016c3cb1f8644dc16690cc80371a8c25240179fde0f4a009c4b100ed003e02580511c12003c766818b032238bc6cc8ec101e6005c74a82810626004c3ac87670f06015c64b858b1d6e378473d82f7000d004e0288e09001e3b340c8818b1c5e3b0400980171d2a006c76581491b320a042588133236a308c7d78ec880370c4c6cc8281096204ac25d82751d8a1dac3b487870eb646d40318c2303d63b242ce92c2802f004c25880511c12003c766818b1c5e03cc0c88d990092005c029801b006600bc0d980450372230c73d83d500723b1425d8ecb005a2282019c053002e228400d827900260144704800f1d9a062c71781911b32012400b83d700663b2c25d8ec507de0fcc1f68ec91d9e3b0c611803b236a1d6494392bd1d6e082415c8e7b13ee0a62019c00f1d9a064400b818b1c5e36641fd83f707e23b247618ec5072a49cc1dd402d811e0fec1fb8ec91d8609dc1ca87568037006c765814900a6003c76681911b32062c717801703ee16740d788a1110e0fec1fb8ec51d923b0c1ca83ba8037003c766818b1c5e014470480f31d82005c00d876900ae3adc539917303e2009c0d783811d7a3d74016401b802612c40288e0909763b1400d8ecf001e3b340c88017006a0fbc7648c23006500d602988a080370fcc20685ab0181004e0078ecd031638bc0c88d99011e014470480f31d82006c765803d0ed21d6c0098ec9184609dc91191b501663b1474a827908521d340078ecd031638bc0288e0901e6006c765803d0ed21d6c0c88d9900263b246118ec1011e488c74a91b504f23b3c019d14b22e639ea009c0511c12003c766818b1c5e03cc00d8ecb007a1da43e981911b32023c024801700660f5c1fe83f507de3b0c762803b072a046c009859d143e06cc0fa4033801e3b3407580511c12062c71780f300363b2c0958ec10322366400b81ad114227b474a829305020c4c44f815506a1006e0288e09001e3b340c58ec10322366400b814900ce00cc075801a8067003c766818b0322019c00b803300aa2282019c00f1d9a06447648c2300a238240c58d991d8a02e40e583db12660a12007c0511c12005c0078ecb029200cc71780351b32013c06e888d110e021c7648ec507ee12f476192590f8a20140e6406787f60fdc1f880b8806b00cc028851d015e0692019c00f1d96052400b8133031236640198ec9085e00d46f0849f0a9a3b0c03b83e10962140c00f92311aa23b1402a9234806b06246cc80331d92308c0078ecb00a2382400b89631d8a01541f888a080673b040c48d99001e3b2c0a480511c12005c07583fb003727b40438e9505260a0444b400f82660144704800f1c5e006c76480eb0a3a12e40d680f3007a1db43fb812b002e00d2016c16d1aa1006e25c855111fd003e0288e0903123664007806300ce006c0a081471bc23adc0af8597041e0dc47628ecf0372470200dc0332272006c75b837105f60e2200dc03322720624277851d00a2005c0998cc1104a254473d820903fa3b3c74a805312823b242a8807709ca3e34076818505c1003e0288e090972006c75b81af028e00cc89c82d7104a491476081891b32014470484b90256012400b807d0232047400783131d2a1f541eb810d005a4a3a086ce7b0072354412680c70e9101f60288e09097204ac28e801702661db43fb80358a9613bc03b84f904e60f5c04340339d8206246cc80511c1212e4277851d002e378407880331d9203ac086808713da09cc74a82930502227200dcec100a23824095830f0262047200bc1fb02260c6c03e8e2f002e3b2c09b801b1d8206ac028818b1c123b3425c81c504a6058200dc11306360e3c08980171d9604dc03e8e2f063607ec028818b2272382464f8ecd05ae12e41288322802f01f4717801b02260c6c0998cc10356062c1c48ecd002e3784112803509a23b242a68076802f06ac76080511c12044c0fd8261002d045e16b806080fb044c09981b5034e39440288e09025203cc1448077096204643b687f700fa3b2c47f84f91d920f8c08b407d834e39440288e0901e604cc144807700fa06d40a781e700350a260d38e5100a2382407981b5029e006c145807d1d9a152c76581e789a2044c18d81fb198206941c48aff044a071203ec0511c12044c09484b102321dac3c3801b063607ec040807d010a06442658d991d820a2484c821d120239ec74a828103cd0a2e099811306360a2c765854b1d9a00741c4428b834e3944099808523110a26704812906363b0464f926500ad069e0d381aa83db0244208829503da01ca0dac14f162e044c18d81fb00a238247608c9f0252)) (q (ReplayFast.packedGroup 6 0x247728395001a383c07980111dd612c401e87650f92010a008c0091dca00442658ee70942336c0df84b1001a383c11d82ed1da204a401a8e3301e604643b287c904d500d60c580028023000c0088e33006a06246d1403580123b9428180111c66004c77483e11dda12842588cdb085e007c9188d5b1dce024c05e4013800644e416b8141001a383c0758057065206247688ee30712368c08280871d4100460a784a11e6e1404001814103f1002624f8011001a0024272839905b23cdc99f8007021e01e41bf4011801a00242b48469006900260048d5b1dd612c40018013001a383c079808d007a1da43ad8003028206446d18ee3018e1b44911827f1d423af4074821313da269c1fa8ee7247e3ba2004ceeb00120044034c4b100060034707806b0027062c7194011882e040a004c3e7082e3ba2001c00d1c1e396408f8009096201a477480031dca127c2518eeb21220f9c14b84871c6603bc0498c4d243e057a001c0691dd2002472c800301920034707812700263bac2658ee70ab60e5400840698012396400180c9023e0034707812701ce058477280131dd60514265850300ae3b9c0fd85cc8013000c72c80811dd6051424f8ee50012156c774806907ca0f6477785f31dcd01a60408eeb028a047c72c80090ab63ba407383fb00ae07ec24f8ee50076000c064800d1c1e049c02480690f9e09ac1d18ee707264932040ce590ab200260048076802713bc72c80030192047c0068e0f024e0e840408ebd01ca004c0568ed10286034c111811b1dce424425d83950f99034e777820904063a1475082f71429032606b80c91dd2368c22081ba815b047c0728cdb041e081c1008eef1d0a3a8413181b90b4e087c7c140819cb20354009820b01023b42009c0091cb215640068e0f1cb2049c02492250fea0f8c0094081841a08140ff8e851d420bdc08090b28013002408f402f822a3b92004c0091dd215c424f8ee50a02142c72c811d0a92000c0068e0f024e00441c983951dce14f41e6401187c20e8c3e48770801339642a48003001a383c09385611dd6002420b8ee50f9a0f8c00884868013000c2b08eeb1cb204740068e0f024e012425884bb1dce045421d83ef1dca0f341f1802f07263fd436d86d711ba38cc3cc8f7308ea3b4404089990bce077405640039cb23bb42a78cdb0006002424f84a1093226ac03b811f01ee024c05e815d081200c205ecc59047900260018501000600242508fb1215e02f487080648013000c24f850b093239640a281651c66485408f84090126034c2b780e70462015a001c56d001a2f8c776807709ca0b6472c8eeb001a383c0938049023e433c20b83ed1dd2035c1f384f90fde1fd43aa8763007a000c0048fdd247607ec0cd8da30286036a006c113001a06542b6803f01fe01da08ec0d7023a3ba2089c0ff001a2a3c4d540ff82ae03fc08984a681ff0654776800d1cb2055c7758553096203fc09a8ee902c3105c08f4135826a035c460415789aa003466d8007186a25640ab40cf819e07646ad413d8a0215b208ec469037503fe07f800d186903fe0ca8eed01ea00fc08e813d00ee134c07f8da303263b8c8ff8e330a2205845708b1d06ee2e9a09ec11d0a0216b208ec11d027906ee66d80d5019e032475e8d5b1b4632ec208841903b504762d68195001a3bb466d86db023a3ba42158ee712b2074208ec195001a15b42d6803f0db6123466d811d1dce13840e8822f05da1c949a885e1072104760068e59032a3bb42188da30326077a01fc00d1cb206542a78eec801b061c71981951dda14440068eeb0a9600fc0d88ae11dc647fc5d3837706f62c747e98a58822704f4052c6db219d00fe0c385ad001500360d8800d07f621fc07581871c6600fc26a84d3027606547768511014a3b8c7738ed1071204744ff85b71dde3a84186859f15c900360c38e33007e134c77384b1032a3bb477483db085606346d1800d100e14ca01fc13b0242061c719803f01ea06ea07fc1951dda10a421892b11dcd00fe0ca8eed1dc606346d180e301ea03fc012800700ee00fc18090bb24d6086c10880b7022629120cac18f0329084613c8281257e3a820cdced1040e066c74241959cb206540efc1651c65076666d80d701aa03247748ebd1b4643dc31c841104b6077c0ed8cba83373b4466d82010416083c7508ebd1dde122c10882cf021e0c02080ceef0b5206e42c7821719b603bc0808e0f03b212440cd8923247247042ce8eeb03ea3b9a0ecccdb0b5212440ec4231865225ac17f422587fa11b402b41fd8cca46120fad1a9233a12ec4de4013802613e2043c213010d07ae57a83571589054e99f815283cf22d401841cd839a1524158802d805a4cfc521402d805a079c9028a40805b28fc51e86df03ce2904016886b10d24114405848d0da64f347f28a3a805b00b451f86df252228da016c02d23a628d2016ca3d005a28e451f81eb10d623f451b41eb83ce2904369848d147e12c4822881f275248c47b78fb114760104856402d946a079c520870f16421bdc24686d3005a066a0f3c519146d073651c8517146d072e12f81c2838f2d141fe92f6838b15245c18bbf0a3e2e5a0d4c1bd03524f8a028c2c9066100ce0288032836b0144232415b80a2056a018c051006101e60288078835701440e341a980a225020d3c051089d) (ReplayFast.packedGroup 6 0x10e0018069008639140a2893500e101a615d8003255e43dc003834d034205640a6404f8e22013a021c0030086095c0a64043800615b439a8043000e407c03d4043800615b439a8019091a0af415f810d000d0086532851f14ad002e13e91388013410c3e380070db61014004854925160192004c0070db612b4248848f0d6e101482184a70012010c003807906d600843d1800a8087000c03b800f0a36145c20f930b140e49ac07190f700860784119805b05420cea026d08d076218c47e6842507fa464a022c361002500f605984e8807705cc5e6402f8d8e242a002c6b90009005603f801480530e241c5800380763fbc1c18003005e06c414f809b267e013403b8007007a0aec82480290a362c040db8afd15be2b4c1db8044807b0e1401d80070db60e0c0268003005e01f44198a250e3e0bfc0c885fb0c0600f201dc1ad000e01a431a803a80d31b6c1c18385243e442487690e30596228c17f812d03564fa201dc00705ae06b40348383000600bc0d8838503d601f415582b5057602bc12c83d70a3623b44748b01202a3b5470a8ea7025208043a3845f1dea0304098803b005100f61c18f5104323e0c14e803c80d30e0c00386d500d101f603e835726f901f64eb835f159101a60d88007030e0d341bf403191b238fa016c02d06ae0362017c07d005e001c1c1838500623fbc99f8f530b5a01a48e64049891a140c1e18972806306c4018804906fd020606f8c31011202ac2948b1106be278203ec0070c6a0e140d8802f000e0e0c12c80310216011a018c0e9000e0e0c88490ed00620b2c0b1406b92320d4c26e40699eb2011a02fc8a300ad01261c18fb0806300bc0a08071057603a41c188b5006200dc1d240478116041a017c04707060e14001802f0092022c0c381691c560c34718404da1fe062c8a34049808e03a40d689ff04260e0c0018385000e05fc12c830105fa1b0c5fd82ab051a1ae43598f83002a3d442e9821f09ae0222017c38300060e140248007005e166417e4049870600d40014047808e37d41c2830d1bd1011e6ee804707060e14074813b13fe084c0c7800704b20c045fd86b90d661afc00283c3002a138a023cdf51b7e0e140504043a1d208da01ec383227a1c64096403b9daa3bdc37e8efa806f4a3c32f40359c7205a46fa402f9ac605fc6fa402996060d5c563401f803e0d5c1a98a16803f279c1af8b36802f0ec47e68631243203b2009c00d0006033c72c4003801a004400180131b4603340638ee906fa356a009c0031bde06240b58e32801b00340088eeb0026010a006c011000600340178be3003e005c0c881971115007e0088eeb001a383c25d8ee717c612c41f383e3003d005e0018def001a383c092802f1b4612c40088be3002e00d476882831d0a3bac25d8ee7006e012466d80770aca002c01080e3251e166431c825d001e177c7bc820b0c12434c8068ea100524c2c0e49350806b0044775800d1c1e00bc25d8ee717c612c40018def024a00dc0a380770aca008477480e304463b8c1c28eef001e19b41068046805f0044775800d1c1e000c6f780f1090e0044775800307ce0f8c7748ee5082e008200fc02f1dd1004600b81b1001a383c0098eed00223ba40018def003e39640038149001a383c0098eed000637bc16b8061096212f477383f10a1d007e2aa8077000e12c408b40138026062c00bc0031869004e001800a80230fec0018c35029203ac02b800713be0ca41c4400987f64622001c0111dd2005c719800307f6004a001c009003e000c00b8e3300ee062c776854b1dd5007e0d88002802f003470780f3000600447748009002e495400180111dd203ac0048141001a383c775803d23522f8c773856507de4b0c091862b0161005e00b8eeb00060044774800924a9005e3b280171b46007c77283e3006a00447748003001a383c2a4856513463bb201ac7c900223ba466d816f1ab643dc0f6826b1dcd007e0088ee9082e05bc6ad4017801a383c07980111dd2023c00b805f018e032c6ad8ebd003e105c772401f80223ba4001814101823bbc3b587b30eca0034707801f1d4200d477383ef00fa3b4418890be806b167c0fa401f8006004477480eb02820034707804919b627fc10983ef1dce0e540fa873b0b3a06cc0f9828d050e070a00bc08f001a383c09587690eb61d94079800300223ba40758141009246d413c80171d7a0304777914b1d0a086402b83f507de3b94773803b072a07d4026873b0b3a3a840d981f2802f0034707812b0eb6000c0088ee901d6050402485af1d4204e477783eb041a48940cc8ee5082e356a008c0110012005c776854d0471005e00f80030ac6127c77283e1006a368c06680111c66050400b915b0eb21f2c2298a711dcd005e001801f0ac600d46d18009085210b42a380171dcd00d600181911dda153400880090471007e22b81030012000c0d880768023000c0c58eed0a9a03dc001913908ae002403b81891ae6368c24f8ee507c2007c05a8d5a8013000c0048011006a029489c403580123b940088eeb07c600347078e33006a3bb44d180111dd600d4021c54b1dd900d60048ee500223bac1f180350a9201a201ace33006a3b9c0068e0f01e6002477280111dd60f8c25880030282121c08180eb07de048c02b81910cca0af40fd8da31dc60aa400740359c66))) (q (q (ReplayFast.packedGroup 6 0x8b40aa884c808b145c0474025804a028c28c80a6804b0094003808105422a1403d8a2f0c7e0d7c1aa80450399020604c8081011a01ea04cc025000e0d843d3800f0006398c0bd81651ac6472c71c4081804a004c003824706be022403f807106f63f1c871808f10d6182c3c98099106a020437b851700c902861fc8070804b009439285170a36023a04cc61f0f2608a441a80808123028428c8b7a80672604012c4890a7e1ccc90781b10ada15bc0128033086d009604c92a5033e009495c402782e205f4712401f8122007c4c0801f241e1bcc37a853f0612478c0d8815322322a3c86893452772009a048c781003d02361af8012806f0e340c4826e804f0e3c7ab8046803f1acc01b801d068600dc359801d2256062c1c692af023d006600c800680230b3c1ce400b8016127c07580e3083d002e0648029028203240d88005000e127c00182f70652023444383fb136a2644516930b021e002c32f8f5d004e02a404881a71352151c133801f0021012628b8048819306c4064800b1321032600280c9003a0692064c007032206340c480c906d626a44c840cb85ea001a064c5490471031e8218c3080fb410c03e4089a0860222060d043271902f682181088177410c06c4065a086019205cd043017502d682182548077410c01d401fa086007a059d043067502c682187e0815f410c56f40ada0862512052d0431691028e8218a188143410c5cc409da0862ce2049d0431631023e8218bc08117410c5934085a0862df2040d04317d901fe8218b0280f7410c5414071a0862fda036d04316b901ae8218b3c80bf410c5fa405ba0862d5a02ad043177901268218a06807f410c5d7403da0862cca01bd119000d00661b08018806b01ec6e481811a6900ce09f81a280630234014402da79203e40da8329121a3262015c61d00a9008e07a806d0b59005601991c8801b008c0148023000606bc01a800d000e004c99f90ed209202dc024839f22e60b14136400d806a0c6c0118013267e001400181ad035e001c36d8329011a00dc01f802b001a00c4149805b208601f46188089015600b48b68f930dee0f0c00a807f007900b60f181ef03722c841268f27109622e2015c013005a00ac137403f804600141a681b503ce3e240c586b1077e185483884e4805b001c99f802d039a3d4480f8353145627144e389cb117e186201bc007065200d40118013267e000c0d7803724d6009c31a803f05260126137802c807f00fc0f84035804600d404281ad000623ac16e81b102cd00d60d7808d000d00ae02481f6804706c4003836d06c2109a010c30f0252060a006c29300be2392002c1b10006061c0c6803500460a4c002800d267e001c1a6836d005500360c38007069a00140c6800300460a4c99f86d504de00b40094005835a003400380050b5a0c141c08302801b06340018023052600d40c3818f035a06bc2d68121004a00840478007069a0734035800d072e38b47b0832f1d71003609080250b5a00347b08906801b0734006832f1c7d0036065800c80d735fc68b832f1ec2367a010c1b1031a000c01180770526008404d826f1489008603b829304de0082015c6771195008e015800706da061c1a681ad031e008c85090e123fe024a02fc1390d4100c630393aa8057063c018806b005600c401a8187031e000c0d7805f03e20854014405fa2e60b147ce826d11a100ae0189173031e06b40d7806b00be43349bd89010056070495f898f22ea0c14003406ba1c24404014405f806200d40c3818f036206b40d7805f015e1f5202fc05f000e027489b889a80bf001c1a688cb132a02845278375165214845894031835a06bc01887d5005100c60188028807f0b148748b2a80630634001818f010a284c05b81871fa606c40d79043011600fc18f801321d230c4044803101f64e14035403f94263f4c8b688c3058a004c0408030806b06340c3818f0362000c0d7805f000e0d340518329011a00fc01a80ad015e02dc0454035807e001c0d780a3011a063c05790a1000e028c02f818d031e06bc046803f0362061c1a680af016e000c19480ad035a00d48b688c3058a004c04080a4806b0c7c30980711f1a00d2057d101257e140c2468264815b1c3c38e805b220207c495f81c1241500fe0c68003000e061c1a6805f052638e4009824f015900d601a803e815b07340aa83572086298a052ce351abe3b82040c08100f9028e02f802881432654576852115a9013602682251f990276002824880bf017c0034093957a048202fc05f06d6061c0d680718b5a0484505802524d5017e99f836d030e0d34011c1b106fd006600c8043037a3e2200cc07100be008c014815b0032000c0d48f88811b0cac194805680e30b2c82387bf0052228c74186b10c2a0cac02b8c0103cd017e7c48243048202cc30a81e718020b2c046807101d6017a047c6011b1e09ec6ca407184860904059861503ce300404680710719023619580288043458401040738c2a090c120813280470b2c36d871325de3e240f38615048602340a2849f004601cc11e83fb0a1e49542b08436811b0fec16586db06020c140a5821b00ae037444680eb0a1e326405c405d8b9e017436c408b81be004a043c003001d0186130806080ff08fc04e81e9053101ee0b7816b1a4d01e67a48c790be101a676c80a31db5) (ReplayFast.packedGroup 6 0x54029856d002a1524019807a802b004400a801b0b5a000406280190339006e0ba8001018a004400a8019033a004400c848d000e1b6c000812f05960794066802303a2006c20b895d0161006687b8081025d0056000808d0b5a000400880c5005d00469ef81b100020044009c0a9004100460008095002200342a340118002018c007c001003a020c001800700be015a005c54900660192004ce4501a202fa000c0010a92014c004856d0016099c032400b800200e4004c1b10003002c0008009069600740618381010e4284870925723fe0094008845701660fbc0fe81f7000a011c00c800e8023002400e800b07020004061801f00ce01a479085fb214247fc92b90e10006001c36d82d7000a0154050937b0032011c28d80ae8013000402280090025003e057802b15b50026000809b0002007c03380090052003c00a852500210056000801f00ce4cfc1338f1709e20046000933f003e019c28b8084801f000400f8067001e002401480070016000c99f80050316145c060801105b6005401f402980820002007c001003e019c004807106a60122004c001003e146c03340018016001c000801d0316063c0c88013221e019c016800f001a06bc0d6800900620f5c28d80370052031c03e80ab012613c40b88e3c805300a418d8059221e02dc02e803b017638e477b803d1c2a0a8c152815109ee13c405690aa806f009405b8088805b000c00540018002003400540018016000492a80770172145c28d80b500de023a000c001004309c40974001800200dc0054001801606240c3800705ae019c030805b0006003400780e10096386c6d78f131e2200b425c8df900020084065806880030b5c009802900020bdc744404b801e116c02883f300950186004800a80b7019c0058189030e018402d895d09ca014600c805080c3002c0038031835e00c202dc00b00b601d400683cc80b7002c1c08067001606240c3800705ae000c034800f26c60154053826f008e235c0e7403d807a1864035404180da016a016c4b900c1002e016807900e6002c0488041010220bc4704041803a01e40398c4d1869002e039801d00f2001c61a80f7093e2d7c0058c4c805b001c052804100ce01dc28285030059010603c80070db601cc0648041099e30d441780f701021e8a064c29b251a133c0409003082e198a052cc29012301e4003807300ce020495780f880f3001c08f807906c2019a03cc079023e007402080771c8a400c2674079823e00746144073a7be01cc013c027002501ce00e817926210146226805080ab0154007807918660b4407e84b90041019e134812e80bf06bc02f803080a3146c052404b82ee31e201bc00300ce001c165834d21c60d8412093db006e014200cc0190096385c25c8f0880db00cc28b806c808b007c04d8fef008a2ed45aa933f01220ac429280730b7616f48468bac808b146402240c1810a0d5c58a409d82f226a204cc547034901fe03f804306d602740148099019203042b8402b8c7a170401540d19116072c7224019876645a48c5804a802f006400b404f809e005a03cc66500f1033e0e38016819b089c00b40c982b6005a021c043002d03160a6801681832aec00b40bd837a005a059c66509f502a639a8016814f199417040a3826e005a026c04d002d02863328956813f25b400b409d83ae005a04cc2b7002d025699d8016811b4a6400b408ba0da005a041c653002d01fe316801680c718ac00b405f88e6005a02bc689002d0156345801680a3001c028800d069a438c04f836121da03e4910811e80a3007c0598064803f007c003401189220042026c62b044100be04d8c38802f005c28c8054802f01540178621002d00be0458ba100be00bc0e285f100aa2efc041805700ce4d5c52f402f80be2de42f8808b174213c402a804d00a243845d9802f002d01460458ba100be2de42f88ae700aa1b14026806310ba202c0628aad003e2c8c7cf85bb10b6215c7a587e910be207c27886e50a3a01fc501822b00a2026c187830d16a6130442983b313922eca03fc5f100aa022c5d086c500be2de4573804d00c6217440588571e960314556801f118a216c18d836b0556172c0c88386803f007c0b6404d80aa01fc591801f02da0132045c0330a92017c0324057800e0154876805680cf4424003405f80ce2b9c02a805f177e1bac0458a030c4a001c1a491090496297c1af85f106f6229a045c067010343b4003405f80be019e591806700ff0d5c02a406780c6215c7a58b2300aa0d5c04190611189018e02a905d002f005c5d5405f8ea2001a02bc35f140501361ae8aac802f001c79881d3211a08741d88631002e2cec25386b70922018c1ff80671f9a1094073809500ae29e42868f790bb5005e79881d3211a087436b810f0222019c00b804c80ab02f402a85390066017c02a85f1001a15b4283850901820154006802d000d015602a807f00bd015602a80810a2e2f62040c7210a92019203fc033017901ee280806480e7116c12280d110a901c628b808a801300340d88008801701cc7c44009a3120fdc0058008807314049e5402fa0ba42f40174025804a001c01c807b02f243b403f81cc807301c401c804580660114392403980e2054c01c407f86ae004a038c007004a43b4050864300e218741ad863680e301c404e807f011e)) (q (ReplayFast.packedGroup 3 0x40018005006603140544005800600140974003800600040c581b1015204ba002c053027a002a001c001000a000c003807f0362000e0038001000a000c0ea8009035a028c04f8020800b000c01a8009000a003c0d8801c8013000c39840058022009c00680050002010c009800921ee49ac0318097009e000404580988027000c005800d11150026004801500260042004c0010086182c3098003001202f200ac00302f2222c00381d50002182c06781848027038c874400f835e001404e40038022005400c8003001a004c00d8547000600043888083001e180c026401b8002022a009c0190002004a00cc1b1002b) (ReplayFast.packedGroup 0 0xc00080168007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28591 : (runProg 6 (evenMask 217) (s28591,get4 s28591 0) p28591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h95 h96 h102 h106 h109 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28591 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R Z5167 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z5970,Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z7197,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4134,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,Z5309,Z1146,Z1146⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨Z2904,(R (R Z7521 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z428 65),Z4400,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,(R Z5504 u91 91),Z1337,Z1337⟩,⟨(R u106 Z2269 106),Z6682,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3074 u64 64),Z7810,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4665,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u96 Z1644 96),Z5796,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z5200 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1973 102),Z6074,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2758 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4226,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1186,(R Z5387 u124 124),Z1186,Z1186⟩,⟨(R u106 Z2178 106),Z6402,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4530,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1404,(R Z5561 u109 109),Z1404,Z1404⟩,⟨Z2403,Z6737,Z2403,Z2403⟩,Z3211⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4699 u124 124),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1712,(R Z5819 u109 109),Z1712,Z1712⟩,⟨Z2634,Z6999,Z2634,Z2634⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3840,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z5233,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,Z6174,Z2012,Z2012⟩,⟨(R u53 Z2809 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z327 79),Z4291,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1231,Z5417,Z1231,Z1231⟩,⟨Z2214,(R (R Z6492 u64 64) u128 128),Z2214,Z2214⟩,⟨(R u121 Z2945 121),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4610 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1495 u95 95),Z5718,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u79 Z2445 79),Z6798,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3337⟩,⟨⟨(R u65 Z851 65),(R Z5065 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1796,(R (R Z5835 u109 109) u124 124),Z1796,Z1796⟩,⟨Z2671,Z7057,Z2671,Z2671⟩,Z3611⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R (R Z5289 u109 109) u124 124),Z1113,Z1113⟩,⟨(R Z2052 u38 38),Z6256,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2847 117),(R Z7459 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4354 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R (R Z5481 u91 91) u109 109),Z1305,Z1305⟩,⟨Z2235,(R Z6582 u95 95),Z2235,Z2235⟩,⟨(R u57 Z3001 57),(R Z7738 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4637 u109 109) u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1527 96),Z5739,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2485,(R Z6854 u95 95),Z2485,Z2485⟩,Z3417⟩,⟨⟨Z916,Z5104,Z916,Z916⟩,⟨(R u4 Z1831 4),Z5859,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,(R (R Z7117 u64 64) u128 128),Z2715,Z2715⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5171 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5990,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2744 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z175,Z4174,Z175,Z175⟩,⟨Z1158,(R Z5313 u91 91),Z1158,Z1158⟩,⟨(R u57 Z2100 57),Z6342,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2909 u128 128),(R (R Z7556 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z440,(R Z4411 u124 124),Z440,Z440⟩,⟨Z1342,(R Z5534 u109 109),Z1342,Z1342⟩,⟨Z2275,(R (R Z6706 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7826 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4670,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5804 u124 124),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2582,(R (R Z6945 u64 64) u128 128),Z2582,Z2582⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5215 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,(R (R Z6098 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u117 Z2781 117),(R Z7323 u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4242 u124 124),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R Z1207 u32 32),(R Z5391 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6422,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2933 121),Z7618,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4546,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1431 96),(R Z5565 u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2409,Z6759,Z2409,Z2409⟩,(R Z3235 u64 64)⟩,⟨⟨(R u14 Z771 14),Z4714,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u102 Z1744 102),(R Z5823 u109 109),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2648,(R (R Z7015 u64 64) u128 128),Z2648,Z2648⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3859,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,Z5261,Z1077,Z1077⟩,⟨Z2021,Z6210,Z2021,Z2021⟩,⟨(R u53 Z2819 53),Z7417,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4303 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R Z5429 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z6522,Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4616,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1499 u95 95),Z5723,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2454,Z6816,Z2454,Z2454⟩,Z3352⟩,⟨⟨Z885,Z5071,Z885,Z885⟩,⟨Z1805,Z5839,Z1805,Z1805⟩,⟨Z2680,(R (R Z7067 u64 64) u128 128),Z2680,Z2680⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,Z5293,Z1118,Z1118⟩,⟨(R u102 Z2058 102),Z6274,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2871,(R (R Z7478 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z377 68),(R Z4361 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1315,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1315,Z1315⟩,⟨Z2239,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R (R Z7758 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4641 u109 109),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1533,Z5748,Z1533,Z1533⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3427⟩,⟨⟨Z940,(R Z5112 u124 124),Z940,Z940⟩,⟨(R u4 Z1837 4),Z5864,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),Z5177,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1954 102),Z6010,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2749 117),(R Z7259 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4186,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,(R Z5332 u109 109),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6350,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2917 57),Z7575,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4418,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1349,Z5540,Z1349,Z1349⟩,⟨(R u46 Z2299 46),Z6718,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7836 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4682 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5809,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2602,Z6969,Z2602,Z2602⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R Z5220 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1995,Z6130,Z1995,Z1995⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7352 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4250,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),(R Z5395 u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z7633,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4551,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z5571,Z1469,Z1469⟩,⟨Z2418,Z6776,Z2418,Z2418⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4726 u124 124),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5827 u109 109),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2660,(R (R Z7030 u64 64) u128 128),Z2660,Z2660⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3863,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R Z5277 u109 109),Z1093,Z1093⟩,⟨Z2027,(R (R Z6230 u64 64) u128 128),Z2027,Z2027⟩,⟨(R u117 Z2833 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4326 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z5460 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6546,Z2223,Z2223⟩,⟨(R u121 Z2977 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4622 u109 109),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1507,(R Z5727 u109 109),Z1507,Z1507⟩,⟨Z2459,(R (R Z6828 u64 64) u128 128),Z2459,Z2459⟩,Z3359⟩,⟨⟨Z897,Z5081,Z897,Z897⟩,⟨Z1815,Z5845,Z1815,Z1815⟩,⟨Z2693,Z7077,Z2693,Z2693⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3930,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,Z5298,Z1125,Z1125⟩,⟨(R u102 Z2067 102),(R (R Z6292 u64 64) u128 128),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2881 u64 64),(R (R Z7488 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4366 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,(R Z5489 u91 91),Z1320,Z1320⟩,⟨Z2248,Z6642,Z2248,Z2248⟩,⟨(R u57 Z3015 57),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4645 u109 109),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1544,Z5752,Z1544,Z1544⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6892 u95 95),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3470⟩,⟨⟨(R Z964 u91 91),Z5142,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),Z5868,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z7139 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z5190 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1966 102),Z6030,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2753,Z7278,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z4198,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1179 u95 95),(R Z5365 u109 109),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2166 106),Z6378,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),Z7582,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4522 u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1367,Z5557,Z1367,Z1367⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R Z6730 u64 64) u128 128),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R Z3206 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z749 79),Z4690,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1689 65),(R Z5814 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R (R Z6981 u64 64) u128 128),Z2610,Z2610⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3833,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),Z5228,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2007,Z6158,Z2007,Z2007⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4270,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1222 96),Z5401,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,Z6482,Z2196,Z2196⟩,⟨(R u121 Z2941 121),Z7649,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4598,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R Z5584 u124 124),Z1473,Z1473⟩,⟨(R u79 Z2434 79),(R Z6784 u95 95),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3317⟩,⟨⟨(R u65 Z840 65),Z4730,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5831 u109 109),Z1787,Z1787⟩,⟨Z2665,Z7042,Z2665,Z2665⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3874,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1103,(R Z5285 u109 109),Z1103,Z1103⟩,⟨Z2036,Z6242,Z2036,Z2036⟩,⟨(R u117 Z2843 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4346 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1290,(R Z5474 u91 91),Z1290,Z1290⟩,⟨Z2230,(R (R Z6566 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4628 u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u14 Z1517 14),(R Z5731 u109 109),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 Z2467 46),Z6845,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3385⟩,⟨⟨Z911,(R (R Z5094 u91 91) u109 109),Z911,Z911⟩,⟨(R u4 Z1822 4),Z5852,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2704,(R (R Z7094 u64 64) u128 128),Z2704,Z2704⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3963 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨(R u102 Z2072 102),Z6306,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2891,Z7510,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z421 65),(R Z4392 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,(R Z5497 u91 91),Z1329,Z1329⟩,⟨(R Z2264 u42 42),Z6662,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R (R Z7795 u64 64) u95 95) u128 128),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u14 Z666 14),Z4650,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1568,(R Z5792 u109 109),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6916 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3489⟩,⟨⟨(R Z969 u91 91),Z5163,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1860 68),Z5954,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R Z5168 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z5974,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z7220,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4158 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R Z5310 u124 124),Z1151,Z1151⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2906 u128 128),Z7528,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4406,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R (R Z5506 u91 91) u124 124),Z1338,Z1338⟩,⟨(R u106 Z2270 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3075 u64 64),(R (R Z7816 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4666,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u96 Z1646 96),Z5798,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2560,(R Z6937 u95 95),Z2560,Z2560⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z5206,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6078,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2760 53),(R Z7298 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z225,Z4230,Z225,Z225⟩,⟨Z1189,Z5388,Z1189,Z1189⟩,⟨(R u106 Z2182 106),Z6406,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2930 121),(R Z7598 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,Z4538,Z546,Z546⟩,⟨(R Z1415 u32 32),(R Z5562 u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2404,Z6745,Z2404,Z2404⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4702,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5820 u109 109) u124 124),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2635,(R (R Z7000 u64 64) u128 128),Z2635,Z2635⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3841,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z5234,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,Z6178,Z2013,Z2013⟩,⟨(R u53 Z2810 53),Z7406,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z330,Z4294,Z330,Z330⟩,⟨Z1235,(R (R Z5423 u91 91) u109 109),Z1235,Z1235⟩,⟨Z2215,(R Z6498 u95 95),Z2215,Z2215⟩,⟨Z2946,(R (R Z7666 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z586 68),(R Z4612 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1496 u95 95),Z5719,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2446 79),(R (R Z6805 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3339⟩,⟨⟨Z859,Z5066,Z859,Z859⟩,⟨Z1799,(R (R Z5836 u109 109) u124 124),Z1799,Z1799⟩,⟨Z2673,Z7058,Z2673,Z2673⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R Z5290 u109 109),Z1114,Z1114⟩,⟨(R Z2053 u38 38),(R Z6258 u95 95),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2848 117),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4358 u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R (R Z5482 u91 91) u109 109),Z1310,Z1310⟩,⟨Z2236,(R Z6589 u95 95),Z2236,Z2236⟩,⟨(R u57 Z3002 57),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4638 u109 109) u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1528 96),Z5741,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2487,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2487,Z2487⟩,Z3422⟩,⟨⟨Z917,(R Z5107 u109 109),Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z5860 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2716 u124 124),Z7122,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z5173,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5994 u95 95),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2745 117),Z7242,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4178 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R (R Z5319 u91 91) u109 109),Z1161,Z1161⟩,⟨(R u57 Z2102 57),(R (R Z6345 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2910 u128 128),(R (R Z7565 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4412 u124 124),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1343,Z5535,Z1343,Z1343⟩,⟨(R u106 Z2279 106),(R (R Z6710 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7831 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4674,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5805,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2585,Z6957,Z2585,Z2585⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z5216 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,(R (R Z6100 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7331 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u102 Z270 102),Z4245,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u96 Z1210 96),(R Z5392 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2186 106),Z6426,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2934 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4548,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1432 96),Z5566,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2412,Z6762,Z2412,Z2412⟩,Z3237⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4718,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u106 Z1746 106),(R Z5824 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,(R (R Z7021 u64 64) u128 128),Z2649,Z2649⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3860,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z5263,Z1087,Z1087⟩,⟨Z2024,Z6214,Z2024,Z2024⟩,⟨(R u53 Z2820 53),Z7418,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4306,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R Z5430 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R (R Z6529 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z2951 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4618,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,Z5724,Z1500,Z1500⟩,⟨(R u46 Z2455 46),Z6818,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3353⟩,⟨⟨Z887,Z5072,Z887,Z887⟩,⟨Z1808,Z5841,Z1808,Z1808⟩,⟨Z2681,Z7071,Z2681,Z2681⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1119,Z5294,Z1119,Z1119⟩,⟨(R u102 Z2059 102),Z6282,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2875,Z7480,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z378 68),(R Z4362 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R (R Z5486 u91 91) u109 109),Z1316,Z1316⟩,⟨Z2240,(R (R Z6626 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 Z3012 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4642 u109 109),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u96 Z1537 96),Z5749,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2502 u110 110),(R (R Z6882 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3428⟩,⟨⟨Z942,Z5113,Z942,Z942⟩,⟨(R u4 Z1838 4),Z5865,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R Z7128 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z5181,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1957 102),Z6018,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2750 117),(R Z7260 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4190,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1176 u95 95),Z5333,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2123 121),Z6362,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z7576,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4420,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1358,Z5541,Z1358,Z1358⟩,⟨Z2321,(R Z6722 u95 95),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7841 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4683 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z5811 u124 124),Z1659,Z1659⟩,⟨Z2607,(R (R Z6970 u64 64) u128 128),Z2607,Z2607⟩,Z3540⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R u117 Z1053 117),(R Z5221 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1998,Z6142,Z1998,Z1998⟩,⟨(R u117 Z2786 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4252,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1217 96),(R Z5396 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2191,(R (R Z6446 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u121 Z2938 121),Z7635,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4590 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,Z5575,Z1470,Z1470⟩,⟨(R Z2423 u15 15),Z6777,(R Z2423 u15 15),(R Z2423 u15 15)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z811,(R Z4727 u124 124),Z811,Z811⟩,⟨Z1765,(R Z5828 u109 109),Z1765,Z1765⟩,⟨Z2661,(R (R Z7035 u64 64) u128 128),Z2661,Z2661⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z5278,Z1098,Z1098⟩,⟨Z2028,Z6234,Z2028,Z2028⟩,⟨(R u117 Z2834 117),Z7439,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4336 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z5462 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6550,Z2224,Z2224⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7699 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4623 u109 109),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u14 Z1508 14),(R Z5728 u109 109),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2461,Z6831,Z2461,Z2461⟩,Z3375⟩,⟨⟨Z899,Z5086,Z899,Z899⟩,⟨Z1816,Z5848,Z1816,Z1816⟩,⟨Z2695,(R (R Z7081 u64 64) u128 128),Z2695,Z2695⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3950,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1126,(R Z5300 u124 124),Z1126,Z1126⟩,⟨(R u102 Z2068 102),Z6294,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2883 u64 64),Z7499,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4368 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R Z5490 u91 91),Z1322,Z1322⟩,⟨Z2250,Z6646,Z2250,Z2250⟩,⟨(R u121 Z3036 121),(R Z7782 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4646 u109 109),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1551 u78 78),(R Z5789 u109 109),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6898,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3471⟩,⟨⟨Z966,Z5146,Z966,Z966⟩,⟨(R u68 Z1854 68),(R Z5869 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R Z7143 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),Z5192,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1969 102),Z6038,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2754 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4210,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1180 u95 95),Z5371,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2171 106),Z6390,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2926 57),Z7586,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z517,(R Z4524 u109 109),Z517,Z517⟩,⟨Z1394,Z5558,Z1394,Z1394⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6733,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7852 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4692,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u65 Z1698 65),Z5816,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6990,Z2611,Z2611⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3835,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5229,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2008,Z6162,Z2008,Z2008⟩,⟨Z2806,(R (R Z7387 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z316 79),(R Z4282 u109 109),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u96 Z1223 96),Z5402,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,Z6486,Z2198,Z2198⟩,⟨(R u121 Z2942 121),Z7650,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4600,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1478,(R Z5585 u124 124),Z1478,Z1478⟩,⟨Z2435,Z6787,Z2435,Z2435⟩,Z3319⟩,⟨⟨(R u65 Z843 65),Z4732,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R Z5832 u109 109) u124 124),Z1788,Z1788⟩,⟨Z2666,Z7048,Z2666,Z2666⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3875,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1105,(R Z5286 u109 109),Z1105,Z1105⟩,⟨Z2038,Z6246,Z2038,Z2038⟩,⟨(R u117 Z2844 117),(R Z7454 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4348 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1299,(R Z5476 u91 91),Z1299,Z1299⟩,⟨Z2232,(R (R Z6568 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7731 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4632 u109 109),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1518,Z5734,Z1518,Z1518⟩,⟨(R u46 Z2469 46),(R (R Z6847 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3386⟩,⟨⟨Z913,(R Z5095 u91 91),Z913,Z913⟩,⟨(R u4 Z1825 4),Z5855,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2705,(R Z7098 u95 95),Z2705,Z2705⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4122,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,Z5305,Z1134,Z1134⟩,⟨Z2073,Z6310,Z2073,Z2073⟩,⟨Z2892,(R (R Z7511 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z422 65),Z4394,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R Z5498 u91 91),Z1331,Z1331⟩,⟨(R Z2266 u42 42),Z6666,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3066,(R (R (R Z7796 u64 64) u95 95) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4652,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1571,(R (R Z5793 u109 109) u124 124),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6919,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3491⟩,⟨⟨Z970,Z5164,Z970,Z970⟩,⟨(R u68 Z1862 68),Z5958,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R (R Z5169 u109 109) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),Z5978,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),Z7221,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4162,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,(R Z5311 u124 124),Z1153,Z1153⟩,⟨(R u57 Z2097 57),Z6330,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2907 u128 128),(R (R Z7530 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4408,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R (R Z5507 u91 91) u124 124),Z1339,Z1339⟩,⟨(R u106 Z2272 106),Z6702,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3076,(R (R Z7817 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4667,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u96 Z1649 96),Z5800,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2576,Z6940,Z2576,Z2576⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3797,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5207,Z1018,Z1018⟩,⟨(R (R u102 Z1975 102) u110 110),Z6082,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2762 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z4234,Z228,Z228⟩,⟨Z1192,Z5389,Z1192,Z1192⟩,⟨(R (R u106 Z2183 106) u110 110),Z6410,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2931 121),(R Z7599 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4540,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1419 u32 32),(R (R Z5563 u109 109) u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2406,Z6746,Z2406,Z2406⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4704,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1739 102),(R Z5821 u109 109),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2639,(R Z7007 u95 95),Z2639,Z2639⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1070,Z5259,Z1070,Z1070⟩,⟨Z2014,Z6182,Z2014,Z2014⟩,⟨(R u53 Z2817 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,Z4298,Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5424 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2216,Z6506,Z2216,Z2216⟩,⟨(R u57 Z2947 57),(R (R Z7672 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4613,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1497 u95 95),Z5720,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2447 79),(R Z6809 u95 95),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3341⟩,⟨⟨Z864,Z5069,Z864,Z864⟩,⟨Z1802,(R Z5837 u109 109),Z1802,Z1802⟩,⟨Z2675,Z7065,Z2675,Z2675⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,(R Z5291 u109 109),Z1115,Z1115⟩,⟨(R Z2056 u38 38),Z6266,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2859,Z7474,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4359 u91 91) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1311,(R (R Z5483 u91 91) u109 109),Z1311,Z1311⟩,⟨Z2237,(R Z6590 u95 95),Z2237,Z2237⟩,⟨(R u57 Z3003 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R Z4639 u109 109) u124 124),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u96 Z1530 96),Z5745,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2489,Z6867,Z2489,Z2489⟩,Z3424⟩,⟨⟨Z935,Z5108,Z935,Z935⟩,⟨(R u4 Z1834 4),(R Z5861 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2717 u124 124),Z7123,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z5174,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z6002,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4182,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,(R Z5325 u91 91),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2911 u128 128),(R (R Z7566 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z464 u42 42),Z4414,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1346,Z5536,Z1346,Z1346⟩,⟨(R u106 Z2281 106),(R (R Z6712 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7832 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4676,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5806,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2599,(R (R Z6958 u64 64) u128 128),Z2599,Z2599⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z5217 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,Z6106,Z1984,Z1984⟩,⟨(R u117 Z2783 117),Z7340,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4246,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1212,(R Z5393 u109 109),Z1212,Z1212⟩,⟨(R (R u106 Z2187 106) u110 110),Z6430,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2935 121),(R (R Z7631 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4549,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5568,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2413,(R (R Z6763 u64 64) u128 128),Z2413,Z2413⟩,Z3254⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4721 u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5825 u109 109) u124 124),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2658,Z7022,Z2658,Z2658⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨Z2025,Z6222,Z2025,Z2025⟩,⟨(R u53 Z2821 53),Z7428,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4310,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R (R Z5456 u91 91) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R (R Z6530 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u57 Z2953 57),(R (R Z7686 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z595,Z4620,Z595,Z595⟩,⟨Z1505,(R Z5725 u109 109),Z1505,Z1505⟩,⟨(R u46 Z2456 46),Z6826,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3355⟩,⟨⟨Z894,Z5074,Z894,Z894⟩,⟨Z1813,Z5842,Z1813,Z1813⟩,⟨Z2684,Z7072,Z2684,Z2684⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,Z5296,Z1123,Z1123⟩,⟨(R u102 Z2060 102),Z6286,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2878,(R (R Z7482 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),(R Z4363 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,(R (R Z5487 u91 91) u109 109),Z1317,Z1317⟩,⟨Z2241,Z6630,Z2241,Z2241⟩,⟨(R u57 Z3013 57),(R (R Z7767 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4643 u109 109),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1539 96),(R Z5750 u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6883 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3430⟩,⟨⟨Z950,Z5114,Z950,Z950⟩,⟨(R u68 Z1848 68),(R Z5866 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z7135,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z5185,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1962 102),Z6022,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2751 117),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4194 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1177 u95 95),Z5338,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2125 121),(R Z6366 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,Z4518,Z493,Z493⟩,⟨Z1363,(R Z5551 u109 109),Z1363,Z1363⟩,⟨(R u46 Z2351 46),Z6725,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3180 u64 64),(R (R Z7842 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4686,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u1 Z1663 1),Z5812,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z6979,Z2608,Z2608⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3829,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),Z5224,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2003,Z6146,Z2003,Z2003⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7367 u95 95),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z304,(R Z4254 u91 91),Z304,Z304⟩,⟨(R u96 Z1219 96),Z5398,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2193,Z6466,Z2193,Z2193⟩,⟨(R u121 Z2939 121),Z7641,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4592 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,Z5579,Z1471,Z1471⟩,⟨Z2432,(R (R Z6778 u64 64) u128 128),Z2432,Z2432⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u1 Z814 1),(R Z4728 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5829 u109 109) u124 124),Z1773,Z1773⟩,⟨Z2662,(R (R Z7036 u64 64) u128 128),Z2662,Z2662⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,Z5283,Z1100,Z1100⟩,⟨Z2029,Z6236,Z2029,Z2029⟩,⟨(R u117 Z2835 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4338 u91 91) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1282 u91 91),(R Z5463 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z6558,Z2225,Z2225⟩,⟨(R u121 Z2979 121),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4624 u109 109),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1509,(R (R Z5729 u109 109) u124 124),Z1509,Z1509⟩,⟨Z2463,Z6834,Z2463,Z2463⟩,Z3382⟩,⟨⟨Z901,Z5087,Z901,Z901⟩,⟨Z1817,Z5849,Z1817,Z1817⟩,⟨Z2698,Z7084,Z2698,Z2698⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3954,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨(R u102 Z2070 102),Z6298,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2884 u64 64),(R (R Z7500 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4380,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,(R Z5492 u91 91),Z1326,Z1326⟩,⟨Z2252,(R (R Z6650 u64 64) u128 128),Z2252,Z2252⟩,⟨(R u121 Z3037 121),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4647 u109 109),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1564,(R Z5790 u109 109),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6899,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3477⟩,⟨⟨(R Z967 u91 91),(R Z5157 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1857 68),Z5871,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5193 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6054,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2755 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4220,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1181 u95 95),(R Z5382 u109 109),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2176 106),Z6394,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2927 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4526,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1398,(R Z5559 u109 109),Z1398,Z1398⟩,⟨Z2401,Z6734,Z2401,Z2401⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u79 Z753 79),Z4694,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u65 Z1700 65),(R Z5817 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R Z6991 u64 64) u128 128),Z2613,Z2613⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3837,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),Z5231,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,(R (R Z6166 u64 64) u128 128),Z2010,Z2010⟩,⟨(R u53 Z2807 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4286,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1226 96),Z5406,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,(R (R Z6489 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4604,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,Z5586,Z1479,Z1479⟩,⟨(R u79 Z2436 79),(R (R Z6792 u64 64) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3323⟩,⟨⟨(R u65 Z845 65),(R Z5058 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z5833 u109 109),Z1789,Z1789⟩,⟨Z2667,Z7051,Z2667,Z2667⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3876,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1108,(R Z5287 u109 109),Z1108,Z1108⟩,⟨Z2040,Z6250,Z2040,Z2040⟩,⟨(R u117 Z2845 117),(R Z7455 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4350 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1300,(R (R Z5478 u91 91) u124 124),Z1300,Z1300⟩,⟨Z2233,(R Z6574 u95 95),Z2233,Z2233⟩,⟨Z2999,(R (R Z7732 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4634 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u14 Z1519 14),Z5736,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2472,(R Z6850 u95 95),Z2472,Z2472⟩,Z3390⟩,⟨⟨Z914,(R Z5100 u91 91),Z914,Z914⟩,⟨(R u4 Z1827 4),Z5856,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2713 u124 124),(R (R Z7106 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4126,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,Z5306,Z1135,Z1135⟩,⟨Z2076,Z6312,Z2076,Z2076⟩,⟨Z2895,Z7512,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),Z4396,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,(R Z5501 u91 91),Z1335,Z1335⟩,⟨Z2267,(R (R Z6670 u64 64) u128 128),Z2267,Z2267⟩,⟨Z3072,Z7803,Z3072,Z3072⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4656,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5794 u109 109),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6923 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨(R u4 Z973 4),(R Z5165 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z5962,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z5170 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5986,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2743 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4166,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,Z5312,Z1156,Z1156⟩,⟨(R u57 Z2099 57),Z6338,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2908,(R (R (R Z7538 u64 64) u95 95) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z436,(R Z4410 u124 124),Z436,Z436⟩,⟨Z1340,(R Z5508 u91 91),Z1340,Z1340⟩,⟨Z2273,(R (R Z6705 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7822 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4668,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5801,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2581,Z6941,Z2581,Z2581⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5214 u91 91) u109 109),Z1023,Z1023⟩,⟨(R (R u102 Z1976 102) u110 110),Z6094,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2780 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z251 u38 38),Z4238,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R Z1203 u32 32),(R Z5390 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6414 u95 95),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2932 121),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4543 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),(R Z5564 u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2407,(R (R Z6747 u64 64) u128 128),Z2407,Z2407⟩,(R Z3234 u64 64)⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5822 u109 109),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2646,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2646,Z2646⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z5260 u109 109),Z1076,Z1076⟩,⟨Z2016,Z6206,Z2016,Z2016⟩,⟨(R u53 Z2818 53),Z7416,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4302 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R (R Z5428 u91 91) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z6514,Z2217,Z2217⟩,⟨(R u57 Z2948 57),Z7673,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4614,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,(R Z5722 u124 124),Z1498,Z1498⟩,⟨(R Z2448 u109 109),Z6811,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3351⟩,⟨⟨Z882,(R Z5070 u124 124),Z882,Z882⟩,⟨Z1803,Z5838,Z1803,Z1803⟩,⟨Z2677,Z7066,Z2677,Z2677⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1116,Z5292,Z1116,Z1116⟩,⟨(R u102 Z2057 102),Z6270,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2869,Z7476,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4360 u91 91) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1313,(R (R Z5484 u91 91) u109 109),Z1313,Z1313⟩,⟨Z2238,(R Z6594 u95 95),Z2238,Z2238⟩,⟨(R u57 Z3010 57),(R (R Z7753 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4640 u109 109) u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1531,Z5746,Z1531,Z1531⟩,⟨Z2498,(R (R Z6873 u64 64) u128 128),Z2498,Z2498⟩,Z3425⟩,⟨⟨Z938,Z5111,Z938,Z938⟩,⟨(R u4 Z1836 4),Z5862,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2718 u124 124),Z7126,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z5176,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4184,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,(R Z5326 u91 91),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6348 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2914 57),Z7567,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4416,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1347,(R Z5539 u124 124),Z1347,Z1347⟩,⟨(R Z2293 u124 124),Z6716,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7835,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4678,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5808 u124 124),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2601,Z6968,Z2601,Z2601⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R (R Z5219 u91 91) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1986,Z6110,Z1986,Z1986⟩,⟨(R u117 Z2784 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z4248,Z281,Z281⟩,⟨(R u96 Z1213 96),(R (R Z5394 u109 109) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6438,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2936 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4550,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,Z5570,Z1450,Z1450⟩,⟨Z2415,Z6768,Z2415,Z2415⟩,(R Z3258 u128 128)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4722 u124 124),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u102 Z1750 102),(R Z5826 u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2659,(R (R Z7026 u64 64) u128 128),Z2659,Z2659⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3862,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,Z5267,Z1090,Z1090⟩,⟨Z2026,Z6226,Z2026,Z2026⟩,⟨(R u53 Z2822 53),Z7429,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4314 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R Z5457 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6542,Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z599,(R Z4621 u109 109),Z599,Z599⟩,⟨(R u14 Z1506 14),(R Z5726 u109 109),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 Z2458 46),Z6827,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3357⟩,⟨⟨Z895,(R Z5080 u109 109),Z895,Z895⟩,⟨Z1814,Z5843,Z1814,Z1814⟩,⟨Z2690,(R Z7073 u95 95),Z2690,Z2690⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,Z5297,Z1124,Z1124⟩,⟨Z2064,(R (R Z6290 u64 64) u128 128),Z2064,Z2064⟩,⟨(R Z2880 u64 64),(R (R Z7487 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,(R Z4364 u91 91),Z387,Z387⟩,⟨Z1319,(R Z5488 u91 91),Z1319,Z1319⟩,⟨Z2242,Z6634,Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R (R Z7768 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4644 u109 109),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u96 Z1541 96),(R Z5751 u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6888,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3469⟩,⟨⟨Z956,(R Z5140 u109 109),Z956,Z956⟩,⟨(R u68 Z1851 68),(R Z5867 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z5188,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1963 102),(R (R Z6026 u64 64) u128 128),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2752 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4196 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,Z5339,Z1178,Z1178⟩,⟨(R u106 Z2164 106),Z6370,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),Z7581,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4520,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1364,Z5552,Z1364,Z1364⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6728,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7847 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z746 79),Z4688,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u1 Z1668 1),Z5813,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2609,Z6980,Z2609,Z2609⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3830,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5227 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2005,Z6150,Z2005,Z2005⟩,⟨(R u117 Z2788 117),(R Z7368 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z307 u15 15),Z4258,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1221,Z5399,Z1221,Z1221⟩,⟨Z2194,Z6470,Z2194,Z2194⟩,⟨(R u121 Z2940 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4596,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1472,Z5582,Z1472,Z1472⟩,⟨Z2433,Z6783,Z2433,Z2433⟩,(R Z3263 u95 95)⟩,⟨⟨Z833,Z4729,Z833,Z833⟩,⟨Z1782,(R Z5830 u109 109),Z1782,Z1782⟩,⟨Z2663,Z7038,Z2663,Z2663⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3873,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1101,Z5284,Z1101,Z1101⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R u117 Z2836 117),(R Z7444 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4340 u91 91) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,(R (R Z5473 u91 91) u109 109),Z1288,Z1288⟩,⟨Z2226,(R (R Z6565 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7722 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z619,(R Z4626 u109 109),Z619,Z619⟩,⟨(R u14 Z1510 14),(R Z5730 u109 109),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2465 46),(R (R Z6838 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3384⟩,⟨⟨Z908,(R Z5088 u91 91),Z908,Z908⟩,⟨Z1818,(R Z5850 u124 124),Z1818,Z1818⟩,⟨Z2699,Z7093,Z2699,Z2699⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3958,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1128,Z5302,Z1128,Z1128⟩,⟨(R u102 Z2071 102),Z6302,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2885 u64 64),Z7501,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4388,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R Z5493 u91 91),Z1328,Z1328⟩,⟨Z2261,Z6654,Z2261,Z2261⟩,⟨(R u121 Z3039 121),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4648 u109 109),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1566,(R Z5791 u109 109),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6900 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3488⟩,⟨⟨(R Z968 u91 91),Z5158,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5872 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z7156,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z5194,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6058,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2757 53),(R (R Z7291 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4224 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,Z5383,Z1182,Z1182⟩,⟨(R u106 Z2177 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),Z7590,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4528,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1403,(R Z5560 u109 109),Z1403,Z1403⟩,⟨Z2402,Z6736,Z2402,Z2402⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4698 u124 124),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1706,(R Z5818 u109 109),Z1706,Z1706⟩,⟨Z2623,Z6998,Z2623,Z2623⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3839,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5232 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2011,Z6170,Z2011,Z2011⟩,⟨(R u53 Z2808 53),(R (R Z7396 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4290,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 Z1228 96),Z5410,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,(R (R Z6490 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u121 Z2944 121),(R Z7657 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4606,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,(R Z5717 u109 109),Z1481,Z1481⟩,⟨(R u79 Z2437 79),Z6795,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3331⟩,⟨⟨(R u65 Z849 65),Z5059,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1793,(R Z5834 u109 109),Z1793,Z1793⟩,⟨Z2668,(R (R Z7052 u64 64) u128 128),Z2668,Z2668⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3877,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1110,(R Z5288 u109 109),Z1110,Z1110⟩,⟨Z2050,Z6254,Z2050,Z2050⟩,⟨(R u117 Z2846 117),(R Z7456 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4352 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,(R Z5479 u91 91),Z1302,Z1302⟩,⟨Z2234,(R Z6578 u95 95),Z2234,Z2234⟩,⟨(R u57 Z3000 57),(R Z7736 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4636 u109 109),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u14 Z1520 14),Z5737,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2479 u64 64),(R Z6853 u95 95),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3413⟩,⟨⟨Z915,(R Z5101 u91 91),Z915,Z915⟩,⟨(R u4 Z1828 4),Z5858,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2714 u124 124),Z7115,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4130 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,Z5308,Z1137,Z1137⟩,⟨Z2081,Z6318,Z2081,Z2081⟩,⟨Z2901,Z7514,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z427 65),Z4398,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,(R Z5502 u91 91),Z1336,Z1336⟩,⟨(R Z2268 u42 42),Z6678,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3073 u64 64),Z7806,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z669 14),Z4658,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1643 96),(R Z5795 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6929,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩,⟨⟨(R u4 Z976 4),(R Z5166 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z5966,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),Z7191,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28591 ok28591)
