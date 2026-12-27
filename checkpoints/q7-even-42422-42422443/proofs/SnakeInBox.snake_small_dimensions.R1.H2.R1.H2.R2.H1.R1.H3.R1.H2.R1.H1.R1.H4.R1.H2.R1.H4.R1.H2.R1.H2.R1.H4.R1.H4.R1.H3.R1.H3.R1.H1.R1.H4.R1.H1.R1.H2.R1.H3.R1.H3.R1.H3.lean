import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s23616 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 963865983540641799) (lf 155659) (lf 155659)) (node (lf 3154485291) (lf 9371909855430677545006) (lf 3154485291) (lf 3154485291)) (node (lf 8855446076609906933904) (lf 846758097967349780) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1859763)) (node (node (lf 13624369291) (lf 1135024762768031830) (lf 13624369291) (lf 13624369291)) (node (lf 4094107685) (lf 8412679180088710447180) (lf 4094107685) (lf 4094107685)) (node (lf 9224362949183415074970) (lf 108863462883376) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 1237015) (lf 1008908577555300380) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 9298167939321234718810) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003074085041039229124) (lf 3490125)) (node (node (lf 14966513807) (lf 1144016568389681196) (lf 14966513807) (lf 14966513807)) (node (lf 12249124497688531386380) (lf 84671790792716) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584194637) (lf 3449251))) (node (node (node (lf 1597603) (lf 963872583764852794) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 8265060181606887161914) (lf 33538124849165) (lf 33538124849165)) (node (lf 186922882973716) (lf 990895282181341206) (lf 186922882973716) (lf 186922882973716)) (lf 1040507)) (node (node (lf 11745239183) (lf 1080987064931844192) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665754) (lf 9371972922318135263308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162959) (lf 12616974396) (lf 123710025162959) (lf 123710025162959)) (lf 3178785)) (node (node (lf 3825475609) (lf 1008919572671741980) (lf 3825475609) (lf 3825475609)) (node (lf 7896134315035445444742) (lf 9298240000213807661152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1908841) (lf 3178841)) (node (node (lf 1843361) (lf 1026938369496236076) (lf 1843361) (lf 1843361)) (node (lf 8707854109071898132620) (lf 127552744914956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523751535) (lf 3539327))) (node (node (node (lf 1237127) (lf 1135009369739460666) (lf 1237127) (lf 1237127)) (node (lf 131403519221927) (lf 8486466146488078221370) (lf 131403519221927) (lf 131403519221927)) (node (lf 999917878962176150) (lf 96767761055776) (lf 999917878962176150) (lf 999917878962176150)) (lf 1139548161054703804)) (node (node (lf 5436219409) (lf 1135033558861054054) (lf 5436219409) (lf 5436219409)) (node (lf 4094009373) (lf 9371954909019137376334) (lf 4094009373) (lf 4094009373)) (node (lf 9371954918371161194702) (lf 15570108478) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178801)) (node (node (lf 10404369013426366930962) (lf 1135026961187029020) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 13490512069) (lf 16845488142) (lf 13490512069) (lf 13490512069)) (lf 15638241481) (lf 3424613)) (node (node (lf 88255274378863047984037892) (lf 1080989262411497516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8191291231262545068174) (lf 103363622961166) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718383) (lf 113254932381703))) (node (node (node (lf 1384601) (lf 963883578881130574) (lf 1384601) (lf 1384601)) (node (lf 11879702673) (lf 9371972912422530613306) (lf 11879702673) (lf 11879702673)) (node (lf 1008925627905540248) (lf 103365099356196) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260675)) (node (node (lf 12013707411) (lf 139646432804892) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 8855446079352376918102) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 14899937368) (lf 123709622460577) (lf 123709622460577)) (lf 3506491)) (node (node (lf 18143888187405) (lf 1144052852273938460) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893214411) (lf 1802339) (lf 13893214411) (lf 13893214411)) (lf 1958125) (lf 3457387)) (node (node (lf 1384489) (lf 7896125293534955274286) (lf 1384489) (lf 1384489)) (node (lf 123709085573325) (lf 999887088138846228) (lf 123709085573325) (lf 123709085573325)) (lf 1085498367650955440) (lf 112159246352428)))) (node (node (node (node (lf 1138821) (lf 1008901982968873006) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 8412724199592309817390) (lf 11745452195) (lf 11745452195)) (node (lf 745555) (lf 103364025614356) (lf 745555) (lf 745555)) (lf 2007269)) (node (node (lf 42334217707533) (lf 1144031961552699399) (lf 42334217707533) (lf 42334217707533)) (node (lf 1387141674337452068) (lf 8265123241897275113548) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 139103053766861) (lf 14765391920) (lf 139103053766861) (lf 139103053766861)) (lf 3326223)) (node (node (lf 1253527) (lf 1135009369000722460) (lf 1253527) (lf 1253527)) (node (lf 1630279) (lf 8855473103149164445786) (lf 1630279) (lf 1630279)) (lf 9003074083391570215076) (lf 3457359)) (node (node (lf 122056529330318) (lf 1008918473160097836) (lf 122056529330318) (lf 122056529330318)) (node (lf 114912724082829) (lf 90169349013516) (lf 114912724082829) (lf 114912724082829)) (lf 7315693613) (lf 3391869))) (node (node (node (lf 172037) (lf 981886982408585274) (lf 172037) (lf 172037)) (node (lf 90673421238057828838834188) (lf 9298077849736501100602) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 65426915254343) (lf 6936696432321592819738) (lf 65426915254343) (lf 65426915254343)) (lf 2089211)) (node (node (lf 13892968591) (lf 1135030260460388448) (lf 13892968591) (lf 13892968591)) (node (lf 1126003273486450858) (lf 9372026965513663807564) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101321423) (lf 114361826410556) (lf 15101321423) (lf 15101321423)) (lf 3326241)) (node (node (lf 10805780631) (lf 1144027563506122780) (lf 10805780631) (lf 10805780631)) (node (lf 8486466157489704943750) (lf 9298194966416557129828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13282128667113555558440) (lf 3473755)) (node (node (lf 2617548835) (lf 1144031961552699436) (lf 2617548835) (lf 2617548835)) (node (lf 44535523139599) (lf 81373390077966) (lf 44535523139599) (lf 44535523139599)) (lf 7449927759) (lf 138547391594503))) (node (node (node (lf 1106053) (lf 963882476215304197) (lf 1106053) (lf 1106053)) (node (lf 8781442908838841073806) (lf 8265123232001670463546) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 990895282852429856) (lf 1777753) (lf 1777753)) (lf 1720444884832141422)) (node (node (lf 14026940559) (lf 1144052852877934716) (lf 14026940559) (lf 14026940559)) (node (lf 16980091067) (lf 8855473096552094679118) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401054597152) (lf 122060556238916) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375413)) (node (node (lf 12550627467) (lf 1080987063388209180) (lf 12550627467) (lf 12550627467)) (node (lf 14027399365) (lf 9932922900) (lf 14027399365) (lf 14027399365)) (lf 8855486620552901755048) (lf 3359079)) (node (node (lf 125355601207428) (lf 1144040757645852716) (lf 125355601207428) (lf 125355601207428)) (node (lf 8781650092016033906830) (lf 118756785979406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129454063665) (lf 125353251864604))) (node (node (node (lf 1006739467) (lf 1026933973664432206) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026295952) (lf 9298239979323086733370) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1558312547386998810) (lf 990899681167441956) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3482023)) (node (node (lf 14161207443) (lf 963865983540641820) (lf 14161207443) (lf 14161207443)) (node (lf 13624729795) (lf 8855464093750886432854) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 15571075176) (lf 843875) (lf 843875)) (lf 3350935)) (node (node (lf 10478020867438799962132) (lf 1008901980485435436) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13893198019) (lf 78074720927756) (lf 13893198019) (lf 13893198019)) (lf 1941675) (lf 3408241)) (node (node (lf 3825541157) (lf 9298077843139431333934) (lf 3825541157) (lf 3825541157)) (node (lf 132506252353743) (lf 7231862348601457147924) (lf 132506252353743) (lf 132506252353743)) (lf 974899) (lf 119855827861548)))) (node (node (node (node (lf 1138823) (lf 1080959577006932014) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 9371954891426951331886) (lf 12550758539) (lf 12550758539)) (node (lf 14698602707) (lf 107762072190996) (lf 14698602707) (lf 14698602707)) (lf 7986798679)) (node (node (lf 81000834017446539126980612) (lf 1035947769988956250) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1458342) (lf 9371927886321861476428) (lf 1458342) (lf 1458342)) (node (lf 138553499295962) (lf 120958896013368) (lf 138553499295962) (lf 138553499295962)) (lf 3277079)) (node (node (lf 1761431) (lf 981896874993221660) (lf 1761431) (lf 1761431)) (node (lf 98531217821732469624815622) (lf 9372026973210245202010) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108203214782563847118798886) (lf 3391829)) (node (node (lf 53328528777233) (lf 1144026463994478636) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724033677) (lf 999902480764993548) (lf 114912724033677) (lf 114912724033677)) (lf 16175177957) (lf 3506557))) (node (node (node (lf 1220741) (lf 1008908580172857402) (lf 1220741) (lf 1220741)) (node (lf 26941189349391) (lf 8265069188806141919290) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110882003) (lf 990895282449776666) (lf 122610110882003) (lf 122610110882003)) (lf 208915598884972)) (node (node (lf 2214731791) (lf 1144037459715145824) (lf 2214731791) (lf 2214731791)) (node (lf 1126002723126591642) (lf 8486466157483194499150) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070935) (lf 1044956072446328892) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 14563942553) (lf 1035945568885194780) (lf 14563942553) (lf 14563942553)) (node (lf 5973286983) (lf 9372026979807314968678) (lf 5973286983) (lf 5973286983)) (lf 16175145191) (lf 3375457)) (node (node (lf 12013838499) (lf 1080983764853276716) (lf 12013838499) (lf 12013838499)) (node (lf 12322920481182758551566) (lf 8560027918612425900046) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16175194343) (lf 95660598853639))) (node (node (node (lf 1646727) (lf 1008918475643289676) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 9371927876426256826426) (lf 1450033) (lf 1450033)) (node (lf 6510288969) (lf 14765260832) (lf 6510288969) (lf 6510288969)) (lf 140204511707358)) (node (node (lf 11879587985) (lf 113254932512796) (lf 11879587985) (lf 11879587985)) (node (lf 12685025441) (lf 8265123247394833252438) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212121) (lf 122060556255302) (lf 123710025212121) (lf 123710025212121)) (lf 3211577)) (node (node (lf 120409073868939) (lf 1080989262411497500) (lf 120409073868939) (lf 120409073868939)) (node (lf 15638077641) (lf 882802290632196144) (lf 15638077641) (lf 15638077641)) (lf 892971) (lf 3506535)) (node (node (lf 11342766243) (lf 7527109347266800336942) (lf 11342766243) (lf 11342766243)) (node (lf 53331750412361) (lf 6936669407425293664276) (lf 53331750412361) (lf 53331750412361)) (lf 13577312605488510795824) (lf 126452897726492))) (node (node (node (lf 1812062219) (lf 981902375437156438) (lf 1812062219) (lf 1812062219)) (node (lf 417811) (lf 8043708269816829296716) (lf 417811) (lf 417811)) (node (lf 122610379350171) (lf 14765293604) (lf 122610379350171) (lf 122610379350171)) (lf 3211529)) (node (node (lf 1946329107) (lf 1035923578652311580) (lf 1946329107) (lf 1946329107)) (node (lf 6778560579) (lf 9298194958719975735382) (lf 6778560579) (lf 6778560579)) (lf 1859747) (lf 3293509)) (node (node (lf 10805797007) (lf 927843783054671916) (lf 10805797007) (lf 10805797007)) (node (lf 14698504331) (lf 7231790286609372577804) (lf 14698504331) (lf 14698504331)) (lf 1958059) (lf 3506545)) (node (node (lf 7046897705) (lf 9298086850338686091310) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353741) (lf 8560027921910960783380) (lf 132506252353741) (lf 132506252353741)) (lf 13651140118577370775602) (lf 126452763508780)))) (node (node (node (node (lf 1335435) (lf 918836587491065914) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 9372080992216517935150) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 122060555845652) (lf 14698569875) (lf 14698569875)) (lf 1999064)) (node (node (lf 112159850864772) (lf 1144034161180262490) (lf 112159850864772) (lf 112159850864772)) (node (lf 11946737814) (lf 9298167931624653324364) (lf 11946737814) (lf 11946737814)) (node (lf 123710025195735) (lf 13153894456) (lf 123710025195735) (lf 123710025195735)) (lf 3277083)) (node (node (lf 5972893719) (lf 1080976068271767580) (lf 5972893719) (lf 5972893719)) (node (lf 118211393151171) (lf 9371972933313251541088) (lf 118211393151171) (lf 118211393151171)) (lf 1071984270166999238) (lf 3359063)) (node (node (lf 10625756950164750401552) (lf 1135020364117164076) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 121509793800333) (lf 114358605185036) (lf 121509793800333) (lf 121509793800333)) (lf 15906676941) (lf 3408255))) (node (node (node (lf 188423) (lf 1035930177937129530) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 9371873833230728282170) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 122060555894810) (lf 119311441649815) (lf 119311441649815)) (lf 1711436586065690684)) (node (node (lf 3288473613) (lf 1144039658604183652) (lf 3288473613) (lf 3288473613)) (node (lf 8389107771) (lf 8855419053356566134862) (lf 8389107771) (lf 8389107771)) (node (lf 140202699579599) (lf 127555966140476) (lf 140202699579599) (lf 140202699579599)) (lf 3457325)) (node (node (lf 32437539397643) (lf 1008926169741606940) (lf 32437539397643) (lf 32437539397643)) (node (lf 7047028805) (lf 1022401787203895308) (lf 7047028805) (lf 7047028805)) (lf 15638257833) (lf 3490145)) (node (node (lf 55528357404707) (lf 1080987063388209196) (lf 55528357404707) (lf 55528357404707)) (node (lf 131406606508239) (lf 7674638246268285353998) (lf 131406606508239) (lf 131406606508239)) (lf 17114718439) (lf 102263641554972))) (node (node (node (lf 1646725) (lf 1080976069681348684) (lf 1646725) (lf 1646725)) (node (lf 62125695672337) (lf 9298167921729048674362) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384969) (lf 882795691481956388) (lf 14564384969) (lf 14564384969)) (lf 140204511707358)) (node (node (lf 1543675923) (lf 125351036813340) (lf 1543675923) (lf 1543675923)) (node (lf 12617908384) (lf 9298140915524447191126) (lf 12617908384) (lf 12617908384)) (node (lf 123710025113761) (lf 14765654096) (lf 123710025113761) (lf 123710025113761)) (lf 3359035)) (node (node (lf 33537319477275) (lf 1135033558256893980) (lf 33537319477275) (lf 33537319477275)) (node (lf 6107537483) (lf 114355853721662) (lf 6107537483) (lf 6107537483)) (lf 811083) (lf 3309929)) (node (node (lf 127005338427555) (lf 8486340039101441851438) (lf 127005338427555) (lf 127005338427555)) (node (lf 62128917192721) (lf 6936696429023057936404) (lf 62128917192721) (lf 62128917192721)) (lf 1085498367919587536) (lf 95666437472300))) (node (node (node (lf 13624254603) (lf 1026938371845161046) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 9298086866831360507980) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 11811618864) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 83572884127876) (lf 918836583665713180) (lf 83572884127876) (lf 83572884127876)) (node (lf 97926681079912863791333380) (lf 9372081014206750490710) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13134568226422340206628) (lf 3244363)) (node (node (lf 14966595727) (lf 1026922976333217836) (lf 14966595727) (lf 14966595727)) (node (lf 44535388872717) (lf 82472767504396) (lf 44535388872717) (lf 44535388872717)) (lf 9224444023323630321834) (lf 3424627)) (node (node (lf 11879653541) (lf 8412679163596036030510) (lf 11879653541) (lf 11879653541)) (node (lf 8855446076609906966728) (lf 96766955749396) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2007219) (lf 837765197128482862))))) (node (node (node (node (node (lf 286731) (lf 963865986829303854) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 8265123225404600696878) (lf 3959791659) (lf 3959791659)) (node (lf 8855446076609772716176) (lf 7231970434992514236436) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1728691)) (node (node (lf 1155085) (lf 1135024762163740679) (lf 1155085) (lf 1155085)) (node (lf 4094107669) (lf 8855401037858544992332) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956382669815962) (lf 990906279042613296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535)) (node (node (lf 1252013892092182534) (lf 1026922976333217820) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1026930679425286276) (lf 9371954915616207143002) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9003074085041039229092) (lf 3359055)) (node (node (lf 87971266216078) (lf 927853678659469356) (lf 87971266216078) (lf 87971266216078)) (node (lf 12249124496039062568972) (lf 6936696424625011425292) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584194605) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 963872580610506759) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 8412634134196832010298) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 186922480205844) (lf 999902481436082198) (lf 186922480205844) (lf 186922480205844)) (lf 1007707)) (node (node (lf 13892722831) (lf 1135030259721961477) (lf 13892722831) (lf 13892722831)) (node (lf 94905178124558541550600218) (lf 8855473095452583051340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202833862871) (lf 107764756545596) (lf 140202833862871) (lf 140202833862871)) (lf 3211553)) (node (node (lf 5972959257) (lf 1026933971449659420) (lf 5972959257) (lf 5972959257)) (node (lf 8486430125394151096454) (lf 9372026976508780085344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129454243941) (lf 3359067)) (node (node (lf 15100813465) (lf 1035945568885194796) (lf 15100813465) (lf 15100813465)) (node (lf 8707854107422429315212) (lf 7674512145478718750734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584211023) (lf 8925839367))) (node (node (node (lf 1368199) (lf 1144016568860000314) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 8855401027962940342330) (lf 131403519221903) (lf 131403519221903)) (node (lf 972895731106496662) (lf 972865486348288032) (lf 972895731106496662) (lf 972895731106496662)) (lf 1139548161054572732)) (node (node (lf 9731956877) (lf 1135039056419192944) (lf 9731956877) (lf 9731956877)) (node (lf 8389107757) (lf 8855464089352839921742) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 990906280384790596) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 10404369013426366930954) (lf 1144034160575987740) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 14027399367) (lf 1022401787740766228) (lf 14027399367) (lf 14027399367)) (lf 15638241449) (lf 3457381)) (node (node (lf 92370051022980) (lf 1135032458745249836) (lf 92370051022980) (lf 92370051022980)) (node (lf 8781587041621250719886) (lf 7674728318260832927758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16040714415) (lf 119855827861532))) (node (node (node (lf 1646745) (lf 963883579015348302) (lf 1646745) (lf 1646745)) (node (lf 16174686383) (lf 8855473085556978401338) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 936838887815757860) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 14161191059) (lf 837765192095219740) (lf 14161191059) (lf 14161191059)) (node (lf 13356277955) (lf 9298167937122211463254) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 127558248792168) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522875)) (node (node (lf 33537319477269) (lf 918829986595848236) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758980291) (lf 2056412) (lf 13758980291) (lf 13758980291)) (lf 1941731) (lf 3506539)) (node (node (lf 2751782949) (lf 8265060175009817395246) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595533) (lf 87970862596116) (lf 132505178595533) (lf 132505178595533)) (lf 1085497268139327664) (lf 113258623778860)))) (node (node (node (node (lf 1204357) (lf 1008901980485435399) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 8486511175887282241582) (lf 12550791339) (lf 12550791339)) (node (lf 680003) (lf 9932619796) (lf 680003) (lf 680003)) (lf 16980549861)) (node (node (lf 42334217805837) (lf 1144031962157006934) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387141674337452052) (lf 8412697194487219961932) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 139103322218701) (lf 14899609648) (lf 139103322218701) (lf 139103322218701)) (lf 3162391)) (node (node (lf 1237139) (lf 1144016568389681180) (lf 1237139) (lf 1237139)) (node (lf 56630687948871) (lf 9298194960918998990938) (lf 56630687948871) (lf 56630687948871)) (lf 1892455) (lf 3244369)) (node (node (lf 122056126677134) (lf 1035940071326973996) (lf 122056126677134) (lf 122056126677134)) (node (lf 121509793849541) (lf 7674638245168773726220) (lf 121509793849541) (lf 121509793849541)) (lf 8389501005) (lf 3416479))) (node (node (node (lf 303109) (lf 1008908577555300357) (lf 303109) (lf 303109)) (node (lf 90673421238059478307602444) (lf 9371864826031473524794) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48934106488855) (lf 990879889286758426) (lf 48934106488855) (lf 48934106488855)) (lf 2056411)) (node (node (lf 7600842263877932630150) (lf 1144037459110920197) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126003273486450842) (lf 9372081008709192351820) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17114603743) (lf 999917877149237308) (lf 17114603743) (lf 17114603743)) (lf 3227941)) (node (node (lf 14563877015) (lf 981902372551442460) (lf 14563877015) (lf 14563877015)) (node (lf 1646665) (lf 9372026978707803340900) (lf 1646665) (lf 1646665)) (lf 13282160193960348811304) (lf 3490139)) (node (node (lf 2885984291) (lf 1008926169741606956) (lf 2885984291) (lf 2885984291)) (node (lf 44535523106831) (lf 82472901722126) (lf 44535523106831) (lf 44535523106831)) (lf 8523735119) (lf 8925839388))) (node (node (node (lf 1187975) (lf 963882479369502796) (lf 1187975) (lf 1187975)) (node (lf 1071953480082866318) (lf 8486484160886587736122) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 6510288983) (lf 103364830920736) (lf 6510288983) (lf 6510288983)) (lf 14093884496544902529086)) (node (node (lf 10805715085) (lf 95660598984732) (lf 10805715085) (lf 10805715085)) (node (lf 16912982202) (lf 9298239990318203011150) (lf 16912982202) (lf 16912982202)) (node (lf 193520556769312) (lf 14765555780) (lf 193520556769312) (lf 193520556769312)) (lf 3424565)) (node (node (lf 14698111115) (lf 1135030259721961500) (lf 14698111115) (lf 14698111115)) (node (lf 14564270277) (lf 1022405086678351898) (lf 14564270277) (lf 14564270277)) (lf 909421) (lf 3408231)) (node (node (lf 1368103) (lf 1135039055815114796) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 122060555796494) (lf 1712209) (lf 1712209)) (lf 13577312605488510992464) (lf 125351036682247))) (node (node (node (lf 1812045835) (lf 1035941172919189582) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 9372026955618059157562) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 107763145932836) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3514795)) (node (node (lf 12013756563) (lf 981880382318559260) (lf 12013756563) (lf 12013756563)) (node (lf 14161600707) (lf 9298185951520720978006) (lf 14161600707) (lf 14161600707)) (lf 1876195) (lf 3547567)) (node (node (lf 10478020865789331144716) (lf 1026916379263352876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14698537163) (lf 5682263784414951669772) (lf 14698537163) (lf 14698537163)) (lf 1958115) (lf 3441009)) (node (node (lf 7046766629) (lf 7896134300734210031662) (lf 7046766629) (lf 7046766629)) (node (lf 132505178595473) (lf 7305649324896429572116) (lf 132505178595473) (lf 132505178595473)) (lf 811091) (lf 123154228576300)))) (node (node (node (node (lf 1204359) (lf 1135002772535476270) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 8855473078959908634670) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134467) (lf 990906277163565076) (lf 14430134467) (lf 14430134467)) (lf 16443580633)) (node (node (lf 79174300680324) (lf 1080983766262743130) (lf 79174300680324) (lf 79174300680324)) (node (lf 1458326) (lf 8412724216084984234060) (lf 1458326) (lf 1458326)) (node (lf 1135030266232520908) (lf 122058407641144) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3293463)) (node (node (lf 1677910037) (lf 1008918473160097820) (lf 1677910037) (lf 1677910037)) (node (lf 118211393167559) (lf 9372081016405773746266) (lf 118211393167559) (lf 118211393167559)) (lf 108203214782563297027211302) (lf 3424597)) (node (node (lf 1297054836503805968) (lf 963883575726948396) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 130306960662733) (lf 103363488743436) (lf 130306960662733) (lf 130306960662733)) (lf 16980517101) (lf 3539325))) (node (node (node (lf 1351813) (lf 1026922978548154426) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 8412643141396086767674) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748119) (lf 103364428267546) (lf 119311441748119) (lf 119311441748119)) (lf 1711436586065690684)) (node (node (lf 3288473615) (lf 1035953267547095140) (lf 3288473615) (lf 3288473615)) (node (lf 1548349) (lf 8855401038958056620110) (lf 1548349) (lf 1548349)) (node (lf 140202699612367) (lf 14765490236) (lf 140202699612367) (lf 140202699612367)) (lf 3162411)) (node (node (lf 1269787) (lf 1080981565829988380) (lf 1269787) (lf 1269787)) (node (lf 7047028807) (lf 9372081023002843512934) (lf 7047028807) (lf 7047028807)) (lf 132506789404873) (lf 3408225)) (node (node (lf 11476983971) (lf 1135026961187029036) (lf 11476983971) (lf 11476983971)) (node (lf 114912858300615) (lf 90169483231246) (lf 114912858300615) (lf 114912858300615)) (lf 17114734831) (lf 95666571690012))) (node (node (node (lf 1187973) (lf 1008918475777507404) (lf 1187973) (lf 1187973)) (node (lf 62125695688749) (lf 8412724206189379584058) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510288921) (lf 14899478560) (lf 6510288921) (lf 6510288921)) (lf 17114808558)) (node (node (lf 14027071633) (lf 117653515894812) (lf 14027071633) (lf 14027071633)) (node (lf 12617908384) (lf 8412697199984778100822) (lf 12617908384) (lf 12617908384)) (node (lf 123710025212113) (lf 14899789894) (lf 123710025212113) (lf 123710025212113)) (lf 3227961)) (node (node (lf 981886983751221386) (lf 1135032458745249820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15638143177) (lf 936845486160740400) (lf 15638143177) (lf 15638143177)) (lf 909411) (lf 3178857)) (node (node (lf 11745435815) (lf 7896044228741662457902) (lf 11745435815) (lf 11745435815)) (node (lf 62128917192783) (lf 990876590349172756) (lf 62128917192783) (lf 62128917192783)) (lf 132507191877809) (lf 131950321729564))) (node (node (node (lf 9597722763) (lf 981902375571374166) (lf 9597722763) (lf 9597722763)) (node (lf 1532083) (lf 8265069198701746569292) (lf 1532083) (lf 1532083)) (node (lf 121510733439131) (lf 96768163708966) (lf 121510733439131) (lf 121510733439131)) (lf 3227913)) (node (node (lf 1946361877) (lf 1080959575597105180) (lf 1946361877) (lf 1946361877)) (node (lf 5167980613) (lf 9371981935014948159574) (lf 5167980613) (lf 5167980613)) (lf 1876069) (lf 3162439)) (node (node (lf 14966595739) (lf 963872580610506796) (lf 14966595739) (lf 14966595739)) (node (lf 1679437) (lf 990873291277369356) (lf 1679437) (lf 1679437)) (lf 1859787) (lf 3539313)) (node (node (lf 11342766245) (lf 9371873826633658515502) (lf 11342766245) (lf 11342766245)) (node (lf 123709085556881) (lf 90169885884436) (lf 123709085556881) (lf 123709085556881)) (lf 2056437) (lf 131950321729580)))) (node (node (node (node (lf 1597579) (lf 918836587625283642) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 7600977394952135344186) (lf 26941055082509) (lf 26941055082509)) (node (lf 981902380672499858) (lf 14765162516) (lf 981902380672499858) (lf 981902380672499858)) (lf 16376463576)) (node (node (lf 1171471) (lf 1026943869269082208) (lf 1171471) (lf 1171471)) (node (lf 171527639466008) (lf 9371954907919625748556) (lf 171527639466008) (lf 171527639466008)) (node (lf 123710025195727) (lf 13959299128) (lf 123710025195727) (lf 123710025195727)) (lf 3375389)) (node (node (lf 2214797333) (lf 1144026463994478620) (lf 2214797333) (lf 2214797333)) (node (lf 127007486173379) (lf 8855473106447699329120) (lf 127007486173379) (lf 127007486173379)) (lf 1071984270166999206) (lf 3408215)) (node (node (lf 1319065) (lf 1144027563506122796) (lf 1319065) (lf 1319065)) (node (lf 130306960629901) (lf 122060555780108) (lf 130306960629901) (lf 130306960629901)) (lf 16980484301) (lf 3441023))) (node (node (node (lf 319495) (lf 1080966174076698682) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 8043744288718243676218) (lf 97318524510375) (lf 97318524510375)) (node (lf 118211661586583) (lf 14765211674) (lf 118211661586583) (lf 118211661586583)) (lf 208915598770236)) (node (node (lf 5435957261) (lf 1144039658738401380) (lf 5435957261) (lf 5435957261)) (node (lf 33539064438813) (lf 9298140911126400680014) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967038159) (lf 936857579513495614) (lf 14967038159) (lf 14967038159)) (lf 3506477)) (node (node (lf 50029725442059) (lf 1026940568519524380) (lf 50029725442059) (lf 50029725442059)) (node (lf 5973352521) (lf 1022405085738827788) (lf 5973352521) (lf 5973352521)) (lf 16175145189) (lf 3514795)) (node (node (lf 6778298403) (lf 1135030259721961516) (lf 6778298403) (lf 6778298403)) (node (lf 122609573945487) (lf 96766553096206) (lf 122609573945487) (lf 122609573945487)) (lf 16040911055) (lf 112159112134684))) (node (node (node (lf 1253521) (lf 1080976069815566412) (lf 1253521) (lf 1253521)) (node (lf 11215841098488869093392) (lf 9371954898024021098554) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384921) (lf 11006312484) (lf 14564384921) (lf 14564384921)) (lf 3162371)) (node (node (lf 1812127763) (lf 126450682658844) (lf 1812127763) (lf 1812127763)) (node (lf 1441952) (lf 9371927891819419615318) (lf 1441952) (lf 1441952)) (node (lf 123709890961617) (lf 14899871824) (lf 123709890961617) (lf 123709890961617)) (lf 3391803)) (node (node (lf 15944730714125) (lf 1144040757645852700) (lf 15944730714125) (lf 15944730714125)) (node (lf 6107553867) (lf 15235317828) (lf 6107553867) (lf 6107553867)) (lf 811051) (lf 3342697)) (node (node (lf 15503515811) (lf 8855274920576303972398) (lf 15503515811) (lf 15503515811)) (node (lf 101553310987325458780586000) (lf 7231844334202947633172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1085498367919587504) (lf 102258474057733))) (node (node (node (lf 10403045515) (lf 1035945570965700694) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 9371873843126332932172) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 103365904662576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149)) (node (node (lf 83572884127876) (lf 927843783054671900) (lf 83572884127876) (lf 83572884127876)) (node (lf 125907840311491) (lf 8412724223781565628506) (lf 125907840311491) (lf 125907840311491)) (lf 13134568224772871192612) (lf 3375437)) (node (node (lf 10403111055) (lf 1035930175722176556) (lf 10403111055) (lf 10403111055)) (node (lf 59928551661581) (lf 5903651734897633214476) (lf 59928551661581) (lf 59928551661581)) (lf 1941613) (lf 3473779)) (node (node (lf 15637749925) (lf 8486466139891008454702) (lf 15637749925) (lf 15637749925)) (node (lf 8265082710607389065360) (lf 972858889278521364) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2056403) (lf 918829990421299246))))) (node (node (node (node (node (lf 548875) (lf 981880385338818606) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 8855419035764380090414) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 990895282047123476) (lf 1728595) (lf 1728595)) (lf 1126034062429536434)) (node (node (lf 42333143932939) (lf 1135024762902249558) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825508373) (lf 9298122895628379537484) (lf 3825508373) (lf 3825508373)) (node (lf 123709890977997) (lf 114361021104176) (lf 123709890977997) (lf 123709890977997)) (lf 3244303)) (node (node (lf 10256777027746147745798) (lf 1035930175722176540) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1026932878448541828) (lf 8855464095949909688410) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8707908163813707907236) (lf 3408207)) (node (node (lf 122056529363094) (lf 963882476215304236) (lf 122056529363094) (lf 122056529363094)) (node (lf 12249124497688531337228) (lf 990879888347234316) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8389501029) (lf 3219847))) (node (node (node (lf 1089541) (lf 963872583899070522) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 8486421110491804434490) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 186922882859028) (lf 103364159832086) (lf 186922882859028) (lf 186922882859028)) (lf 1007675)) (node (node (lf 11745222795) (lf 1135030260326170720) (lf 11745222795) (lf 11745222795)) (node (lf 94905178115550791936065562) (lf 9371981929517390020684) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321431) (lf 108864268189756) (lf 15101321431) (lf 15101321431)) (lf 3244321)) (node (node (lf 5973155865) (lf 1080977167783411740) (lf 5973155865) (lf 5973155865)) (node (lf 8486466154191170060422) (lf 9372081019704308629600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129454227529) (lf 3391835)) (node (node (lf 15100813457) (lf 1080981565829988396) (lf 15100813457) (lf 15100813457)) (node (lf 8707854109071898083468) (lf 999880490666328078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584210991) (lf 95666437472263))) (node (node (node (lf 1630343) (lf 1144016568994218042) (lf 1630343) (lf 1630343)) (node (lf 792729753094504590) (lf 9298122885732774887482) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 999917878962077846) (lf 122056528560160) (lf 999917878962077846) (lf 999917878962077846)) (lf 9335178535360133824700)) (node (node (lf 10805715087) (lf 1144046255673950320) (lf 10805715087) (lf 10805715087)) (node (lf 8389107741) (lf 9298185947122674466894) (lf 8389107741) (lf 8389107741)) (node (lf 53332287299617) (lf 114362363281476) (lf 53332287299617) (lf 53332287299617)) (lf 3244337)) (node (node (lf 12550627475) (lf 1026943867054456860) (lf 12550627475) (lf 12550627475)) (node (lf 14564270279) (lf 1022405086275698708) (lf 14564270279) (lf 14564270279)) (lf 16175145161) (lf 3506533)) (node (node (lf 1026913085091496068) (lf 1144039658134208556) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297806) (lf 107761669537806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1974385) (lf 123154228576284))) (node (node (node (lf 1646761) (lf 981897977390645326) (lf 1646761) (lf 1646761)) (node (lf 16174686377) (lf 9298194943326812946490) (lf 16174686377) (lf 16174686377)) (node (lf 1558312547387064394) (lf 11006361636) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3416479)) (node (node (lf 10403111059) (lf 918829986595848220) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 9371954913417183887446) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 1818844) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162431)) (node (node (lf 33537319477261) (lf 963865983540641836) (lf 33537319477261) (lf 33537319477261)) (node (lf 14698520779) (lf 2056414) (lf 14698520779) (lf 14698520779)) (lf 2056429) (lf 3285391)) (node (node (lf 3825541159) (lf 8412634127599762243630) (lf 3825541159) (lf 3825541159)) (node (lf 114912858316945) (lf 6125057704176870785044) (lf 114912858316945) (lf 114912858316945)) (lf 974947) (lf 117656670355500)))) (node (node (node (node (lf 1335429) (lf 1008901983103090734) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 8855446057362144362542) (lf 11745452171) (lf 11745452171)) (node (lf 679955) (lf 7674728321559367811092) (lf 679955) (lf 679955)) (lf 8523800679)) (node (node (lf 80999653353768227677749252) (lf 1008926172224684122) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387141673934684180) (lf 8855419052257054507084) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1135030266232520908) (lf 127555160834096) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3211543)) (node (node (lf 14429642899) (lf 927853678659469340) (lf 14429642899) (lf 14429642899)) (node (lf 98530627489893313900199942) (lf 9371981937213971415130) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 57731273252903) (lf 3342673)) (node (node (lf 1318945) (lf 1080976068271767596) (lf 1318945) (lf 1318945)) (node (lf 121509793849485) (lf 96766418878476) (lf 121509793849485) (lf 121509793849485)) (lf 8389500973) (lf 3441021))) (node (node (node (lf 565253) (lf 1008908580038639674) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 7896134307331279798330) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788998) (lf 87971265249306) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056379)) (node (node (lf 1187857) (lf 1144037459580928096) (lf 1187857) (lf 1187857)) (node (lf 1126003273486385306) (lf 8043744299713359953998) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245099727) (lf 118759872987196) (lf 122610245099727) (lf 122610245099727)) (lf 3326245)) (node (node (lf 10805780629) (lf 1008923970718318620) (lf 10805780629) (lf 10805780629)) (node (lf 4899528773) (lf 9372081021903331885156) (lf 4899528773) (lf 4899528773)) (lf 132506789404901) (lf 3539291)) (node (node (lf 11208532131) (lf 1026940568519524396) (lf 11208532131) (lf 11208532131)) (node (lf 12322920481182758551622) (lf 87970459942926) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8523735087) (lf 95660598853637))) (node (node (node (lf 1253511) (lf 963882476215304199) (lf 1253511) (lf 1253511)) (node (lf 1071953480082833550) (lf 8855419042361449857082) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5973401673) (lf 114359947362336) (lf 5973401673) (lf 5973401673)) (lf 1720444884832075838)) (node (node (lf 11879456909) (lf 102258474057756) (lf 11879456909) (lf 11879456909)) (node (lf 69823216705583) (lf 9372026966613175435342) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556703776) (lf 14899773508) (lf 193520556703776) (lf 193520556703776)) (lf 3473717)) (node (node (lf 14698373275) (lf 1144037459110920220) (lf 14698373275) (lf 14698373275)) (node (lf 15638012101) (lf 936838889090973732) (lf 15638012101) (lf 15638012101)) (lf 893027) (lf 3424615)) (node (node (lf 10846892702916925472774) (lf 1144046255204073516) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 53331750412365) (lf 14899331086) (lf 53331750412365) (lf 53331750412365)) (lf 13577312605488510992432) (lf 125353386082332))) (node (node (node (lf 2885787659) (lf 1080977169192976462) (lf 2885787659) (lf 2885787659)) (node (lf 483379) (lf 9372080998813587701818) (lf 483379) (lf 483379)) (node (lf 122610379350227) (lf 114360215797796) (lf 122610379350227) (lf 122610379350227)) (lf 3383707)) (node (node (lf 14161240211) (lf 1008901980485435420) (lf 14161240211) (lf 14161240211)) (node (lf 8338874188302428700867) (lf 9371972927815693402198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1892579) (lf 3195205)) (node (node (lf 10478020867438799912972) (lf 1135002771930857516) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13893197963) (lf 5903624713299868942348) (lf 13893197963) (lf 13893197963)) (lf 2056431) (lf 3457393)) (node (node (lf 3825606697) (lf 8043708253324154880046) (lf 3825606697) (lf 3825606697)) (node (lf 123709085556937) (lf 990882087907393556) (lf 123709085556937) (lf 123709085556937)) (lf 811059) (lf 125353251864620)))) (node (node (node (node (lf 1597575) (lf 1144009971790233646) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 9298194936729743179822) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 999913476418306068) (lf 14430134419) (lf 14430134419)) (lf 16376463576)) (node (node (lf 918813498284261508) (lf 1135026961925505114) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11946737814) (lf 8486511192379956658252) (lf 11946737814) (lf 11946737814)) (node (lf 138553297944780) (lf 12616958008) (lf 138553297944780) (lf 138553297944780)) (lf 3195163)) (node (node (lf 2214797335) (lf 1026932871938015260) (lf 2214797335) (lf 2214797335)) (node (lf 127007486189767) (lf 8855464099248444571744) (lf 127007486189767) (lf 127007486189767)) (lf 131407277777063) (lf 3473749)) (node (node (lf 10625756950164750401552) (lf 981897974504865836) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 121510062301325) (lf 936825693676224524) (lf 121510062301325) (lf 121510062301325)) (lf 16175177933) (lf 3359103))) (node (node (node (lf 1613957) (lf 1026922978682372154) (lf 1613957) (lf 1613957)) (node (lf 34637770743823) (lf 8486430117691059191866) (lf 34637770743823) (lf 34637770743823)) (node (lf 122610110881991) (lf 114359544709146) (lf 122610110881991) (lf 122610110881991)) (lf 208915598884924)) (node (node (lf 5435957263) (lf 1080989263820882020) (lf 5435957263) (lf 5435957263)) (node (lf 4094124077) (lf 9298122896727891165262) (lf 4094124077) (lf 4094124077)) (node (lf 14967070927) (lf 1044957171957956668) (lf 14967070927) (lf 14967070927)) (lf 3375405)) (node (node (lf 32437539397651) (lf 1135024762163740700) (lf 32437539397651) (lf 32437539397651)) (node (lf 5436416069) (lf 9372081028500401651824) (lf 5436416069) (lf 5436416069)) (lf 132506789404841) (lf 3440993)) (node (node (lf 1351717) (lf 1144034160575987756) (lf 1351717) (lf 1351717)) (node (lf 122609573945543) (lf 7674593210272011567118) (lf 122609573945543) (lf 122609573945543)) (lf 16175194319) (lf 102258473926661))) (node (node (node (lf 1253509) (lf 1026932874152804428) (lf 1253509) (lf 1253509)) (node (lf 62125695688721) (lf 8486511182484352008250) (lf 62125695688721) (lf 62125695688721)) (node (lf 12691792317210438467608) (lf 7674638258362913259556) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114808542)) (node (node (lf 14027202705) (lf 119852807585820) (lf 14027202705) (lf 14027202705)) (node (lf 1540272) (lf 8486484176279750525014) (lf 1540272) (lf 1540272)) (node (lf 123710025212065) (lf 990910679236673616) (lf 123710025212065) (lf 123710025212065)) (lf 3277113)) (node (node (lf 18143888236565) (lf 1144039658134208540) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 936845487771353136) (lf 1663051) (lf 1663051)) (lf 909387) (lf 3228009)) (node (node (lf 15503532199) (lf 8043618181331607306286) (lf 15503532199) (lf 15503532199)) (node (lf 62127843434513) (lf 84672327663636) (lf 62127843434513) (lf 62127843434513)) (lf 132507057660081) (lf 138547391594524))) (node (node (node (lf 10403029131) (lf 1008923973201428566) (lf 10403029131) (lf 10403029131)) (node (lf 1466531) (lf 8412643151291691417676) (lf 1466531) (lf 1466531)) (node (lf 121510733373595) (lf 103365233573926) (lf 121510733373595) (lf 121510733373595)) (lf 3260681)) (node (node (lf 204821) (lf 1135002771930857500) (lf 204821) (lf 204821)) (node (lf 6778593349) (lf 9298239994716249522262) (lf 6778593349) (lf 6778593349)) (lf 57731139018789) (lf 3260743)) (node (node (lf 10805764239) (lf 981886979388424236) (lf 10805764239) (lf 10805764239)) (node (lf 44535388921869) (lf 999880490532110348) (lf 44535388921869) (lf 44535388921869)) (lf 1859755) (lf 3359091)) (node (node (lf 11879653543) (lf 8043744282121173909550) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353737) (lf 6936768486617095995412) (lf 132506252353737) (lf 132506252353737)) (lf 2007267) (lf 138547391594540)))) (node (node (node (node (lf 1335443) (lf 927843786880041018) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 7896125300132025040954) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973254165) (lf 14899380244) (lf 5973254165) (lf 5973254165)) (lf 1900760)) (node (node (lf 9961448974183116652550) (lf 1035951068523839584) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1531963) (lf 8486529206778466173004) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 14496235576) (lf 140202833862875) (lf 140202833862875)) (lf 3440925)) (node (node (lf 3825410069) (lf 963883575726948380) (lf 3825410069) (lf 3825410069)) (node (lf 127008023044291) (lf 9298194964217533874272) (lf 127008023044291) (lf 127008023044291)) (lf 1044962122311188646) (lf 3424599)) (node (node (lf 15100813465) (lf 981902372551442476) (lf 15100813465) (lf 15100813465)) (node (lf 8117504253868195217548) (lf 14765096972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999) (lf 3473791))) (node (node (node (lf 581639) (lf 1080966174210916410) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 8265105217603160948794) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609976533143) (lf 999889287967440928) (lf 122609976533143) (lf 122609976533143)) (lf 139104664395965)) (node (node (lf 3288604689) (lf 1080990363332509798) (lf 3288604689) (lf 3288604689)) (node (lf 68723570860077) (lf 8855446074954330406990) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114587351) (lf 14899970110) (lf 17114587351) (lf 17114587351)) (lf 3522861)) (node (node (lf 50031738724379) (lf 1035947767908483100) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047094345) (lf 936826794463068174) (lf 7047094345) (lf 7047094345)) (lf 132506789388489) (lf 3375461)) (node (node (lf 3020234789) (lf 1144037459110920236) (lf 3020234789) (lf 3020234789)) (node (lf 122609439662223) (lf 1044913185855307790) (lf 122609439662223) (lf 122609439662223)) (lf 16040911023) (lf 113254932381701))) (node (node (node (lf 1384593) (lf 1135019265209892940) (lf 1384593) (lf 1384593)) (node (lf 11879702697) (lf 8486529196882861523002) (lf 11879702697) (lf 11879702697)) (node (lf 15101272265) (lf 846766894060372004) (lf 15101272265) (lf 15101272265)) (lf 3195139)) (node (node (lf 10134659219) (lf 131948911886364) (lf 10134659219) (lf 10134659219)) (node (lf 12617908384) (lf 8412724221582542372950) (lf 12617908384) (lf 12617908384)) (node (lf 123709890961569) (lf 127557308317776) (lf 123709890961569) (lf 123709890961569)) (lf 3440955)) (node (node (lf 33537051025429) (lf 1135039055815114780) (lf 33537051025429) (lf 33537051025429)) (node (lf 6107521091) (lf 122059750137936) (lf 6107521091) (lf 6107521091)) (lf 614443) (lf 3359083)) (node (node (lf 15503581351) (lf 9297996778346138517550) (lf 15503581351) (lf 15503581351)) (node (lf 101553901350691461298454544) (lf 7969714097152671875092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8892402629997261095088) (lf 102263507337260))) (node (node (node (lf 11476787339) (lf 1080981567239487574) (lf 11476787339) (lf 11476787339)) (node (lf 3825623077) (lf 8043744298613848326220) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029675162) (lf 11811668016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301)) (node (node (lf 10000416900) (lf 963872580610506780) (lf 10000416900) (lf 10000416900)) (node (lf 125907840344261) (lf 8486511200076538052698) (lf 125907840344261) (lf 125907840344261)) (lf 128108474179749) (lf 3440973)) (node (node (lf 14966546583) (lf 1080966172666970156) (lf 14966546583) (lf 14966546583)) (node (lf 12249124497688531386436) (lf 6936669403027247153164) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584194661) (lf 3506547)) (node (node (lf 15637815465) (lf 8855401021365870575662) (lf 15637815465) (lf 15637815465)) (node (lf 8855378520966094717072) (lf 122055723253780) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056371) (lf 927837189810274350))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008901980485435397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 9298140893534214635566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 712787) (lf 999902481301864468) (lf 712787) (lf 712787)) (lf 2072821)) (node (node (lf 42333143965709) (lf 1144031961552699397) (lf 42333143965709) (lf 42333143965709)) (node (lf 4093943829) (lf 9371909871923351961676) (lf 4093943829) (lf 4093943829)) (node (lf 139103322218715) (lf 118759067680816) (lf 139103322218715) (lf 139103322218715)) (lf 3260687)) (node (node (lf 1252047977019793414) (lf 1080966172666970140) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1026932878649892996) (lf 9371972930014716657754) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9003056068993060733092) (lf 3440975)) (node (node (lf 122056529363086) (lf 981896874993221676) (lf 122056529363086) (lf 122056529363086)) (node (lf 114912724082885) (lf 87970325725196) (lf 114912724082885) (lf 114912724082885)) (lf 7315693645) (lf 3375485))) (node (node (node (lf 106501) (lf 981886982274367546) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 8855355991966666555450) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761367) (lf 990906277297782806) (lf 1761367) (lf 1761367)) (lf 2072827)) (node (node (lf 13892706443) (lf 1135030259721961479) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124557991190806554) (lf 9298239989218691383372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862863) (lf 990906279847919676) (lf 140202833862863) (lf 140202833862863)) (lf 3277089)) (node (node (lf 10268893333) (lf 1135020364117164060) (lf 10268893333) (lf 10268893333)) (node (lf 8486466157489772093574) (lf 8855473108646722584676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 62129454227497) (lf 3440987)) (node (node (lf 1335331) (lf 1135024762163740716) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 8559955861018387841038) (lf 1695823) (lf 1695823)) (lf 8523735143) (lf 131950321729543))) (node (node (node (lf 79791760605869320014184452) (lf 927853682350473292) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071953480082866342) (lf 9371909862027747311674) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 999917328870719638) (lf 10737877024) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089087)) (node (node (lf 11879456911) (lf 1144052852743716988) (lf 11879456911) (lf 11879456911)) (node (lf 68723570745373) (lf 9371972923417646891086) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556769360) (lf 999917877686108228) (lf 193520556769360) (lf 193520556769360)) (lf 3309873)) (node (node (lf 14698111123) (lf 1035951066443415580) (lf 14698111123) (lf 14698111123)) (node (lf 15638012103) (lf 122055723606036) (lf 15638012103) (lf 15638012103)) (lf 16175145129) (lf 3539301)) (node (node (lf 125355399856260) (lf 1080990361923141676) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092566125265038) (lf 108861181181966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856716849) (lf 123154362794012))) (node (node (node (lf 7379454317793767374980) (lf 1008919575154917454) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 9371981919621785370682) (lf 16174686353) (lf 16174686353)) (node (lf 1558312547387064346) (lf 7674728330355460833316) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3449251)) (node (node (lf 12013723795) (lf 927837185984806940) (lf 12013723795) (lf 12013723795)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 15571058792) (lf 827491) (lf 827491)) (lf 3309887)) (node (node (lf 33537050976269) (lf 981880382318559276) (lf 33537050976269) (lf 33537050976269)) (node (lf 13758980235) (lf 7674485122781442850828) (lf 13758980235) (lf 13758980235)) (lf 1941707) (lf 3375473)) (node (node (lf 3288670245) (lf 8486421103894734667822) (lf 3288670245) (lf 3288670245)) (node (lf 132505178595529) (lf 6936714443421567451156) (lf 132505178595529) (lf 132505178595529)) (lf 974931) (lf 119855693643820)))) (node (node (node (node (lf 1597573) (lf 1026916381478387758) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 9298167915131978907694) (lf 12550758563) (lf 12550758563)) (node (lf 6107619411) (lf 990899680093700116) (lf 6107619411) (lf 6107619411)) (lf 8523800663)) (node (node (lf 81000833945388945089052676) (lf 1026940570734198874) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12013854871) (lf 9298140910026889052236) (lf 12013854871) (lf 12013854871)) (node (lf 123160135155916) (lf 103358254252088) (lf 123160135155916) (lf 123160135155916)) (lf 3227927)) (node (node (lf 14429642899) (lf 963882476215304220) (lf 14429642899) (lf 14429642899)) (node (lf 98531217785703672605851654) (lf 9298239996915272777818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 108203214782563847118798918) (lf 3375445)) (node (node (lf 53328528777241) (lf 1135019264605519916) (lf 53328528777241) (lf 53328528777241)) (node (lf 121510062301381) (lf 990895281510252556) (lf 121510062301381) (lf 121510062301381)) (lf 7315497005) (lf 3473789))) (node (node (node (lf 1155205) (lf 1008908577555300359) (lf 1155205) (lf 1155205)) (node (lf 26941189349415) (lf 8043708259921224646714) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104419557713788950) (lf 96767358402586) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2072701)) (node (node (lf 1140973581) (lf 1144037459110920199) (lf 1140973581) (lf 1140973581)) (node (lf 9224218816401005428890) (lf 8412679181188222074958) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612375) (lf 122060556173372) (lf 140202699612375) (lf 140202699612375)) (lf 3162407)) (node (node (lf 14563877013) (lf 1026938369496236060) (lf 14563877013) (lf 14563877013)) (node (lf 5436416071) (lf 9298240003512342544486) (lf 5436416071) (lf 5436416071)) (lf 15638257893) (lf 3318163)) (node (node (lf 11476967587) (lf 1035947767908483116) (lf 11476967587) (lf 11476967587)) (node (lf 100949364581849158054887438) (lf 7674584203072756809742) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7449731119) (lf 95666437472284))) (node (node (node (lf 1384583) (lf 981896877879017548) (lf 1384583) (lf 1384583)) (node (lf 1071952929991475342) (lf 9298140900131284402234) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973401625) (lf 122060555943968) (lf 5973401625) (lf 5973401625)) (lf 14093884496544902529086)) (node (node (lf 14026940557) (lf 112155286667292) (lf 14026940557) (lf 14026940557)) (node (lf 174826577149998) (lf 9372081009808703979598) (lf 174826577149998) (lf 174826577149998)) (node (lf 1585320401054597152) (lf 127556503011396) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506485)) (node (node (lf 120409073868947) (lf 1035953265466703900) (lf 120409073868947) (lf 120409073868947)) (node (lf 14564335817) (lf 15235055652) (lf 14564335817) (lf 14564335817)) (lf 893003) (lf 3457383)) (node (node (lf 10847144907794660253702) (lf 1144052852273938476) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62127843434573) (lf 5903651739295679725588) (lf 62127843434573) (lf 62127843434573)) (lf 111225344864161882050265136) (lf 126452763508764))) (node (node (node (lf 5033271307) (lf 1144027563976278094) (lf 5033271307) (lf 5033271307)) (node (lf 417827) (lf 7896134317226884448332) (lf 417827) (lf 417827)) (node (lf 122610379350219) (lf 122060555976740) (lf 122610379350219) (lf 122610379350219)) (lf 3178761)) (node (node (lf 1220629) (lf 1026916379263352860) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 8855473100950141190230) (lf 1613893) (lf 1613893)) (lf 1859779) (lf 3227973)) (node (node (lf 10805797015) (lf 918836583665713196) (lf 10805797015) (lf 10805797015)) (node (lf 14698504387) (lf 6936642381429482881036) (lf 14698504387) (lf 14698504387)) (lf 1958091) (lf 3482023)) (node (node (lf 7046832169) (lf 8265069182209072152622) (lf 7046832169) (lf 7046832169)) (node (lf 132505178579145) (lf 999889287162134548) (lf 132505178579145) (lf 132505178579145)) (lf 679987) (lf 125353386082348)))) (node (node (node (node (lf 1204363) (lf 918836583665713157) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 9298239972726016966702) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 114359142055956) (lf 14698569923) (lf 14698569923)) (lf 1999080)) (node (node (lf 112159649513604) (lf 1144034161046044762) (lf 112159649513604) (lf 112159649513604)) (node (lf 1360022) (lf 8855446073854818779212) (lf 1360022) (lf 1360022)) (node (lf 138553499295948) (lf 507960) (lf 138553499295948) (lf 138553499295948)) (lf 3244315)) (node (node (lf 3825410071) (lf 1035940071326973980) (lf 3825410071) (lf 3825410071)) (node (lf 127008023060679) (lf 9298185957018279116896) (lf 127008023060679) (lf 127008023060679)) (lf 128108608413863) (lf 3490133)) (node (node (lf 1297089471455625232) (lf 1026933971449659436) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 130306155323533) (lf 9395748876) (lf 130306155323533) (lf 130306155323533)) (lf 16980484325) (lf 3383707))) (node (node (node (lf 122887) (lf 1035930177802911802) (lf 122887) (lf 122887)) (node (lf 34637770711055) (lf 9298086856935755857978) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610110881943) (lf 118757591285786) (lf 122610110881943) (lf 122610110881943)) (lf 1711436586065690684)) (node (node (lf 2214731789) (lf 1135032459349426276) (lf 2214731789) (lf 2214731789)) (node (lf 4094124061) (lf 9371909873022863589454) (lf 4094124061) (lf 4094124061)) (node (lf 17114587355) (lf 14899707964) (lf 17114587355) (lf 17114587355)) (lf 3440941)) (node (node (lf 50029725442067) (lf 1144031961552699420) (lf 50029725442067) (lf 50029725442067)) (node (lf 5973286981) (lf 1022398488668962828) (lf 5973286981) (lf 5973286981)) (lf 15638257865) (lf 3473761)) (node (node (lf 3020202019) (lf 1026943867054456876) (lf 3020202019) (lf 3020202019)) (node (lf 114912858267791) (lf 91268994875406) (lf 114912858267791) (lf 114912858267791)) (lf 16175194287) (lf 102263507337244))) (node (node (node (lf 1384581) (lf 1035940073407561804) (lf 1384581) (lf 1384581)) (node (lf 62125695672361) (lf 8855446063959214129210) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272279) (lf 96768029491236) (lf 15101272279) (lf 15101272279)) (lf 140204511707358)) (node (node (lf 7674638256168252850316) (lf 123151745122332) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1540256) (lf 8855419057754612645974) (lf 1540256) (lf 1540256)) (node (lf 123710025179345) (lf 122060556337232) (lf 123710025179345) (lf 123710025179345)) (lf 3309881)) (node (node (lf 18143888236557) (lf 1080990361923141660) (lf 18143888236557) (lf 18143888236557)) (node (lf 5302231115) (lf 16845865020) (lf 5302231115) (lf 5302231115)) (lf 909355) (lf 3260777)) (node (node (lf 11745419427) (lf 8264979110216524578862) (lf 11745419427) (lf 11745419427)) (node (lf 62128917192781) (lf 720657307998093332) (lf 62128917192781) (lf 62128917192781)) (lf 132506789224625) (lf 139646903238684))) (node (node (node (lf 11476770955) (lf 1026938371710943318) (lf 11476770955) (lf 11476770955)) (node (lf 1466515) (lf 8855365009061525962828) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 127554489745446) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 237589) (lf 1144009971319816220) (lf 237589) (lf 237589)) (node (lf 6778626117) (lf 9372026971011221946454) (lf 6778626117) (lf 6778626117)) (lf 13134568226422340206660) (lf 3342663)) (node (node (lf 14966595735) (lf 1008908577555300396) (lf 14966595735) (lf 14966595735)) (node (lf 42336231399437) (lf 81373255860236) (lf 42336231399437) (lf 42336231399437)) (lf 1663147) (lf 3391859)) (node (node (lf 15637749927) (lf 8265105211006091182126) (lf 15637749927) (lf 15637749927)) (node (lf 132506252353681) (lf 7674638249566820237332) (lf 132506252353681) (lf 132506252353681)) (lf 2007251) (lf 139646903238700)))) (node (node (node (node (lf 1597587) (lf 963872580610506757) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 8043699252721969889338) (lf 59926672416781) (lf 59926672416781)) (node (lf 186922882973764) (lf 96767089967126) (lf 186922882973764) (lf 186922882973764)) (lf 1024123)) (node (node (lf 9961593089371192508422) (lf 1080987064797626464) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 94905178124558541550665770) (lf 8855464088253328293964) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321435) (lf 1802296) (lf 15101321435) (lf 15101321435)) (lf 3490077)) (node (node (lf 5972893717) (lf 981897974504865820) (lf 5972893717) (lf 5972893717)) (node (lf 127008023109831) (lf 9371981940512506298464) (lf 127008023109831) (lf 127008023109831)) (lf 1071983720075411622) (lf 3473751)) (node (node (lf 1319057) (lf 1008923970718318636) (lf 1319057) (lf 1319057)) (node (lf 8707800064226900869260) (lf 14899314700) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211047) (lf 3506559))) (node (node (node (lf 1171591) (lf 1135009369605242938) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 8412679170193105797178) (lf 97318524477583) (lf 97318524477583)) (node (lf 999917878962176198) (lf 90170691190816) (lf 999917878962176198) (lf 999917878962176198)) (lf 1139548161054703836)) (node (node (lf 5436088337) (lf 1080990363466727526) (lf 5436088337) (lf 5436088337)) (node (lf 68723570860061) (lf 9298167932724164952142) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114587343) (lf 1818686) (lf 17114587343) (lf 17114587343)) (lf 3457327)) (node (node (lf 10404368996933625331722) (lf 1080983764853276700) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 7047159881) (lf 15234875406) (lf 7047159881) (lf 7047159881)) (lf 132506789388457) (lf 3391845)) (node (node (lf 6778363941) (lf 1035953265466703916) (lf 6778363941) (lf 6778363941)) (node (lf 8781650092566125297862) (lf 9529917454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718415) (lf 113258623778844))) (node (node (node (lf 1646737) (lf 1144026464464650316) (lf 1646737) (lf 1646737)) (node (lf 132503030849705) (lf 8855464078357723643962) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101272217) (lf 7231970443788607258660) (lf 15101272217) (lf 15101272217)) (lf 3227907)) (node (node (lf 10403094675) (lf 138546786959388) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 8486511197877514797142) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 14765719640) (lf 123709890896033) (lf 123709890896033)) (lf 3473723)) (node (node (lf 33537051025421) (lf 1144046255204073500) (lf 33537051025421) (lf 33537051025421)) (node (lf 99739700883462732043010058) (lf 13959454800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 109412288176133264657432618) (lf 3391851)) (node (node (lf 8486285992611741450374) (lf 9371783754641110941742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858317001) (lf 990879888884105236) (lf 114912858317001) (lf 114912858317001)) (lf 1085498367919390896) (lf 112159112134700))) (node (node (node (lf 11476885643) (lf 1135024762163740677) (lf 11476885643) (lf 11476885643)) (node (lf 3825623061) (lf 8265105227498765598796) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029609626) (lf 107763951239216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260685)) (node (node (lf 10201768068) (lf 981886979388424220) (lf 10201768068) (lf 10201768068)) (node (lf 918844288368394372) (lf 8855446081551400173658) (lf 918844288368394372) (lf 918844288368394372)) (lf 130307497435301) (lf 3457357)) (node (node (lf 14966546575) (lf 1135009369000722476) (lf 14966546575) (lf 14966546575)) (node (lf 12248998395249496195084) (lf 990876589812301836) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8389533805) (lf 3252619)) (node (node (lf 1400875) (lf 9298122879135705120814) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 9932570644) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1859795) (lf 963865986695086126))))))
set_option maxRecDepth 524288 in
private def p23616 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x367e1398d2e9a8f1e5433687871a8d36760998cfe9abf188c2c58d5e9b37082c2bc4d9986c615e26cbc0a90789347631187251a7a34743914d738f2e1c8a69ec62308d2119c2aa8d7282a318b40a883711a7a3652326c6210c993656316821102a20aba39cc31f19d51c9630f87950f3219b433287870e4a3652335c66b0e71342e3168d0a9b2b11a4318c54f0c61364e10881491add36461648d149b1f112c2174cff8c5a33fa31bc58d0c6d0ac631682b09b1b04440c246598c5a19626c5c62d029a35b26c4c11105310da61b683690045361e310860d0b4e192a289c4e90a25361627685bb063e147a6c1c4ed09e2077a6c0c3811a0a1bec2f5875d8cda1d742af472b8cd61caa6bfc58b1afb18843188d7b8f0e19b439187951a4935e63c587249aef0dc41b3c36f00450d8e1b38363004511d623a87249aeb0d6c67d4d4b9a961e6a6b9c5e70c9135c627784f1004535be3168273056135b620884b1090535ae30786489ad31e3c37fc76f0dfd359e2c183cf06ae022c1c04d658b9a358e3c4878b0ed1358667b87669abf1e5468ec66d1a3935762d08d5b8c42192a6acc4eb0c16165c28146378c6e355e3c38d538cda354a6aac0a90416092a6a9c7950c9135460d082da9a9f33d43ca4d4d8c06111a6a5c7810e991d7e3af855e9a930c2c289471f8e9e1dbc38f456d8ae215b41544d338c460814166813d0c9f34cc3274d478c4618d26a2c407085934ee2bf8d358c3e18c2691c4110962044422346498c42192268ec7870c61341623283811a031c8c3cb86fa99fb1c8c67ac7970f0d1afe3b786be99e70a6c02386d50ceb1d9433a46a384ee18140748292838b0b8c1914143806607cc0e241418f0a1a8a000c14300020502071c0b70325038607180e10c0903fe01880fe838b06b40e24cbf808a0ba41b08320997b16642ca8548984f0d842bc40f981be03e2598c3650af12c9e022834700cd024e01780928de71e0c3794b098c522c221f6c3ed00cd18e633687870c712c262e086528ccf06fc16086669593189c2cb860b0c81284e1a8806681bb037407e466785ee022c27384fb0e82199c45fc6b70dfa343c2ae83828e33016c23047038e02157c33587628db7101c225842c8c8b170c1e4463d828e052c01143ff882218ac67e848306de0c8a194c7970db1026e6798b091662255c04d81470296053453183ff0652191423984b50c56130c45f88bd0db618f450946db859a32fa31ec0a90b860f141e483430cd21b6c033819f04c20f940c4824b049a125c2ba828f05a618f430246db83a609741264669833604240c44645896a18ac45f88bd08f6105c0118cbd059a284c05485c30412075c127432992ae026c1ff862b0c422b242d586690c8a0ca41e586db08f61044577860f08961c0a36dc14d14c618842398489165e34043c387890cda19943ca87330c92131c30784491a5a2bba194c09b0c8a2b242d5814d14c604cc310832909122cbc15f8d010f0e19b436c87950c9217a469a432995920ffc0a68a630296051c31588bf117a11ec3018411082e008c1948cd1197a335c16683ab14262f2c0eb817b053119160a68a63026618ac31084711a461e543cc866d0cca1e1c36d8d01165e166c38c8d050c891c6615989c7040634ea334cac90b56130c55183f9079a0d5c38c817d08e2348c2588c270f2a1e74577866d0cd21cc438484c708560eb238ccaa3079a336a381c6491a3a131a23cc7970e6111d6332879887ff130c1b2836b08ea11e45518ac9079a335c1fcc3f900be0ffa04dc62b0c422c9c33687030e321e546918cf509060d541b2836b15462b242d583cd0c920ec4307809b15de350e088818a99eb348c310840508222bbc307844b0c9210bc2d585ad02022b2450980a903152c9e3108cf514c61e1c6808b2f0e1e1b2468289c7057609b45934d41879a0d5c1c04b2781ee0a340da81bf164e13ac2cb850905de109469fc4490c31341631087871a02181c5974d01857e18d267ac621138e34143ca866d0f0e340467a8b2e9a030b246804d3d8c06120a682c62b117e22f46918273056215dc107821119db33b42414cf3966234146798a629a7709b41524d0f8b1e343a69cc621059a16b4102864d1a67344c1514d059662255c699866d0f0e346c6828b2e9a37181c68d4d0989ce16246844d3781ee108268dc2730c5a0b243208569055133ce4ab8621027a33cc395866b0dc2346c13686211a6b0a9410189c69a671e543918621081211942338555027a1924531860f1a6309cc5778d2f82220a4a696c111088134ae22584c69a5313ac2804d278d1e1dfc3424d258c4216ac1ad86490bce1192691c621096212d45778ac90c1e16ac3244d21858206fc07b8be69a3f0d2c30a4d1d99ee1cc2321c6070c4e190a68dc2bb138d34663158411095a0dac2414d058c42341431a4d178b1a0b0c3194d158c5a09cc1544d138f3234463c586da9a1f022c1144d0d84da0a7a685c27304160aa2684c1bf09f5341e1e684c69a0b0b144ab4d038c421c8c392866d0cca1e1c3cc86310a961922680c62d029a33fe13982aa99fb0dac20884828ebf1e2c3af46578c52195a67dc6230812119267cc2e3068218241814cf78f2e1e5267ac58d0c6e0b1c4ab4cf38812119a678c4810c060aba677c48119db105c20c802299d713b42de81dd0a3d) (q (ReplayFast.packedGroup 6 0x198e33180068cbf197c003465d8cba001a327c2cd0b5a188409e82050c9d0a7e312829e854f189415342a18c4a0a82152c625054911a6311846888cb188c23244678c46119a235c62308d513e627384f889f7139c27d46678b1e199a174c04505d1331e2778e1a8c5318a46634def89da37ba70bc3e31c2d38362ca8e0c96c7189c5b14d778c4e35da328c6290ca138c60668092838b01140e24d558b863552717c5ab1ad535b63158d6c81f300c407c41df8086077a192c04506490c8e0228322864301141904327808a0c9a32ac6290ca9194e314865288ff18ac23f447d8c5611f2241c62b090511ee315847a890318ac2404097805e025a04ac02f01290bb627782ec81fb00c407e40ab807e02aa28fc4ed0a3d037601880dc813300bc04c40fb806203ea281c4eb0a05141e27585068a3b13b428e451b89da146a28cc4ed0a31070e01981c2839300cc0e441c78066071a180c03506010bfe01a82fe860b00d41824303806a0c0a183c035060d0aa631682a8855718b415542ad8c5a0ab268bc61f1a2d141627585048a1313ac28446418c4e190231fc6270c7d389e30f8e269c3f187c70f4deb8b2237aa6c1c0431b0533e601a8cf8843b087410c8b888cb7196c00342eb864a13bc17586049c5b15d4108820f0c0a38ae2098415004538a66258ca9098a32b21d9c5a70a210ba61d982e90645381627681dd1c09389e3118625149d3896304853b0c29388e2c481bf044938861398d889c3f188c3108b129b7716d427685311b752ca627384e9165134b6306860f15e1338e2528d2c98df338c63784f5199114063048d1f0a01387661781571719386e1a2834b05d9378622e8de096ff05540b08b7e9c33117c2714e178b6a0d841e24c45983205845cd4c3d8a8e185a5f0cc3d17c20a146224e0d8b6a0f8c2ef4dfd8b6a0fac2ef4db382120a4a5c1c5b50a8a0f9c2ec46e38dc61bac6fe46398c3e18e2024c04904c6382c131820b04e635bc149816f05b51d0e10286d9859a1b62024c74300922e0c6d94e0b85960b526d9c2cb1c151e266d9878897070ae416187dc8db316b430f8b828cdb19b436c40498092015c0068059001e01547064e1589ce1cf427c8e138a42185a708c5850c67187c3194e0f89da3812706c27305220a4c6c181df0a6216c42ec861d0a3210e423083e906411ae63b786b89c1700c40198e0998c230241428c949697056c5a54e078b6a0fa41e346358c3e18d2686c2051a1938162988dee9c0733d40e58251047138065f18b8702b630b26ffc1bf18c133d62988c298b62176a5f2c40f08cd2e0e319879599ea1e52384c76f0e112df64408b8302b630a2440c15502c22df231cc6390db11d0e44085311182148401a8deb116e2f942db87f504c62c2446381bf0b4e1834310858909ce13e439e87410e861e5c3c0876f0db21d2435b86cd0a22072c12381ff041620fc13682b51bfd2f96409805700922204298800d03be2f9429080351bd622dc273829104d609cc41f8625040a1fd42c482b509f21cf43a087430f2e1e043b786d90d6e1b346ffc2a504520a340ad87d49bfb1e846c34dfb84c60b6a6fcc2891bef1d0c3b786cc9beb1d043c086b69be315c42ef4881910200cc5a78be5806a37ac6f888b6914b03d46794881914a220446080351bd622dc0188049001e00cc02c87d501ee37c45f48be505ee0c8c42e85b51be70f8c2ec4df1837e1fd2663c5b30ca522964408049001a015c5f581de910300d46f588b700aa01642d885190bb237c41da83e307d20c7c42e88a51102118417b844b198d37c630b85b10a3217e4024800f00b20c8430e8439052537be2d8851a8e471c8c3cb8731098d2fc622b861497d716dc13185da97cb00c40198bf117d614345f24deb89d637aa3a6c74d0f021c1a6f6c273052137ae304853b0a0137a66be87e29bcf1dbc3a1450f8b4e143a339c77f0ce6011a354c70d032a1ba43544de583d233ca6f1c7410f021e32390c7210d171e0c3454de188be019a3bbc78b0eee17c26efc1951bb337643474ddd857226020ccc6a50331376e0908cf28cf703640824141828219ea3bcc7810ef217c2340c7830d0137663bf86a48e3f1844216871f0a1d37563c2867a9ba704c40688066852b0104021829496cb034c0334b638be6185c2a286191baa2d8c22b8dd296c711845b184d116c9375e33d87850d1937562f9861908be374e5b1862b0921374638784209b9f00fc12746ab8efe1aaa45dc8b91176019a6e6c17705b534ce2d6860f1a65372e133826500cd37262db824a8c6318c467d4dc784f609e41b14dc58dc61bac3964dc38c5216e4329447988f21c8a6e0c5650ac2194a38ec7810e3936fe06a80669b7b1bac371474f8ede1d3a6ddc31f0a311e563ca86d90c97188432585e9053d36e639984ca9b6f173412882469b6b103c2324db38f161cca6a4c4e91a9136c630685a70c9136be1058d6e9a7b0c2c28747258e4a34f26bbc5930c8135062c7808b1a8133c61f183c2855f18b467782af19e209e413d8d768d4f1a9c33ac675008d33be3168577041e084467746d38efe1b4a36bc72f0dad36b6207842e9b570424033466d8cda1ad26d4cd470c91369e2d086489b4b16dc2ef47618ec2157a328c5b30ca10d9e316860304f209ec1b384829b47105c01146658cca1e226d0c3cf0ba1) (ReplayFast.packedGroup 6 0x129c2c788ca894f3ccc24388eb1c82239425388f306b2102423287970e5211246f38e250c2a1e1447744a79c822394799848711d60d642048f3709ee23bc23287970e521cac22486ff0f3e0df41e788e70c2a14bc4788db111ee129c3bf44f7881213dc2908f350c293cde1ac84091e6d3ce66f387289e6339047984f378e7a35cc2324f3588921e5a68fc307069a347a799ce410c7e3cc62bd859711ca23bc17b88cb037e13ec3a287170c32112422b8e8311d109fe13f86769e5f07ec0e44f2d8a5e186a795c30b1c5e1e7438483ac9e531e4431d4f278b7e194a38fc30b0e3d3c966d888f09e4716842c083d70b953c86101829e9e3f080c4654f1d8e7e1da23b9c6bd0ee53c6e39785cc9e330ae43194f1781362c6a074c4010a620c9a073c0e701d23c5630986049d9b0c941908cbf1d991a2637b8688824f049c07d4f138b7a091a1d2c5610ade0e7a1cec3a50ace0e721c6c39b071a15e2354c0bf0d520f6a788c12d01f532f63458102984f009c05d8660878f136c2ef4323868e145c65e8c2706450f061e083c69e1f03542014ce98b9233a26b2c57f1ac93c3619986729a9b04446a68d889e1716f40ee851a9e13047c06c8f0788560412782c3b701553c0e3a786789e0303ac3024eff884e118277ec28f0c093bee03a80949df30b8c3bd852f06053bde034809f011e3bd66ea86829de709dc0114ee39dc61a12778c0db027e041434786968c9733dc194864a9ddf356c689829e9ddb0dac25a84829acb359469a4eeb8d1e0412774c41b0c0932ae2258caa9dcf378c27b4ee580e2027a771c68f02053b8671584408ef70d043bd4edf9a520bf43bd4edd806a00bc1cf4edb8c5a09cc3024ed9825e03fa0b6c08b02d909be13781b705193b5e2258ed581ee3b4e20384209da3032c04c4ecf8b76076c28f4ecd8b7615e2765c509036a343a764c0c301313b1e2d68d5a9d3703dc1454d8f8896101c6c780f71d353b160f586749d870b1c7244eb984e63ae43294ea18b0e3a82760c35907053afe07b84229d7b16b4506469b9ae61a6a75dc1dd05313ae62b882b09d6f11247374eb5836a0bbc2844eb380b603ea758c5bb063e1462757c1bf09f13ab615c87588adb0b242b68dc10c813aae30386189d5309d40ef4ea787960e7a74bc58b1d2d3a962c2858d13813a8e20484669d430bdc27d4e9f8cca18ca74ec7110f3139c62dd8e708ab315642324e9b88421c6e388871a9d33162c7254e978b1a26323bec5af0ef93a5610882ac9d270b1431a4e918cee1e1a353c6a70325363e2038d8e9d1f0b1415b8a688adb17e42b686529d1b0b1416089ca9d17016c2014e899c6e33f43b74e8784da0a92742c5c30af13a0e203841e9d0313ac3024e7f84060a9273ec7990cca34d273dc5851a6939e603b80929cef10243184ced86ca33b2738c31f077d340e2dc86568c6318c468184650f3239c273ac7330e62199467b8d350a961922739ccf708ca39c62aa86489cdf148430a4e6d9a9e18ca735c52f17c939a607b82c5084618cc733c7170f21399617183209cc738dc1e68d3d9a7a1e42720c48b1c81398620e8c1c9cbf35e42324e5d858a18ca72dc5970c1618fa216c44b080e10b469a86650e3514062a0850085fb166417e8d289cb3082c1274e578c0e2f941a986189b73112c3188db89cab10b438e87268d8f1b1c3384e539c9611a2728c1bf1c29393e07080fa8f03161c3c047978f2e1dba726c7991af21dba725ccfd0c6539262c686329c8f07c40f283b28c6335e433286309c8b19743414e43820a1a2c3304e418b3618fa71fc5670c7d38f6130825d00cd11e623c84ca9c7713dc71cc41f0e2e1d1271bc58b1a6938d62cd84890c7d38ce67e86349c3733f469a4db586d6121c23d4d818b36190269ec66b098d34362078d0586b21192676c48508f52f96303861691030d6c2324797883e1e2e38987268f0b148427b4783882211ea3c0c2f709ed0a9e10282a68eff16fc32b47078e0e1c74216477d84021d021e0c56f07811dee17183248eeb196c330476f86b233ea3b6c6231b011d963118d048e3f13a438f46378c3e18da318c61f0c611d8e3158cec8a0313ac28047618c2234f21ffc04507fd0ece27483b28eb7058c44047598c4a343233dc0390cf5143e274850e8eaf18845f247558c4636d2151c625054513de27384f6838300ac0e042f9805a0be2048c02701210236013808c811f009c047410580720412083c039020d040e01c8102813b00dc04e409f806e027a0e6c03b0399073e01d81ce861f00f41874311807a0c42186c03d0619144627485108e231e2c388473f8f161cfa33bc7970ced1d263cb8748800f1d94003467f8eca19fa39dc7650ead1a1e3b286868deb1d9437a465f8efe197a377c77f0ea91bae3bf86ee8d1f1dfc34746bd8dd61af238bc73b0e2d1c0639d87008d3f1cec34f47418ede1d82397c76f0ed91b2e3c086ca8e271e04389470d8f021d02374c6e90eb51be6374870c8def1ba437b46ed8e5e1d62373c72f0dcd1b1e39786c68d631cbc358465d8f0a1972372c7850dd91a563c28694840f1e0c103465b8f06196a359c7830dc91abe3c186ae8be31df42f846798ef617c233bc7750be1157e3b1855e86bf1be41af42078d66081a023c679008d19c633b80468cdf19c402346618cde011a003c661000d))) (q (ReplayFast.packedGroup 6 0x8f412185788447088c2a8822a9d8b00ac08c8039067e3b1238cc05f0e313d2620083fb1e8716541d1407d80fa08f40554efd86820ef47324a1381aa284a5b5c07101391d6e3ad8b6b02b22dba391c4090e453b6e08980d9020532f665e81929c770d2c1814da380e602aa6cac12d01fd037e06f80fc9b1702bc33a4d298282065265eccbd0d41345619486c89793028c1e24bc7854a15742354bc58f1610825dfc58705ee38ea5dbc40f08cd13be27584ef06052ece3d787b300cd2eae30082928dc70b3437187589753018c07f46c78d8e096a5a0c14b028e35c259fc4eb09da232e03180610a9118c61ad84688b670354200428f80720a3c5d5443b8ac215a4125428f80762edc5df828f01ba2ea430481430875154e171830288770a145d9428f80762edc01e8bc7168210ec21c834500820a3c30b851705d511de1b583c4887700ec5db803d178e2d0459f847708763bf223bcbc900762edc01e8bc708621dec5e2841d01ba2ea2218c5170c2910b60d681c287ef09cc14942dd8a1207ec69442af825e03e2154c0cd01aa0e7a0d1c5d50ba615e20a7c041007e062a087c10f11e60aa4218814f11ed05460a68127824e0b720a7cd9f11d2183c7a188f50c3e0aa43d787b3080e39dc475814f0566232c2c68e491e8a1e342a9877904d60b720a7cd9f11d2183c7a188f51cee23ac15487af0f6605440d182af029e34542bb820f1b4611ea0d1c1a31b3e23a43078f4311ea39d473b88eb055223b424b8d2b06ca0f2c1fb8e2f0c92239c2a5859d085a0efa1fbcf431e9223d21fac365090a11fa16ec14d05ba0ac2093c603024d0b762bb820f04221d8a0d1cd9f11d20aa408788f30f5e1ecc0d1845d08be372c16e85e10a8e019c0d282da85bb043c47982a91b3e23a40d1845d0f661ebc22f8dcb09c20b6a0d1c477094e23d43d787b30c620fdc1fa83e90b66239c30e81a30a4214c42eb82dd11e20acc2d4846d1b1618ca318c4e3034606942d985450c3916ce03385470c3910c62d9865885530aa447b863111d2043c479843111de232c76d8d9511e93b6e2c481bf1a2e1e3c3c38de719ee13e46d8852111e216c428c84350c3938962d885310bb134f669e8d34886313ac3048e2508623b6a7a4c7990cca3d22318c10f11e618c431488f68c6318c430786490f3219947a582b31e9a18d447a4f4d8c62183c32487990cca0b247a5c10f11e63d243cb88f49e9318d416188ca9e8f183c73b4e999d3234327a2ce6d0c911d862078e7c8c6318c447b84bf1b86239c2d488f08c6316ac47384b511d616743b0840f0c6223d47a1c10f11e6365616487978c0e35da3b0c60f0f2d178e6e585e18bc615842f04477894e23d42c688ca88db13a43b0442d861210b2154c10f0c5223ca087c2a91b2a23ac301810f11ee1ebc3d9846d0cae15c40a682b088db180c236847719de0ac2740ccfd1a2d36561548405021e23dc6ca88e71d0215fc73ecd3519fa22026cac10f1e4e23da391c72311012fc63bc872719f50aa608788f71e8623d45f888eb055223a420788cb1a2e1e1c6b9846702663ae2154c10f11ee12f41544bf197e2365473e82a89e87043c2b688f69d9f181c71a4e7d91da043c47b84b311ce0f4c4748d2b021e23dc73e8e818ada23d273ec7331c43199469d4d95821e23dc24e86549b171d243c34bf1821e23dc257814d090615bc32b44a18f1e1cbc2e5436787f2336a154c10f0caa23da093c48306e20d9a087c12711da0aa408788eb09360dac5f88603094110fe208843e97e30dac24d84a10f5e1ecc3d6c41708320534158820f0422008a293c20f1a2912860a68482821f049c47684a711ea15fc69a810f024e23b42d0878f0f0e1d3c67b8d6b11d21284478860d0a4e14845f844a18b42049c47684a711ea1e1c67b8d6b11d21eb43d987af082a0aa43c784a10e5e15fc18f8eb10a42172c1e58e711d9e0da23d6c10f0f5a10242d0878719ee35ac474878f0e9e1e3408786210c5a13a4306877904d6149c2918e8111dd0aa609388ed094e23d42bf88e71b160aa46be88ea8553180c25388f50f5e1ecc2088417083223a471787990cca18cc1598d950046083c1544d8b824e23b425388f50afe043c73e8db10f5b1eb447841998ce606623d8c5210b951eb62768eda8a4f0ecc0e58e208933362c0a685770561043e09388ed094e23d408785a10c920f662bf8e7c821f049c476860f021e23a2093c7b10f5a049c2f385e90c1a183c47888e909da126447a857f1a761e3c3c687870f22379c3658d730cd6232c7a1860911de06fc16184f909f60a3414485250a4e03d420e8cf307b2131a7a1c2730f5e1ecc3168edb1c5a104415888eb1d6f04cc233449984e61ebc3d9862d0c0e38b46c841278b4219243ce87990f3e1cbc332866b1a7623d430382c90c8215ec2cd88e507ae131c75b85ca821f181c47a860911de16142fb84570932110421f810f024e33e4730cccd1cc2338224cc4990946128447588f71afa239a7a0c5310c2d3cfe67b8db09e7b0d946b64ced893233b279dc4a711e93cde15a88ca894f181c2534f358a5a16c42ec4f338eba1ad2798c7410cf11e5e32988f6894f39044728f33090e23ac311840906b23cc432084a705de0bdc4778d2908ca14bc39588f109d20b24471826d0be2184447484f788ae1862253ce4111ca) (q (ReplayFast.packedGroup 6 0x419615e8e48a0c709b47488f18a0c340e43c6505f81a241760fa8268a0b7104408884b108813bce13a8ef2a0b30dac25a847ea0af33dc35a5055812e3f141088d6e95f7199c57d50539836337c20e8ccaa0a305347e34fd39876055460d4f498ef235e42ac4edd8b3609cc1b29031029a1224108820f08fe120425a841708323b747e945ed8c4a34442f64d9b81ee306a3bfc189030a01ec05545fb8b6e366a222ccad19461074604441580360c0a209c441088a17ec2ff8415082601147a444af895e1952259c4b30efd413e6288c1b02c22e7225ec4bd0ca91dde3ac8a0e8bdb17b43bb5013949235d45184f49a02615e276ec059006a00bc0298f491db941362ca83e30741412e0998ea2a0930f8c1b0839e860f0d241834b7b82ce2dea23cc4791d45411e2dc8518a08b0d2c18345c18b82195a821c72f0e6d195e25e8656a08300d40198508a07f13a42d4835b0e8140f603b809687eb05341fa4ff39fe60a927f0c4a91fc140ee2dd8518a073187c2038ff48bdb156c2f6829e85f313d417c50378c120b7281ac5f70c3540ce17b837ca06305346b74fe187c23f82817c5f90c3540b6290902b8b323e92814c3570e8118c609e8630a04f148478550258086011428f502386b20e02810c1331b5d19660a68658a03f06b40ef4d2980d602dc0ab8d28a03b00a401684228dd71c2c37582f8a0371664282465984e619627fac4e91fe940663088f3081c3038407e5017826640561b5849b08fd404e1068209004540461e7837c81af0dac6cb40a18142035a6d5c187030a02846d5500f8e26108a806c7170be1402e27485a90e814026208860487eb127c1fa5007894a363217dc02105f60b72802c42d04ea3622801c5c306d615e2800c1dd05213ffe09e8fe6978f35cc1948bc69ffb0de460947738ee617427fdc49f07e51a6e7f3869b02d51b9e37386929ff33c742e54ff781ba06127fac6110ef10e861b083a09fe717b43a04b318b2a2cc27f8c08b0b1e089a7f7cc05171e05846244fed8b1e1d027f5c167189111ae1ad846a9b43168c6d04659856215c432c4fe989d219da7f3c40906b211aa7f2c07701293f8e33b873c9fc30d846cb4fdf819a02627eec5a50b993f4616e8fd105fd1be602386f907b50d06281850706820b8c2cc82fe9fb71ba42944fd9808a0c740114f1383ba3c4a7ebc0411fab00fc0c44fd185ba01941a68fd09fa70a540114fd18386140a7e7c583044d3f360a6849f024d3f2e2548fc98152061a16ec50905ba070a2a9c5950b6a0d8470b83bf0972154c1cf4d978b86365a7e3c20b0561397e6b5840f1cbe1e627e2c075012d3f0e6328221172d3f0629085cc9f7f028c1e04fbd8a4209442f04fbb8b0a13e21b8c47d08fe10641b8802287e7105c1b7847a87db0fcc1f64fb98402388a7dbc58709ce06fc10082c10eba1ad46874db78b7a3c2c0ee85211b6d338e22b841119c5380e7018e0e864333ac7858347064133b62088cec9ca70d647294f3384a6080479982269dd70ad47754fb5858608041298d171f67388c3c9c6bd0f253c8613682b51e413bae1368203053e1b7c35c8e2304a20b523b6c1131dd50c8e0fb832289af0d643b640e989ae03a2716c62d1c590bae02282ea8ecb0d643b24ddf81b6377a7b5c0db1ed53db608a8f6c9e5716ac7954edf8b323b7a5b2c04116c9154605a85509e0f04647834ef7815e3bda77cc34d1df110de26b843686030d34180423d86d608f2236c5a908d93cd62c88f349c8f18347234e978afe3a5a752c57f1d4936d624d8db4876718341d9467b822619ea287c60d0a1d238e08788e2897301cc25c4da3825a03e203ec0c700f90a3e01b828e8aa70d042a940c38186368a277c34b09dd39961a08e6485d30d0c17441c5868207127d8c5c30152093a29ec53d05f93ebe09e84689f5b37141524fab8a763ea630486169f4f033c04c4fa58c12140a7d1c4bb088917762da85dd1f43159c1e24f9f8b860f0a7cec0cd1f013e6e2b8857707913dc606783951df503a61da843501d1284e0978f7101f50b9617282fe810307f4509407f810201fc2bc4f9981aa07f42eb82689f2f034c2014f9587763e4e06483fa9f2316d41b085950af12d960948b6486fb0d5c1be4f8f9ac617427c6c6071c813b8e2fb8618849b3b9406d8ee2848b09342b882449f1713a42cf875c9f1314bc7854f878f4219327c2c5310c393e0e2fc82929f0301d404947ad8c061eb27bfc57f1e311e0e25887829efb12dc32a4f7b87821dec7af8cbf0b760f127bccdd51ec53c061908f4d064903b60768f009eef01a4057808e9eb30b7c7ac4f75835207327b9c02d066a19d27b8c013001604bc1a780669a5334a40474f6f868a019a2a8c0710aa13dae01380bf022a00e47b54f6d82aa0652786cf0d0d0a3b927b5c6751ed31a440814f679dc62daa7b2c47109213d8e0ad8f5a86070d341814f61868e0c92065c0cb01293d7e171834105fd3d761a584609eb701ac0474f59865e0c326efc1151bbe04127abc11703e21b5e081829b0dae1a4a7aac56707913d4e03480af013d3d4629d85910bb53c3601e8f0c9e9f002400880669e9b16ec28d407780ee01e42bc4eeb81b23baa21bc34f025610dc230430189fa0c027a5c237013910b60f9842c8aa30eac04f44b98186024a121c4b90efd08f625a847a8457) (ReplayFast.packedGroup 6 0x1c3c2ea424994ca092452a81d11482112c532824914aa104c53381d11482183c73a84c7079615543c384728aab104c53381d11482183c6b98cf71c5e192451a85550b5a1d544ec80d71495104e2098a648b830f4c2bf8d3c8827074452086550c523df425f8a63149628d42bf876084930924533825f89561952124c1d11482183c1248e77149509264828249144a38dc3c687130b160744520840704be297417b8e6884bf0744520840701ee108422486090c31092624f848519c907462098a5d0c121704525890503a2092452a8d750e4e1c4c20480f70842112421182ef0826297427584a51bd6097c31380e11cc117061248ce314a9104e209824914aa29942c284bd14ce07446be8a4b19da2414512866712f5104e303824914aa17042bd859308251706720863f144a121c17b8905149603dc3b78409201e1c9a23ccd7501ee10245e2424988f229940e882490b8211242ee8a4b0f0628941ab83cd1a0e1cdc38483ad0612348a2eec5c1089207446ba84090e4e1c4c2eac42101ee24122e0c4791d56299223cc1d1049212f453384730f1a1e1c3898d7319ee192469285e71496416c48284491a6d11ce749890488830f2c12885de83a3074451a425f84be298a0e8c111097620dc41c81d11a9a362418c860304ee09d40118441014e062c0c481330c7a0634525847303422952239c44908f1074608884bb106e20e423981d11a5e180c13b8441088e112418c8023014e062c0c481330c7a063452581a108f22952239c839106e03440ef82751a5d034608884bb01520624068847303a615dc2208603052515de0988067068a0d3c1e04473897635346c48fb10632083477940d18152170c06980d120f9097e532857f04bd104e12f83138c0e13da12fca6314ca129412481a108ae138c1e58d350f1e1cbc2e8825105b509261248a630b42169453385c113b109262ce824913b216b432b8a668493170453385ab146a0924525825f01ad09266a1846304920ba600c801d02a5092612485c114ce16ac51a80a90976167441b883902220624239831304be0f142bb836d0496374c770425f8b82299c2d58a35107220dc0548249022212ec0c484730626350c70b8a250b3a0f2c1f582e900ce3404098824b0baa104a124cd430b82299c2d58a35015212ec70b8a250b3a097c2ee83cb1a02074c1244d018266170453385ab146a02a425d85550a9620dc41c82091f3625ec18c863d1496241404584691a02408a6a1c5c114ce16ac51a80a90976350a2eec25f01520f142ee857703ee0922239c4bb1f460f041a7813107d6019a04ec069013903b630280ed08e6054a853c6070c7d42466438bf9083a31fa45fc08b0b1e22fa7ddd0910d9d3ace79a8b329b8f005c75945fb8b2a3f1c3008dc70bf53b7668b82c3037e429c3c64e8584163a1273dcfbb1bc639ea6acc3590e81146e6ac842d0a3517ee31685fa87eb0fd476e42f986720be27f5c1611fd50bee2cc82faa00718ac8014b318c562cc2857c60f215d144e3068512a093165482440d7896a035a757c5891d5d37e62c48eaf037e37e2627c5950bb528564ff8a15061627c2622c587219515666228c4e8a9b10242ac86330a9a153c5f84f1f840a3c7a23dc49f06ca166c244847aa1af1c9c39687791b7a156c15250d587c60efa3bfc12b0efd434e15a89cea193018c86450d19a8226a2867c409080e2b6a866c5972081432e17b90ca8c8b02a432250cb879a0df2864c05b07f9431e39984c6a18b168c1e985caa1871b7415246638dda198a14fc205053d36862c08da0a183125c82c50bf87ae16042e850bd8b42172a85dc0b70d4d263e2c0898ea17316ac7f643d587aa0eb2814c58b205140f62ce903ca16f3ad468750b58c4a080c2c187409c9b39346ad42498b860922856c1a11f950fc61f890ac849302a412450b3863e111a6f9c5b50b2a37ca858c3d3098d38fe2c98bea88ff11f423f85f71c7d42be2d58d5aa15716b485550ad8b2a3692855c5ab13e142a61f885e0a14b0b04336c20104a63fc215dc2050576022c129829f0cda3f3a842c901210a294a23dc47b0c7d14b62d8852d0a310a2e07b82b70515004e00990a4a14f1b2c14450a5809a03ea851c05b04d1306607b8c18a143086c5ce509f8b4216ac55e509d81ee422223dc5f708f5426e2c490888ab31e343c387791ae6156284ccd4f1c5d425e06f80fd04f60aaa84ac62504063fb23c1c36509121e0a7f6c3571fd93f8e2738fe30f01424e1298bf8a00b182c284900505b9424638b84209ad71d5c23a8d6aa11f16846b5407f80fe054a7a4c6230c921e6c7a487988aa70f8c2a94ff38576080c2c18ff2a11b15f41298eaf1beb37d4711508b84da0a32844c1bf1d5e37de6fb828ca10f123c72d508592ee199c5104d1584da080c0df82a51a2a0a325f3c1bf05822f9a6d2c2631b49420e1668ec6a1033d7c6914eef859a16b41028eee9ba319dc6e8478b88421e2c232507f8152170c83ecd9720f715dc12550798c4213a42d38f30a0ef0ca439e5075841a093a839c5af06ae1d727e4c18d05b5376625a8fc88cbf02a40c441079bb2041a1afc65f06bd41c62d58648a0df1e343898420893309cc24c506d8f1a1c4c69b45138b4e144a36cc2bd0406163436c4e81957a26e47408d74a0d7386c6ba5069840a0a92833c2bf0c69)))) (q (q (ReplayFast.packedGroup 6 0x11826b1c3951f4d176e2e68d631cfd15ae2ed80430ad615d46e785db8c02176a6b8cddd21a629b22edcfc7029305140a48d708497398c2ed86011b060b6c148824b1f41176e2b585631b06176a808ceaf20ee3c827a7c0cd1e9e024a5a2cb45168705840ab8b429bbb0b0c6ee497b8b0a25ea5a5c1f703bd2d165a58b448beb17d430c4d838c0209941318d830521402675789bc9cc7398c2fa861699e704840c88cf29f4307dc6c14f5580be01742a4424b8ad615d41258baa9cc718047318290849705d41254e6389d613b42fa81f71c0f18641a9854899bf03dc3eb4cd3840242325e6c0f712c1299e2b485710bb5220605b811b02c2064a422c49119c921062bf8f44907b15fc6be483598a2337c2628cd8905303dc0df8bf2903b3214636821b1731206e2b08fa08eab124460c4731806200bc0198bf31712058461f465180aa014c018803300b21f5c69088ba8bff00bc0198c71214232222a3c74f0765062e05581828143067c05040ed8a8a151c033408798a205840ab8c1b01f230ea025c6070782136c31f85611ea90046043803f008a402400888310096062c076452d99ae2f2c1d58cd083170f841e0404b831620f440d8011106240240258045007e0144296881d14ce0f02296c3a7079e0ff466d418b810e40240088831007e011470380ed903a336c66983ab1799021e008883109c240247eb4011898601340288461201214b44208627002200fc02080870bee180c2ff865101da062a328d00919c914b68048045008214b441486510822111a328c4c3201d14b6731881b2012011401f84490a5a20741e0836107960f2426385bf0b761cc480888448a5b402402284490eaa131c1e9883d0ca221146be8585106a14b40e8860d1ced1d561ad804500821ccc6bc88810eaa101422388249cc74024022803f089240f41e08e63103940f622483cb218e199471b50119e7e0742807c051009a1182678c5b5008a00fc1b08cf0a013403c40e9009009a014425d84609e570d5c795500fa0120134028844908c212c44148d7508121c9c389842101ee1ee2804d00909522072804c4ab094a127c42288250baa20a2769c35b1cbd19161a2834f077d0fce6cb8ed30c890dc61f9863d06e11dd62988518881b0b1473f440b811605a607b8b76810f01040228446810b03dc6cd87910d3e05ac042808702d21e34389878f1bce162c17b897b1d4239a421281eb067e06ec205840d02461dd27f3c2f7181d3dbe13a86049de304647784d53808a3dba37dcd530df513ee3cd86cb0f3a1ae46f38589040609b415a81bf1d5e08941448d01051a13ec19c81ef11493e8e2c68d1c9f370d841f083c29e730b2c16b4f298c0636ca235c40f08d51dce2c085a504a61dcc7f84ed386860c926a4c6111a9118e6204877886db0db405383c88a9f094c6d043858c720a921bfc3850a9e0dfa767ce371bc63a82765cdc303bd39fe2bf86329ceb0af42c68f2884f304f473f420f84f2083c1584d498b523522739c5a11e890bb61b782ec9c97183c7a24e1b81ee0a326cdc58b1cb935a631590089a9b061403d81889a870f945e442a382660a8a69ec36121a91df6273877c9a5716148354d079a0e1e0203bc2a900ed17ce0ff8d6e80ef17d42f9839f00ee024a65fc05f197e0aa2692c2531ac90ffe82d8d23068a0ffa683cde31c6d340611480b90449338606080bb044d33360d082d6978b35cc73944759aea11d48384b8381162e72598c3591cbd299e26d8ce48efb16243be4a659e1627fa531c13d0e4919366a7864c94bb112c7694481890613542404a559c9635d2388c7110e6508f624b823c944b15f417b8a251c6d292e25d8e70948316843264a3587a634d43c48d2a944b35a480849d98a461e024bdc7811bc618ca482c44b190d20e613482da906f16dc598479586d6120a3c1c36509051d867f38cfd1c6d195e2fc90008bbb16b410282cd057e1e54833403b807a00ec28943198632111a2eac35b0ba911ee2d185a513e511ce3b78f391d410d9e1a283248493162c2f38e1b1a0907461b38a5504920744512847308f6292a239c36714aa11cc25485dd06b628d2239c24906ce29540e88a25091633920e8c37308e6292c1ac85dd03a2297417b82490c0e347c66641d186b2177412483730c4e074452084eb0b2e24144bd808b0cae195453346579cbe40f45cf45dd86ce29540e88a41095612a45338a350bab16ac72f454b8b42397a23fc36b0c8911ce124836714aa121c24f847f01be366c48244418e2a1bfc35c838507020bbc2ae8eca8827163c045876486cf17540e88a4106ce28d425f8a67082612d45258d0d08e60d6472f897b0e521ae42a58557081e16d412485930c0e190448282b301163fc422087648bab0744520824906ce28d423985931706130c482844b19c2118409780f7183911ce1b38a3503a2290453185d508e61cc22eac41314c60f5c0e88d2b14810d9e20981d114820d9c5258d0d1ae61cc42aa436783a229042098367096e299c717879f0cd615561e68d2a86cf104c1e681d114820e9c1b984c30896131c3988cf71c5e299c328836688e733dc8478f2714cd104e2098d73144a11cc53382490caa3b3c25f8a4b1aea28d2239c41319ee0924512859b03a229043078e2f0c92369c51a85ad14c60f8c6d289d888270744520844b080e) (q (ReplayFast.packedGroup 6 0xc40178033006a12141ce8c7120a62e741e584e1010e432c2e840918122002c0368d3b06ca1e1c67b878f0e5e002c036857f146a1684001802f006a36c40d58f0b1b6e14842b48ea70b9506ae07b87ce8123002c3178497146a01b469d878f0e5e15fc2d08003006600d404290c70c12141c29085cb07ae03dc3e2408581ee1eea036c003001618bc01a806d21e237ac0248595092e03dc86387ba80db000c005803521e237ac1f880f70f761f243d5803b85ee378a001c00b219a000c14e806d057a021401d806c810b002c31782cb081606fc110406d80060a74005862f00621eac15f806d1a76381416584b1180d01b6005862f006200d486c87f3009216543ef82f70596300a001c00b0c5e00c40178025006a085c3d587a3058a000c86c87f309e616140248e5d0ace16543c687df0e260bdc863808508462dc424b813302ae10142408bda8007085c86687dd0416002c51a8053005e00d402c85c50b4215fc0d58d3b00061f7c3c783650e5e01b41d1839f090a0f2c20085cb200613d4277406d8016085c69d878d0e2643340d587df000600c401a806d0a4213d42918c0f0bea1fc424283930fca3ac43f58c0d07a61f8a036c561001628d410b8d3b0f1a1c4c3c7872f0e9e43340d587df06ca000c2bf85a10b8a1f74105862f21de359485e8485072609443f5824714ba0f4c0e587e50fc60ecc2568e711181000e00590d90afe28d4866822d006200bc69d878f0f0e1cbc5bb8cf70b42188410385cd0ba20cf40f580bb0006024433e86ef1b6214a2001c1eb000601b403781c11f163f6c356420783ce02e412d86c50d861aac6ea81c1000602420d5ca3500161684310822d006200bc01a858b1a761e3c3978b7718222d241bb83790e82174403681ab040e079c05c86c104b5085e866800b006a00ec0df8221058639243c8869f042e06340b687c91bd61f4a205c031005e2dbc10d808b17ea098c3e9422184420b8645a904110b10886005862f006a37ac024859510a9085e6fd803b006200bc3e982170116127c5ba403b8076433210bc00b0c5e014c02c8373092e100c66e403b946a002c2d0858d0c4200c40178025006a2ddc6088b490442086c10b8c091cfe2fe43c782d10e9e1cbc3a08bff17c643b4170837703d2048405b84f506720be437886e50dda19bc01d852886431654024400b80161fd419088b7006200cc41487d48643002c30490f310ba1fd4018802f08161f52005c00b1dfe181c16486410b360c8487a90e910a90c860058607059219042cd8d77006200bc01a832105ee10e43f987ab21ee03dc6018b7102ca06845ed44398592181c320859b06420bdc019803520790c8601880330fbe34843dd400b864241dc41f8eab0fba015402c87b700160b0433385df10323e3423043218642439c3ea80f70fea1f54018802f00660b2c5f38b6f116e022c30490f310b90f1e088829686430f1c2e2800b8c0e3bfc02a800b0012003c02b80591d56185c2a48ceb2002416c3018439064211848568db502a50f1e3038eff18be0acc2a383c7116a1f4c13685890c2e03dc2909088878f317c2a382b300aa01642db82630b26429c75585df078e11822efc5b704c6164c2ef83cb1c7e148486a8eff146a3aac189844905b60634697811104d60a5c0e58737076622cc3e7858921391cde3a587510e7e19ac2648eaf1135151e3038a3500aa01643f986171d563d042db826321d6164c2908449078e118416d87f10bbe1fac0c683cb0222132414b87370396151a62fc60721f235dc3f98033006a181c3208d770b36216415a81bf05ee317a87cd0db1dfe181c6bb88b4a1ef1f7c2e28053006a01643f5840307ae331287ac7f51dfe1fb2879c033006a166428450f181ee1f4a877c02f006a1f7c3f9839d079642f2876c5a10b9943ae3fa8593214d43a63e48031005e102a6f1cd171bc63422873c2b31a1620fc15a87f49c0b28d43c38cf71b621fc470290e5a11e1f92702ce050fe5438e0458b88a1c328d42d085a71126381444850df8396383a86ec2511aa9436e01a88b71bd6230a86cc0350fda37ac3f950d58a6238fa869c5a110814336018803317e521de6cf8876a197086c3d550c7806200cc01a90c705ee31a460781bf01ee1eaa863c031005e1fb43e490a1811603dc5b94ffd85ee06fc6344cdd806200bc01a8b731ffa303a667c0391c852e8601780351742333c1bc8cdc918323043f881bf1cf5227639c889ca11b098c6aa507d8b563d12729c4e70ef12f662c58e52946b2c245ec48438afe28d2328ccdf0fae3bfc45c80310066015c0df86510cce217c5f68489112e345416488429a2b0b0409e8d1497b31f5c3fb80f700aa014c018802f001a00cc01a805700b220a45bb88bb011640dc2cc885e97a32dbc5ec815717a12fee0908bfaa0ef20cc77f883ea0e316142c687ec811b01a4057808d01394176273875d0d6a388a820c5992081416e0ee82969beb3abc15a8df4a0831824820503d837e31aa77fc60b21990a6602180410c060a6237bc2df008e1bdc77f830c9f8f031c82e4fa183ee0d1c28b85489eb7051413d8fc69b17009c01b8d8a9deb07d414b4cbd822a32f23c1c4970f061242731c1311b05377616f830c86670ccc33a4dcf8cde37545adc1571eb517d6203842289df2d6c27785f4811b3bd40464d83869e) (ReplayFast.packedGroup 6 0xcc62d828717fd00962e2800b0356436c00581ab0f5201bc0428201006200bc0128033037e388c35b870d1a123abc19c81c118ae2fcc5c482d118b61cc461f811d03e242ea0e0c03318c106ae3cb806f0b5a02141008eff00160b240d59077059a3c8413686df1dde1afc306823921be22ca0d5c62100de16b40428201059200bc01980350b1207040d581bf20ba2e241bb8c6a8383000c0068009010a188403785ad0402164c16482130c4e16240178033006a06fc82e8c57169e0d540d1839e835701bc10085ad1032388c166864b0d690216042800b0f2e1fd2042c00b010a1fd2043c26d1ddd02162c982b300de16b416487dd059a081413687591dde1b7c30686bf1c061fc2037c0030fb2000c00588131dfe203c018803310521eba005c00300161f6403781ab101d01be0188033037e2fcc00180f70f5d002e042806f0016168404382531aca14847da81c103d6223c7a3887683d700cc01a901a8383021c005857f0b42094c03780851a761e3c39785d1079600bc01a8365073e15a4818408780160f6400590e51b3e0216005857f010a021c02387dc810f021400187d8810b01bc005857f0b42000c01280850f4a1fe415e820320ca1e3c3c68de70d721cbc365826d010e095c12c81ab101e06fc75785250512229414641aba08201ba043c003006600d42e68e230a42406c407408580de002c2bf85a1006600d436c82531a2e3ed43c788330e5e16647e0850480df002c04385c50006014c018805700de1f7c1348085212501be00580871c6e1e3c39786b90afe16842e286210006014c01a805700de09a43d5820104a60b0c2e8822706ea0de45a8874080df002c0438e370f1e1ae4852800b00de1714001805300ae09a46a887ea81eb345c048c7932149021e00187fb0122021c3ec803b101d0246037800b0b8a000c04888090342000c029805710710246005857f008e0244037800b0afe1684018802f105a38dc3c7872f034203d4410840705b61edc12880f71cd217441bc8b7681eb068480381330ec2338c4134091801615fc07a406f801615fc00183d900de02443fd80f5808e2062048c00b00a601642e284c3080618bc001805500ae024424b80f51765024600583d900de014c02c85c50986100c3178091092e1edc07ac0f719b90246005857f008d01be0058003211e01bc6cf87fe80df002c847857f0b42367c4258e3707ae1e3c39785d104a61f92023c2b90e85003e2d88774801718bc0188033006a003c6f580490b2a011c42a800b10521eea023c0351bd600c402387ed1d9e0bdc60882851931011e01a8deb007643a2007c00f0f0e0ca43c686cb0f1e1ae46f38003102216b43d38621004a003402b806d10761fcc2c682010586024427381bf1d5e34247118741045234040f782f505e201bc6f681df0a1614ac3a986e9008e03d4146826f04e2196a048c2e1001e1e1c1948003102201b441d87f3007622d4043c003001a00cc01a80571bda077c304852f0a0d01b61668eac801f345c3f9400b8b2a1f7a001c003001628d4007806d1cee1f9a036c00f146a18343f8800b00da28d43078f8903ba41c43f28d851bd101b600187e6801f003c0018a3500da183c3068087111a21c40f58890810f28d4306860f0016345c3c38d731aea003c0438867113a21d2043c08710c207ac43540879fc2021a036c00b010e01b41b98003146a188404888930442102468b878d0f0e394c6b9826d1076412c6d74091801616341618e731469021e043800f001628d473b8f470c1a3a24428884b03d6215a043c003109e000c870800f111a002c51a8e370f0e33dc6d886491122183c32b84f710e1003e0078a350016000c323802f006a021c048904911263d1c73b887d0c1a1ce404d4091810e003c51a800b0986000c317848d03563d1c73b8e890122183442c8dbb10ad06ae00780031126098c2ff87e6810f002c26180030c5e014c02c8087091a07041fd81ab19b10706043800b0006219474488468357003c0058003079a213c6958220810f003c005800306e608842c2806d112641ac436406d801618bc190400f8016130c001862f00a600bc01a80590b8a003c200806d00a601642e284c3001e1004001800b1a761e44335857f0c5e00d4246808719ba0f5c661841d098d021e001800b109e41ac423400f946a002c69d878719ee423c3c7872f0afe168400780870a42172c1eb884b1b621ce442b40918016000c0484087801618bc2618003001e123451a8d3b0f0e33dc8478db1010e02464388e891095021e02980590986171420184bb1d62335c1eb8856801f28d40058d3b0f1e1cbc2bf85a10986000c317802f006a0d84054800f07961744128843b09220e8a007c0a906c2170c51a800b1a761e1c67b908f005e003c01a839f1b2e3e7c2b185650ad212ec7d88db110f60c8c785406d89220e72001c20700060dac0368a350b42002c2bf8d3b0f1e1cbc04880870f561eec3df83cf0381000e00180f70355081e07b800283d7115c32b8618835701b451a85a1001615fc69d878f0e5e0244043878719ee1d3c6f380030f561eec0e083cb079e1efc2e1849b077e0c240f585211e1636c40d541eb946a2e843c0850f0f9214bc3e741c18122002c51a806d1a761e3c397857f0b4200bc01985d1217a094429085ff103a136c30e408780aa))) (q (ReplayFast.packedGroup 6 0xff60018e3c87df000c71643d9800637821eac0031ba50efe0018cee875f000c6e5436980060da21b1c00306c50e9600187628727000c59340238006008a033c00300cd034600180d0833b067470c437b8c9a39fa1bbcb091d950dd6001834f1b7d0c8e08b81028643187c2a642398b4a08e2186c6230c710c0e06d8cbc85cf161c81942e18c5a3a1215ec2031be9028613080a0855b13c47b7428b86c2350a144c4b107fd0a1e1968ddc850708fc7e341e383c63dd2140c4b508fd09c62d0847a813b02bc04e426f84ba074c122425b8c4a3fca123c597200908e62c18f32846b183483c42338b460f52117c62121710896136828a81d30d44074422180060d4c0fe8dd284330b9c18141c7838e32845648219037e31940e481f905a908661608902838f32845648527038e31947e1821918fa3e7415582ad0bf215a4320421f8aba156c311840917e108763bd9048843734ec10bcd4f211d081e0018ef31b1107ae00186a31b31032e29a8c2880e701cc065409f804e373a002c6870dea027c002830c83830cd401680bf024219ba0b4c1030dce0b3a07ac111088501be3a683ac80b30a5c754829280af02a42e18e5880ab02dc5ad40538b0608041298224809304f4152401f8036007c0a9403581923c12019c119020900c61eb83cf146100be55b89a91a8224da006c00300ce07f430b400b8b2214ec7d240098b2a16c41f785330bb1000e02a800b000601240068031001200bc3fd400d806600d46e085048013012400680570006002c6e181df00a60022024c00b1b860124006803500ae0164037854880a7330411b8c768063002c6e1816900aa00c4017c00b01ea0124017403190ae148c42a40098006002402980f5015600c40198bb1174e0a145de41698092002c02a885901ea00be029802f006a016432a86530ac215bc1d283a309a6100202ac00b1b860154005800d006a01be6e0903680ab03d402a886b009221b4029805906e60ff402b854910d2148c5d0405580a6016402480f506e60ff4001802f0066015c02a8811079e09a440e87d880ab01542c7820103820d5c005804900de05a41e788c30c3e345c3c7900b1a0622f20b4c0530092000c02b826900b203d41b983fd001202ac017820704a605a410d81eb16cd081e2c7820100a60124001805704d216bc1ab805901ea0dcc1fe806f006200cc5aa8bf718aa2d4c143875f1fda1da43c785d10c66230a0e0c0530092000c02b826900b203d41b983fd043a07040f58055040e085a02ac04900de1fcc02a87f4843b002c024806f079e0f3446187f3113e0b0c251849d10fa3a64449421780a6016402480f506e60ff4005806f190612ac25b848c840f00cc119821b18c507ae0178b8b04662e520e0c0530092000c02b82690b5e0d5c02c80f506e60ff400480ab00de00c40178033006a2f0c5b38baf17462ee41d8837b04360a1c3828e9f0fe905a6024806f1186187c2d7805300b203d41b983fd0012000c0558033169a2ebc71b878f205208d463140558b02187c69a83cf0b0216bc1ab805300b2012407a837307fa002c00480030156003402b878f0f0e1c2439785d10b96148402a83af167a0c248399047045e077c5da4055879e1604119823116b241ca005c0f50092002c462886f00aa22b41e9806f0016231c2bf8003102a169469d878f0e5e05a42e841ab84a63ee202ac00b0092231407a886f03821e3c397806f118e15fc02a8053006200cc02b80590356081c0f5885f2082121445d88970fae337c2048e6909ea2fca0f5c00b000607ac40a42078016012446280f510de014c02c820710be0ff41e78cd8840f002c02488c5035601540298033006a015c02c90411176332c27a8c7083d705a46d041ab80de002c4638003102a16940d58d648383002c02488c500de231c20687d681eb002c0248f27118a06ac07a88ad0fee01bc00588c70afe000c40a85a51a2e3ed43c788b90e5e17442e683d70a4207ac42f41ab8016000c40a816984a61fda07ac06f00163c9c4638003102a0154029802f006a015c02c80f510be0f841b0839f0fee166416182011a2e3ecc45d40f58016012479388c500de002c4638003102a1fdc07a87d6809301bc005805500a600d402b80591bd601242ca8629118e1fdc45d803b10bd01be03786071dfe015c02c86291b86152430b4085837e438a037c00b0ca21fda012c58920b9002e005802500de05a404287f30356070416487dd059a08720e0c607006a1904651859b05ee1f7a0d5c1c1050206aa0e0c085040e1eaa042c06f004a02140058169040216240df81c1042d021602980250006015c1348031006602120b4c0530006015c1348eff006200cc45a87ed04a602160b48c568017002c04280250006014c019805704d2315a10ec7591b7a1e84520400b80160094461821d00dd02160058025118601bc042821d84a61fd2042c031010a05a65fc828518f10216012800300a6015c1344025801600c40178085004a08743ea821f043605a210fc21d0016081c3ea421d804a0214037800b005e070410e821b17260b240df9077059a2e5a10ec085004a07040378201005e00cc5c4821f042f00cc63082c91dfe01bc2d682070f921edc166864b0c0e3852103c033006203dc5f941c1805e00cc10e4025804a06ac018803305020a0c5f941ab8062) (q (ReplayFast.packedGroup 6 0x11ec3038f210652173c5528aa30966160c72890871539173e1f781c708f6173c7938aa88b9f1cfc1f781c71e4e1b8479086dd0d961c4c15a86070b9d1b8629190108c8f03dc70d8eb508490fbe0e3873f08f60fbc79083290c8e2a5c2c186e10c0e16ec728851b1525191e79083290c8e11ec3038a411b0e026c2dd851b153e11b62c48e5087df11ec68d8a41144d071e39f81c714e6214c23690af14fe1d341f78a208e9b071c539873f08da11ec54b85830c0e3c841948e51152639ac370cd87152911b668d8a9b14423c84370872b1efa35d454441c788f60fe439f8607038e3c84194846d14ee160c3a68a7b1ca229d472d8655096e123a3a6c47b148229da39bcd230c2e1cdc7af824688db1cfc23d83f9038e181c23686471482361c04d86171cd614848088a9e88db3c84370872b08f611b4554874d1efa2a323a6c47b0c622462236cf210dba1b2c3898329056a09b4303858308da394425e85cf9542165c48d80f71c3606d430c850908920bbc212446d87a6168c2c18f210dbe1cbc3a783290c0e185c72885210b9e094c3a68b0913c2370c23689e68e9b14845438aa108da14bc552451b8a5e146a0e3c47b038e1d3468d8a2714560f4c25e8a1d1cae370c19381d1061632ea3a6c47b215e290442d8a2707de2a0a0e3ca1b0592071a39fc73f0e97346c4b7473f84da1cfc15b88ce8e7f11ec4c6873f13061d2c52089908e972c244b1829f0dc21cac3a58f7d130d1d2e31888ce8e7f290479389908e4304ac02c465b80ca0184230459392de34144ba447b8b26196c3038eab0c2e30f423d805900821c8223dc3531b4a37ec069847b02620a5c02180ec8e6303dc68a430d827a0c3486145079a2235e409e8faf08ce157428347078b6a11da373c2b7010d01be38389c30c0e1b9c4bc806f138a1fbc75586170e42088472b82b30e6226b439b89a10c1e021c4b5873902120ff46a884608e730a5c82d81f70a911cde69181111f420a5a398c70713861fbc110806f138a1c844e085a105663aac22486e712f2236409e8d391ad625ac4d080d108f2265a390ce570c0e185c32d8c3d0e3e37ec16d805904ce0424006471f8336067c07647078dce18bc16587070c2e17e4148829302861c7a383c06f138a1c1c4df88d90a423cbc38f829703960ecc377874a8e3f23643738979057e037470447078c5e1b9c4bc806f138a1fbc38382cd12d6077478582970a6e14e4165810905a70ff4033819f05a51c1e46c86e712f201bc4e287070bba25aa383c8d90dce25e415f862f03ba3c2c14b8f2f0596037462e8c8f050a3002373c7ef0e0e270c38f878719ee1b9a38fc8d91d26270a373c06f0dce2712383c2c904411c163cd86f18e263b5a377c6651d2519461ac858107ae1944234406f8caa01bc0e58291052e17e430b86bf03fa3732037c6530b7e265c2ce8dc3137e18a44e0825f097a3df44db89a1135a0f4c1858d4906b601ba374c4cd0f1218ea373c7ef1b3e26847a38e2f135a265c362c4b502a109ee2918eae828b09ec0a282aa8443088416a46c38e5e1c52360c2f71c723a8235fc6291b86381c30b406380c63a2a35dc36d05b508260ee820888ab046422a87210065194626681572045152e1ac854a8bff168c1e985fe8c0b036c09f451f89d6182430243ef84e6181c1f78d908947346c307860d094604cc307860d029a367c56a89a31f462bc2251cded04e636bc10782b103be15a421681f703ea3e943288a671a62367c4fd89a31f6a2bc2127c12f1eb908262dd851f063602a4127820d0412128c011810b1d751ab62978fa8876f0d0c1db8f928d5725f47578a5e8443181c5f2861904420b5a32dc53117c9195e38780f71a7e1082328cd9f15cd111e051819f03110d0608886091a5e016414b860303ee07cc1a084468c9b07cc80f464b9b6619a405384a28c7b353425143eb87d62f22305cd271ea514d60ea85351bdd0db66d983ae863f16ec8128d85063e04440ed836d07fe111a052c11119d607742de8ebb063a128c052907486ff022c37f86b9216e0dfa2ffc4c72086172a244cd0d027a3eb2017c5970c1609b444589a9214e080c15a89370bfe2b6c2448a87005e1aec7f88d0f04a206d47d2850905b60d342a18639833e066c033402f935224dc2cb90a704da182c10182b501ee17fc56d8489150e022c2438ae50c4e092c34f87010e2e05ac0178133096a3bb420284170842140407082ff089239822ffc13d054a1b843958ea28bf7094c7ee45e38c4635622efc0971b8e02622e6c4e90c2215922c3c57f1cda423a2bbc53b0bb11416015802d0aee205c3da87db0a0a22fa2bbc02b005a00a4136828d0d9e1c5c212856b88923aaa2b2ced7080e4032282c02b005214122adc46d1a9638ba2a6c5a70e3d151e304853b215214f41d7845f0c3914ce30c85f90c3a068416d8db30102138a295c1cb0521149601580290572422a283c5ef0549141638986cb203a17bc14644f78c220c2c2d4835b081e1c1c1d64003800615aa0a4c003029103b600180ec89e7000c6a941278006049a1b8c00306e113c600185e289df000c2fd44ad800615da0a8c00302a1128e0018ef28937000c31e448d80063f62240c0031f9911fe0018daa87db000c1f6447b80062d92221c0030f59020600180808873000c5a0440b80063b821ffc0031c55) (ReplayFast.packedGroup 6 0x2241eb83d3122a243484d85210a463ac448b408985520054008826d0426028411082b301122454179d09b02db14845f24089802209b40508221056602240df8df71d4102260b687170cd6084c110831305920acc28282a9002a0ab405087cb1d56112476c8bff084a133c5f9841503d20bcc09080890d4d05b61548247002a004413683130142088415986cf0ee20a340df8be50a423c8c25e895481a3080c36686cf0d721a7c7f880d102d90ab67978be48553181c07b82a9071612c460e42a98c0e0c4c07b84c30426189c1544247802a0044189821301420884159847b0c0e091c0e382ad151a199c58242ad84420acc189821308f6004413680a10c0e005412380f7055a145454f42ad8c0e088415980110626084c23d80a1002a091c10186250cce3df42588b2b095e163c26183f915860f346a085ab06ae2d74381424784da080c48c8951037e11b4750847306521d1449f82a50e0204cc6228d191249005618984c30426181c31385971cb61404356848f08223aac30b82ad08b6150c7e88015048d0046189821301420884164847b0c0e004447c89070f72146c1b189028a3706fc75087450e1a1c043b58c4511f6090c5f2890b0a423c8a154c48f0c7e158c0708c1a802303dc18980110426028411082c908f6181c75586171db23cbc15486670116297c1eb841596ee3e9c60b42a99052288a008c2210592181c2cb85010d5a3aac30b845b00220aa2189c21304420b243038415062642144188362882b0c4c20a425b8116160c10183591ffe04f4394872d0dfe1ae46de83811fe2171c12d44158142084c11082b308f6181c20a87c70a360d8c489826d0406181c4a28d1f037e11b417b8329054a04cc5f28d191e5e0fe412b8c668a37244c303848f1272396c20489451a3e06fc17b86c118d2112428d44158426028411082b30c0e10542478e5b038e2bec54445159c26426a20ac21308f6181c39b43638b2e14043568eab0c2e116c154c543048d084e2cd82210592181c3138eab0c2e0444697845908b62eac14b827704ea010c0fb8363048e019c0ee85150a5e067c2bc82db0426105415444af8976181c75586170222116422d8297088e11e602181f700cd10ce1fe82da87173b6430c43419d6a386a123c067033e044416d83fd00b103461288fc8814302840378221059211ec3038eab0c2e0c4c2248ed90a42091c136834111ba235c1c588d51c6a12bc06888e10f023c74791438b8afa10242fa85a11e9217fc30688d11a5e044446d84bb0c0642ca1a0c60708f6088416480a100de0c4c75584491db2185c290824704da0acc1a087150e26379c39787350f02034471a81c7136226ac2be84bd136a0e2c85890bd0c1a26541e589af06c2292a1a0c0f70c0e11ec11082c9014201bc1898eab08923b6430b8521048e09b4159834101a238d40e384210bce0e2c25e89b487171164777896702221ce21a0c2f70849091e46680f7048e1084212840905ee25d471a896e848f03dc38a8de70f0225bc71a897508f225c425d8c1c81430884164847b0c0e13ac2cb8e5b014223344be80f7048e121c71a8d6901a225dc13a8eab0c2e12bc81b84490a42260417784250d863c8a123c2210592028446680f71cb625d41238313091e1024177838f0716108c3878d731aea25c425d8d971ce20d02050ce5b0b2e140411086070c4e189413685cf1c6a3aac30b844908b61ab42a18433055a40dc177838f0732028446a88db081213a420f870f0cee18342fac4bd11c1028615981c70fd2019c050811100b110ce30184330525071e1368409027a2f1c32b40d181a2071a2e7ce5b0b2e181c31385cf08220ab484090368b9f0c4c24745078a0e1e646d845bf99460c1c654457b880e40342fa451b9e5e187227bc3d7079a249212bc94912260f3c490422984da08a2110c6070c2e0b5430386410ac22b2423d81fd04ae1524812822084af0b5423d825707dd132e06c8f5687df017c0328268857b346c5354257959211ec30386171cae088402087388453071c16680d108f6181c7558617210e181c247863f0af608a45468a9f0e622462114c52104060ad41f781bf057a3854757909b1bf2095c12c83290e8e047415286bd053608a47bc86d087df3b6424783531516279448a813d0e7230640be8c3a8543160c72840d18e9611ec4c689890fc2181c755861708920d4c11085210566233c1508991059a258c1f78987099612d405480d10cd21182265c47b131a26242d0898307f20f4c66d84b1130a423c2ad879d13161cbc35685cb0afa01ba1f7c5a10fc204f46b58507130a1ccc06890b113050a866e18653131616fc4c183d31efa12f44c384f71309071e23d81c70f3234441f78f21131a1f843ce8de70c0e185c29082a100de15f427c82210c0e185c755835308f63c8413682b3053e258c39c80dd18160a1464b42a1838e1e6468883ef1e4209b467b86071592396c35682b3091e0a844678657080e04cc144898487df071c3cd871307de17bc68d8eab089234dc47c43ef87de1d2a259c18d09950fbe0e3879b0d961c4c3ce8de70c0e3aac30b8d1b089214847578a230b2e2b24159864711f1071e39f81c707de346c259851b1b8628aa28dc5bb0a36181c790832908da370c55044b387de071c2e7826d0965173e68d8f27145512ce1f781c70e7e))))) (q (q (q (ReplayFast.packedGroup 6 0xc142b1806f01c23f9a068c02f00fe09b4312804b01ee08841598607080e183c068806f0b2e396c3568487034a26bc27486770af61b241a041a58c1e09b410f848881a3012c312826d005e183c20384e70cee181c32b402f8c0e01fc720826d009603dc15e8011005e26a44c884070b02034403782f708461c545f28de70f09034620386071c8226443128e5b0d5a121c4e489b51fea1c9c7ff402f8c0e01fc720826d00960af411082b3040600bc114822f0b2e396c356848701a22a4455284e90c220c32068c26d0c4a03dc12d80d1161a386c2748611036a0692117c24b0c0e390407b862701c22a8412d8b07090e306a114c26d01ee0bca017c60700fe39040258011005e2bb43338a8683d7423c74e8a5c83a73b6423641a58a120bbc2bd408986fe1e746d3404b80fe0af4008822105920acc23d86070c4e069448588cd11fa101c0f581d109d208bc1358eab0c2e112422e852105d6153447d804b0a9208a40e982908097088416487b91cb6150c26883d90112012a117c60f080e18843038e4111f21de433b87270ede0a8447f8363120507ae11082c9034a242c00888fd0c1e101c31086071c8223e4466862709da1ab430c80e1055a240c82284e7037e05b417b8be918b209fc39e41a58c0e390415e80110c4a09b40d288e111a6233c203860f03d6236c3568be500de14847f141eb8c1e101c2748ff50cee1c9c39e876f11aa121c72d89d900dd069613686250c0e390415e801104420acc2c18203045e121c17f81a5121e2444203860f03d6245c7fa82350dba1e6c1ad82a52106243409990ad094d07ae356823b1229069600882bd0c0e3904312826d0b06080c117848705fe0694495840906b208d449886ad0c322f94189892e834b004415e86071c8218941368583040608bc24382ff080e0dbc0d287c3127a3fd436e8f211d560b3422e81ea834b0dbc00882bd0c0e3904312826d0b06080c117848705fe183c20385a106b2393411a82cd034a1f4425381a11d560b6c12e83d886df004415e86071c8218941368583040608bc24382ff0c1e101c2d086ad0c322f9411d85390f9a24ec1ec81a51c990bfe303891b126e433c4a1835905fe256c356861917ca2554189c4490a422efa17fc4e90b3e4062117c20304da18943038e41057a004411082b30c7e396c2b4822f123624dc4aa82f7080e139c684873d0e8e19dc35e86110356388c4ad8313094d08be72d8203057a160c13686250c0e3904008822105661684117892f121e139c0df8ea10e7a0ca43ae82a506ae0d64099891d20b224aa117c2bd0b42396c2c1826d0c0e390411082b3080e183c7558617047624543e6822f09d2253c29c83d9034a17b43cc8d5a834b069416682db04c2129a117c2030c4a1de433c86dd045e178c1528923202e24ea11dc26d0c4a0e2a0f5c41f094d01367558e570022118409581310c0e185c23d8b3f009a189c39c82db052e165c72d842d0476075c120850903d615e417f836f091d01fe7558e570022118409581310c0e185c23d8b3f00c21c6411082c90c4e0b6c351829704d208fc12087390cd2060c2cb8e5b08e201fa0b6c16d1d5d107e22f83fd1aa10aee16682ba86c7121c72d42bd857a1894008847b0c0e09b41b1841f099e27344d2806f0c1e101c35686571fd2271a280c4730be1133e15e82030c0e11ec1b1841f01ee09b4008822105663aac30b84491db20d4c0e384cf080e11b432b842116562c4419487151cb61ab42a18e35090e0a9437f8aa9164611840998d41026204ac02c8dd91599133e5748ad71cb638d42438a830e32022c04c8b7688db03dc1368625080e183c2368656883f0d8c15e826d0c4a004423d860712be24cc4a88eab0c2e101c30785970d5a1124290895709d219e42f8874f0e2e0ecc20f81cb05de0a4413a903686c70af41368625002211ec30384e7099e257c46e89330b1239442038362899f0af4136862500220884159847b0c0e03dc30b85212136273407b84e721362694203860f0cf217c46f387170f023b5c4c68f8d13710af60088221059211ec30382bd120e290c4be86170a42133c3568a5f0d56199c3a28a270e2e3e3476b8a56899f3aac224847b04420b240088a430c1e101c48380f70c4207442748dd1095f09ac30386170a423aac22484210e2a1d3c29583b28717139c1c54489827a0a946e2875688e71c5c76b446d969219da212ca2312de105607b81bf17d90e2e33b8e5086c7183c33b431384a23c4a154c20107ae1dca123c4c51869090e1eb84128453238c48388cd19a6240a109cc47193a131464d40c589fa3cba050c2030911022606280c705b500560208043052d004618984c30426028411082b308f6181c00880151a3e091c15682a904520f5c12183f9011206fc17b8c66811311ec18984c30426181c11082b30142004400a8247055a0aa4114824307f20f5c04485831a3e080c312892306ae168c5af8cc50abe107433590b08487347c136820304860d8c68c8133054a1b7c194872f08da25547098f2286c7160c261848f1ffa24ec4aa84090b4234145b085e30e5108a61548015055a091c008826d0142080c18984c304260884159847b0c0e24540df846d06520a94099836304863464114891a86c7130c1fc890d07a631b2044c2a9002a091c008826d0626084c05082210566) (q (ReplayFast.packedGroup 6 0xc3c58c460584060e121e4c5b5079117fe1a9834f0bc115ce59089b914ae1b6450644398ae610e46b645fd826605b22fdcdbd1f0d00fe01f8045078117d60ed80228be310243c545eb9b3e17aa2f6c015075d17ae00882ca8bb718f414945cf87d6159c6fe45c99af618d2037cec31c2201ba2e3c4f51c3516262c48a0e8077238448d803b12a916f63c686cb1c3516be0da8fa4801b00fc006459f8afe1d0a2cdc57f1f1e39fa2cbc189015209a22c9c01101c5038619780e081c7038c24b40c9819211920b0c16117f1001633d80050d21038e79e849080ab01540714589964a29643718b1c86f716841bd434182360d022bdc623207d0c3e2c2830e87d716d41f5456b8b0617ea2b1c57f218915862da8d3c8abf12dc32c409f816e027a2a6c1891fae03940114543a0de18ea0d9cecd03663c02295c0710c09149e5d68ef7170d050660d8141193d146e66d8ce91915145614b84790c2d14364de8253142114262e1907b1f3d141619e852889f33fe427c437999ae2e6c1bc8cc8884b35746b090ec808f252c2bf804682b314142128bdf02b22f4a212c50502c61092282cc051892055461844ff8c1e021a27ec57d0b0601ba023c94d11da252c023890089ef31445ce8157187513b615b8a58891302d40608bba8883110432a40bb817202ec642422f9c0208bc2448bd4899f136c1fc44af9612077a092c12509fe15e2253c0b1016e2da20b0c161171912867ce82da82830a1463840558282015223dc47b1919056e0ad815d172512260b08b8088f731cc2868c8088e3336464485c919cd11b67e98c5088cb0d3c20144418b8a2c24255865b0e3209a416d84ab0443194c2dc865b04410036063800c847708ec628443b8a72019a1c6c25b02bd08fe11f829684b739e41c641458a4e051412d442582ba30aa11dcb7f17a6055c5b942358afe29520afc23b046a057c5bd8bce883f2d1459d8b43166e055459c43cd92960ae448043c383f207221c5c3c307162f7a1e1cfef02ca058c5b9438b9fd62e121bfc5c504ae13dc1e9890c86d30da41e1423182361a9a046c215046202320c9c57f0b06263a08ac57f094239fa083c115020e064a1b7c0db1ead0d8e02181f500cd0d0608f8bfa8667010c03343138afe176a187cee71c210c362de9024860b0e4418042ff8236064a17bc03d06650bce067840285db2fac131843a85bb17f414942bd82623d7215dc68b1db50ab601c80c11c850a861d585510d120a1a13fc0bb0cc219cc340867d1ea60f34047425b9d2a008a11dc23502ca1d6a11cc02105b9057e0ae815f16d908d65be8bd0845f055c0aa8b7684532eec1d58c8084432c2432a817700b1087e2c682010c3e0d6c2d7821f0e821e3c68b421f8bd639f20e9c3490805071e0bd83fd048906c622e841e835f054c1768022834b103c72a8d7482db3a8c67e8e48824b06bc0e1412381b60cec22a411f823e048c0928bd681c30eac2a88689061d034619a86eb07b5022627e814280ff04c4230404d8c3e418a025ced71cce3a4a018c061214500be13680f71f76386a00ec4eb0a1240dc00e81b11dd100460178e570c0e1864584801108f6194c32a8561214e134438c846100c204c441c402f84420b241598607057a012c07b802f006201fc044804d130228ac2c18667011629842cb8e5b090e296c52e83d70881013611082c9057a012c0178031080e01fc044804d01a21bf43138607090e18fc2b18e5b01c205b42128f2f0c2d05b607b84871cb63fec18286270c0e18fc2b180e1181e06946b382f7214228cc7e2901481a3189c30384870c7e158c72d80e101ee1c3438980d1034a108485084491da23e9c27240d192de05b4511404d857a012c07b803103d6188403f8407005e088416490850d5a074402684af1fe901360178221059201fc15e804b01ee00c40f58a2112ee1adc852804d13ad022603f8031005e012c07b82bd04420b2404481eb01a2123c72d908481a30af403f802f009603dc11082c90566071c4ba8a1f0116034434e86b70dfa05ac8528d67026627548568a2e838f012c15e8031011201fc203802f04420b2415980d103421adc39385931aea1d5c68284650266286c2ae8fcb09520b6c4e8818504a2014c06e8fcf036a055c5f040d18062101c02580f70e2615ac210408980fe00c4203802f009603dc15e822105920acc4c08a2b14a2199c045862306b2298434d8e5b0d5a04cc24781d109d208e44ef90ad01a228e2018c03100ff3e3403f403184420b24017801112e6012c07b82bd056611ec50e8667011628fc27585971cb602240ff820113a600c451d848f08121a6c09990ad145a03461e7841280632874243900307f200c460b85df17310226017801104420b24523804b12e628743338a3f0d5a07443068e5b0b2e0af4159860701a228ec2438a3d07ae0222068c02f04420b24008804b12e6199c51f86ad03a20af42c18a4701ee10241ac84af046900be303804b005e03440e9861881a3181c11082b300220af4025807f005e03440e3826d043e199c15d86191cae08a42438e5b10f2107c4fc422990e6107c4fa421f8c0e08841598011009601fc72080d1038e189c53e84870c7e396c2b180e115020ab420a40d18c0e01fc720804b01ee004411082b301a226140d281c7133906963038e410c4e121c7fd863f1cb6) (ReplayFast.packedGroup 6 0x4be3048f2c824f09c4097812703170814055412f94b607f452c41279a722c92055c57f0cad028e00a905b03ba04240e3407588c600542dd864b00ce067c22380a3051603942a6849301f601d42ac4047818e118c0d780471a7202561bd8a58808f2c9411a8ac080170694008800b008e11244a58095125a25347a380ab096a24e204ac94b129a24b410d8948801700440058ae508922c9420389bd058e41b4724401b84a23554286400b80220e6c097823f024e1c6432d800b003608ec1278a13073a025200dc3f50735002e02381270922125c237859507ea159c20f900f09de165425a865b0e3218b410782db0386002c0d1839f069638ec230801b0256062a0d1c437034601f40c145678cb61c641278a13073d0fd638c8d9301250e6e00881271e71057e307860d15bd04be097823f024e004424881599db211b2097c12f02b20fd40238449096a196484f815f15c22c8433b89b882bf159c34e85e70c1e2b8c07b857f0a850566008812f008e12d411f81270d8213b438c84491db20b2c0ac815f0736024c1cc859700321a7481b85e70c1e13f428d8ae28b2f0f342b3456f947a17744fb45678f3219943cd87131cfe3b54571451b81ee150a097c23f024e04ba265ce1d188104be38c80958022125c236812f01f6005c04a84f686f706bc265860f06f628f416689f6899706bc42084a18b423af21b2ce7f1b362a5a063c0c7141908fe023817d047e0d941fb890086cb0d9411f894d125a183c099812704da03546fd88ec86cb08fc4a6892d12920d940a689391e8e0f0e008894a86cb08fc4968901129a00444a5908f0afe1e643328f18854f0afc73f423f847e011c0be83f6847f0a9c1578719024e004411f42a7808e00447b2423f9f020b2c1c541fd8afe392a063ca0f018e27da0b1c60f0b4235ac32486bd160103568418d13054d031e50889ef213234ea023c655008d02ae496894d0c1e2484717879b0e3a3514184800f0616251a02dc1631965011e0938fd70a36011c1a981fd00b6098c2988721075d016e023851b0156049c095805b03fa165c093818500f60622055c04706a61182023c0ab0a36049c7eb8365008e09941ba8144808f049c05583651b06146c09380d5030e011c1418dec808f02ac09380d5030e029c054851b030a042c1b280fb002238c436180c7008d0356055812706ca035411f83f686cb3f5c030836481ab02ac09380d5003e13c411fc7190cb605ec27983c081ab02ac06b87190cb6132a055c51b024e02ac7eb834f01aa16cc131877f075d031e3c1823a815702ac28d8127030e01f46b780111e7102ae28d807b0cd2004409380c70942185c30480ff08c212441e1834b073a156431f407b80f602aa063c1271fae00440a88f388157031c0bd823f0155146e09382da89e33f5c2ed43658256197c1b241af92922b840d78b22899713cc1e0903b02f601621b2c12b0c96016418d903a85db2b845918f1714ae2834308808685472c7c2ee8a0a834b069432a41279cc6049a110c1d51e9905162da803f047219142784127824e08841b284cb029e1c7c09885e1047213c416881450d920aaa11cc5670ade1762110c127033e04c4110817102de08e409885e105da0994279800f00b108860938011033e0d94098814f01da178436182d10f060f3465741af94ae2bfc6998a0c824f0884093835300fd049e0d784cb0022049c1b2803f035e1b1422482a305a2146c5918ae115fe2c844dc860f1a2e1e3438e8dad06df04041fb42a399fe06be0938365035e0acc16886c320fe146c591894915c2295c506860f0c9e0b34102908315fe1e643ca8d11054506be1b28127007e067c16a81af02e205bc77a84ac835f049c361801106ca00fc0cf865b0f0612b40ba83cd06dd049e0d78127099705bc1fb4127802206bc0b7812706ca04c407c83cd196a324c61184cb180d1b263018cc68d832c8c4a48ae116422af452b8e2f057b353c83341af86ca0044361878319c9049e008812702de0fdc1b282d1024e05c403f900f057a0d140d784910a362f2c66b86c119a106be0b786c3028e052c33381ae824f0b441b2814f00221b24093851b15fe3a0459046c986ca0b44361878308fa11c457f894914ae04f461c46c38bee185a360c3ab157912fe137806686df32c46188c9106de30820d2c449088212fc25b86291b8606921b2c17700fe0d4c1b246bd8afe39b228acb03027a296a1b2cf830c2d08e630983530a29072631585670ade0d947f241a595c22bfc55e8b1b0c220c2c0d24125839213ac3048599024a007611c801c848f091c61646ab879214c417542e586920b9234dc06b00e22da2333c27505250d361a68478852f0a5c1498479205d11de23b8795078216ec20b8f612069196632c869b0ccd1a8e2d68f448d3b427c324469b858a19621e6c3cd09db13b4344c2c5079919e65988a988b3f0afc2cf454f93762afc54c854f141d19de30786368ccf0b0c46b465993760b044a54047808e252232bc26d070900ee01d8960800b10ac00242a7859a0a9a15ac909056a237a0b1cc5102c6306a323ce8f12ba0ae4483464188962be215dc2bb0d41152e4dc89ab133e152c4c446018e22131a2bac5851e8905262ba860102920ac203cc4b9012e3e9c03c83c48c7f0de463789148c0b1634302463d94b20c3c5294627964a))) (q (ReplayFast.packedGroup 6 0x8946f28e1a80370f340058f7d0c6a1e1c6b98f272026002c1e68f7d0c6a1e1c6b98f2700362c245018d7513dd006e136878706521e34834813d15a2194c81c85b915f9002e008800b12962534496860f0f8e011c00d865911ae163404889391ce63a644a4891309de1a8c47640918016049c4a4894b008e196446b858d129a24b430781350121049e005894b0cb225342c3892c8037011c005894b129a24b430789010d1209b446b801b024e04d41908938826b12d477690c107c6154c2b085f70b2a389429d8ede824f1634005894d125a183c048d07d1241011e005892d008e053449c894b1e8e2532023c1330016252c480868904da181446b401b8016252c4a4857f00162534496894b0d12183c73989488017011c68d8091164a26f42c6812715ca011c00581351606103c72e878f0f0e379c6b98d75158204e42f9801b164626f46f985211d5e3eac58c413996062c944de858d1cba1e1c6b9840f1d6d006e1b08b25137a163472e878f0d720b1c00d8fcf1c46020c58c859909220e8c1778e68826b2c941638ec30f1e1ae40a688b1088604d40248b22826b18b41398daf1422147c0d58b18824f031c0238d1b008e0244572812716062a6c59289bd058e3a62093cd1b029a2c8c54d8b252182196456089bd1ace1bfc3c78e7e82132b8c580846b157d0346248904c81230244063c00b0091000e001820b106d0246008809081470a642214091801602445708ae301ee16842bf82c5133e3d145708ae31cfe1e3436585e902be0a3409781bf15b9024630780470cb202444508b21137216347a38f4515fe1b1484f40918016011c32c80c70146002c0238659018e1684307809106e6161c58084071376283c07b8e5f178a160c129820106b60d7435a870f0ece1744711842319c20342063c60f21a6101c454860f0c421b1434e879d0f361ae439780c720a209ac7298ff5162e2c74297902e818f26ec507854f00a615ac0d581b50a4240ac58b40a3808e36bc099865902c50246250860f0cb2152c0518b0115fe280c544809106c902ae0a6814f02a1028e6d48678808f004402340958c4a435a024c6190c3a00542fc85450e3e1aea023c0470092296c51e883114b202547a383cd0c6a29243c3862b19ee38bc51880a906d612d414080d71c2e0f9c11e84970bee180c20b83710d560bac0ec8f00812b012452d8a3d0c1e29644eb85ad079a355c31a4049808e002c0248ae3164a02543078a0f059a3b1c3cc8d11079a1dda026c5b704c63d42024c04915ca01340558b1e80930124023800b012b37ec00a871f0c39012602682a309d20122026c04700163e12024c5dd13ee183c0244047808e2b9452d804d163e2c8c13680a2809b011c572800b025e2c8c52d8b25057e39fc3c78de7163201342f380951e16148480440959632296c59282bf1cfe1e34365871304da02542e38ebe809b2c642738b25009309b402640478212031c0af804700922c8478b82bf0b4e36a457f84b50d8101260638047024e2c74571815f0b4219243ce8de700160f342c4826d026a2c5c3048e6f0c921e64688879d0e9e156c2888abf039612d47d88b0103fe012209ac27b1375049e0af85a1057a1922063c0c70213295c51e8a59211e1e64332840c818f031c5708b21057e183c45081c31f12082458a909f0ae9031e2d083cd018e2b8c45188a70c1e021c3248a0f1f122c5c27d89ba818f16842bf8743018e3c2c7c485211cfe3d143c7860f1bce2b74757899e818f392c4fb40a3964a40e43c682a6809b187c2038e9120cd011e1e6804d008e028c5708b2114ae3c5c055c26d20721e3474940a3802a002c0518ae3164a296458e862102be09b427480ab0c3640bc3048291162e072c20385231e060eca055cb1d164a14842ad8abf01520b2c334826f0156150416940ab9eaa15241c983510781028e0518ae514b62c7c13690611cfd028e2d080a2809b011c17685890afe031c5728a5b14222c7c10284e90c2202ac02681330a2a101403a40c785da1284051c15f108101d63c1847c808f005403a804720b63c2c67581090a6e14e41c9819f08fd011e0238ae115c62b9451e859f13ed011e1e6800b025e005402385210a6e14e40d28127018e283c4058a0912d228444038d3b074e16ec0d18d0709ce0c3c73d8f4709421e3c17881b913ae04e409a835f2169011e03a800b002a40bc81a82cb052236cc3c182d703aa11f40cf804700ce0c5481d4095835e16940c58139026a13fc45588af164a2c64313857f1cf6101c6b282f105ea03dc0f381bb04aa19742a1844f0cdd011e023809514b5011e0238515027a0dec5804047818e011c69c8b0280eb01d47858537014501d603a8ae30ade2b920d2c5731645068e27684fd024e275c5078a0912d2341c101838513c609ac1458db300cd049e2d2812714b234944bb412789fa049c59289bb0c1e0b341298424824f169427e84ed00de1d0c3c7850d1e3501d61e6800b026604bc00a8127074e070c0d285211e9a40ec0d181db03aa0c5418d80751606292427f8a0283872c8c52b84ff141906960d289d7035f283c5048a11080e15fc273860f009906962d2818b105e20ac52c8a530c7a15fc4bd840705ea045407b8e7b1aca150c0f38255089e1be20c5c18b09fe2c920d1cf4d2076076c18d849a824f031c3608133024d) (q (ReplayFast.packedGroup 6 0x1ae439781511402015c170842d0b322bb40df849118e105467da80530ad6025c57640fd802201f407e81af166903f603e815100220b2c1b0824b036206947ad805705c210b42cc84c303762cb424880fd082906ee0b5872b20422eda0d2c07d002205440d88063098612440d78a190c823b5c38a870f0e261ae46b98735034a06ac5db808302ae2cb4264859907960e820d8c011139e06be239816a82a3004403e8b13136a2b6c054c1b91a2d017e008807d0062017c0544135971e3e9c65340a980c6130c2498cb280bf01f4018801100be2be456d89a915ee2a1c2bf818301160f5c3c786ff2045018e16281d880bf0acc03e80310022101c02f80a913222aac2fe8062815304d405440638986124c5558063031a36e209acd0d04861cac0b58b348153273c74c899080bf101c5898a91089604d2018c24b00fa130c315836b096a004405582cb1ae201e40188a4715f226a413682030b1a0e1409990c10906416420c841701fa06ec1f9805e80f3004425a80ab059601e405483e302a102a62da8011096a0dac26190c101520f9c322870702e238a2054c4c3015105d61d782d4815300448608497047a037c0d8838a8063004425a80ab059601f426180310152170c14080d7008a0d0c02c828b0cd212fa02ccf971e1e0b62018c011096a02ac6b882cb00fa130c0d781d500be00c403283ef00b205bc16c4031898600c40cf819b02de01fc14b403189860b6401884611955017e25a81d5002a0dac31584830bee180c7948291052607f402f806507de0f7c16c8175095a11da0fec2eb08c2186c23c83e51f7d075600a85bb02c60514145863904d20b620d7c011096a02ac6b882cb035d071e304854105f906ee2dd8163204a0a2c1c685f700fe18e429c861a83731bc43c641598afa13e2031c063175211b2031c4c302b2018c17980ff047505660ac8834836301fc77140f39666101c30880f2835f12d42618497195d03ce536862504da1402063c2c515f101f6008801a80f316d425c8e1700f100fe01083248037002c00e84a9003600fc13385ce8037002c00d81e7003a12a40d08fd704e6364c07985331b660b6c6f683ef1db238c41418363209e01f41e0881b1ef632fc24a407d89b606ba012d03b1e9a0c6c2fa401d8016097c00e80c70035007600e807d0016009457c8a1903622b3c6ba872906b6103c4648623139e08043be8b2d0372151c55541b98b1e104c2bd83cb1d6506c659a8acf14320d6c3118d750e52273c2c182010efa15ec59686ad1665009600e807d001606c409c8af5156a0d6c4ff90ab0c46070c4d385830402094c0128aeb1aea1ca42bd86ad15e106c6005813900fa00748558ed3003a42ac03e89f1159626640ea860f081e397c5e283590d6a1d9c53c8053035615ac0da902d1589031e063800a832f3e2457641839a2e366c4c8401d8016007400d80c784e60a54079401d80fa006c00580c70272007455b810915ed0076231840f003a35d4395816b8f22345c72e857f13990076566857f1cba1e3c35c89f302d615fc162862d133606ac7348ac705de1664304801c82d727cc53d90a51335031e03e800b1e8e06e406340f19b36345c4c240c7818e04e455940c7858a27ac231857f081a1e3c35c872f1326031c7da80530ad62abc04bc1b5205901f600d800b01e201f40f3889501e501f60f38ad90272101c03e8b130c1e2aec2d58e1f13662c3c2c180f7140e08046c98273034222546d9829107ee0b6c07f842d050638c40fa83ed02d62ff45a38bef174a305413e83a91e6101f60d08495151e09cc6c980971366428406e80df03060ac403e82da81e3006c00581a101e2079c44c8adb04e626d468b878d0e26101c07b8421027203cc6f683f71b660b6c22481f501ba0fbc7a7853302d705f411740f18036002c07881e7032e05ac4fa887301e736bc1fb817d01e5065e0f3816b0272267468b878f0e5e2b5c7da856b15a614847d4416b9c5e1bbc3cc40f18016006c0f38aad132a07f44f68d170f0e33dc07883f1211e2ae2079c1b10a6503c6005801b03ce071c005801b03ce26542c68e5d0f221a7c0dd89ed03420a746c98daf012e04cc5c38b9702d60b3c07980f10d6605a43508b79032e05ec25341fd8016006c2d681e7132a1634556860f038e3d120f3c49f0155076616089ce83ab0b044cc41c795760b1c4ca41c38582269a063c63b0f1e1ae40638a01150e19b44d440c78b92031c537866d132506ee538808b132906e616285c8835f413c15784f6834b160c1298201044d006e008801a83472f34602419d973a32cc0b38c1a831705bc1494163862a14dc81d415f89360e920a2c539044100fe1f484a90342138c01f819d01da05120a8c5610aa6385c79a84b90439053e1868208824f0b1409341398342012416d845f08ba17b209ac58b0a35049e7198d74821315fc83540c78afe27ac6be89f4812b359c4d4401b8016068479c400b80163c9c00d8095001618a42b68949129615fc490855f20d624e204ac00b0c52004400d800b1292252c2bf89211efa0f3452a893880370044063801b0016024632a83f702fa3ae2023c6330f0e35cc09e846908ce15742f783848037002c1e68f7d0036296459080f7160204f41368ae3081e229c4518f27157e04241ad87290e4e02542f887090d9610a4226844f0466) (ReplayFast.packedGroup 6 0x18b46f683f704e610b406e851f10522baa02bc0310006022c00e84c300ae130402cc3f701ba1d5202bc0311d261e1c67b80850b5619242518031003a02140a684c3013616c4812805700b1026e018801d1d261e1c67b85ab0c9217a42f38db10f1a1b2c389878f0e5e379c16280f708423afc70d8e9b0892114422981e9025e0a6c36a873b0136158c4d28eaf15d10286129859a813713d429440859d261e1c67b8db1029a1e3c35c82c510c6264c558844301362acc70780571f5610b45379055010a2aba04dc62d04e636bc28f89eb03562aba04bc60f01ee014c0f5830b165d022e00e860f06de363a02cd031092e0efa001c031003a022c02c8af9018e2adc001812715b5000e0a689a91d861e3c37f8d41150e1cbc35c820f0986025c57b8003009237b432d81de812f26a42e0856302a211242908a01205e414202cc08b0062007402c8b33159e1844049c30b00a5022e018801d01162be40638ab71116142c749878f0dfe024c57b805721a22a1a049ce930f0e35cc3c686cb0f1e1cbc35c88871112168c2bf83d3022a17042e886e9067e07bc0c8818f0ce21bb42948d75144a2b6c54389a902a206fc5008e1b04d64142043c0871ae9022e03c88c90062273c03e8e0f00ae3eac216905515560214596407d959e007459a83d30c82180476b407980620166025801c80af16c42988009189e09cc1b640539dae1c6c36d40319e4e01f402b803100a633c400882cb1be61c7c16b405380a6130c316859519e216d41b08011029238342bc82670422024c06840538b2a0f8c67883610c5612d438385610aa6029c27586090a7a0bec29d81b302bd00c602b803100fa01e402c80110142014c4d28af515ae16346a380471b62290c04d81630b7618b4008807d134a0d84261827307ee05146d98491024a03742308415025e2ba2029c01100b200c402b80790142025c029808b148a04f42838d3915e2053c4ff408b9a7615fc6a3878f008e36c435c872f03a2053c04540538b422b640298d3b0f0e33dc0a78db115a9025e03e84c300f2004424880f707ee037460d4053933a2b644fa8d3b1f6a094c3c78ad31aca1ae42cc85210b5e014a02cc079006201f406a801100fa016474680970c1e2c3c4d880f10c6d025e008860f00c63a3404b80d58c1e035a04bca05161e26c42d68636811725cc4e98fb50ad6014c04b8a3e80f3004425a80ab0596017c65b4057806201f402b80d5002201e42618493014203f404582cb1965022e2da908d20aa022c4f08b8312c9022e82a808b130a2a142c68d1d19ca04cc27b817707ed022e2d680a10c420d6409a89a70402163c04584d7079604dc7db8aea826f16442bb4135849236a207ec4c30926267453e808b173a3f1476885df08d90356008807d0062015c03c80d50596130c249805f1965035682a804b0986124c3078b9d01aa035e2078bc50e1e3b5a06aca8f011626ca050c2c5038501e6008836b096a0fac26190c1028e3bec03c8b9f02ca059c6298f111839017e16082b7058a25fa02bc01100ae00c403e84c30926017c05080fd0596035c1628e7f0f1e1e1c3c886ff1ae619ac06a899d14fa0f5c045813481fb191c56b8af51506290c09e8bd881ab298c3288a1c8143017c02b807d0062018c32380d5161e272c5538a6904da028206ace9701aa392c078c5a7029e026a06ac60f1d261e1c7a38cf7140a420c526405f80ae00c402f80d51d1a269456b8af51506345c6af878f04921ae432485570b5a3fc486e89fc81ab01f40c980d501af064c2d08ad9134e2a141ac808b04860f5c1c085e70df503562d082c501e21e3c3c3872f1ae603546aa8251217e29f4810872481ab03c43c38cf71ae61e3c39786b90b42188406a898514fa2784424884d1b521c9410082531f6a15ac0298db10bca04dc09d87410b3606f40db850506ba198a06ac7910cd61e1c6b9878f0d721bfc328899d214a27d202fc05700fa00c402c8e8d00be2c3c5538d0d010f1bc4393405f9d2e3a4c3c78f471c961ae454689b10aae16b47f890dd14090166031807c80af00c400884b500fa130c8608133029a3f14165805900ae017c4d289fd15ea1b64521405f8326017c4d381c3150a0aa44ff405f858a03c43c786b900be09b43a183850406259202fc973143a19b44e940578c1e015c02f908f20ae021a02cc28101ae0d0c02c40878596035415b8087172225b404589e881ab28a44bf90a513b902a64fe806d1485018e382908e80bf29a450b826d01a9015e30782c51d26086c3c38cf7065219242ab85ad1d0e276a018c07d0986092c018801100ae2d8c02f8e0d1f22099c73c80d080bf018c02f8af915b626a454381830b1a0d64045878f1bce1bfc35c838107060f2c1778deb01522bb202fc06300fa017c4e78b131556163c045840f1a1a1d9439483cb1bce1bfc35c8ec105de37ac59680a9837e3abc7de822280bf06e40c140578022018c03e803100be015c0548af915b626a457b8d170f1e1e1c35c872f065205445008d0b148e09b413c40a981fa00440548063034605ac53589cd1cea04f43958bb6834729b44e7826d040604f41528dc5176d05ae2bf81b91cb903f600880a900c6130c07e8491212e068a07ec16b0e5636745db40a9962602a44da405786c20044031807d0496130c16580fd15f226a457b8d170f1e)))) (q (q (ReplayFast.packedGroup 6 0x10cc2688449098603f424a83731e7237b46c9810f050638c40c381330b5a04242bf80df0b36148419e86170c12043441e84090a4e1aa408d8542821b23547da893a821324fc0b688dc81fb120416540f781e2117422f83af05b502862d280a080af129402b40f1802203c2079c5210c3903c603184d30a65011e125804681cf092c11540e38496039a068c24b1e2901de2bf90bc80c7018c242800300ee250407184851286138c252892b0436012449f407781c63ce400184e300ee258425484a501a101de0248063000609cc16b8ded0566187430c82db050618247d08ea514aa18cc3c38d731d4633ec0998355056215a42b880771f360bbc4918de311a1038e25584e280af015c80340df8b420c4a06bc2df062103563248db10c1e24c2068c9350baa249a063c2c305722332054c2b911f9029e15c86568137055c77b4091870e0b92043c02d0ded01ee01b827e80c7138c24f8494809b046c0cc401b8986006a018c38f092d008e1238c36803f0e541fc4003810e000c01880230342013403180df199a3e74164904f090e007a031cff7045e11b42458fde809b008c001804d1999008e0318011004601ec0b8816f1b2a021c16880a70122000c213805f0135029e03d8f9d010d01ee0118d95010e0b44001801101c60252011c0030222000c04380311b1a3f5c6a681891a5e09d413b802300f5026e64a8bc1184a2e4c60480af00d219ec3488687050a3d2c630842d18e900c60088030812f079404940318006367c1658003022234bc2fc82dd1756129425882d702e600c42488095983630ec0ae8cb28127045c667408b81163212048cc0b172e059c650408b99022eec63f82a1185d021e0088003009a0b52042c5691be101f628b8b4a80f335b421c81c88047008c1ff831880df3354609841d198501b619e82ac803f007c08884f080af3f5c088805680b30d0408f805880af353402b40639b3e000a02ccc43023a04845ee405785d2102c086815280a714dc21d404d9b3e0b2a025c3430801011e066825a806304b4727402f8cea00763488322800700440188003005e011c00e8655161212dc4ff8ad90122291413682b7027a18c46e29068803b0b14018801d000600bc02386550c52194c25b8dc30b3a012c08486290caa0b1425b8dc30ca616740258b0913fa087c4d2404b95ae2b5422083d3022a148429186150c122b4a023cab5058a18a47be8ab3155a15fc0238091145900be0018031005e01e4048801d0caa12dc6e180871c4e293c585826d0b9900be001803100f23df455d8091146e09b415b813d176e1cb46de9069161227c2004c5950a6233d400486170bf20db2001c031003a130c001802f00960134522805300ae34b4373806f13fd015e52285311f56269c1658aeb14ca0b34775405380622ad443f8883003a2bd41e980531a5a2bc46d3879d0f361e7c3a786cb0cd6089426384cd1c8e114467940538b5609b415b805315ea0f4c4ff8a651f1214844d384fd15d606fc27c4053859a17ec14f404d809600bc0018031003a0b1474987870f2233dc194866b1b62014c036804d00ae27ec0248dfb089212ca02bce0f0a62003c7328fab059610b46518c61197213d40ee89f8809b00c400e802f1d26000c025878719ee013416280571b6216ac577857f07a61ba42cd818d04a20b2c16c4057806200740178e930f1a1b2c001804b00a614943c3832900da013402b8e930f0e33dc2d586490bd21e3436582c500b23e2470d89a5037e2ba202cce930f1e1cbc813856280af3a4c3c38cf70b5619242f487910cd60ca43c7872f058a02a4400857f07a6158c85886e90b36112419f8191031e07bc0978ddb0d8e3b744fc405380620074749878719ee01346d8882503a2014c5218f85001e14d41a286391e71014e40f88231d261e1c67b85ab0c9217a43c8866b0f1a1b2c3c7872f058a15fc1e9856321621ba42cd833f032207bc6ed8e9a809b3a4c3c383290f1e379c516806d13d6013474987871e7e2ac2026cf0b1f12264c2908eaf155d012e018801d000600bc025860f0c42015c042826d0dce016403180530aca28540268b2880df098c03e406380de007202cc031003a016404b801d0c1e02143738a1700c633aa02cc03100b1021600e860f00b229a4037809303a101be00780638612014a02cc0630039015e018801d000600bc025860f0c4228dc13686e713e2018c56582630b6e3d4456284e70ac900be018801d005e2be455b8003148e35c402b8af309d216a402c8af700de291c1368af9111635c416589a91d861e3436582d505ae386c1328639037e071c576407d80920b6c2ff807e80df2a1c6cd878f212a26a202cc5a904da0f4c08a85210a462bb4304840d0f1a1b2c3c786ff1c3606d428180950b322a1a02bc26d00ae2bdc7d58aed135238440df85bc80af00c455b840d0f1a1b2c3c7872f0d721bfc1368e1b012a2a1c4d48151037e065c500402f800635c4018801d005e015c02c8b3309d203ca02cce0f1f56050c59682cb1bfe273a02bc03100fa00be0018d71006200740178fab037201ba017c02f006200744218ed7139a1c4c3c68ec2805f000c0188a391ae2007402b8acd1f562b1c4cd81bf0896101c0174057800600c451c801d03723dfa001c031003a130c001808b00ae021426084c300b102164d388850886) (q (ReplayFast.packedGroup 6 0xbc00b8027008a18e2013cc8b02f232140758c1f02e630bc06d8bbb190204440138691064631e2017c34f06960d1404540278d0e1bd47a98551050e2e34642806918fd00766398245046e200a00bc017185e021c08d4017802e31040758c1f01b631e40f08c1f022e1b5a00bc017004e00741ca8c88803b00d400e8c85000a13146458c87086a196a00ec01d177600d4002800b0006109c0588ddf005d007625c8017804e0dcc0998c79171a005c62084cb0242015200bc0fb171a009c01a8c7903c22eec01b8c4101d6307c08b80db002e362c00e401781d6307c08b80af002e321419a833b18fe321c12683a71cca10d46454017802e31fc1c78c88802f005c067403797760a3c5c6802706e600d463c81e100ba0014090809b1a52027c1d383d1190a012c2ca80cb038a31fc19c8337191a321c0748c8a804f00d463c805d00ca001401e8bbb004e00dc1fd83b5191500de62081210266078402e8c85009e02646208b8d099600da017cc1f087a322a013c03d17760a3c02e80eb183e036c01380991719009e63c80eb183e045c02e8005006a07840328027015e00bc64283fb074e3d7c7a98c7f0d0a005c0678672805f02bc0138c7901d6307c08b803503c200bc027c335021100f663c81e1007a31040758c1f022e036c36b403d806a00141db8c851d922e340f08c8b0302307c03d8f6a806b320401a80f9185e013c6208c7901d6307c06d80610d221a1c01e8b8d191201cc6b18bbb0aa2321201ec0f9185e009c63c8c81009e31040758c1f01b601843488117006a01740328005007a02ec05783fb17760eec645403d807a078402e8065000a0bdc33a8c8d06620cb41978c8718fe3214822853f080501860758323183d013e07c8c81007a31e40f0812100d62e3470e8027016e013c642832f0d4d013e032804f00ba01840f08c79190200d407c8c2f00d62e3470e8079177600147ca8c8a80f302dc0138121000a041c64283fb00f20e9c7868c8c820f0cbc01b4079800a03b4201406b9912041c07c805d009e00146b18079190a002c262806a820f00d4002848e81f3047401a8c8100ba3bec07c8087188103e65c68c1f000a02dc07c8c1f0006041a08ec0eb02373f246204035806a322207cc427085601ae32d8c86806b320401e8c7903c201ac5c68027006a31040758c1f022e03e464280bb065e19d40438691185e036c19140f998f200d462080eb183e045c0358b8d004e32041c78c7f010e30bc06d80f9015e03ec5dd40f9865a00f40f080050cea1a447838105190e109c32d408782e6322a01ac06b171a009c1b98c81007a31e40f08061024202dc01a8c85071e31fc196809f185e03e45fc8161046100d6640803d065e027c6138c2f0d02021c7a980351775021e01a822880d70dcc640803d18f207841ca8399190a31fc19a802d0236310409080bf00d6021c3308c57074e08a435781fb03e6030c639847b045a073a08dcc8118f203ac60f81170222021c07d8488822308a407dc179191501ae64082df005a0cd401e8c7903c2018402e8065024202fc0e086610dca1abc17c8c8d08f231cc0d48087074e08a4061822d00d5021e01e8335005a078433086f300c201940028f590df2021c482406b83c2073201ac17f1915005e0758c1f002e036c06c8c2f1b462fe200bc0eb183e018403280d308f231cc0fd8c570352009c08b803902061a4c34686b103c60a141168bf91b4603ec617801700d631f432e823705be2eec01a8c80821f164c32d40fd8bd601fa075c177191501061a88478800b0014644401383e20bda002c005021e321a002c005183e010422480eb01e1001608080fd1912001464284d309b63f5407840058222001407e8c89002603c208ac2bb032900160028c8702233224087c4d1191500165fc80fd188202fc1e58c890986112419d84e3021e30bc0bf80f11776011464082290009043e2248bf9017e3db40aa86a11bbe1a04213842b21223204086cefd1cca2eec24483a71dc904267af8c7e81fb3224075c4d51915033e19c8c8c80f70cec1978335190e320463f83bd086a3992034c0cf07220262031c06309c900de0348037016e009c03d8198818f124441a405f80be031a053c4570881011e0238fde80eb40bc28f40579b3e002a012d03b008a0092024c0fd0013238c15c800911d6029c47b8f4711d2172431a88e70f0e12ec67b831f1e4900260048f3711c5002603a88f3021233dc05388f700ae1ecc00888f500923eac477858501d623a47258e2f0b4e239c4788f41001217dc11e40eb88b217ac22d817480eb04243a48cf7014e23dc02b908f11d2104469184b102220c24008866700ea34bc1e380eb0296072c246851311e104263c3863501fb004447a40a79efa18a402b88ed11d623cc25e88e908963c9c47383d30e45015e79d80fd11d2015c4758ced11ca162c08488e3051204cc78f80a680af03f402b88e8821303f447484a50f6606840888d23030a353418e849b03b6081a07ec0fd04be23da07ecf3b11c6183c09c88f30afe168415c8f4480af0684231810f08ae015a063c0c7056903de26880f0803716d41e2400d81ee03c422f845d08ae1344317865505b6006c16b82b3001a061c09980fd021223840b68942801b003414185f90521042616b82b301ee03c422e845f05b6094431784570036) (ReplayFast.packedGroup 6 0x940138427003e127422083f91242125c015401f804a009c00f8928804f12c448e40259d12247a011c37306fe0f3c011892909560f3c01186551251008e1e78023003e24741b9837f08ae187429086191a0e18244914023879e00860088926803f085c71b40198932079c00c800a803b011c1dc801e80370074499801b0c5224da00ec011126a15fc00d893711fa007402482051efe1e3c7938f7d1b862474495857b1261007658489368037004449a801b1266007402482631c15007647e86d911a5006e00d80111269006e00d804911fa15fc05487428037006c49688fd002224d42bf8f7f0f1e1cbc6a8825104c20974876803501e5006e00c87990cca004469d89348033290400c8049059a23f446982531b26168426180d5002237b41fb8935021610b46b28fb50586148449780a1205600941bf40198b4203540a78f0b123a148429783d3125e05640df88d2802f137c028400f8b021d946d0808d0bc5003600684db09c2306c1188c50801b130c2388c1709ba0134626400187ee37b4139862d0002003400782db03ea011430e8ee31f3200f42eb851f03ba232a007c0d30252010430e834f09c203f2006c0011bda342c16a8f9903ea009a000c001033e0fdc000800d02de36ba006cded07ee0034000812920be0b54007806503ee18742f581a108c1003e1fb8001025237b4139818b0562083c2b881df0096005c30e400d87ee0004139816f05620aac168808480030fdc6f6801105b610b40fa80550002187430b8609001a37ec13382390bda00d4279834b001e077c00c820f029a05ec718817d0922006c2968c6f1e860de453a400d8002185c30482d70c3a17ac22483f71bda0b6c0fa82b3085a0404008801d006a098401084d1001a1954001804911be254c4ae8961126a06ac203860f0d6e1c74217402181ba050200ec2d7000218742f58ded05b607d41fb80110e3209a46d7817d01562112000c0551bda0b6c0fa82d707ee09cc31680010bd60d4c06880e3006e028c00e852f03be008420d401d85ae0b6c02a800106a600dc3168003009209cc0688ded03ea3d3c01686130086148412882b3085a004435f801d0432008c006839d0076037c4a888dd1ffa2462011c8df12a6334c4ae400185b637b402a804305060fdc06e81f5002209cc3168ee300c6147c7d08001069a09a46d7824103ae03947c0804f004620d41ce806f0006095a011c14d0921000631682731dc6147c6f682db00aa010c141852107ee0b5c06e82b3085a004405680cd04c201840318059053a019c24b849106e6118c02e8023042608bc34d80010d2e1a64369867f0536023c0f48b8880bb08bc02e4067906a08ec02e406180c6367c0a680c700150176024894511ae334c4a4404384ce010a02ac2731b6501160958044804f18741a7802f05ad005600a802680a70054052400d802a0032028c01501e1013e00a8368809700540294045802a0dd2021c01501d900fe00a8370807b00540404037802a0ff201ac01507b100be00a83d4805b005403340098b1a1d0c004402b88963352013c4d501ed00762f58718802f13cc28c400785760bfa002c2db191605e45dd8c7d000a31cc122823700060122002c005000e00bc6434007800a005c003842701d6307c6458173185e036c0bc8119085632040ee8103064e1a44343802c800b005c116800701d6307c6458173185e036c0bc8bbb000a321c08c842b19020d0c64284891ecd00166458179002e2c24003842702e630bc5dd807101d6307c06d8005069e0d146428c810a121544260868308c61a54001813e802f322c0bc8bbb02e630bc00b801d190e00ac0ef850b005e0d3c1a58345004d00be0038427000a01fa015c01d190e001c21380eb183e322c0b98c2f01b605e45dd8039000a00840d381ad18ae00ac0ed8367190201fc038834f0696321463f855105be3912013cc81190a31fc16f80e0803b322c0b98c2f01d6307c06d81191ed2001c21380eb183e10ac640801d191a04646458173185e036c0bc8bbb002e0014343802d004e0d0c64284891d8a315c0d6802e804f036c013802f86ee040c34686950982118c001852a805b2eec1d383b51dca122464240278042076c192401d868e01f428b803e800f005c6458173185e03ac60f80db004e321c01986910d0e05e45dd8007190a15446408045091231f40388f4b18e62dac116801d0c720d1c18b8c8d0c9a3b1462b401d991605cc61780eb183e036c0138c870066001c642817917761a443438551190204346ca9090800f322c63e8179177600bc00380430039001e00380170c71001e01780eb183e322c0b98c2f01b6009c64380330d221bd40bc8bbb00e200e400b800506560d441a4834318fe320401682df050e035c00383a70a1611ec0d384af0982118c0018ef0805f03ac60f8c8b02e630bc06d8027190e00cc34886f50d0e05e45dd80710072005c00284bb005e0144195835106920d0c63f8c81005a0b7c06b80070a1611ec0d381df01ea08b41ff809d041a2e346e4801f191100be64584b101a603ac60f8173185e036c0138c87023231f40bc8bbb002e066c31c833318e6091411b88050f6604f40b44027991605cc63e81791776005c0028449026200bc01383cb01a6019c1998c73048a08dc4068803096212ec40287230ff9009e645817302f2))) (q (q (ReplayFast.packedGroup 5 0x6c6198031004e30940108302806330cc01e8c09006a025200dc0450036328c0188cb28037011400d84971965006e021842700920d3c0698131005a009c612803d1812036408980291966006c70440498086109c0138c25007a302406c8113020a1a2c3508c4b009222045c940499ee232ca022c043084e009c612803d1812036408986070c861e5c6c08f71099e03245c983a71782182c08240438086181c3cb8d810e321192003c027184a00f40038c08808732dc7b28cb2808305e465b403f82f22f0201ecd9505ad00de05f8037195100ee732877b19f23be42188f4c804302dc0108b92806f02dc058803717262f041f08ec8806f2d5c05e80b7016231ec5c98bc11d92030c1c4839701cd00d66b1815a805f11140488349071e074c1fd8f5f079100ae26e8cb2804f32dc0bb82d6803f32540f4801f18c1009665980510011008e5648496804302c425c8bc0803f32540f281f118ea022465c401b83c2002c0fd81f3000a325465c8c750672025c03680b919520e545c940198756005e0b88bc0801f0cc419b8ca505c6328a005c1f9005d002646b805712020f0c00883cd20ca1e1c67b800f129a002400580531b62251a007c4bd0015003600f8011001a008c00789610c3e0d5c2d185811c6e28943c789550dfe1cbc1c085d111c2085480586ad12b5003e008800d0046005c00c802112821ca41ab85a30e120ec4397840908ea17940074019802e188400683570b46008c2c08d7f144a38dc49d878f0dfe1cbc1c085d111aa085480586ad1279005e00b8011001a008c2c085c5004a38dc717878f004e006400d402799c612c41ab86ff0702020c1be82ef06e60fe424b8378804b005c008800d00460dcc2e28e2f126a12c467183f9092e335a00bc011001a008c3ce87990f3e1bfc3a78d790cca19ac71b8021002e12c4208862b05ce254c012843f00ea0c24290852f0a1e2562012c44908ae42c41e140219aea250200bc79f0cd61e64332879d0e5e1c24008800d06ae168c011858106e617142e58e370a4224d47958555075a25641e18309002e127c28e81db007d007e008801f06e6125c00a8654803f008c1b985c5003e003401180a70b4616041b985c519b2432407f905305de0c1c1be86090e0218543b887b0802f005c00a8cda803f0fe466c401787f2133c00b400d8042008c0128929003e003422b8e370f1e1cbc0798076801b247400f8025125216843e087bd0046160401380770ba214840f782510c3a112471b84070f1a1c4c7418421067203bc006825911a1009e7108768803f18bc1b98497003e0dcc2e283f90046335a012c655003f18bc01183730b8a) (ReplayFast.packedGroup 4 0x32b4225800719520cec0138c2518120364014801f0125001e00284c30796000c656803d1812111420e8cb3071e008c2df4005800a001c0048003195a009c612803d1812036422a4009800632b401e833b066e0cfc0078ca9194632e47048301060a0e3c0ce4007800632b40138c25007a30240038ca500121a3c7844009807a30240138c2502261a943858009032a312a004ccb3001632a426f8008801700340058c32801b000c6568005004e048c612400b8796000c6568007194a0cc4659801900120f6c1ee84d5001a05c41e04007800632b401e8c09000a32cc2228027184a3d7c1b983991726001c0058c33002619f47bb80168027009c612803d0eda3022005c0d91ec6375c019400780060092002c003195a009c612842b194a109c01e803b0889000e0138c25007a30240898003098600146258037022a000c002803d00b6005465b40058056000e00d8027184a00f46048003068a0d4c6528edb197232a40138c25007a302408980290d2232dc00280131929001605f80b5007e312a001c01b1952009c612803d18120364089800300fe109c0828691004e309401e8c09022600a401c8c951c12002c00280c103da19d47b9833d1946031465c40038006006c6548c4b017e001a00dccb3069e006c0188c4b0262034c087802c8063)) (q (ReplayFast.packedGroup 1 0x1045e080b5015e02cc6548b9318f6000c26c8cb3008e174c00e4003800a01045e080b5195202b4001803d1966137c0174005992a00f40018445000a) (ReplayFast.packedGroup 0 0x80110596017c00280030042312a001c00516ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23616 : (runProg 6 (evenMask 217) (s23616,get4 s23616 0) p23616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h64 h78 h79 h86 h91 h96 h106 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23616 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4219,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),Z5284,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2081,(R Z7128 u95 95),Z2081,Z2081⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z219 65),Z4614,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u26 Z1299 26),Z5674,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2346,(R (R Z7672 u64 64) u128 128),Z2346,Z2346⟩,Z3382⟩,⟨⟨Z493,(R Z4819 u78 78),Z493,Z493⟩,⟨Z1761,Z5821,Z1761,Z1761⟩,Z2607,Z3677⟩,⟨⟨(R u79 Z749 79),(R Z5114 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1948 u46 46),(R (R Z6778 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2756 53),Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,Z5525,Z1093,Z1093⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z7253 u46 46),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z315 79),Z4660,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1470,Z5697,Z1470,Z1470⟩,⟨Z2432,(R (R (R Z7740 u64 64) u95 95) u128 128),Z2432,Z2432⟩,Z3469⟩,⟨⟨(R u4 Z563 4),(R Z4852 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1813,Z5848,Z1813,Z1813⟩,Z2666,Z3725⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5159 u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1974,(R (R Z6883 u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2808 53),Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4416,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1162,Z5554,Z1162,Z1162⟩,⟨(R Z2238 u123 123),(R (R Z7433 u64 64) u128 128),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z353 4),Z4702,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u26 Z1517 26),Z5737,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2448,(R (R (R Z7796 u64 64) u95 95) u128 128),Z2448,Z2448⟩,Z3545⟩,⟨⟨(R Z622 u15 15),(R Z4881 u78 78),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u68 Z1848 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u124 Z2706 124),Z3778⟩,⟨⟨Z887,(R Z5179 u86 86),Z887,Z887⟩,⟨Z2025,(R (R Z7000 u64 64) u128 128),Z2025,Z2025⟩,(R u117 Z2847 117),(R Z4007 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4518,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1216 96),Z5576,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2290 u106 106),(R (R Z7530 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3323⟩,⟨⟨(R u65 Z421 65),(R (R Z4767 u78 78) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),Z5798,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2498,Z2498⟩,Z3595⟩,⟨⟨Z663,(R Z4903 u78 78),Z663,Z663⟩,⟨(R u117 Z1900 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2737 117),Z3806⟩,⟨⟨Z970,Z5249,Z970,Z970⟩,⟨Z2058,(R Z7079 u47 47),Z2058,Z2058⟩,(R Z2910 u128 128),(R Z4144 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4226,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),Z5292,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z7136 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z244,Z4619,Z244,Z244⟩,⟨(R (R u26 Z1310 26) u58 58),Z5680,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2382,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2382,Z2382⟩,Z3390⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4824 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,Z2611,Z3684⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z5131 u86 86),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1954,(R (R Z6805 u64 64) u128 128),Z1954,Z1954⟩,(R u53 Z2760 53),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4392,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,Z5530,Z1101,Z1101⟩,⟨Z2197,Z7297,Z2197,Z2197⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z327 79),Z4668,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1495 u95 95),Z5704,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u79 Z2436 79),(R (R Z7758 u64 64) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3475⟩,⟨⟨(R u68 Z577 68),(R Z4858 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1817,Z5855,Z1817,Z1817⟩,(R Z2690 u60 60),Z3738⟩,⟨⟨(R u1 Z814 1),(R Z5164 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1981,(R (R Z6900 u64 64) u128 128),Z1981,Z1981⟩,(R u53 Z2818 53),Z3967⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4477,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1178,Z5559,Z1178,Z1178⟩,⟨Z2242,(R Z7449 u46 46),Z2242,Z2242⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z367 68),Z4732,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1530 96),Z5743,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z7812 u46 46) u47 47),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3563⟩,⟨⟨(R u79 Z639 79),(R Z4885 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u68 Z1857 68),(R (R Z6165 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2715,Z3784⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5186 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2029,(R (R Z7030 u64 64) u128 128),Z2029,Z2029⟩,Z2878,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4530,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1231 u86 86),Z5582,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7542 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3335⟩,⟨⟨(R u65 Z428 65),(R Z4775 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1698 65),Z5803,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3613⟩,⟨⟨(R Z675 u46 46),(R Z5066 u86 86),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u117 Z1909 117),(R (R Z6730 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2741 117),Z3827⟩,⟨⟨(R u4 Z984 4),Z5256,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2064,Z7087,Z2064,Z2064⟩,(R u57 Z2922 57),(R Z4160 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4238,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),Z5297,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2121 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z251,Z4630,Z251,Z251⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z5686,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z7693 u46 46) u92 92),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3427⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4841 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1789,Z5834,Z1789,Z1789⟩,Z2635,Z3708⟩,⟨⟨Z773,(R Z5137 u86 86),Z773,Z773⟩,⟨Z1963,(R Z6845 u47 47),Z1963,Z1963⟩,(R u117 Z2780 117),Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4396,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1132,Z5535,Z1132,Z1132⟩,⟨Z2216,(R Z7358 u46 46),Z2216,Z2216⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u4 Z339 4),Z4672,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1499 u95 95),Z5720,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u79 Z2440 79),(R Z7764 u46 46),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3505⟩,⟨⟨(R u68 Z590 68),(R Z4871 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1827 4),Z5865,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u124 Z2697 124),Z3758⟩,⟨⟨(R u65 Z845 65),(R Z5168 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2001 u47 47),Z6957,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2833 117),(R Z3983 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4486,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,Z5565,Z1182,Z1182⟩,⟨(R u42 Z2253 42),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u68 Z377 68),(R (R Z4757 u78 78) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1646 96),Z5789,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2481,(R (R Z7827 u46 46) u47 47),Z2481,Z2481⟩,Z3582⟩,⟨⟨Z645,(R Z4890 u78 78),Z645,Z645⟩,⟨(R u68 Z1863 68),Z6461,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2725 53),Z3791⟩,⟨⟨(R u91 Z945 91),Z5223,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z2035,Z7058,Z2035,Z2035⟩,(R Z2883 u64 64),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4590,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5655,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2325,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2325,Z2325⟩,Z3352⟩,⟨⟨(R u26 Z446 26),(R Z4779 u78 78),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u42 Z1720 42),Z5809,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u121 (R u117 Z2551 117) 121),Z3639⟩,⟨⟨(R u79 Z733 79),(R Z5104 u86 86),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u117 Z1917 117),Z6740,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2745 117),Z3831⟩,⟨⟨(R u4 Z990 4),Z5266,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2070,Z7093,Z2070,Z2070⟩,(R (R u57 Z2929 57) u58 58),(R Z4170 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4374,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,Z5312,Z1087,Z1087⟩,⟨(R u121 Z2128 121),(R (R Z7167 u46 46) u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4648,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z5691,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z2428,(R (R (R Z7711 u64 64) u92 92) u128 128),Z2428,Z2428⟩,Z3446⟩,⟨⟨(R u4 Z555 4),(R Z4845 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1802,Z5842,Z1802,Z1802⟩,(R Z2660 u123 123),Z3716⟩,⟨⟨(R Z784 u32 32),(R Z5146 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1968,(R (R Z6873 u64 64) u128 128),Z1968,Z1968⟩,(R u117 Z2785 117),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4404,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,Z5541,Z1151,Z1151⟩,⟨Z2224,(R (R Z7392 u46 46) u47 47),Z2224,Z2224⟩,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u4 Z346 4),Z4690,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u26 Z1507 26),Z5728,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2444,(R (R Z7768 u64 64) u128 128),Z2444,Z2444⟩,Z3531⟩,⟨⟨Z607,(R Z4876 u78 78),Z607,Z607⟩,⟨(R u4 Z1834 4),Z5966,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u124 Z2701 124),Z3762⟩,⟨⟨Z871,(R Z5174 u86 86),Z871,Z871⟩,⟨Z2011,Z6976,Z2011,Z2011⟩,(R u117 Z2843 117),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4498,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1198,Z5570,Z1198,Z1198⟩,⟨(R u124 Z2276 124),(R Z7514 u92 92),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R Z3263 u95 95) u123 123)⟩,⟨⟨(R u1 Z389 1),(R (R Z4762 u78 78) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5794,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2489,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2489,Z2489⟩,Z3589⟩,⟨⟨Z655,(R Z4896 u78 78),Z655,Z655⟩,⟨(R u53 Z1879 53),(R Z6577 u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2731 53),Z3799⟩,⟨⟨Z956,Z5230,Z956,Z956⟩,⟨Z2050,Z7072,Z2050,Z2050⟩,(R Z2906 u128 128),(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4600,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),Z5661,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R (R (R Z7642 u64 64) u92 92) u128 128),Z2336,Z2336⟩,Z3359⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4814 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1735,Z5816,Z1735,Z1735⟩,(R Z2582 u58 58),Z3665⟩,⟨⟨(R u79 Z740 79),(R Z5109 u86 86),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1937,(R (R Z6763 u64 64) u128 128),Z1937,Z1937⟩,(R u117 Z2752 117),Z3837⟩,⟨⟨(R u68 Z1008 68),Z5279,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2077,(R (R Z7117 u64 64) u128 128),Z2077,Z2077⟩,(R u121 Z2934 121),Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4220,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),Z5285,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2082,Z7129,Z2082,Z2082⟩,(R u121 Z2944 121)⟩,⟨⟨Z228,Z4615,Z228,Z228⟩,⟨(R u26 Z1300 26),Z5676,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2347,(R Z7674 u46 46),Z2347,Z2347⟩,Z3384⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4820 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1762 u106 106),Z5822,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2608,Z3680⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z5127 u86 86),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R Z1949 u46 46),Z6783,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2757 53),Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4387,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1097,Z5526,Z1097,Z1097⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z7254 u47 47),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z316 79),Z4665,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1471,Z5698,Z1471,Z1471⟩,⟨Z2433,(R (R Z7747 u64 64) u128 128),Z2433,Z2433⟩,Z3470⟩,⟨⟨(R u4 Z564 4),(R Z4853 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1814,Z5849,Z1814,Z1814⟩,Z2667,Z3733⟩,⟨⟨(R u96 Z803 96),(R Z5160 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1975,Z6895,Z1975,Z1975⟩,(R u53 Z2809 53),(R Z3903 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4418,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,Z5555,Z1165,Z1165⟩,⟨(R Z2239 u123 123),(R Z7439 u92 92),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u68 Z361 68),Z4714,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u26 Z1518 26),Z5739,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2454,(R Z7804 u46 46),Z2454,Z2454⟩,Z3546⟩,⟨⟨(R Z623 u15 15),(R Z4882 u78 78),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u68 Z1851 68),Z6106,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u124 Z2707 124),Z3780⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5181 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2026,Z7010,Z2026,Z2026⟩,(R u117 Z2848 117),(R Z4020 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4520,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1217 96),Z5577,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2295,(R Z7533 u95 95),Z2295,Z2295⟩,Z3325⟩,⟨⟨(R u65 Z422 65),(R Z4770 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1689 65),Z5800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u128 128),(R (R Z7849 u46 46) u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3596⟩,⟨⟨Z664,(R Z5061 u86 86),Z664,Z664⟩,⟨(R u117 Z1903 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2738 117),Z3808⟩,⟨⟨(R u4 Z973 4),Z5251,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2059,(R (R Z7081 u64 64) u128 128),Z2059,Z2059⟩,(R Z2911 u128 128),(R Z4146 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4227,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z5293,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u121 Z2977 121)⟩,⟨⟨Z248,Z4620,Z248,Z248⟩,⟨(R (R u26 Z1311 26) u58 58),Z5681,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2388,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2388,Z2388⟩,Z3422⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4825 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1782,Z5830,Z1782,Z1782⟩,Z2613,Z3691⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5133 u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1955,Z6823,Z1955,Z1955⟩,(R u53 Z2761 53),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4393,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1102,Z5531,Z1102,Z1102⟩,⟨Z2198,(R Z7303 u46 46),Z2198,Z2198⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z330,Z4669,Z330,Z330⟩,⟨(R Z1496 u95 95),Z5707,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2437 79),(R Z7760 u47 47),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3491⟩,⟨⟨(R u68 Z581 68),(R Z4868 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1818,Z5859,Z1818,Z1818⟩,(R Z2691 u60 60),Z3739⟩,⟨⟨(R u1 Z817 1),(R Z5165 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1984,(R (R Z6916 u64 64) u128 128),Z1984,Z1984⟩,(R u53 Z2820 53),(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4478,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1179 u95 95),Z5561,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u42 Z2243 42),(R (R Z7452 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z371 68),(R (R Z4751 u78 78) u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5748,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3566⟩,⟨⟨(R u79 Z640 79),(R Z4887 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u68 Z1859 68),Z6234,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2721 53),Z3786⟩,⟨⟨Z917,(R Z5188 u86 86),Z917,Z917⟩,⟨Z2030,(R (R Z7031 u46 46) u47 47),Z2030,Z2030⟩,(R Z2880 u64 64),(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4534,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1235,Z5583,Z1235,Z1235⟩,⟨(R Z2320 u46 46),(R (R Z7545 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3337⟩,⟨⟨(R u65 Z430 65),(R Z4776 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1700 65),Z5805,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 (R u117 Z2538 117) 121),Z3620⟩,⟨⟨(R Z677 u46 46),(R Z5067 u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u117 Z1911 117),Z6732,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2742 117),Z3828⟩,⟨⟨(R u4 Z986 4),Z5259,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2066,Z7088,Z2066,Z2066⟩,(R u57 Z2926 57),(R Z4162 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),Z5303,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2123 121),(R Z7159 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3092 124)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4634,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z5687,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨(R Z2398 u78 78),(R (R Z7694 u47 47) u92 92),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3428⟩,⟨⟨(R u4 Z548 4),(R Z4842 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1796,Z5837,Z1796,Z1796⟩,Z2639,Z3710⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5139 u86 86),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1964,(R (R Z6847 u64 64) u128 128),Z1964,Z1964⟩,(R u117 Z2781 117),Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4398,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,Z5536,Z1137,Z1137⟩,⟨Z2219,(R (R Z7361 u64 64) u128 128),Z2219,Z2219⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u4 Z340 4),Z4674,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1500,Z5721,Z1500,Z1500⟩,⟨Z2441,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2441,Z2441⟩,Z3517⟩,⟨⟨Z599,(R Z4872 u78 78),Z599,Z599⟩,⟨(R u4 Z1828 4),Z5868,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2698,Z3759⟩,⟨⟨(R u65 Z849 65),(R Z5170 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2004,(R (R Z6958 u64 64) u128 128),Z2004,Z2004⟩,(R u117 Z2834 117),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4488,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1186,Z5566,Z1186,Z1186⟩,⟨(R u42 Z2255 42),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R (R (R Z3259 u95 95) u123 123) u128 128)⟩,⟨⟨(R u68 Z378 68),(R (R Z4759 u78 78) u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),Z5790,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨Z2482,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2482,Z2482⟩,Z3583⟩,⟨⟨(R Z650 u78 78),(R Z4892 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1864 68),Z6469,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2726 53),Z3793⟩,⟨⟨(R u91 Z948 91),Z5226,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2038,(R Z7064 u46 46),Z2038,Z2038⟩,Z2895,(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4592,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5656,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2328,(R (R Z7577 u64 64) u128 128),Z2328,Z2328⟩,Z3353⟩,⟨⟨(R u26 Z452 26),(R Z4780 u78 78),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u42 Z1723 42),Z5810,(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2560,Z3642⟩,⟨⟨(R u79 Z735 79),(R Z5106 u86 86),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1924,(R Z6744 u46 46),Z1924,Z1924⟩,(R u117 Z2747 117),Z3832⟩,⟨⟨(R u68 Z999 68),Z5267,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2071,(R (R Z7094 u64 64) u128 128),Z2071,Z2071⟩,(R u121 Z2931 121),(R Z4174 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4376,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5521,Z1088,Z1088⟩,⟨(R Z2131 u106 106),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨Z281,Z4650,Z281,Z281⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z5692,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2429,(R (R (R Z7722 u64 64) u92 92) u128 128),Z2429,Z2429⟩,Z3451⟩,⟨⟨(R u4 Z557 4),(R Z4848 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1803,Z5843,Z1803,Z1803⟩,(R Z2661 u123 123),Z3718⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5147 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1970,(R (R Z6878 u46 46) u47 47),Z1970,Z1970⟩,(R u117 Z2787 117),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4406,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,Z5551,Z1156,Z1156⟩,⟨Z2230,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2230,Z2230⟩,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u4 Z347 4),Z4692,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1508,Z5730,Z1508,Z1508⟩,⟨(R u79 Z2445 79),(R Z7776 u95 95),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3533⟩,⟨⟨Z608,(R Z4877 u78 78),Z608,Z608⟩,⟨(R u4 Z1836 4),Z5970,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u124 Z2703 124),Z3763⟩,⟨⟨(R u26 Z873 26),(R Z5176 u86 86),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2012,(R (R Z6981 u64 64) u128 128),Z2012,Z2012⟩,(R u117 Z2844 117),(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4500,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1203 u32 32),Z5571,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u124 Z2278 124),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3317⟩,⟨⟨(R u1 Z398 1),(R (R Z4763 u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z5795,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨Z2491,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2491,Z2491⟩,Z3591⟩,⟨⟨Z657,(R Z4897 u78 78),Z657,Z657⟩,⟨(R u53 Z1885 53),(R (R Z6626 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2732 53),Z3800⟩,⟨⟨(R u91 Z958 91),Z5231,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2052,Z7074,Z2052,Z2052⟩,(R Z2907 u128 128),(R Z4133 u86 86)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4602,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),Z5662,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2342,(R (R Z7651 u64 64) u128 128),Z2342,Z2342⟩,Z3373⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4815 u78 78),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1744,Z5817,Z1744,Z1744⟩,(R Z2585 u58 58),Z3671⟩,⟨⟨(R u79 Z742 79),(R Z5110 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1943,Z6764,Z1943,Z1943⟩,Z2753,Z3839⟩,⟨⟨(R u68 Z1012 68),Z5280,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2078,(R Z7123 u92 92),Z2078,Z2078⟩,(R u121 Z2940 121),Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4224,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),Z5288,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R Z7133 u46 46),Z2083,Z2083⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z237,Z4616,Z237,Z237⟩,⟨(R u26 Z1302 26),Z5678,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2376,(R (R Z7677 u64 64) u128 128),Z2376,Z2376⟩,Z3385⟩,⟨⟨(R Z515 u15 15),(R Z4821 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1763 u106 106),Z5824,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2609,Z3682⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z5129 u86 86),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R Z1950 u46 46),(R Z6789 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2758 53),Z3868⟩⟩,⟨⟨⟨Z35,Z4388,Z35,Z35⟩,⟨Z1098,Z5527,Z1098,Z1098⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z7256 u64 64) u128 128),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z321 79),Z4666,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1472,Z5701,Z1472,Z1472⟩,⟨(R u79 Z2434 79),(R (R Z7753 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3471⟩,⟨⟨(R u4 Z566 4),(R Z4855 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1815,Z5852,Z1815,Z1815⟩,Z2678,Z3735⟩,⟨⟨(R u96 Z804 96),(R Z5161 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1976,(R Z6898 u47 47),Z1976,Z1976⟩,(R u53 Z2810 53),Z3907⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4420,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1176 u95 95),Z5557,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2240 u123 123),(R (R Z7441 u47 47) u92 92),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3209⟩,⟨⟨(R u68 Z365 68),Z4718,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u26 Z1519 26),Z5741,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2472,(R (R Z7807 u64 64) u128 128),Z2472,Z2472⟩,Z3547⟩,⟨⟨(R u79 Z637 79),(R Z4883 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u68 Z1853 68),Z6110,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u124 Z2709 124),Z3782⟩,⟨⟨(R Z913 u86 86),(R Z5182 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2027,(R (R Z7015 u64 64) u128 128),Z2027,Z2027⟩,Z2859,(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4522,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),Z5579,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R Z7538 u64 64) u95 95) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3331⟩,⟨⟨(R u65 Z424 65),(R Z4772 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),Z5801,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3606⟩,⟨⟨Z666,(R Z5064 u86 86),Z666,Z666⟩,⟨(R u117 Z1905 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2739 117),Z3823⟩,⟨⟨(R u4 Z978 4),Z5252,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2060,Z7082,Z2060,Z2060⟩,(R u57 Z2920 57),(R Z4154 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4228,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),Z5294,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z7146,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R u57 Z3010 57)⟩,⟨⟨Z249,Z4622,Z249,Z249⟩,⟨(R (R u26 Z1313 26) u58 58),Z5683,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R Z2395 u106 106),(R (R Z7687 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3424⟩,⟨⟨(R u79 Z532 79),(R Z4838 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1787,Z5831,Z1787,Z1787⟩,Z2623,Z3696⟩,⟨⟨Z758,(R Z5134 u86 86),Z758,Z758⟩,⟨Z1959,(R (R Z6828 u64 64) u128 128),Z1959,Z1959⟩,(R u53 Z2762 53),Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4394,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,Z5533,Z1129,Z1129⟩,⟨(R Z2210 u47 47),(R (R Z7306 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z334,Z4670,Z334,Z334⟩,⟨(R Z1497 u95 95),Z5717,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2438,(R (R Z7762 u64 64) u128 128),Z2438,Z2438⟩,Z3496⟩,⟨⟨(R u68 Z583 68),(R Z4869 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1822 4),Z5862,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2693,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z5166 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1998 u47 47),(R (R Z6945 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2821 53),(R Z3981 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4479,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1180 u95 95),Z5562,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u42 Z2244 42),(R (R Z7478 u64 64) u128 128),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R Z4754 u78 78) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1568,Z5749,Z1568,Z1568⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3568⟩,⟨⟨(R u79 Z641 79),(R Z4888 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u68 Z1860 68),Z6377,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2722 53),Z3787⟩,⟨⟨(R Z938 u27 27),(R Z5189 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2032,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2032,Z2032⟩,(R Z2881 u64 64),(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4538,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5586,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2322,(R (R Z7556 u64 64) u128 128),Z2322,Z2322⟩,Z3341⟩,⟨⟨(R u65 Z431 65),(R Z4777 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1706,Z5806,Z1706,Z1706⟩,(R u121 (R u117 Z2544 117) 121),Z3633⟩,⟨⟨(R Z678 u46 46),(R Z5071 u86 86),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u117 Z1913 117),Z6733,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2743 117),Z3829⟩,⟨⟨(R u4 Z987 4),Z5260,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2067,(R Z7091 u46 46),Z2067,Z2067⟩,(R u57 Z2927 57),(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z7160 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨⟨(R Z276 u78 78),Z4644,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5688,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3443⟩,⟨⟨(R u4 Z551 4),(R Z4843 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1797,Z5839,Z1797,Z1797⟩,Z2646,Z3712⟩,⟨⟨(R Z780 u15 15),(R Z5140 u86 86),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1965,(R Z6850 u95 95),Z1965,Z1965⟩,(R u117 Z2782 117),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4400,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1143,Z5537,Z1143,Z1143⟩,⟨Z2220,(R (R Z7387 u64 64) u128 128),Z2220,Z2220⟩,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u4 Z341 4),Z4678,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u26 Z1505 26),Z5723,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u79 Z2442 79),(R Z7766 u47 47),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3527⟩,⟨⟨Z605,(R Z4874 u78 78),Z605,Z605⟩,⟨(R u4 Z1831 4),Z5871,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2699,Z3760⟩,⟨⟨Z864,(R Z5171 u86 86),Z864,Z864⟩,⟨Z2008,Z6965,Z2008,Z2008⟩,(R u117 Z2835 117),(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4490,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1192,Z5567,Z1192,Z1192⟩,⟨(R Z2267 u60 60),Z7506,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R (R (R Z3260 u95 95) u123 123) u128 128)⟩,⟨⟨(R u68 Z379 68),(R (R Z4760 u78 78) u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z5791,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨Z2484,(R Z7833 u46 46),Z2484,Z2484⟩,Z3585⟩,⟨⟨Z653,(R Z4893 u78 78),Z653,Z653⟩,⟨Z1871,Z6471,Z1871,Z1871⟩,(R u53 Z2728 53),Z3795⟩,⟨⟨(R u91 Z952 91),Z5227,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2040,(R (R Z7067 u64 64) u128 128),Z2040,Z2040⟩,Z2901,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4594,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5657,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2330,(R (R Z7596 u64 64) u128 128),Z2330,Z2330⟩,Z3355⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R Z4782 u78 78),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u42 Z1726 42),Z5812,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2576,Z3647⟩,⟨⟨(R u79 Z736 79),(R Z5107 u86 86),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1928,(R Z6745 u47 47),Z1928,Z1928⟩,(R u117 Z2748 117),Z3833⟩,⟨⟨(R u68 Z1002 68),Z5277,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2073,Z7108,Z2073,Z2073⟩,(R u121 Z2932 121),(R Z4182 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z5523,Z1090,Z1090⟩,⟨(R u42 Z2151 42),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R Z302 u15 15),Z4654,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1447,Z5693,Z1447,Z1447⟩,⟨Z2430,(R (R (R Z7726 u64 64) u92 92) u128 128),Z2430,Z2430⟩,Z3454⟩,⟨⟨(R u4 Z560 4),(R Z4850 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1805,Z5845,Z1805,Z1805⟩,(R Z2663 u123 123),Z3719⟩,⟨⟨(R u79 Z791 79),(R Z5157 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1972,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1972,Z1972⟩,Z2806,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4408,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,Z5552,Z1158,Z1158⟩,⟨Z2233,(R Z7408 u47 47),Z2233,Z2233⟩,Z3203⟩,⟨⟨(R u4 Z351 4),Z4694,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1509,Z5734,Z1509,Z1509⟩,⟨(R u79 Z2446 79),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3534⟩,⟨⟨Z609,(R Z4878 u78 78),Z609,Z609⟩,⟨(R u4 Z1837 4),Z6077,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2704,Z3775⟩,⟨⟨(R u26 Z875 26),(R Z5177 u86 86),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2021,(R Z6990 u92 92),Z2021,Z2021⟩,(R u117 Z2845 117),(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4506,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1213 96),Z5572,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u124 Z2285 124),(R Z7522 u95 95),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3319⟩,⟨⟨(R u65 Z415 65),(R (R Z4764 u78 78) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z5796,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2493,(R (R Z7842 u64 64) u128 128),Z2493,Z2493⟩,Z3593⟩,⟨⟨Z658,(R Z4899 u78 78),Z658,Z658⟩,⟨(R u53 Z1888 53),(R Z6661 u47 47),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2735 53),Z3801⟩,⟨⟨(R u91 Z961 91),Z5233,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2055,Z7077,Z2055,Z2055⟩,Z2908,(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4606,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u26 Z1290 26),Z5672,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2344,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2344,Z2344⟩,Z3375⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4817 u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1750,Z5818,Z1750,Z1750⟩,Z2602,Z3674⟩,⟨⟨(R u79 Z744 79),(R Z5111 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1945 u46 46),Z6769,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2754 53),Z3840⟩,⟨⟨(R u68 Z1015 68),Z5281,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2079,(R (R Z7125 u47 47) u92 92),Z2079,Z2079⟩,(R u121 Z2941 121),Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4225,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,Z5290,Z1044,Z1044⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7134 u47 47),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z243,Z4617,Z243,Z243⟩,⟨(R u26 Z1305 26),Z5679,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2377,(R (R Z7681 u64 64) u128 128),Z2377,Z2377⟩,Z3386⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4822 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1764 u106 106),Z5827,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2610,Z3683⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z5130 u86 86),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1951,(R (R Z6792 u64 64) u128 128),Z1951,Z1951⟩,(R u53 Z2759 53),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4390,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,Z5528,Z1100,Z1100⟩,⟨Z2189,(R Z7279 u46 46),Z2189,Z2189⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z322 79),Z4667,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1473,Z5703,Z1473,Z1473⟩,⟨Z2435,(R Z7755 u46 46),Z2435,Z2435⟩,Z3472⟩,⟨⟨(R u68 Z574 68),(R Z4857 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1816,Z5853,Z1816,Z1816⟩,Z2679,Z3737⟩,⟨⟨Z811,(R Z5163 u86 86),Z811,Z811⟩,⟨Z1977,Z6899,Z1977,Z1977⟩,(R u53 Z2817 53),Z3959⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4470,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1177 u95 95),Z5558,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2241 u123 123),(R (R (R Z7443 u64 64) u92 92) u128 128),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3211⟩,⟨⟨(R u68 Z366 68),Z4730,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1520,Z5742,Z1520,Z1520⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7809 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3550⟩,⟨⟨(R u79 Z638 79),(R Z4884 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u68 Z1854 68),(R Z6157 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u124 Z2710 124),Z3783⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5183 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2028,(R (R Z7021 u64 64) u128 128),Z2028,Z2028⟩,Z2869,(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4526,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),Z5580,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7540,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3333⟩,⟨⟨(R u65 Z427 65),(R Z4773 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3611⟩,⟨⟨Z669,(R Z5065 u86 86),Z669,Z669⟩,⟨(R u117 Z1907 117),Z6725,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2740 117),Z3826⟩,⟨⟨(R u4 Z982 4),Z5253,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2062,Z7085,Z2062,Z2062⟩,(R u57 Z2921 57),(R Z4158 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4230,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),Z5296,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),(R Z7148 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3011 57)⟩,⟨⟨Z250,Z4626,Z250,Z250⟩,⟨(R u91 Z1381 91),Z5685,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z7688 u92 92) u95 95),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3425⟩,⟨⟨(R u91 Z535 91),(R Z4840 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1788,Z5833,Z1788,Z1788⟩,Z2634,Z3707⟩,⟨⟨Z771,(R Z5136 u86 86),Z771,Z771⟩,⟨Z1961,(R Z6844 u46 46),Z1961,Z1961⟩,(R u53 Z2763 53),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4395,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1130,Z5534,Z1130,Z1130⟩,⟨(R Z2212 u47 47),(R (R Z7342 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3158⟩,⟨⟨(R u4 Z335 4),Z4671,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1498,Z5719,Z1498,Z1498⟩,⟨Z2439,(R (R Z7763 u46 46) u47 47),Z2439,Z2439⟩,Z3498⟩,⟨⟨(R u68 Z587 68),(R Z4870 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1825 4),Z5864,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u124 Z2694 124),Z3756⟩,⟨⟨(R u65 Z843 65),(R Z5167 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2000,Z6953,Z2000,Z2000⟩,(R u53 Z2822 53),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4482,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1181 u95 95),Z5564,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u42 Z2246 42),(R (R Z7483 u46 46) u47 47),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z373 68),(R (R Z4756 u78 78) u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5752,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7817 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3569⟩,⟨⟨Z644,(R Z4889 u78 78),Z644,Z644⟩,⟨(R u68 Z1862 68),(R (R Z6398 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2724 53),Z3789⟩,⟨⟨(R Z942 u27 27),(R Z5192 u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2033,Z7053,Z2033,Z2033⟩,Z2882,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4550,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5654,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2323,(R (R Z7561 u46 46) u47 47),Z2323,Z2323⟩,Z3351⟩,⟨⟨Z440,(R Z4778 u78 78),Z440,Z440⟩,⟨Z1712,Z5807,Z1712,Z1712⟩,(R u121 (R u117 Z2550 117) 121),Z3635⟩,⟨⟨(R u79 Z732 79),(R Z5103 u86 86),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u117 Z1914 117),Z6738,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2744 117),Z3830⟩,⟨⟨(R u4 Z989 4),Z5261,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2068,(R Z7092 u47 47),Z2068,Z2068⟩,(R u57 Z2928 57),(R Z4168 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4373,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z5308,Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4646,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z5689,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R (R Z7704 u64 64) u92 92) u95 95) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3445⟩,⟨⟨(R u4 Z554 4),(R Z4844 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1799,Z5841,Z1799,Z1799⟩,Z2649,Z3713⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5142 u86 86),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1966,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1966,Z1966⟩,(R u117 Z2784 117),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4402,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,Z5540,Z1146,Z1146⟩,⟨Z2222,(R (R Z7391 u64 64) u128 128),Z2222,Z2222⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z345 4),Z4686,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1506 26),Z5724,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u79 Z2443 79),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3530⟩,⟨⟨Z606,(R Z4875 u78 78),Z606,Z606⟩,⟨(R u4 Z1833 4),Z5958,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u124 Z2700 124),Z3761⟩,⟨⟨(R u26 Z869 26),(R Z5172 u86 86),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z2010,(R (R Z6970 u64 64) u128 128),Z2010,Z2010⟩,(R u117 Z2836 117),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4494,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1195,Z5568,Z1195,Z1195⟩,⟨(R u124 Z2274 124),(R (R Z7511 u64 64) u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z384,(R (R Z4761 u78 78) u86 86),Z384,Z384⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z5792,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨Z2485,(R (R Z7837 u46 46) u47 47),Z2485,Z2485⟩,Z3586⟩,⟨⟨Z654,(R Z4894 u78 78),Z654,Z654⟩,⟨(R u53 Z1874 53),(R (R Z6568 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2729 53),Z3797⟩,⟨⟨(R u91 Z954 91),Z5228,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2044,(R Z7071 u92 92),Z2044,Z2044⟩,Z2904,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4598,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5659,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2334,(R (R Z7632 u64 64) u128 128),Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R Z4783 u78 78),(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨(R u42 Z1729 42),Z5813,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R Z2581 u58 58),Z3651⟩,⟨⟨(R u79 Z738 79),(R Z5108 u86 86),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1931,(R (R Z6747 u64 64) u128 128),Z1931,Z1931⟩,(R u117 Z2751 117),Z3835⟩,⟨⟨(R u68 Z1006 68),Z5278,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2076,Z7112,Z2076,Z2076⟩,(R u121 Z2933 121),(R Z4186 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1092,Z5524,Z1092,Z1092⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z7237 u64 64) u128 128),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z303 u15 15),Z4658,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1469,Z5694,Z1469,Z1469⟩,⟨(R u79 Z2431 79),(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3456⟩,⟨⟨(R u4 Z561 4),(R Z4851 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1808,Z5846,Z1808,Z1808⟩,(R Z2665 u123 123),Z3721⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5158 u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1973,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1973,Z1973⟩,(R u53 Z2807 53),Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4414,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,Z5553,Z1161,Z1161⟩,⟨(R Z2236 u123 123),(R (R Z7410 u64 64) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z352 4),Z4696,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1510,Z5736,Z1510,Z1510⟩,⟨(R u79 Z2447 79),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3540⟩,⟨⟨(R Z621 u15 15),(R Z4879 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u4 Z1838 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2705,Z3776⟩,⟨⟨(R u26 Z882 26),(R Z5178 u86 86),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2024,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2024,Z2024⟩,(R u117 Z2846 117),(R Z4006 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4510,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1215,Z5573,Z1215,Z1215⟩,⟨(R u124 Z2287 124),Z7523,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3321⟩,⟨⟨(R u65 Z418 65),(R (R Z4766 u78 78) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),Z5797,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2495,Z2495⟩,Z3594⟩,⟨⟨Z660,(R Z4900 u78 78),Z660,Z660⟩,⟨Z1893,(R (R Z6669 u64 64) u128 128),Z1893,Z1893⟩,(R u53 Z2736 53),Z3803⟩,⟨⟨Z966,Z5234,Z966,Z966⟩,⟨Z2057,(R Z7078 u46 46),Z2057,Z2057⟩,(R Z2909 u128 128),(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4613,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u26 Z1291 26),Z5673,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2345,(R (R Z7666 u64 64) u128 128),Z2345,Z2345⟩,Z3376⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4818 u78 78),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1760 u106 106),Z5819,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2605,Z3675⟩,⟨⟨(R u79 Z746 79),(R Z5113 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1946 u46 46),(R Z6775 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2755 53),Z3854⟩,⟨⟨Z1023,Z5283,Z1023,Z1023⟩,⟨Z2080,(R (R (R Z7127 u64 64) u92 92) u128 128),Z2080,Z2080⟩,(R u121 Z2942 121),Z4218⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23616 ok23616)
