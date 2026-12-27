import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s18003 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9371954912317672259668) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 8117459187627968741398) (lf 3154485291) (lf 3154485291)) (lf 1108004270018969750) (lf 3211553)) (node (node (lf 11476770955) (lf 5903597691702104670220) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 828752495416639524) (lf 12148170915) (lf 12148170915)) (lf 1040463) (lf 3375481)) (node (node (lf 84023517546404981246148614) (lf 6493974567954688507918) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 140200551866543) (lf 614443) (lf 1144037459110920199)) (node (node (lf 4228079631) (lf 7969786154746709934100) (lf 4228079631) (lf 4228079631)) (lf 43435743043599) (lf 16443416757) (lf 8855446060660679245876))) (node (node (node (lf 1335435) (lf 8855446081551400173658) (lf 1335435) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 7674638252865355120666) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1008925627905638552) (lf 3424567)) (node (node (lf 95667176464518) (lf 8117243009348296425484) (lf 95667176464518) (lf 95667176464518)) (node (lf 828761849185206420) (lf 8560145025396877279270) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101272273) (lf 138550143131694)) (node (node (lf 10805780631) (lf 7010591488410552565774) (lf 10805780631) (lf 10805780631)) (lf 945866985711370435) (lf 2072813) (lf 138550008463404)) (node (node (lf 11476967587) (lf 8560280123490093989908) (lf 11476967587) (lf 11476967587)) (lf 6107603027) (lf 13872496543863466164280) (lf 1008926169741606966))) (node (node (node (lf 319495) (lf 138553498468448) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169870) (lf 7969741125347505913888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6510321755) (lf 3457357)) (node (node (lf 14026940559) (lf 7231952416195958210572) (lf 14026940559) (lf 14026940559)) (node (lf 11511308765289616048152) (lf 8560262124484747264048) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 134156257886372) (lf 119855827861582)) (node (node (lf 12550627467) (lf 5682272796012252938260) (lf 12550627467) (lf 12550627467)) (lf 5973286983) (lf 17114718383) (lf 1008901980485500974)) (node (node (lf 1368103) (lf 6789140491931134230550) (lf 1368103) (lf 1368103)) (lf 46734814781461) (lf 17114783935) (lf 8265123232001670463546))) (node (node (node (lf 1187973) (lf 972865487086747680) (lf 1187973) (lf 1187973)) (node (lf 62125695672337) (lf 8117423164328507850784) (lf 62125695672337) (lf 62125695672337)) (lf 794715) (lf 3408231)) (node (node (lf 14161240211) (lf 6124994650483552600078) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504365) (lf 990896377800671292) (lf 33539064504365) (lf 33539064504365)) (lf 62129454243913) (lf 1008926172224684122)) (node (node (lf 120957017735308) (lf 7231844334202947633172) (lf 120957017735308) (lf 120957017735308)) (lf 15638143177) (lf 2007251) (lf 1135033561612337198)) (node (node (lf 3825541157) (lf 8560081966206000955414) (lf 3825541157) (lf 3825541157)) (lf 119311307415701) (lf 3178761) (lf 1080983764853276750)))) (node (node (node (node (lf 155659) (lf 1144052858045317204) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 8560226081394077073430) (lf 11611234467) (lf 11611234467)) (lf 66526426882133) (lf 3309861)) (node (node (lf 11476885643) (lf 7674485122781442850828) (lf 11476885643) (lf 11476885643)) (node (lf 837768498751226002) (lf 7969822192339821985828) (lf 837768498751226002) (lf 837768498751226002)) (lf 6510321697) (lf 3473785)) (node (node (lf 117657878806662) (lf 7674566188674247294990) (lf 117657878806662) (lf 117657878806662)) (lf 1564833) (lf 1941707) (lf 16912523384)) (node (node (lf 188431) (lf 7674674278363839266836) (lf 188431) (lf 188431)) (lf 7583965263) (lf 8121147479) (lf 1135039059573211188))) (node (node (node (lf 1597603) (lf 9371981937213971415130) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 8560117997202043240474) (lf 130304007577741) (lf 130304007577741)) (lf 1794139) (lf 3277113)) (node (node (lf 2214731791) (lf 7231844329804901122060) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296204436) (lf 7010591507102250238000) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1013430876934635680) (lf 123154228576310)) (node (node (lf 14563877013) (lf 936826793187835918) (lf 14563877013) (lf 14563877013)) (lf 14295802051) (lf 8523751535) (lf 8855419034664868462636)) (node (node (lf 801734203301724323) (lf 7231817313704694988822) (lf 801734203301724323) (lf 801734203301724323)) (lf 14698586323) (lf 1007707) (lf 138553498271798))) (node (node (node (lf 1368199) (lf 9372026979807314968678) (lf 1368199) (lf 1368199)) (node (lf 105015105872015) (lf 7010555469509138186272) (lf 105015105872015) (lf 105015105872015)) (lf 123709890978005) (lf 3424597)) (node (node (lf 14027071633) (lf 936825693676208140) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 1044936275599523896) (lf 1531963) (lf 1531963)) (lf 108203214782563847118798886) (lf 16912539726)) (node (node (lf 10805797013) (lf 7010438369321756573716) (lf 10805797013) (lf 10805797013)) (lf 5973352521) (lf 13577312605488510992432) (lf 1008901980485697582)) (node (node (lf 88859811120685952419553286) (lf 747680005542428694) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 51132995510293) (lf 2089201) (lf 1135030263882711098))) (node (node (node (lf 1253521) (lf 936845487771353136) (lf 1253521) (lf 1253521)) (node (lf 11879702697) (lf 8560172043696106668064) (lf 11879702697) (lf 11879702697)) (lf 8523620431) (lf 3457387)) (node (node (lf 10182981044251920580612) (lf 7010438366023221690382) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576148527) (lf 7674737351848366751806) (lf 34638576148527) (lf 34638576148527)) (lf 66528037642281) (lf 1080983764853276679)) (node (node (lf 2214813711) (lf 6493992585651732906004) (lf 2214813711) (lf 2214813711)) (lf 614411) (lf 2056403) (lf 1144052855495180334)) (node (node (lf 7046897705) (lf 8560117995003019984918) (lf 7046897705) (lf 7046897705)) (lf 9003002018649834406036) (lf 3293449) (lf 123153356161102)))) (node (node (node (node (lf 1138821) (lf 1135030265761759318) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 7010483408616565243930) (lf 11745452171) (lf 11745452171)) (lf 123709622509781) (lf 3408175)) (node (node (lf 9731940491) (lf 6789068428839538032652) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286613) (lf 6789194543922755797030) (lf 33538930286613) (lf 33538930286613)) (lf 53332555800657) (lf 3416479)) (node (node (lf 5972893719) (lf 7674584203072756809742) (lf 5972893719) (lf 5972893719)) (lf 1450145) (lf 1958059) (lf 139654889193479)) (node (node (lf 1297089471455625232) (lf 936830091722719252) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 7583965201) (lf 7986798679) (lf 1008908577555300406))) (node (node (node (lf 303109) (lf 138553095815258) (lf 303109) (lf 303109)) (node (lf 1062944631225090188) (lf 7969930273233320935450) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 120410684874907) (lf 3473723)) (node (node (lf 3288473613) (lf 6789140486433576091660) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 855780690384879664) (lf 34638307581975) (lf 34638307581975)) (lf 15906709701) (lf 16912539702)) (node (node (lf 1269787) (lf 7969849201842958352398) (lf 1269787) (lf 1269787)) (lf 56630687948871) (lf 7449927727) (lf 9371954890327439704108)) (node (node (lf 99517413499043) (lf 6493974572352735019030) (lf 99517413499043) (lf 99517413499043)) (lf 14430134467) (lf 2056411) (lf 16912416822))) (node (node (node (lf 598033) (lf 1144052859924365424) (lf 598033) (lf 598033)) (node (lf 8781505959783715651726) (lf 7010591498306157215776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16980353243) (lf 3440987)) (node (node (lf 1812111379) (lf 5534689832924518449166) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 7969876246530466807864) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 135805189808295) (lf 138552693268564)) (node (node (lf 14832328853) (lf 5903651739295679725588) (lf 14832328853) (lf 14832328853)) (lf 14027399367) (lf 16175145137) (lf 1135024765519183918)) (node (node (lf 1035920284480454790) (lf 7969741119849947774998) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 121510599237843) (lf 1974497) (lf 1144052856300486714))) (node (node (node (lf 1646745) (lf 114355853721660) (lf 1646745) (lf 1646745)) (node (lf 11879686289) (lf 7969930276531855818784) (lf 11879686289) (lf 11879686289)) (lf 8523571287) (lf 3441009)) (node (node (lf 14295408787) (lf 8559964868217642598414) (lf 14295408787) (lf 14295408787)) (node (lf 69823216705583) (lf 8117540274411494113342) (lf 69823216705583) (lf 69823216705583)) (lf 1080992019110232232) (lf 1080987064797626464)) (node (node (lf 4228128791) (lf 7010510426915794632724) (lf 4228128791) (lf 4228128791)) (lf 6241787973) (lf 8121131093) (lf 138550545334324)) (node (node (lf 15637749927) (lf 7231979443291280621590) (lf 15637749927) (lf 15637749927)) (lf 1761367) (lf 3293453) (lf 16912416846)))) (node (node (node (node (lf 1138823) (lf 9372026971011221946454) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 8560036932408750424090) (lf 33538393350181) (lf 33538393350181)) (lf 123709622509721) (lf 3309873)) (node (node (lf 5301985295) (lf 6493929530858903093260) (lf 5301985295) (lf 5301985295)) (node (lf 93091568007182266614972436) (lf 8560118003799113007142) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 12986944727638820388896) (lf 3441023)) (node (node (lf 3825475609) (lf 7674638246268285353998) (lf 3825475609) (lf 3825475609)) (lf 13624713411) (lf 7584194605) (lf 8043591158634331406380)) (node (node (lf 15100813457) (lf 8560172037099036901396) (lf 15100813457) (lf 15100813457)) (lf 131956429430928) (lf 16577781975) (lf 139646433083446))) (node (node (node (lf 1351813) (lf 1135033564967780448) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 8560027928508030550048) (lf 26941189316623) (lf 26941189316623)) (lf 9224362949183415074970) (lf 3547567)) (node (node (lf 5436219409) (lf 8560036924712169029644) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136309) (lf 8560145030894435418160) (lf 66524279136309) (lf 66524279136309)) (lf 134156258181316) (lf 102263507845178)) (node (node (lf 50031738707987) (lf 8560172033800502018062) (lf 50031738707987) (lf 50031738707987)) (lf 1035937878814244998) (lf 16175194343) (lf 1144052855360962604)) (node (node (lf 11611218085) (lf 7674566193072293806102) (lf 11611218085) (lf 11611218085)) (lf 8043744303020015894674) (lf 1139548161054703836) (lf 1080966172667134010))) (node (node (node (lf 79791760605869320014184452) (lf 972859989528608790) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695688749) (lf 936836688792485920) (lf 62125695688749) (lf 62125695688749)) (lf 1135030266232520916) (lf 3318163)) (node (node (lf 10403111059) (lf 7010429358823966933006) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998078618) (lf 8560226100085774745656) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1108013067185733798) (lf 138552827486294)) (node (node (lf 14832279693) (lf 6125039689778361270292) (lf 14832279693) (lf 14832279693)) (lf 14564270277) (lf 811091) (lf 8486511175887282241582)) (node (node (lf 3288670247) (lf 7010555464011580047382) (lf 3288670247) (lf 3288670247)) (lf 121510599237829) (lf 3260675) (lf 1080981565829988430))) (node (node (node (lf 1006739467) (lf 990906273875329104) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 8560262115688654241824) (lf 3691421747) (lf 3691421747)) (lf 1040475) (lf 3391859)) (node (node (lf 14295670933) (lf 7231817309306648477710) (lf 14295670933) (lf 14295670933)) (node (lf 8523341871) (lf 8117504250012521594950) (lf 8523341871) (lf 8523341871)) (lf 909387) (lf 138553498271751)) (node (node (lf 516129) (lf 792714902304587796) (lf 516129) (lf 516129)) (lf 12249124504285802479684) (lf 16980549845) (lf 8855419039062914973748)) (node (node (lf 12416589993) (lf 8560145016600784257046) (lf 12416589993) (lf 12416589993)) (lf 119311441649815) (lf 3277077) (lf 8855419056655101018196))))) (node (node (node (node (node (lf 155655) (lf 1135033564162474068) (lf 155655) (lf 155655)) (node (lf 3959791659) (lf 8560181045397803286550) (lf 3959791659) (lf 3959791659)) (lf 1108003719927611542) (lf 3244321)) (node (node (lf 13624254603) (lf 6493893502061884063756) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 7010591500505180471332) (lf 12148170899) (lf 12148170899)) (lf 1843297) (lf 3408249)) (node (node (lf 83573018345606) (lf 6789122473134578204686) (lf 83573018345606) (lf 83573018345606)) (lf 139650796044462) (lf 109412288176133264657432618) (lf 1144037459715145824)) (node (node (lf 221199) (lf 8117360107336654782484) (lf 221199) (lf 221199)) (lf 100949364581849158054887438) (lf 2023543) (lf 1135030263480057908))) (node (node (node (lf 1597579) (lf 1135030266030194778) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 7969786158045244817434) (lf 97318390292621) (lf 97318390292621)) (lf 977398781112287384) (lf 3473719)) (node (node (lf 95667109314694) (lf 6493947545257412608012) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098979476296319140) (lf 8560181054193896308774) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123709622460577) (lf 138550143148078)) (node (node (lf 12416393367) (lf 7231952417295469838350) (lf 12416393367) (lf 12416393367)) (lf 1613893) (lf 1941677) (lf 1135023665873322028)) (node (node (lf 12013838499) (lf 5903651740395191353366) (lf 12013838499) (lf 12013838499)) (lf 5704933443) (lf 13872496543863466033208) (lf 138553095569462))) (node (node (node (lf 581639) (lf 1144037459111116896) (lf 581639) (lf 581639)) (node (lf 91277957943849737030778894) (lf 8560036935707285307424) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 6241869909) (lf 3457359)) (node (node (lf 10805715085) (lf 7674674273965792755724) (lf 10805715085) (lf 10805715085)) (node (lf 12416622761) (lf 882806686598266936) (lf 12416622761) (lf 12416622761)) (lf 1892455) (lf 8926462030)) (node (node (lf 14698111115) (lf 5903633724897170210836) (lf 14698111115) (lf 14698111115)) (lf 7047028807) (lf 1974385) (lf 95665565122606)) (node (node (lf 56628540137507) (lf 738672806287671318) (lf 56628540137507) (lf 56628540137507)) (lf 51133264076869) (lf 17114718399) (lf 1135026965347778618))) (node (node (node (lf 1253509) (lf 792723701014855716) (lf 1253509) (lf 1253509)) (node (lf 11215841098488869093392) (lf 8560145022098342395936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510272591) (lf 3457383)) (node (node (lf 7748434236364146507923) (lf 6493929531958414721038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423171021246464044) (lf 936857579513495612) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 66527500755017) (lf 1008926169741606919)) (node (node (lf 120956615032972) (lf 7674566191972782178324) (lf 120956615032972) (lf 120956615032972)) (lf 1663051) (lf 2007219) (lf 1135039059170557998)) (node (node (lf 7046766629) (lf 828744798835245078) (lf 7046766629) (lf 7046766629)) (lf 134704738771093) (lf 3211529) (lf 138553095569486)))) (node (node (node (node (lf 286731) (lf 8265123247394833252438) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 8560262110191096102934) (lf 12550774955) (lf 12550774955)) (lf 66526963769431) (lf 3162407)) (node (node (lf 13624369291) (lf 8559928838321111941132) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 8117396144929766834212) (lf 1482805) (lf 1482805)) (lf 6510288977) (lf 3506553)) (node (node (lf 1677910037) (lf 8117288046444081840142) (lf 1677910037) (lf 1677910037)) (lf 12416589985) (lf 1941675) (lf 139646903238776)) (node (node (lf 516119) (lf 7969822183543728963604) (lf 516119) (lf 516119)) (lf 62128917192783) (lf 8121147447) (lf 138550545678388))) (node (node (node (lf 7158066364012550996100) (lf 1080983765390327898) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 855768595756974106) (lf 792728653582860428) (lf 792728653582860428)) (lf 6107586635) (lf 3309881)) (node (node (lf 3288473615) (lf 7674566187574735667212) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930791) (lf 7674674293757002055728) (lf 34638441930791) (lf 34638441930791)) (lf 843875) (lf 123154362794038)) (node (node (lf 14563942553) (lf 7231979438893234110478) (lf 14563942553) (lf 14563942553)) (lf 14295834821) (lf 7584211023) (lf 1135026964408254508)) (node (node (lf 1351717) (lf 7674539171474529533974) (lf 1351717) (lf 1351717)) (lf 14295916739) (lf 1007675) (lf 1144037459110920246))) (node (node (node (lf 1630343) (lf 1144052859253276774) (lf 1630343) (lf 1630343)) (node (lf 7010555477762724118670) (lf 7231916398394055458848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 15101305051) (lf 3473749)) (node (node (lf 14027202705) (lf 972854491232043020) (lf 14027202705) (lf 14027202705)) (node (lf 34638710399003) (lf 7674701319752812838968) (lf 34638710399003) (lf 34638710399003)) (lf 108203214782563297027211302) (lf 139647037456462)) (node (node (lf 10805797005) (lf 7674521155976508391444) (lf 10805797005) (lf 10805797005)) (lf 7047094345) (lf 13577312605488510795824) (lf 138550142681134)) (node (node (lf 127005338427555) (lf 7010510428015306260502) (lf 127005338427555) (lf 127005338427555)) (lf 102762974726248130400632900) (lf 2089185) (lf 9371954898024021098554))) (node (node (node (lf 1384593) (lf 972874283179769904) (lf 1384593) (lf 1384593)) (node (lf 11879702673) (lf 7674737335355692335136) (lf 11879702673) (lf 11879702673)) (lf 794703) (lf 3285391)) (node (node (lf 10182981059645083369476) (lf 7674521152677973508110) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228341815) (lf 7969930293024530235454) (lf 4228341815) (lf 4228341815)) (lf 13282196222757367775272) (lf 119855693889626)) (node (node (lf 4228128795) (lf 6789140490831622602772) (lf 4228128795) (lf 4228128795)) (lf 14698504387) (lf 2056371) (lf 138550545137716)) (node (node (lf 11342766245) (lf 855766396733718550) (lf 11342766245) (lf 11342766245)) (lf 9002984002601856041108) (lf 3195149) (lf 138553498271822)))) (node (node (node (node (lf 1204357) (lf 9371954913417183887446) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 7674566195271317061658) (lf 12550758563) (lf 12550758563)) (lf 119311441764553) (lf 3457327)) (node (node (lf 11610988683) (lf 7674512144379207122956) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 8117360117232259432486) (lf 31339638464533) (lf 31339638464533)) (lf 53332555800609) (lf 3359103)) (node (node (lf 2214797333) (lf 8117315068041846112270) (lf 2214797333) (lf 2214797333)) (lf 104465954111648) (lf 1663147) (lf 139654889267326)) (node (node (lf 1319065) (lf 1044916484390223892) (lf 1319065) (lf 1319065)) (lf 62128917192777) (lf 7986798647) (lf 138550947823670))) (node (node (node (lf 565253) (lf 1144034160576233562) (lf 565253) (lf 565253)) (node (lf 1062946280693858444) (lf 8560226083593100328986) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1126020867820241098) (lf 3522875)) (node (node (lf 5435957261) (lf 7010501415318493364236) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 1044931877553012784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906709669) (lf 139646903238710)) (node (node (lf 3959644179) (lf 8117423154432903200782) (lf 3959644179) (lf 3959644179)) (lf 127008023060679) (lf 8523735119) (lf 1135033561478119468)) (node (node (lf 11611185315) (lf 6789122477532624715798) (lf 11611185315) (lf 11611185315)) (lf 14430134419) (lf 2056379) (lf 139646433427510))) (node (node (node (lf 335897) (lf 139654889193592) (lf 335897) (lf 335897)) (node (lf 8781505959783715618958) (lf 7674674284960909033504) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15101305045) (lf 3473755)) (node (node (lf 5570224147) (lf 5682263785514463297550) (lf 5570224147) (lf 5570224147)) (node (lf 94905178124557991190806554) (lf 8117450199120411656248) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1108016365787996358) (lf 1144030862511161428)) (node (node (lf 14832328845) (lf 6493947549655459119124) (lf 14832328845) (lf 14832328845)) (lf 14564270279) (lf 8892402629997261095088) (lf 8265123225404600696878)) (node (node (lf 1035923583082487942) (lf 8560036930209727168534) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119311307530437) (lf 139654890127584) (lf 1008922871206674510))) (node (node (node (lf 1646761) (lf 118753900298300) (lf 1646761) (lf 1646761)) (node (lf 16174686381) (lf 8117504229121800667168) (lf 16174686381) (lf 16174686381)) (lf 745559) (lf 3457393)) (node (node (lf 117110136283283) (lf 5903651735997144842254) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309039) (lf 8560262132181328658494) (lf 4228309039) (lf 4228309039)) (lf 893027) (lf 123154228772960)) (node (node (lf 270359) (lf 7674593213570546450452) (lf 270359) (lf 270359)) (lf 5436383245) (lf 8121131061) (lf 1135023666410192948)) (node (node (lf 11879653541) (lf 7674701301061115166742) (lf 11879653541) (lf 11879653541)) (lf 48934106587159) (lf 3178773) (lf 139654889193550)))) (node (node (node (node (lf 1204359) (lf 138552827379798) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 6789194537325686030362) (lf 26941055082509) (lf 26941055082509)) (lf 123709622493385) (lf 3424565)) (node (node (lf 96216999387275) (lf 7010438364923710062604) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740197) (lf 1044926379994873894) (lf 101716973740197) (lf 101716973740197)) (lf 123709890961617) (lf 3473791)) (node (node (lf 5972959257) (lf 7969786151448175050766) (lf 5972959257) (lf 5972959257)) (lf 14161584323) (lf 892973) (lf 8264952087519248678956)) (node (node (lf 1843361) (lf 8560181044298291658772) (lf 1843361) (lf 1843361)) (lf 1080987069898621072) (lf 139654554501334) (lf 1008922871206674486))) (node (node (node (lf 1613957) (lf 9371981940512506298464) (lf 1613957) (lf 1613957)) (node (lf 34637904994319) (lf 6494001599448057430048) (lf 34637904994319) (lf 34637904994319)) (lf 1126020317460381850) (lf 3260741)) (node (node (lf 9731956877) (lf 7010555458514021908492) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136297) (lf 7674728336952530599984) (lf 66524279136297) (lf 66524279136297)) (lf 134156258181284) (lf 138550948438074)) (node (node (lf 50031738707979) (lf 7969930266636251168782) (lf 50031738707979) (lf 50031738707979)) (lf 1646665) (lf 16175194287) (lf 810743594062610478)) (node (node (lf 12148088997) (lf 7969714098252183502870) (lf 12148088997) (lf 12148088997)) (lf 1744981) (lf 2089087) (lf 138550947987514))) (node (node (node (lf 1187975) (lf 972862188551864346) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 1044923081459990560) (lf 62125695688745) (lf 62125695688745)) (lf 6510305367) (lf 3440993)) (node (node (lf 12013723795) (lf 8559955861018387841038) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998013082) (lf 8117540271112959230008) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1108016365720617126) (lf 138552827502678)) (node (node (lf 87971266199692) (lf 6493974571253223391252) (lf 87971266199692) (lf 87971266199692)) (lf 15638012101) (lf 811059) (lf 8855446057362144362542)) (node (node (lf 3825541159) (lf 7674638250666331865110) (lf 3825541159) (lf 3825541159)) (lf 134705007239381) (lf 3416479) (lf 138552827101262))) (node (node (node (lf 1812045835) (lf 990910671921840216) (lf 1812045835) (lf 1812045835)) (node (lf 3959857203) (lf 6789194542823244169252) (lf 3959857203) (lf 3959857203)) (lf 8523538511) (lf 3424627)) (node (node (lf 7822230218758660702340) (lf 7674539167076483022862) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819325103) (lf 8117540284307098763344) (lf 12819325103) (lf 12819325103)) (lf 909355) (lf 138553498591328)) (node (node (lf 1812127759) (lf 7010555462912068419604) (lf 1812127759) (lf 1812127759)) (lf 12249124497688330010636) (lf 16980549813) (lf 981883682867068980)) (node (node (lf 15637815465) (lf 7674728322658879438870) (lf 15637815465) (lf 15637815465)) (lf 1108004270019068102) (lf 3293461) (lf 1135026967092609108))))) (node (node (node (node (node (lf 286727) (lf 1135039061720694868) (lf 286727) (lf 286727)) (node (lf 3959808043) (lf 7969930271034297679894) (lf 3959808043) (lf 3959808043)) (lf 1777753) (lf 3277089)) (node (node (lf 10403045515) (lf 6789041407241773760524) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 7231952429390097743908) (lf 12550824099) (lf 12550824099)) (lf 6510321753) (lf 3424633)) (node (node (lf 963853893275631750) (lf 720654009731645454) (lf 963853893275631750) (lf 963853893275631750)) (lf 1564857) (lf 1958125) (lf 138553901228134)) (node (node (lf 516123) (lf 8560081965106489327636) (lf 516123) (lf 516123)) (lf 1712209) (lf 8523817079) (lf 9371954894725486215220))) (node (node (node (lf 1335443) (lf 9371954915616207143002) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 8560081968405024210970) (lf 95119232770189) (lf 95119232770189)) (lf 1008925627905540248) (lf 3178809)) (node (node (lf 1187857) (lf 6493974566855176880140) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 8560226090190170095654) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15101272225) (lf 138550545784884)) (node (node (lf 14563877015) (lf 7674674275065304383502) (lf 14563877015) (lf 14563877015)) (lf 11953868501719538221060) (lf 16980484269) (lf 1135024765384966188)) (node (node (lf 11476983971) (lf 6493947550754970746902) (lf 11476983971) (lf 11476983971)) (lf 5704933395) (lf 13872496542763149099064) (lf 1144034160575987766))) (node (node (node (lf 1171591) (lf 1144052858850623584) (lf 1171591) (lf 1171591)) (node (lf 97318524510375) (lf 6789194540624220913696) (lf 97318524510375) (lf 97318524510375)) (lf 6510321749) (lf 3375445)) (node (node (lf 11879456909) (lf 8560117989505461846028) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 936849882932019256) (lf 12416622745) (lf 12416622745)) (lf 57731273252903) (lf 16912523342)) (node (node (lf 14698373275) (lf 6493929535256949604372) (lf 14698373275) (lf 14698373275)) (lf 5436416069) (lf 62129454063665) (lf 138550142484526)) (node (node (lf 56628540203047) (lf 7010501420816051503126) (lf 56628540203047) (lf 56628540203047)) (lf 51133264076821) (lf 1148555360443678910) (lf 9371927876426256826426))) (node (node (node (lf 1384581) (lf 855780692867924016) (lf 1384581) (lf 1384581)) (node (lf 11216124826914660876304) (lf 7674728328156437577760) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8523620439) (lf 3309929)) (node (node (lf 1220629) (lf 6789077437138304417806) (lf 1220629) (lf 1220629)) (node (lf 173726931255340) (lf 1044949469739221052) (lf 173726931255340) (lf 173726931255340)) (lf 66527500754985) (lf 1008926172358901850)) (node (node (lf 120957017686156) (lf 7969714097152671875092) (lf 120957017686156) (lf 120957017686156)) (lf 647243) (lf 2023635) (lf 138550143025198)) (node (node (lf 3825606697) (lf 7010591492808599076886) (lf 3825606697) (lf 3825606697)) (lf 9003002018649834406084) (lf 3227913) (lf 1144034160575987790)))) (node (node (node (node (lf 286739) (lf 1135026967226826838) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 8560280124589605617686) (lf 11745452195) (lf 11745452195)) (lf 66526963769429) (lf 3457325)) (node (node (lf 1155085) (lf 5903624713299868942348) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 855774093315112996) (lf 33538661834773) (lf 33538661834773)) (lf 6510288929) (lf 3187075)) (node (node (lf 2214797335) (lf 8560009904213916385294) (lf 2214797335) (lf 2214797335)) (lf 1515697) (lf 2056431) (lf 139654889193477)) (node (node (lf 516111) (lf 8117396136133673811988) (lf 516111) (lf 516111)) (lf 7583965257) (lf 8523800679) (lf 1144013269855305780))) (node (node (node (lf 106501) (lf 1135039062123348058) (lf 106501) (lf 106501)) (node (lf 1062946280693907620) (lf 7674701303260138422298) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 104576584816600607743361050) (lf 3391803)) (node (node (lf 5435957263) (lf 8117288045344570212364) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930775) (lf 7969822198936891752496) (lf 34638441930775) (lf 34638441930775)) (lf 811075) (lf 8926462006)) (node (node (lf 14564139161) (lf 7305766415188206534670) (lf 14564139161) (lf 14564139161)) (lf 954873085387358340) (lf 7584210991) (lf 9371927868729675431980)) (node (node (lf 88253503491431971867082756) (lf 8559982887014198624278) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14295916691) (lf 2072827) (lf 138553900974134))) (node (node (node (lf 204807) (lf 138554572210288) (lf 204807) (lf 204807)) (node (lf 8781505959783715651750) (lf 7674638256163890004000) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 139103053766869) (lf 3211609)) (node (node (lf 7674638256168252850316) (lf 7674728317161321299980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33539064422427) (lf 8117423177522647384120) (lf 33539064422427) (lf 33539064422427)) (lf 131407277777095) (lf 1008922873824018516)) (node (node (lf 14832378011) (lf 7969669061156398088212) (lf 14832378011) (lf 14832378011)) (lf 7047159881) (lf 13577312604388730732592) (lf 1135023666007539758)) (node (node (lf 783718705347707014) (lf 7231871356900223533078) (lf 783718705347707014) (lf 783718705347707014)) (lf 102762974726248130400632852) (lf 2072817) (lf 1135039059975864378))) (node (node (node (lf 1646737) (lf 855785090914435128) (lf 1646737) (lf 1646737)) (node (lf 16174686383) (lf 8117459193125526880288) (lf 16174686383) (lf 16174686383)) (lf 1040481) (lf 3375473)) (node (node (lf 10182981059645284720644) (lf 7969669057857863204878) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 69823216705591) (lf 8117504245614475083838) (lf 69823216705591) (lf 69823216705591)) (lf 16175145191) (lf 138553095921754)) (node (node (lf 270363) (lf 7674584206371291693076) (lf 270363) (lf 270363)) (lf 14698504331) (lf 1728691) (lf 1135009372758818868)) (node (node (lf 11879653543) (lf 936831191234347030) (lf 11879653543) (lf 11879653543)) (lf 9003002017000365523092) (lf 3244301) (lf 1144037459110920270)))) (node (node (node (node (lf 1335429) (lf 1135033564296691798) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 8560009910810986151962) (lf 12550758539) (lf 12550758539)) (lf 119311441764505) (lf 3211569)) (node (node (lf 11611021453) (lf 8559955859918876213260) (lf 11611021453) (lf 11611021453)) (node (lf 33538661720085) (lf 8560081975002093977638) (lf 33538661720085) (lf 33538661720085)) (lf 53332555735073) (lf 3383707)) (node (node (lf 3825410069) (lf 792711603769704462) (lf 3825410069) (lf 3825410069)) (lf 4765294659) (lf 1126030764565676202) (lf 783720896786710572)) (node (node (lf 15100813465) (lf 7674701299961603538964) (lf 15100813465) (lf 15100813465)) (lf 131956429430984) (lf 17114783975) (lf 123151745400886))) (node (node (node (lf 1155205) (lf 1144052858447970394) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 6493992592248802672672) (lf 1433647) (lf 1433647)) (lf 1126020867820241050) (lf 3309885)) (node (node (lf 3288604689) (lf 7674584201973245181964) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 7674701315354766327856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15637979301) (lf 102263641718842)) (node (node (lf 3959644171) (lf 8560145012202737745934) (lf 3959644171) (lf 3959644171)) (lf 127008023044291) (lf 8523735087) (lf 1135039059036340268)) (node (node (lf 12148056227) (lf 720658407778156566) (lf 12148056227) (lf 12148056227)) (lf 14698569923) (lf 16980549853) (lf 139654889193526))) (node (node (node (lf 598041) (lf 828739303894351884) (lf 598041) (lf 598041)) (node (lf 8781505959233624260750) (lf 8560118000500578123808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16980386013) (lf 3539291)) (node (node (lf 10134659219) (lf 5903624714399380570126) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 7674737348549831868472) (lf 105015911276699) (lf 105015911276699)) (lf 1108016365787996326) (lf 1008923973335646294)) (node (node (lf 14832378005) (lf 7674539170375017906196) (lf 14832378005) (lf 14832378005)) (lf 15638012103) (lf 974947) (lf 1135026964542472238)) (node (node (lf 1035923583015338118) (lf 6789194535126662774806) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 119311307530389) (lf 3162371) (lf 138552692867150))) (node (node (node (lf 7379454317793767374980) (lf 120952923586620) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8855234388183685070992) (lf 8560226086891635212320) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8523571279) (lf 3482023)) (node (node (lf 12147957909) (lf 6493947546356924235790) (lf 12147957909) (lf 12147957909)) (node (lf 69823216672815) (lf 8560280146579838173246) (lf 69823216672815) (lf 69823216672815)) (lf 892971) (lf 138553498271749)) (node (node (lf 4228128783) (lf 8560036929110215540756) (lf 4228128783) (lf 4228128783)) (lf 6241787917) (lf 7852433461) (lf 1135024765921837108)) (node (node (lf 12416524453) (lf 7969849206241004863510) (lf 12416524453) (lf 12416524453)) (lf 48934106488855) (lf 3195157) (lf 1135024768069320788)))) (node (node (node (node (lf 1597575) (lf 1144052858179534934) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 792718200839471130) (lf 33538393350157) (lf 33538393350157)) (lf 123709622493337) (lf 3359031)) (node (node (lf 783705509597364358) (lf 7231799293808627335180) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 7674701309857208188966) (lf 101716973625493) (lf 101716973625493)) (lf 15101305049) (lf 3539327)) (node (node (lf 5973155865) (lf 8117360104038119899150) (lf 5973155865) (lf 5973155865)) (lf 13624729795) (lf 1974509) (lf 138550008266796)) (node (node (lf 87650737709102135901454371) (lf 8560226080294565445652) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1080987069898621072) (lf 66527500640313) (lf 1035945568885194806))) (node (node (node (lf 122887) (lf 1135039062526001248) (lf 122887) (lf 122887)) (node (lf 34637770711055) (lf 6789149504627947126816) (lf 34637770711055) (lf 34637770711055)) (lf 1810525) (lf 3342661)) (node (node (lf 10805715087) (lf 7674638245168773726220) (lf 10805715087) (lf 10805715087)) (node (lf 66524279136281) (lf 7969930285327948841008) (lf 66524279136281) (lf 66524279136281)) (lf 129757942939812) (lf 1144016568860000314)) (node (node (lf 12550627475) (lf 8560226076996030562318) (lf 12550627475) (lf 12550627475)) (lf 4899528773) (lf 17114718439) (lf 1135006073821233198)) (node (node (lf 12148121765) (lf 8117288050842128351254) (lf 12148121765) (lf 12148121765)) (lf 51133264076883) (lf 14093884496544902529086) (lf 8265096210403906191418))) (node (node (node (lf 1253511) (lf 792721501991600160) (lf 1253511) (lf 1253511)) (node (lf 62125695688721) (lf 7674701306558673305632) (lf 62125695688721) (lf 62125695688721)) (lf 6510305359) (lf 3490145)) (node (node (lf 14161207443) (lf 5682272792713718054926) (lf 14161207443) (lf 14161207443)) (node (lf 1126002723126591642) (lf 8560262128882793775160) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1908841) (lf 1144031962022789206)) (node (node (lf 990879889287708812) (lf 6789122476433113088020) (lf 990879889287708812) (lf 990879889287708812)) (lf 14564335817) (lf 111830139851395718072385586) (lf 1135030263077404718)) (node (node (lf 7046766631) (lf 7969786155846221561878) (lf 7046766631) (lf 7046766631)) (lf 121510599237781) (lf 3482023) (lf 1144031961552699470))) (node (node (node (lf 9597722763) (lf 1044953867785887832) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 792723698397610020) (lf 3959873587) (lf 3959873587)) (lf 712783) (lf 3473779)) (node (node (lf 1237015) (lf 8559982882616152113166) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 8560262142076933308496) (lf 17114325179) (lf 17114325179)) (lf 811083) (lf 1144037459110920197)) (node (node (lf 4228079639) (lf 7231916391796985692180) (lf 4228079639) (lf 4228079639)) (lf 12249124504285802479628) (lf 2007253) (lf 1135026964945125428)) (node (node (lf 15637881001) (lf 8117450180428713984022) (lf 15637881001) (lf 15637881001)) (lf 972895731106496662) (lf 3326229) (lf 9371927890719907987540))))) (node (node (node (node (node (lf 548871) (lf 138552693162068) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 8117504223624242528278) (lf 11745468587) (lf 11745468587)) (lf 53332287348821) (lf 3391779)) (node (node (lf 11476787339) (lf 7010402336126691033100) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 7674674287159932289060) (lf 12550824083) (lf 12550824083)) (lf 6510321745) (lf 3449251)) (node (node (lf 117657945956486) (lf 7010483402019495477262) (lf 117657945956486) (lf 117657945956486)) (lf 1564849) (lf 2056429) (lf 138554572316784)) (node (node (lf 4228046863) (lf 7231952420594004721684) (lf 4228046863) (lf 4228046863)) (lf 6510223439) (lf 8121147495) (lf 1135033562014990388))) (node (node (node (lf 1597587) (lf 1135033564565127258) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 7674674281662374150170) (lf 97318390243469) (lf 97318390243469)) (lf 1008925627771322520) (lf 3227961)) (node (node (lf 1140973581) (lf 7010483400919983849484) (lf 1140973581) (lf 1140973581)) (node (lf 1098977826827436180) (lf 828759092486406192) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101206689) (lf 1144013270325116980)) (node (node (lf 12416393365) (lf 855761998687207438) (lf 12416393365) (lf 12416393365)) (lf 117111478853827) (lf 7584211047) (lf 8265123224305089069100)) (node (node (lf 12013854883) (lf 7010456384819777716246) (lf 12013854883) (lf 12013854883)) (lf 14430150867) (lf 1040507) (lf 1035951066443415606))) (node (node (node (lf 1237127) (lf 1135039062928654438) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 792721499374354464) (lf 105015240155303) (lf 105015240155303)) (lf 1567305453124927572) (lf 3391829)) (node (node (lf 14026940557) (lf 855760899175579660) (lf 14026940557) (lf 14026940557)) (node (lf 101716906541208) (lf 972878680487854136) (lf 101716906541208) (lf 101716906541208)) (lf 108203214782563847118798918) (lf 16912072711)) (node (node (lf 981886983751221386) (lf 6789077440436839301140) (lf 981886983751221386) (lf 981886983751221386)) (lf 7047028805) (lf 13577312605488510992464) (lf 8264979110216524578862)) (node (node (lf 88858040197222780681601030) (lf 6494001593950499291158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 48933972254741) (lf 2089213) (lf 8855446063959214129210))) (node (node (node (lf 1646725) (lf 936845486160740400) (lf 1646725) (lf 1646725)) (node (lf 11879702701) (lf 8117450185926272122912) (lf 11879702701) (lf 11879702701)) (lf 794711) (lf 3391851)) (node (node (lf 10182836929063844724740) (lf 675618013457858574) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564735) (lf 7674728344649111994430) (lf 1564735) (lf 1564735)) (lf 66528037642313) (lf 1080983764853276677)) (node (node (lf 2214813719) (lf 8560009907512451268628) (lf 2214813719) (lf 2214813719)) (lf 745547) (lf 2023603) (lf 1144009971320422446)) (node (node (lf 7046832169) (lf 7674674279463350894614) (lf 7046832169) (lf 7046832169)) (lf 8117540287063797563540) (lf 3260681) (lf 1035951066443415630)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371927891819419615318) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 6493974574551758274586) (lf 12550791339) (lf 12550791339)) (lf 103971162662587912732344344) (lf 3359023)) (node (node (lf 9887652990688889487364) (lf 6493920523659648335884) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286629) (lf 936838887815741476) (lf 33538930286629) (lf 33538930286629)) (lf 6510223393) (lf 3219847)) (node (node (lf 3825410071) (lf 7010501416418004992014) (lf 3825410071) (lf 3825410071)) (lf 1515681) (lf 1958091) (lf 139654889250942)) (node (node (lf 1318945) (lf 8560117993903508357140) (lf 1318945) (lf 1318945)) (lf 7584096337) (lf 8523800631) (lf 1144052855897833524))) (node (node (node (lf 172037) (lf 9372026973210245202010) (lf 172037) (lf 172037)) (node (lf 1062946280693907596) (lf 7674737332057157451802) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 121510733373595) (lf 3440955)) (node (node (lf 2214731789) (lf 8560009903114404757516) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 8560118009296671146032) (lf 31339772698647) (lf 31339772698647)) (lf 811043) (lf 16912523318)) (node (node (lf 7969822190145161576596) (lf 7674701296663068655630) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1630279) (lf 8523735143) (lf 1135030262943186988)) (node (node (lf 95119098552483) (lf 6125039690877872898070) (lf 95119098552483) (lf 95119098552483)) (lf 14698602707) (lf 2089211) (lf 138554572144694))) (node (node (node (lf 335889) (lf 1144046255204139120) (lf 335889) (lf 335889)) (node (lf 8781442908838841073806) (lf 8560081971703559094304) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14832853205) (lf 3227993)) (node (node (lf 1543675923) (lf 8560226075896518934540) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 8560145035292481929272) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 128108608413863) (lf 116556286296071)) (node (node (lf 10403094669) (lf 8559964871516177481748) (lf 10403094669) (lf 10403094669)) (lf 13490512069) (lf 16175145169) (lf 8265105211006091182126)) (node (node (lf 8486285992611741450374) (lf 7674593214670058078230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 102762974726248130400518164) (lf 2072801) (lf 138550948331578))) (node (node (node (lf 1384601) (lf 972878681226281016) (lf 1384601) (lf 1384601)) (node (lf 11879686313) (lf 8560181050895361425440) (lf 11879686313) (lf 11879686313)) (lf 6107619407) (lf 3408241)) (node (node (lf 12147925139) (lf 8117243010447808053262) (lf 12147925139) (lf 12147925139)) (node (lf 4228341807) (lf 8560226103384309628990) (lf 4228341807) (lf 4228341807)) (lf 15638257865) (lf 1144034161180262490)) (node (node (lf 2214780943) (lf 6494001592850987663380) (lf 2214780943) (lf 2214780943)) (lf 119860392116362) (lf 1126035163149123762) (lf 1008905279020580916)) (node (node (lf 12416524455) (lf 1044917583901851670) (lf 12416524455) (lf 12416524455)) (lf 9003002018649834291348) (lf 3260685) (lf 138554572144718)))) (node (node (node (node (lf 1597573) (lf 1135039061854912598) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 6494001596149522546714) (lf 1417261) (lf 1417261)) (lf 123709622509769) (lf 3260721)) (node (node (lf 774698310208405636) (lf 6124994649384040972300) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 7674674288259443916838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332287299617) (lf 3408255)) (node (node (lf 5972893717) (lf 7010555459613533536270) (lf 5972893717) (lf 5972893717)) (lf 13356277955) (lf 925805) (lf 1135002775152082988)) (node (node (lf 1319057) (lf 8560145015501272629268) (lf 1319057) (lf 1319057)) (lf 131955422724240) (lf 17114783959) (lf 16912072758))) (node (node (node (lf 1220741) (lf 8855473106447699329120) (lf 1220741) (lf 1220741)) (node (lf 34637904994343) (lf 7010501426313609642016) (lf 34637904994343) (lf 34637904994343)) (lf 1126020867820175514) (lf 3350935)) (node (node (lf 5436088337) (lf 7674593209172499939340) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 8117423173124600873008) (lf 1515577) (lf 1515577)) (lf 15906414757) (lf 1008908580172857402)) (node (node (lf 6107389979) (lf 7674728318260832927758) (lf 6107389979) (lf 6107389979)) (lf 963880284776317062) (lf 7449731119) (lf 138550008807468)) (node (node (lf 99517413531813) (lf 7010483406417541988374) (lf 99517413531813) (lf 99517413531813)) (lf 14698569875) (lf 16980484317) (lf 1008908577555464250))) (node (node (node (lf 598057) (lf 1130517865746268182) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 855771894291857440) (lf 1450033) (lf 1450033)) (lf 16980353237) (lf 3277149)) (node (node (lf 10403094675) (lf 6493920524759159963662) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078634) (lf 8117504242315940200504) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1071984270166769830) (lf 117656670634070)) (node (node (lf 14832377997) (lf 8559982885914686996500) (lf 14832377997) (lf 14832377997)) (lf 14027399365) (lf 974931) (lf 9371927869829187059758)) (node (node (lf 1384489) (lf 792716001816215574) (lf 1384489) (lf 1384489)) (lf 121510330785989) (lf 3227907) (lf 1008923970718318670))) (node (node (node (lf 1138699) (lf 972881979761164350) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8117540257918819696672) (lf 1466419) (lf 1466419)) (lf 745551) (lf 3359091)) (node (node (lf 14295441557) (lf 7010456380421731205134) (lf 14295441557) (lf 14295441557)) (node (lf 8523341879) (lf 7969930297422576746566) (lf 8523341879) (lf 8523341879)) (lf 909411) (lf 138553498574944)) (node (node (lf 270351) (lf 6789194534027151147028) (lf 270351) (lf 270351)) (lf 6241689613) (lf 2072821) (lf 8265123228703135580212)) (node (node (lf 15637749925) (lf 8117423158830949711894) (lf 15637749925) (lf 15637749925)) (lf 135804250415303) (lf 3227925) (lf 8265123246295321624660)))) (node (node (node (node (lf 1204363) (lf 8486511200076538052698) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 7010555466210603302938) (lf 33538124849165) (lf 33538124849165)) (lf 1008925627905638600) (lf 3408183)) (node (node (lf 79174434898054) (lf 7674521151578461880332) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025317) (lf 8117423167627042734118) (lf 134702591025317) (lf 134702591025317)) (lf 15101305041) (lf 138550008913964)) (node (node (lf 10268893333) (lf 8560081961807954444302) (lf 10268893333) (lf 10268893333)) (lf 14161600707) (lf 16175177901) (lf 1008900880974069804)) (node (node (lf 11208532131) (lf 8560262109091584475156) (lf 11208532131) (lf 11208532131)) (lf 5839167571) (lf 13872496543863466164312) (lf 138552827101238))) (node (node (node (lf 188423) (lf 9372026976508780085344) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 7674593220167616217120) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 53332555817045) (lf 3440973)) (node (node (lf 11879456911) (lf 8560081960708442816524) (lf 11879456911) (lf 11879456911)) (node (lf 11511025036863824265240) (lf 8560226095687728234544) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 134155989450916) (lf 1144016568994218042)) (node (node (lf 14698111123) (lf 8560262105793049591822) (lf 14698111123) (lf 14698111123)) (lf 5436416071) (lf 16040911023) (lf 837765192095285294)) (node (node (lf 6641602578041397330052) (lf 8560009908611962896406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 48933972369429) (lf 17114783983) (lf 1135024766324490298))) (node (node (node (lf 1646727) (lf 87967574491168) (lf 1646727) (lf 1646727)) (node (lf 62125695672361) (lf 7969849211738563002400) (lf 62125695672361) (lf 62125695672361)) (lf 8523620443) (lf 3359079)) (node (node (lf 12013756563) (lf 5903633721598635327502) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 936853181466918972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66528037642343) (lf 1008926169741606917)) (node (node (lf 120957017735316) (lf 720657308266528788) (lf 120957017735316) (lf 120957017735316)) (lf 15638077641) (lf 2023669) (lf 9371954891426951331886)) (node (node (lf 3288670245) (lf 8117360108436166410262) (lf 3288670245) (lf 3288670245)) (lf 134704738771141) (lf 3514795) (lf 1008926169741606990))) (node (node (node (lf 10403029131) (lf 5534662810227242549260) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 7010555471708161441828) (lf 12550840499) (lf 12550840499)) (lf 1040471) (lf 3252619)) (node (node (lf 5838921751) (lf 6125039686479826386958) (lf 5838921751) (lf 5838921751)) (node (lf 17114325167) (lf 8560280156475442823248) (lf 17114325167) (lf 17114325167)) (lf 811051) (lf 1144037459580928096)) (node (node (lf 221207) (lf 7674638249566820237332) (lf 221207) (lf 221207)) (lf 12249124504285802430476) (lf 2007221) (lf 9371927873127721943092)) (node (node (lf 1400875) (lf 7674737329858134196246) (lf 1400875) (lf 1400875)) (lf 1108004270019068054) (lf 3162391) (lf 1135030265627541588))))))
set_option maxRecDepth 524288 in
private def p18003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d8e5b185c4976f04840814bb585fe17125d9c5f50bc12ec60de8baf8a4613025d6c2fd17452eae29083ee9753082c5874ba784fe15ba5d2c08701452e8e1058b3e97430c6c1964b9985f62cd25adc4d309b2141429f8b5b173207325cfc53f09a52e760d181be9737051416e4b99833e12ea5cbc317066d2e5629e859506a60d842694211874e0f9204dc211013609425c9c1f103990cc6198859f172319643404b8f810a02725c6c0d91717048c0814b8984162d625b8c1fd09e12d8e288842095e70944129820d03a118263048058941729e4505817115e52d5e04280a296a306f41514b35841e2c3a591c57d09712c06042809e84d309ac13480748d2b0ea4219469184e209bc03a468d81b2040a343c571081a167a132c0590c120992342c3af086519fe0fd84f08cfb02fc05046778812167a1c0c537070119d62d88b008ce700e459a43318b220cc21ccc2ed073119ae28f8b708ccb14b45ab465f85d22d420d6c30f1645039e01780e6806300c40d6432580660c92047c02d011d040601f8100838f01040e340ed805e03b20e4c041039103ae01780ea81d300bc07444c9895613220cec6910339191e34886468bc71a542f146598d2a197a30ec6950c39003e335800e8c7719ac31d45ef8cd617ba30bc66b0c2d175e33f85d68bef19fc2fb45038cea140a324c6750ce518f634386848c371a1c30d46378d0e192231ac6370c79186632c86648c17196431a46098cb21862303c6590c11175634685d48bd31a34305455d8cfa15722f1c6770ab90676303819c80b317a402c45e18bc601622ecc5e100b1003e2ec800e8baf175c00742cf8b560b3a169c5ab05a50b462d582d0885b16a42164b4f808e2d3a5a5c04516c52d260f58b48960f01245a545ad8b5a2c1a5a2c04b16892d760238b5c968316c45a04b3f8b662cfa590c1fd1641073602481cc839f01240e741d1809207420eac04903a90ce60258338866f012c19b45c58b5e17120e9c04903a510de2d88436886b16c421a42df8b660b7a21dc5b1087510ce2d88432887316c421c40a3808a028a082c047020904260238108820f011c08340a1808a028204ec0450139027e022809e812f00d404b40fb806e03ea081c047020506fe01c81be865b00ec19642d98b660b622dcc5ad0b7117562ea800e970f02d405c8a5287630854109856f07620ecc0154b8582ca057c03f809697070114024824e970316a42d587c296ff120423f87da96fb16a42d3883496f7012c1fe4b7996ee11a423287da96ef1fac23d881096eb2dd4234845f0fc52dd63f58475104514c625585310b260714264460d8cea1832321c6750c852dce144856e96e309cc1194b6f806e00e458b4b1b96361572307c6950c1d1a3e29c84d48bcb19fc2f280588bff1a342ff46798d2219e42ae45e78bce0162326c64d0beb1a3c2fa47dd80b2023c2f585e28c9f193c33f86038c0606423ebc7d708b6117422f87dc8faf1f5c3f6846f10251f5e23884750fad2db63ef847b10152dae5b5844108861ffa5b5c823088a1fea310c6870c4119ee343867b0ab917ae34785ea96d30c8c1e546398c8a0f322f3c5e701d219ac2fc43ef8b5a115c58343e787ce15841f746338c7218ca5b3c2670499198e33a866296a716ac1768b5296cb051416d44c7828a2c2a198c331098d2d8e05f809e960b14843c54b0386b601d216ec5b316060b745828285050e19825a3cb4700b12c0e2d985130426085458146278c0619fc313466983ee13c2315c6590c55140e33485028c8316cc2b68285050e190421d4b618712152a16dc5b3041e0bec16d4b5f8ac615b41f442d78b66083c180854105ae159c2e2465d880a0fa22efc5df0cb92d7606c8108884316cc16d441f883e01c421049cb87560eb4015440181fe0bcc0e289ca87fb10042b283fc8b7b14d42d3858f05ea16f22c6c5a70b1a14bc2de4b5b83e207ac25d4b598b660b72330c36d0c830dac015462d8a96095c11646118cea19022eec5a70b79176e10782508997148c5974381895618b431885db0bba184433086690486132c1c0850296af080412c823e96ab1444282822c8a1b144428682d68ccf199c28146538a06194c33a866896a709f41674b51840a09f41694b4f824a040a5a6c5770975184e33a86129697073429f81d0969301240e6853f163d2d1e33585e6968b0c5c19c42a98076020c04b42a18542158c1544247809207b412381cc968717d4347860096830ebc21a4b3f84fe0b5a59ec351072d2cee2b3856d07f52ce659c8a4503d2293a59cc1e503ce295259bcb3714f20d2c5384b37869a0d2453a4b35833e06fc599c57f05492cc60258b3294d32cc4534834514e92cce18e833696630d2c1a38a64965f16cc1058514965b07640f38a4283c7079c0f18a34965701240f780749653079415f454f8a9e0e72593c04b06aa01d2592c5af0b2a15ba591c305061a2922590c35f0a9e13c258fc1eb0092067c0e84b1d86be01d258dc67b0d0e18ba1ccc5a704fa163c1698b130b790e561ca806d07312c06580843a961716cc5854b198a4a08ba58bc27f054d2c5607c815e96271a5c588c6910c592c3e2d982d6961b0d6c2784b0b84160b6a41bc837109311b44244b098a061a5c333c6910ccd1a4e34a8692960f15e42dc4b05887215b416e4b0388722c061da83b70055) (ReplayFast.packedGroup 6 0x335e0b280c5170921760da802a8483184c28c852d0402140c120817710b930ee61d84b8865b0c641964cd588962d02669c5890812168a668c4dd035612ea56dc12901f50cd602583350055196632c866c931b2c0412544cd824a0412265cadb131a0f1c56943218ada159c5e084b50642133418e84ca86432e4c2878320969709345a58254999f2cec5a78402999b311c27884b89997161c29384df09922e442d04cc98b520e8433c460389762c3426043318ae20cc2109c2130c060b7a663c4c1188e06fa662c1c50c470acc11f86130c45330e3208107023e0a92330c56d0506198421d443588960ede6608c55086a10dc1db836d005533061da836b086532fe015804b18f10c7e014831f18f132f613f8b8881df0dac1b68c55005603bc0af4cbb8ada10ca65cc2a1181e08ac0a78438996f147c105822c980f301c62942d18b560b4265ac2070a3e1452659c44b1735310e621854897fb0bd46588bfd18a530e613d82e1187132c615c858b0b412c262d38b08995f158c5d44cad874e2f12615c115185517ae2c785ea80af043402b4c1d86c230722aac4f70aa919ce0f5867298f314f4656419d895e0672602c12b18f103ce0798c0498ff047c63f4c8783fa321a600c0ad18012ffe05c8bfe8cbf16ac32f4c3583d630d260fc595183d2ec62bf8bb09693067c5a44b45869e2d122f5c2ed0bd62d4a656c59517252c262558b090b19325e1418c9681d3045c0744cab88a2315a654cc8309a5329e15c82b2994b0d842134ca38a7e135a650c1f3037d187e33c861f056517661a480b90bb1327e2be84be97c32f840df4031817e2e3a006c00d006132762a183969937031c04b4b1d83f62c7264cc08b01121452473c17711cd325e140802a974f16cc5d34c1786a20ce2129c06d182d092e129851104950906296824098af148462b4c95967e15ec28585b89927150417f820f0622094230cc1b30351164605e8b0086631644204833089d708141cc405182160142070c61909d50156070805499230d4c03a4c8f8a7e1452646c5430729322e1ad832c846718ac160422b8456142c119449b8936109a602c01f0036004c0128c04991300940e64c87825a0b1a267c4cf06aa0ce2642cc4d037d320e18b834f06593206300819098ff03540824c7d83ee2c9a63dc3a9086931e61ae84a30849068e0d18288984f004400c8074853f0a7c14d856e8a9f04541488b29184e03b21afc35f093e153a63bc08101061452624c1eb1891179e01785e698eb00bc08b83490bcd19361d384028c0f00d40618074881f0d74303405980b218ac15f40e981d219342074c7381b22d3a638c1fd03ea12ea5cbc34f172d2c760658b1c98df0d7460c4c6581763192636c039006a08c2635cb470b3a18a41604c6980f6023a633c12907ba109a632c07d01390b46281863105a1318e308837c98c3029c5a34c5f816a099262ec5010859186630c805898b70d5c60a4c5983a209323ebc5bb0fae2db262bc5770b7131560a1813f0055314e29485850bb92f6e2bf8bda98a314142858250989f069c1444c4d8a4612e206ec0dd0205312e06e81089893067c0df4bc18ace158c25c831716b50a161428bc09727136c5c984d2988f13040fb84b8988b02f45c746038ada180a109c5130426085433a4bf1874e2fc2620c6810b451a766208546866314ac25584df0661190609181068c2b01a4081460388760db432045e58bca180a2f5c6330d3a177227dc0b104c6023c2f58614859f177427d82ce852f186c31e867b052e0efc2d14c438b42310631e86708abb140c2ae4c3f97420cb418b83fa987b09e42f14c3b86460de261cc203059d30de26e82570a9130d60cf81cc986706f4291822c980f301c34c4c31874e1092617c28301de0a92616c3a9089e2f1a5edc52317b50ec62d983b081bb037406d856e9857039c614c2bf184f18ac2fd4c258042025c2be8c238366193e29184ba80af02bc016803f019e179a029c05700a6013c327840e984315fc2604c1f8a7a171260ec4f100de109260dc3d10add3066065839c982f01a42124c15818e0e6a31ac55f0aca0fa22fec6350bf9304e0958424981f1424289822c98130b0c189460789420e7206fc0bb1811015606f856e80a3033c074403180aa014402b80310c0e17ec2f880e70012023a006c05500a2002c0068c0e982317b40474c0f811e2fdc0744c0d81a203a2605c5230a2a089425d455b80fa02ec04f45558aaa156c589c5dd16260b3a581c03b1605302603e8096980f18f42d04c058b02272c1f54c038bc61a02600c0ab015229325ffc0b7015a24020e4c1d903912ff631e869897f704840834bf982f6241a5fbc5ef0bf12fd606c810497e708045e747b9870e1ee25f8c5810add2fbe13c867a97db161c33d4beb840e09425f4c257031e0c4a5f3c541060217125f2c1bd054d0ec613f83b1167d2f0e07c8bc296a315fc5a84be3807200dc1504be18afe12e25dac54117692f4617d8bd097bf06f41504bdd823e040a5edc1bd09752f6625585930cf52f5e13f82d897ab160407c83ea97a708542104bd1841e2cfa4fac0ff13e92f3e04c853704812f360848b5d01b60b625e5c513045d2f260928106978f160407c83e8978b15f41f44bc38b020a925e0c213161d2efe07c8164977b01a41ce4bbb84fe0a925dcc5970b89)) (q (ReplayFast.packedGroup 6 0xa1c10582850ae205040a281531a46209458c82310b520e8426582670ca20c845f6883a8b671574398857b0f0a09e415c823f04ee162c2b883bb0eb2158c2b382870b9a20fc28c85b30ebe080429682590ca610842858ce1188620ec26e87b68ca714b42ae857b0f0a0ae411f8131028a20942d4865305e61b8443645b3847e0a142d98571041e0b6c0988141028a348c41285a90742132c3288bed0a42331c41d8319191d1d662ae823f05b205143f6457b8aba08fc2bd82768e9f01a413a457b97a21d7c2bd85cd107e14b413f82d902622e8c39882590a322cfc0ff8c95187605444128bbb0b52194c17986e1861a2192347cc831a0e30fa2aec4790aba08fc13b858b0ae20eec3478c5708a21ddc41082b90dc21d4c3ef8bfd19c21a6426e881f0c7a15dc29087b719a6166440546e18dca1b84142858b05b62e640a0813d00560bdc60384dd09be14845e0881e8d1f173413b455d847e30ec68a42778aba09da214c42916e9135e1dd841f16ba27d440842cf89da14e428e8b93059e1a3a21dc51d09da135a167cc3519d109de21d827716da209213bc5d30a3a08fc1dd814508420b6416d85110ac6159c2b682cf195210f4422856304ee0eec20f858b0b4e2de43a78759073e12ac5704b7985ea1f7c34c8d41102110ee21d88228fbf0bd468b443b847e0ebc0a284210a2610ea272c273196d0b3e0a28d1d084108fe272823f059e171c3d544e589ca09f42c587df0ae20bac67e4ae1881215c468947df847e171c11f82cf195620923dbc4b919062d6a3cac4750f291c9e28b87270fbe099c103836507122c64046837c859f0b3c67d46f9840e34d237acd470fbd155669d8c52859f32ac11f429785720bb413e85850b560b3c2aa82968b1b0e841cf880a89af343c26b44e5847e171c272458987121eda272c4e50f9514c623a87b689cb12043db423f8f5208fc17587c889c712ac26f8588847f08fc3e442cd98063102132c7eb0a6617746a2869a847f0b34699884516f234cc42285d30f52162c62e83bb047e16643f585330bba1a6434b86211622090c39784ed17b61a3c3c181c1194d090e2cc853918722b843c1423f9a66211437a86f90ba6150c3d4858b18ba16c441c84ab0a5e163434d86990c26198c3108d450e5e09cc61e875d040a071429882b3048608fc27284e3057a02ac1324d458b56080c28187ea9a8315c46a24c3d8a7630f41038c0f163e0932699c7a918ba172441e85171a96162c2d584ab09be162440883af1a322ee43ae850f0fd608140e283811a82197a62ec27d0f512e0662e82d295c315fc28e8ca8859b0b3465a455d88f22112166c7a91702352441187c90b9234cc41e8d4d0742162c2b883bb08b20d9c610851715c20b342ae8c1f0a4e20e26a6c4ab1a97307c41c4d4984fa1f226a3c5ab0406140e1b285029a8b0e7c20488770cf5341e639840289930714264463385d609f409b86328b1315c41cf8588879f18f431b8571079e341c2cf4d138bc619143408d129a870be42ee4d41826210ea589c2f10a6a081458946398ae20e7c20485e30c7134fe2a383890fbd090612c82409a7b2ee428786849a771a5c5888c388c0b14cc3f5400f8322003c3024d398a2208ba69bc14306da10ea69ac267045e156c5f54d3387762daa1dec63d0ae2161c26f8bed077a167a198c83d0fd6204419888389a63057c0b2807f028d34be29e85149a5b1fac1c4883c9a5718bc31e8cd3102134a62ad822e8f03144c1b5836d18da00aa3b7c78107121dba693c5970add349642284810fd5348e38186ff0055348601d8037078521765b4885c9a3f0ebc21d4d1d8a2610e268dc039006e0a9a68cc541177132a62768ca90971345e29a85dc859f18bc34c82ce8aab13fc2aa4d158fda33ee24084790fbd1fb641284770fd932d65ba8844987b14ec65a4c3b828a2f5a4fac40913e90c0613f8300966b24cc4fb816f14c10c061808b349807162c61e46778a7a134a2c4c589180619da610c3a119f52da601d80390981217642e8c208b4b137461d45578ae218dc31e85a50b4613742ab8b6909710566115815905412fb62558bec9a2719dc688cd070795343e64184b89a1b15bc330c2810cc1342e1c284a89a1300d401b815c9a0f137419184b89a0b0c8c6424d038092012c26d4a1d8a4e287214bc58b04f20a5a264c52709be161c2644d01889605145a04cff81a2039a2d0c4df0b0e16825b9c02700522dca33bc5710ced334e2b88cd28cef162433b442d8c5e10b427e867a99fb0e8409b8cfb8c66132a67cc4dd17b533de29e859509a9195606b80fa8c6716ac32886550cf618cc27f82d2852f15c414b4cdd836608b2265c44319b90f16049816087870f141e184ca8ca7110c1b3865299eb24340c489be99e708340e581a899e300e401a822a991714f426a4c219842322c25d4cef82ee245a676cbb119162f6a675c055028d2f962bf8be497df162c5f74ce9990612f2568c0c5012d194e3298cdc936b283c0bf89b08a07146c2814905920a06244da43c589960f141e48ad091cf05cc4734ce799ca339a1e1c9870786262a673c9b30312240a672c17302ee2392671c943031223525b0c52b16c133860e28cca943b137c2a4461f82da28722c9c4ab0b26071430f4cdf83560a6266ec3a106ce10b266dc2b50c3a1a0266cc52d0a91) (ReplayFast.packedGroup 6 0x1bec2c58513181e30cc0d987830f020ae42b980f10cba168a154c6050bb90a962b7805505110a6600e82ed0b1609f410b85d11046113c3f585330bba1a5c58884af032e0aa20e1cd29049d067623c801d059200643ff801d059200642e88804803b2eac00e8461003a173c00784750fa500762ae801d18ae10f4290857705da314c34b8b110d3218f4310861b0d36192430885290b1609f42d58517071e151c2a584dd169a12e40d5832306f20dfc28084fd01620b4c5a9821d18d217b42f885f70c160b9415c857305322fbc2d182b5077e042c606401d8aba120c65582ed0b76162c13e85770a42315c2e683ef087a1b9c37487f9003a15c420686990d2e18dc31e8557079e167c15b82bd0572039426e8779169a12e45ed82a503560c8c64187290ace0f2c5ad82030a360e8c1d2883701ce14bc58485f306d217540e1819c8abb2eac65585cf001e1fda2acc5cf02710d9e28b83670aab0e3c2d28546803b0bb400e42a9889e0ea4397820318720b4c3c181310b0203e421c816305520fb2298c35907d912be1018c3905a612bc3c144eb80ea0b1c04a81bd0455132e1018c3905a61e24257c131162910de22983a708222f1a216c3ff0b322d121dacc530bba14cc3f743318efa1cac2aa882c853b01ac03482c6852f0a740b2424381ae2b6a00cc019057500762ee85330fc100662dd801902720cc400e85d10486066c22582ed18a61a6431e869b0c9214a42c5857108fe1dd436c86db05720a5c17085a30e4a10142918435095208240d983850a2e18b2121c2ed04fa169c2c585710f12205c15c839f19a61a0c34086790d2613dc2ee401d827216ec00c833105da174423f881718a61a6c32485290b1615c41dd82430e4a2f6c0de8bb109ba0d6c6038ba10a2e0adc2a482570039090e0cd844b05da174423f881718a61a6431e869b0c9215fc29486db0db2162c2b882030a320e640988243086e10d426e8509036a12ea198c2ed0662314c34b8b110a52112c5a08685198204c428485130732197c10184810d8a1b243a5872118aa099c66e43318ba212043f742dd8a6a13aa077c5090a2631b42878267181e2e0c0d880ee857712043f1401980321f443e184750f75090e2cf8547080a342a09dc25917e5006609c80190275088630682208463162c15c82790af505662cc83fe80330eec225819b0031047e08f810482771f4424087ba8273003c09d87a1066204e209dccab0273003c3d441378afe217209acc8318f103ee6588cd10531006e2cc87b6801f08c400782fd003603ec38186ff04ee1fb207dc4790036003c11882fb077603ec09b847f026a202a09bc4510612006207dc5cd0037003c11882fd1a4900660a28d0905ba006c0b0801900b632f404b401b828a34240af82dd003603ea099c27d0b5204dc319842d1701003e00785c7027204cc13e82310b160b9c2b88cfc827305644114133876a003e0ac858b04620b9c2b883bb0266107c2c685310b5609f412182bb0dfa1c0441288130812315c2bb8521087a2b841828307061212b4257886f10c221ac61082bd016a04e409d800e8577056409987d68487132c2e9413382b2162c11882e70ae214c413e8133048504d611882e7077620843a9852918a61a6c33186490aee1484264881f0b32145c3db84dd1a7d04ce0ac84cb0a6232d4118830308f208c4173882118a61a6c3088c570aee148421e8727104209f411882e718a61a6c29485ab0ae20eec1018399026a04cc15d85590de90aee28b8c530d3218f434d86490a521b7c371858b0cf62f6425684af103e17542cc87b709ba301c2cf85470a920af415d85d88a6305643e585310f81132e0ac85cd1969090e67e882482b3162c11882e70776090c26582ff0b92171c3e4827d0aba204407f81590f060ae42bdccdb19a5157626585c90486171c41e83af1a6e165c11882ff07761d7400b878305720e543f580a3060a02641c4892489af143c12744cb99563492121c2430b92135c2e3857b0aba0eec20f85ab04620bfc2c585710df61bdc397875d102209641cf840901fe132c31187830afe18c42d9856d198518c618389dc8c4708c417382b91a5630e22d9c57f0b621704686457b84620bfc2ae85c70a2e165c13e858b04620b9c2b8872f0eba080c12c852d0af61e0c15c8ce11886188c41c84dd0382322a2bdc25904061bdc37d8597075e16c42bf856f0cc204c432f86310c262f3c3f5455d8b8e20f226bc243076b171c3e442438486099665585d28487162c11882e7077617343e4872f108a2ddc13284ab09ee20e42ee86971622090a0accbdb037a33b45d8835b00520ed418b8c7916e219fc00ec1591971005e1d78bdb19da2ec41ad8017003a00a41b5868f0ce9132e13e813116ba197c42c8b1a847f0cd426d4231846208fc3d087a90663171c3ca87aa847f08c411f87a90d561aa413bc451173508c611f8277174608c42e3878305722ea42b385c9107a15c460f8be7107233843ae432186ae0e6a07dc05d01f509de13b82310b8e208c23b87ea84ef09dc190823f050a08c42e3814505b6108416c850b0a22158c5dc8cc7172e31e41984321847e08c42e38bd117ae15fc3ae823f04fe346c11885c70df60c842cb83b0864308c42e382f309ad09de2e4823184ee15742bd878504f216cc11f8caf0a4a16e458581311752))) (q (q (ReplayFast.packedGroup 6 0x1c4438682d10956212c276887d05a61e3c15c85a310de1a0c186830f0c8e21cc4358861079a0f2c17081e702260d1c62f42d38956212c276853909fa13cc28e83bb0afe2f6c439843b097612e439c8c35064609b41e5886b0aa6192c10e838518c50b4609980190ae2162c2d5840904fa147433c8ae10d0615fc1b542bd8b9a04ca132c5d10265080e00c81c58b9a2072099c019002e080c0e2813304c9081620685710cf20cc2101c017077604cc20f800f0032162c13e85ab0406081420684f309fa13dc43d85d30b6e16d422882bd0c7e19c422d8555105d08162d5827d0b16006400b8133001e080c2e985770a422b82101c8190ba632ac15e85770a42203c31f867106fa13dc1b341338266005c00c8203073e0812101c19b0266112c00b8019040a10242e7885106d210242b880190b1609f42d5867b0cf2178c31c862f0d0619140728cd307960ae4191878f17621ce40af820302620bac1694205995620720e2c3a1073e203a099c5cf0ae200642c58835074204ca00bc2d1002e03be2e5832e803714845b4401785a2172400d82d1075e34dc2e38597176a005c2b8858b0b96003c20681c5071e145c1bd80ef183e0e540518305061211ac3b882b9124a05dc52940ef8b1609f43c3876105720ba42d186830d021a2c588861d0bbe197c07782b4838b11ac3f7401785a21724168801b0b2e2ed400b83af0b62162c2e585c7001e34dc2bf856f07320a0c140804b06c607141da8517071e081460f8335060a2f8a102c52d0e661c1412c86610a9604c43378b110cbd071610282e900960a0414185ab0e0e1cd419a86610a36211c09881c50fde0e0432f43638ec61a8428b838f066a0dec3b0401780360b442cb83af077634dc00b432f888a003a168c2d10ba2003c197801908d61fca199c4ed09790cbe2e682d185a2174c655801a85a30bac00d83af1a6e066c225868519822d0409f85cf06c60e8c1d285710032162c13e85ab0fe61e3c28b852b07120ae4168836d10961664199840518e6168c20186890d020cbc321861d0706062415a43338b3212a41fd83ff0666040c1dec069072d0b462258cc10d0a173c3898b410e1e31543c7813106c60ef41df873904060b8443a82d0877f06cc60743bd861a0c1c56643a58a1200641dd8713026d0e8e00c885086f7149c26f837a86db137c1de86710a8d006e1d1800f00360db41d2846b0fc50ed62c584df09922e4434343a58b8e006a1d1c5cb00350e662d785970ade100c59d812501b90af62908577081a15c431b863d05790db61b6843f06ff172c09c437d881a0e842b88cc906610dee34e86868037006400d8379906a110c1b6c3a10ae2162c099436b8b460ae43c7413385d604ca1b4c87b094221e41c487f28037173400d43318bc61a0c32282bd9a221a1a00dc5cf001e0eec00c858b06620af44178517071e15dc290801b0d0e1a2432485470a561f9215ec00f081a15c41dd858b04fa16ac2bb8521057a13743438683199221cc652836100d2064c1ce885f091e21c2198c5cf001e0eec00c858b066220bc62b843d0a2e0e3c2bb852100361a1c34486110c92151c2a684f90a5a095c1be8757011a087439682071631006e26e84df003620a2198c461001d0af621f83a1077612e419183cb0c96191430886490bc612ac27b801b06ce2122154c51716c10a6607c8bde84e715f462641ff88161fd20e1c38b0a95067610e84fa803311b400c40fb81f22f6c0de8bb105420d6c16182c50d2213aa077c167093100762a185d2803300742dd80ef0a8600642e940d388a62c5200cc4790386114c0cd82ed01de314c34c863d0c36007413e82990afa148c00c813102be039406982b90ae603ea069c19b08a6057c07c8c7b0ef9006607781c30532148c2be801d059200641768c530d2e2c4434c863d0c42186c34d86490c2214a42c5827d0b560b7416981ff09ea13fc280819d057215cc6588bef056a168c26e84e707e6034c25d80e919bd067613985230afa1dc439e826703390a66229819b0a86007417685bb059215f4154813102c2057c68480f901e20cc42d883a9168210e406f85090a26143c1b6836b05322b4404b831300b60c0c015824f034e072c2cd856e85530bb46298697162209f4169820309021c82139cbdb186e30ca0e1c01d0592006417680ef18a61a6c32485290ff609cc39181c30ee61f5428b838919f2151a0e1c44b05da314c34b8b110d3218f4310801d0b1609f415c85730b420acc40181c10a46070c0988b410fea11ec3ea41c385da09f416e82d30e9a07fc133853f038509ce00e82c900321fec225819b05da03bc629869b0a5216ac10183990262058404687d50a321924308850307120d94256854706fa0dec2738447064a18ec32b419d845a08bc0d981b9011a0e242a3837b09ba3412077c19d003a09cc41e80ef08f220b2077c01d05da162c13e83a908920ed434c86970c4218f4588819b09961cd41548267040e03bc3c482b90ae60ad42d180ff080a15f4291881707d208bc0a78b4081df066c22483a901de10ca154c7ef08920bb42dd82c90ec60b740988b4102be058440b80f701e231941818105013203fc4744273803a17442148272853315f407c80f718e20b1a139c01d05da162c14c85d110461cbc1d482730a3e0aa434c863d089e10cc2be844f0752) (ReplayFast.packedGroup 6 0xcce2e6803700720ccc35280198afe2c5c35786bb00321c22199c333033611b437b433388860ccc17086bb006e00d40ad814508f21bb2199c3c90886080422485cd06661134382427b84f62c4a226c7090b0a1a9429a86af08120bd413c8cc4889317341e1c3c90886080429a83c30d5e17ac35d4443806a00e42e6866b0d3d0f26009801b0d410d8e34983628667147401c803b06650f0e2bf8b6e878300dc01a819b059b112c0b24231807e08c2009c01b08921b443848571002616142d38063006e00d401d80650d5e14e45e886a5058e10241e483c31182224442a83c1078e0b321e4c44900c6019c2138d2116ca11621e1c4490da21c2429c8bd10812019403182c7006e00ec03383c90786108c2268ad308863404376444d806e00ec1e1837706e6128456b43c988921b44384853917a210240328063058e1a941e4849d089a0dcc01b849b078e14ca24dc49f1311113601b803b130e0a5456143c98e1211243688063006e00e401d806500ce14e45e882c70812154c4b58a85078e0f241b98a891516126c54344498026113429484490af1154e031803500720194163840911611126224856317311126294855308921bb42ae86d908e2004a2bcc6bb00321aba2aec03700760e9c20883ea889300dc01d83a908920fb2294c5cf0aa511362a984530aa614a436b80130e12113423886ea8aa7004c2dd801b0aaa174a009c01b0026154c3874555807200ec2be851d098111361d48037007615e422683ec8aa7154c2aa8483006e00ec1f3806300ce10941d385598afa0fb22aac5cb0b8e1bda2a9c44f08ae1536376845308c21bda2a3c17f11bd14be2b683ec8717157c2b283ec85b728445fc89b680af0d1c02b4013802614bc00982db0a8e1ae435685cb0de61b0c2e483cd00c6018403384830716109c1cd82ff05d600dc01d8ae715d60f1c4ca454780260b6c2e385398d5e003c35d42db8b8e1b42009c0130b8e0b6c0a285cb08b20b6c0308037006a05945808c9288131abc35282b90e11004e38586d300c600dc01c806500ce1acc5e882c70d4e0ae400986dd08461024544898b0a670a5456340138d661c2c3698bd10d4e0ae40328063058e00dc01a803b00ce004c1e181650336109a009c53300c6004c081453380c6019c5cc85670ada0ffc24e84268a5f1acc369870b001e1af2294c037007610441f3401b8aee006a292c47909021b02281c02d007a3182280c23904c513fe5838beb039913f605a819089f70cfc5a344f986862d1a27bc0ed0bea320227ac0d10bcd13ce03e808502c508c6085823080f701ec058808e89db01040ee85e089d7076c15781c689c703b4021834317650dae05a836a89970d741cd44af895e0da21d8c57f1a360ec2257c139100112b609c8368895712ac35f84810d6912ae25585cb0d6d12ae25684ab0d7d12b623486b48957120c25544638b2e0ebc23144ab80ba017c21284270b2e0e9c231447b8a7a16546814475807231f20f7c8b7118607bc0e64463808e012c201444788fe12043ec44458ace333a06ac0d517b910fe0258c90887702f421cc29d06250fee17b82f90e850fce230846d1065084e0a28212879b0f341fd8cab10550f361f983cd0906174a214cd1f0a1e2ee2203c12317e90fee1e683f308be213a1f9c5c710990f361e68368879f07e413a43cd8b9e21321e5c09d171e2f4a1dac62703210e9610383b486d30da41d243bd924e295c0b789ea874b0e9442143b58a822d9a1d2c5c7108101362fb85d7009a039a1d1c45b08c61f8a1cfc5870b161eb21c2c7af001e1f321c1c00f0f490e06225868486ff11ac3f2437d8f8600643d1437b88f21fda1bcc7bd00321e6a1b6c40d02710dae08c81910c4e0afa1b4c4810fd10d9e203881a86c714d46a1433185fa30ea197c2fd167e0c8e28885c485cf30d415042d383360c4a168cc9919d50af65fb8050856b02140a342458752112421941a583da069412281cc84fb0a1c16f4265816631d2120c0f90b022eea118c0cf0bcd08161b08b70802f0b0c00b420388ae14942d640ef8b2a19da00bc1f70541003e00780ef001e0cbc2e78019002e003c10184450ab22072101c2030f1e0bac07f82308407003c19785cb001e0cbc2e785d10406006442880190b5609f40078017103a15fc271884b0e261c3c21e83bb076e33040108025050206d4676885d05461ce428582b70352334c0e081cb0d121da430982eb0cc9080e007832f0032173c1bc41c580e20ef20aac173056904ce0d281d4801f080c007801702aa0e7c09985c708d61f6a0aac1330b92005c2b883bb038a080c007841f04ca0554233858b04fa16ac3ba82b90b461a0c33c886f060a0af20aac1550406119c0074155838a005c1dd8203083e099400781330ae2162c13e85ab102e15fc10284ab09fa21ec40a81550d121a0c32383cb06462ec43928595183e2ed41738307061209043a84155895620542ca853d0b16168c2cf82b709ba30bc26a8155054230d417f82bd85d621da0aac15502a203d4430885b020a059c42c42058ae215fc33c85e3040a1a0c32285050b46167c1e682b709ba137c07282a1102a06ec0da859509aa2ed40e642658b8e04ca101c5cb02650716099840d06fd04ce00c801704060e7c0e28132840704cc2a180170ae20eec00c858b04061024132841f057a)) (q (ReplayFast.packedGroup 6 0xa2c13581d109862c1c0d2804901c21454294846902b610bc045831d178224b427780430aa609a4092893081c315b42b3802f098612dc259892b126a134c1a3854d12622f541e3859d0d9e03822a9c34101c224d425a892b078e03b42fe806681c307a42ce80e08a9b0494008449b80220d845cf435180ea126c1a884d285c733fc16585fb0c160b8a2a5c46d06f712b41bd45498206048c09083128a8f269c508816f11ed0b6e16d818102d605f446f42db85b605a40b388e88a7305b429bc5370306151a29bc8f30312268a29ac10d0216256a15ec2bd011d0d561aa8b4519990f3e06283ce8a67081c298c5230a2914b61ab8c18834306840df43e58ac615b41f2411d822e046c08e895c84a30214044825083e330d40f8853280df01bc3a7452191ea283c0b789a48513008414441a7834e0742286ca6506ee22aa11cc909147e08e452644f5822a04644a1433d93b627fc4fd894b016a010c19e84f48933069c26d43f3871e0fca232c465112602c44bf4465816602e44474289803e0a22215c04903e201d2176c42b05d910f63ad83890e910ed60f48119076a0b021f9c3890e3d0bd6036807304e90bc600d87b90f8d0bb6547821b11910ba617687cb0f560ba43af42ed85da1d1c17a879085db0bc4176874085671cec38a82e10e7d00a62c782b2804f009c014828882ab055465585c70f4a05542e384770f3109fe44c816f110505562e78c5702aa171c22b8461095d055665585c7104a315c65585c702aa1dfc2e6882f0a2e0e3c13f85b707e6144421e850c87e709fc5e883f30a262cfc21ecb59060a05441cb43f38eae14b41798b2f0e5a09642a584650cd905562e78cab0b8e0db40aa87a508c21eaa1b6c5c71956173c1f9836882ab171c65585cf0b9a1264290815507de12ba0aacc57087a14841f785210aee11843fe836d02a9126629083ef095e0e3c230882e88e30da41c783cc88cb183c09d87e488b725c4184895882ab15d413c82b90b16155c2d1865b0d02126430e817902a90fa60388bbc84130fa41048457089e119422d883488cb0824229845710890fa61d3820908ae2072104c44f08ae114c1d3820908ca11c44114209901a117c408404d8a620fa2002c2090c31000e0038005000600040268c108a6700dc14081cc876f01240cf83b68a5331dc04b452584b2336228ec51d14da1244535451d8926125c57c41c5838a12a228dc0c504e9005613f801516a110fe227849c8023004421f40fb802203ea11fc011047d09de0088276886b004421a433580220cd2280c01119ad0ede00883b689ff004465f44fb802232ca24fc011192d12760088b9a8937004458e4269802209a2234c011170911360088690889300444e5444580222caa221c011164d00ae008802a80eb004403a443b86e62282215c21d043222d2045c08b06dd10262d78d26879315942b485611895073e2a0853d039d02fe05f843a809b00bc026433380860cca1e1c0ab0a010ec613f83b0878315b4222437982720de2073c10b01cd0e9617f83a4872f15fc5dd43878afe2e9a1b2c57f185d0a9e2bf82a686c7161460340e7819e039a199c0b709f5084e008821284f709ec0f78712862b05d40c389b8855307643048500854722b4539837314cd09ee13d8c570d9109ee234827a83df32ac0f7427b98ae1bea11dc89d06ea27ea0f7c5250e061bbc22e86ca81b3036430a8b8e80f7087403d4099833e312461a826709fd019e18a833d064901961a28033016e04642f0406380da01ac2784061805e00b4446403b847608e454f4039923a244c11b8932806f15fc15140358afe0a0c153401b871e162200cc20f049900561828ba88027235c4b7823d12f50046008857f006e00e458b801b007600dc008857f1a3615b438485390da20fb4227854c8023006c36283c903de0064031801107120e1c2e586f080230184031801300ca0aa413a8067072e004404e827b006a0ccc04c821b002a2222199c51b04020184031801300ca0aa413a853706ca019c1cb801b10d2219c333866f0a961c1a0f7c2a900361a7a00ac013006e00d400a8039112622d445e8293047207ba154c06300360aa4383409980c6018403383970022004c04e803901310aa6030806700c60e5c0088013013a00e41c482a90133026448842a984f600dc01a8039055208ac4c8830d051e2622154c27b052a0a4c562803500720c34115428d82ea061c4d8427b80361a92105c0790fb9018e2e4801980361c3c00d80370072006435283330416018c38383c90a6a16ec2d3801300c200dc01c80650e1216142b9827b0d3e09d4100851910c625a42e98a7d05520a34338866f078219ec333842b0dd909ee384833300c61c1c1e48535007200ec13d8c530d36148c32484bd09ba145c2a4433380c61c1c1e48257066509ee17a86ae8417018c38383c90026018401b8039007601941b18275061a0a8435287090b0a15cc29184bd18da137410586bb05e209ec1478c0686c7018c38383c906c60cce12c833286c70f24384858505520d8c33642a980c60aa4383433399e21a7a154c2a90d89018e2e684490666110c031803500ce1c241e1821b0ba21554368842706da232a1e1c5cd08920f0c031803900ca0b1c2048a80889317341998443006e00e410c821d0e121124352857f162e15e2224c28b0aa5) (ReplayFast.packedGroup 6 0x2732105c2b7186a26bc5a78a408003002c14581e7021e04541dd80ed0bf6182c18e8bc30ada06442a280f90afe150c5e3804d04160004052826107360a2c131837f038e0b9617282ad055e0c2454e42e5939e0aac18489f284c70b9452c4001801606440878bc30ada2f1c10580f90afe0fb414581e7022a0eec07685fb0c560b0427385f90bde17d401785450a8608cc5a384ed00860004131831718b60dfc0e3889713920b4e10e808e84c72f0c131837f038e273a131c1eb14d5082e1dd828b03ce0c7408a80f90542151412b819b086e034c16984a116ba26e411982af015628fc48482491869043e5e1856d0322002c2a2825701f2150c1e082630416043c052833308c90e760cb8357873a0c8424d410f978615b41e0820b01f2043c0ad819706fe0c241ab83c30667103c19943c392aa05f44ca4357832e03e44a583c706670e741ab8bd4841703e42bf81570986258a087c2570782079c07c828b029a054c4b1831312be22340308333043a250c01f810f057e25941ec840f12c203041a3820b11a90afe1a68c6a84c7095c005854503220f045e1856d01f215fc2a18bc707da116c1e18165032e10bc2a180f9001615140f38bc30ada2f1c0c883c10afe0fb422d83c302ca065c1bf81c7078e043c145830907f20afc314861709a2224c4b98995046e098c10e899089a303e40b281970afe2f0c2b6804d0a860e6a22dc0f9178615b42bf83ed02be058c1bf8c5b129625540be8309132910be207846487f30ab4157845a878f103c4a543c38296316c4b143c1978615b407c819b08a6258c2508bc6832305cc0c8423381da08c42fd84e704650dae0b888d883232f0c2b6818f0016151412b80f90afe150c0c8815b01a6130c1b5816d13550dae2a1818f05530d945e1856701f2057c22b80d30542174c18982b70b8630d426a83c083232f0c1b28119016a063c00581e70a8a090414583bb0a860aa401780ed0bf217ec2fa862b0c020b040c8859d09ce120c5a38043007a0dac244846b0786115c36343c383d628021b5c103169e01c40348c2d073a051c042893a85532f0c2b680f906ca002c2a2854305522fa4199839512950cce5e1856d0ad603e4150836504822d3c6168bc7028e115c2e983f90b86326218bc0f90afe059462d83ec855303e42298437178e107408284a112950166124817b1219002e00580f905160eec2a1836500b229544c780b5022603b42fa860103220aa40b989e88553120c5a7810315ba0fa424b8ad880b30d945e1800b048203e414583bb03ca0c5c1548333090601641b5831d055e290c0b38a1886d70f1c4b34333821e07941b5831d00a20abc2fa8a430c0213f202cc1e501f20a2c1dd85430666113c0a98059063a014415785f914862a6c45c85ef016a08740478077028d0166087803f03ca150c4ba896713260dac44a82af016a08740168b2900b218a419d83930c2e26741e1839d0182236a199c10f03ca15b407c857f05160eec0b283ed03d6316c217802f063a014415785f914862a8c1998aa4885f259c4ce89a1092a0dae0f2897512ce0abc1b542a9862e002c2a182a9085d01962fa80648987305462d849b86ba0faa217c0f902be115c069815b17860d9412b82b70ba633dc63283c111e226b40b489be878315b45a7810917aa2d141e042a98016095c2a182a901f20594227845708a62f0c2b685670ad60a841b282410afe0c4c2e985c3028e0b4404283f9137e05dc47843f998e612dc5ea42a9851607940058543062e0aa408a83bb01da17d430085f9005e2f0c2b680f90afe054c5e383ed03d631cc4df8a03016a0ccc0c88a090906316a0f5c04b03d50aa65e1856d06ca090407c8975129e259c4c98041016a04640818109169e01c40348437178e30b44cf8153073a051c44a899d010a00b410e83490552236a1e3c16712ad0ed60b88996862f002c5e1804901f20a845a48567163e134c0f58317186907ae07c816503d6057a18bc2570a86114c22b82b786260bfc2e941eb8ada03e42bf815300fe0fb418b849e8017002c0e3c04901f2065c0c98bc305422c7c2b3856d169207ac269807500220d3c5ea419d88a612945e3400b856e095c0d280f9077606744c78a991592002c1848ace801701442f985e9056208dc0e3817d001628a40a588c5043a02c415e419d856e095c0d2828b0776067418e82ad055e0c24550419d81f20adc12b81a5051625d44c9819d0612265a0cec10f055e2ca431285e9046e13ac005817d12ae052c0ce8894856f03e415b894f06ff04841a8c365020503ae2f685f701d50c7608a8c2901d90ade1dd819306ca040c4e989e913de0c242a782ab13f109b64b38231137d09ae1a983f9024a1092134c5510ba5091e230837e83db089c56841d1808200f447f41a5834a07440f381d9153107460d28a9103ba2aba0d2c1db03d2079454a411f83ba07a451e40e59486076c52a40e185220a545414099913627c41b989f281170adc12381ed01320d9414581cd04ce09b4135811903a22c1c024808b11b203d4134833b09de24d40f480e50b32047c47480e1006600b44958887096e14a2070c0e102ce315c0a888f681cb0d4424d892f1262167424b83b481c313442ca892d0ba6010c24185e48117091c08c818f011605cc474408b83da0734133824701320adc0728673005e)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c1dd806700b201dc2a281e712c6284c4dc810b02be29641ec8a69068101de02c8067001a014c000804301f20a2c1dd82d312ce28544df810b02be296c1ec8a69060a08c4531825f05c50166033800d0002014c096804301f20a2c1dd854300b2114c22b85d305860c1403b85450246044c19980b10176037c008821715c62ba41718a2e81630b6c47d816f135501de03b80450176037c03a8b9518ca0e9403dc1a7163e0a9a033c05300b2114c22b83d10002150c12b83050ba615fc2a4828308122f2202ccb15001b014c021800101f20eec2a1805918e6019c0b2845308ae0f642e98a690019019e000804300a6016463980f905160eec033854503ce05941ec830506420d0c1a389fb02e22b9a033c05900a6000402180f905160eec03383d9060a31cc03d8191112a0dcc4cc407b941205c45774067977e01660298001025a010c07c83bb00b201ec2a2896301d2067c4dc810b019e01442f985ff00ce10941f88101062e26e418a82b1121202c451f4067877615144b180510bf218ec1a9835914d6019c532419f98e6014a074c0010086014c02c807b0a8a10dc07489b903160c5a074c00100a604b45fa407b98e601ec4df40b18176111203dc18b060a298a02cc15300a60004096804305160eec02c854500f603a419980b102e6215c4ff81eb06a610941fb8bf081d303e44a580f902e203a208dc57f025a01240cf8449009a0a7c2128599163d03a6182899480f72e34000405982a60004021828b07762e3402c807b060a067424a8a0d02e22bd2058c483033901ee5048171060a2bba02cc00101f20c14160405380b203e40ad854300020c7403d84570ba603a402c804301f20eec0298b37001b00342a281e7137222ac4b180b1046100362bf828b07760b4c4b3826304da00340228085165a0a6c58f819f08922c92029c28b0776014c2a281e702360d0c1a68a0502e20c145754343822603b42fc802f016a08c45a389ed113e0874001411b82e6252a029c053023606461c7819c82372bf4246819c80a702d44ce894f133e225408d803f092e0d2401685e500a60fc41fa837313362e5c4cc40e98002016406ec0f9171a056a03dcbbf00b301ec18e8043000203e414583bb0a8601642a281e701d203740c889b9166e258c52c8a1302160d06118826105c60c5e1828a5c83230a2c1dd8123033a123451881671409048e4aa81671295037622b85d30b5e15fc06e40e980f62c5202cc07b063a010c00080f90afe0eec2a18b1508ae174c2d7805901bb048c320859701b90166169828b01d20c5c52d8b37142a26fc0c8826d03be2cb412f8a3905c630d402c8a62862f044c182819d00ee282c06f8497042e28cc57282e315dd03a64b3895702ce253a03dc0f902a601fc5e383ab075a072403d8545178e0e9c07c80430002101c31a83e7172e136414583bb060a03a41928317066626e451f8a7114ba13141fa82b10f390cce01781e7016a044c27143178a3a2bda03dc04305a62f1c1d380f907ce2e5c000828b0776101c03d8305062e282c24b849315fd0c76021800101f20eec2418453086e0f9c18e854501a60a2c2038b9701d30c14192819d137229ac59b8a71019e0fd4074432592c60c864ca817112950c7622980f902ca010c1698453178e0eb41d580f907ce10dc241800105160eec069807f03922e5c203807b062f0c140ce82c0839301240e442d3816a02e453a42c192ce0ed44a7400d915e02c451c89bf115e077c10d800d0461043e1a182308087150c0878042857b0c3c0004263937e296c48688af0156087403c82bc846f05dc246893e8393127c015819f054d064608b810b1375046e086811b129903ae0b78175129103260a3828508920e1a03dcb2d14f229bc1a0826c80ef0b6c2a3817511f9010e2a18043019201dc26580f901920c841f340778336010e2a180010017002c096835d094230c418b400b81f205940af807f178e15b45f28c9a800303e42bf828b0776150c00585450002010c2298077029a055c5e1856d073a262451388c3158a0344075807a80ef010c000800b0a8a150c0c883bb01f226241458a53022603b42fc85ef170e113c120825706ca2b140e48153028e230c03b82d28393294c51382a902ce279a0c8c5430086043e22983948087002c2a28001021e098c021812b01f215fc5e182a10ada01340c880a5015602c449288c3008a13cc30381b7012d064602180f900161514000810f1312079c1dd830906fe071c56589e7152e014411882b1046e17cc27085e90391010e07c800b0a8a00040878989005e079c14583bb14a62e1c08980ed0bf2010c56a81eb1785010e02184f8821f043c06485430322132c131c2c1178d043e2a18191021d067608980ed168613f20c8c19104c60674160c56d1785098e07c800b0a8a00044c4848305160eec5298b8704b90646253819084bb044c27b419181f206440b2420b868e08c20c8c0f902be01fc5ed8c9a821f2f0c2b683168003064400581e70a8a095c07c857f05160eec2a18bc3054215b4087811501da0c742fd862b0582137c000845308ae001c052825d04160dfc0e3835705c9082e15b85d3186a33dc3b0400788ae114c1458115077603b42fd862b0582139c2ce85f90c7617d401780f905420d942a18233168e13b4003832504160dfc0e389d107b2) (ReplayFast.packedGroup 6 0xbc1a5823109da271a11cc04900e9082e526820994960dcc452420383d2082a0edc38f04b906de0bb888b10fe076c442419f80a203b427a89b28187258c446837312c1003616d854702ea05c446e400b801a2f6c005404d836e0b0c150400b8016030c0268bc70ada0c3c5e1404d81f2058c0cf81970336064c07c857f061e0c241208bc306ca15b40268075184e09ec0a38d3d182507e600080f9077602b418781c70349043648c891f021a238a053c0a7016624620edc34b03d208c20e4c05101da045c4ee41bb82f6276a0d6c1f303f20a820d3c05101da04544ea40ad911e220c45f88bd113202b408640c38016030c0c9819f061e03e42bf8bc30ada01346138096833f03e4161819183760a82057c191015e02dc45e4191914a02cc52640a98152067c0c840e781ce24220cfc0b3015a22020c8c8ab014e2422054c0af016e02a4444400b8322002a058c5390161064603580f908d1002e07c800b02c9046e5268a4f136204361a582308137123c04d40e7862a2972067c02f1206242446f890d022a00fc07381e906962eca04dc17311d5024608c810d128d019e29c85208017037c048806701f2057c03f819f001a026c07c809100020a2c1dd8543060a0c3400581a70b5e07640e481d9077606440d6890113622934527803d0a6a033c1c985e703c6077408d8a3a839307241b441d998022ffc48c41c9837a13a427380d304ba08c44d841bd949e09744c241a78a86002c186830501f2000414583bb0ba60fbc64a846918a202940d381ad071e29320d6c0fb1232125448e41a7861a0c1417480d304ba06b20cfc0f9032b31cc0af4191930625fc24a895a80cf03e40af807f01360244000828b0776120c21b841b083a2fd40338075014a031405d830501a609740aec9011362061c0d6409b81f215fc5e1856d07da0ca404d846881d703ac1b588d0820324040c489b081f70a340b789d881a7256c07588d6816b0b6c2904091978e15b407c816502be0a9c03f81d900cf03e40cf405b9436288c50b895314422694451804103b6033c1324059832a066403a400d81f2150c0068203032201641028be5037a03ec00a856700ce11ec68184ab16aa0c2c0af81310d461ac416e8712806b0d84212400d80b2003407c8543058a06441b0805b074e10940cd8165079e00d202dc191040a0b140fe80f90afe0fb425a805b0336065c069405b81f20a9c280805a802f11ec29e80b5005500362a1819106c203e42bf801709e20164096800d07da15b41d382a7084a12cc0da819b020100360c8836101f2005c278853f096a12c415380910ad6003464c816280b303e42bf8bc3054215b402c40d383fa03e42bf83ed009a2c0c091827a80b703e42bf83ed02ca0ca42b3815d00b6034a0aec35b1606309c6818b55012d04062b285690a7e019c22480b598ee32640ae409b80b6127a048c5670ad613c4194853f00ce31dc24f40678a7e340a006c5671a060ca424f40018002019c0fe809104ae03e42a1809b001a0d8409680b51756174c1878123072a056c5ab80cc801b150c12b80010122019c04d819108ae114c07c857f0ba60c3c0ad80e907d615b41538c35075603cc06e830505160eec5f284b3036a04045908b7100be0cec2248085001a1c5c12d83f304ae0c941a18238801b096412f826103d60c94118800c820316bc29e8c9909fd03a62d781fd01f212d458682a708f614f425883291932127a04dc0f901360e9c0748165032212941b08c1281d30ea41d683ab01f208241808541060a0c3c0ad82b504a20724125409b81f2026c1b0812d016a10945d585d3060a346205ac453094a059204dc1fd01f206445ea845308ae12d458685d3054e11ec29e82c5060a0ca424f809b160502c6469895102de2502033c2410122000407c857f0a862f0c150856b0ace15b40fb806708a6115c22780e906c213c42e984b30a7a0b440ad812b032e048a048c0010202095c2a1803508a6115c2e983050122307c10240918202150c12b8001006a115c22982c50ba607f407c857f034e0a9c25a83eb0122048c058805f016a03e415385af000212cc294854103e307ac12c83f283d7150c1c7843c8123016c04881d9836a1122058c5430202095c000803508ae114c07c85d3058a069c15384b501e615fc1f583a7020a0c140a9815703fa0d7c23a812300be02c405ac09303621122058c33b01f20a9c00082570776037c2778b1f064a02c40f580b5015702ac48440b183b202c451f41eb846226e44d581130679069e0fe856d17aa0d6c586812308f60ca4069c091093d00d607c819106c20814096803500ce06f40da83a7084a1294069807f0892067e02d8468806b03e42bf82a7006a159c2b6828107da0c3c194815f00fe00ac02d8d0316aa11a20c8c0f9178e0f9c2b684b5054d048e278847b00e901de07c8bc306ca0a842b5856d050207dc033845308ae055c03b83610ba613c418982ff0a7a06f42598c790a5231dc19a82528203000412b80f90a862f0c1b282a10ad6159c2b6828103ee019c229845702ae03a41b084f10ba606f4259831305fe14f40f88c770a5208fc12940e9800201de07c82a1178615b425a8bd480cf03e42bf8059896a0fb2029c57f0add010e025834f00e9000615e8000801b227c10e89ec800303e4006815b001a014c000804301f2)) (q (ReplayFast.packedGroup 6 0x25144bb8985005a00fc0888010800f00bc0d2800300020a2c1dd81c90bea001c1a48117046208fc4f04007805e000c0058001155a001c560404581f2002401780030016113c22b845300020a2c1dd8543009a054c057805305860c1402285670aca16541538bd500f612d4059807706d209740de84df128a25ec4b782b10f4d011604285af008a02d2029c0f904820d94045404d81f216bc022815b017601f406f804d011e0b1403a807918ca0e9403d81cb08922f54030805280f303e42b38565054e2f5407181b100f1023e15b8c648103020450f818713490026004808f014f0c3c1bf409988ae114c2e9408f801600240a68157005e000c229800101f215fc1dd854306120c3c5e182a10ada2f541ce84b5038e0694021805b0102043446b4081830205ec4ec4043809e029c05640098016114c2a183950011004e0b988e2801303e4001800901e615fc1f583a70ada2f0c1628105000200bc0ec828b07760c140ae808101d6097407d849712350026005845708a6150c2e9800901f2056c01780cd0a86004c047831318120b140748042811f0c1417f82e68027002407c815b005e002c00081d908a60a2c1dd8543011e0c4c06e80e90166020412581eb091e0974009408f8b5e002407c815b0016113c2bf83050b82170c17e82a1096e0b42021c04301de01ea040c0fb123101de247848d1579002600583d7000200bc22b84530a86054c2e98077058a0c14033857f00121522017c30d005d01e6193802a80c30c9c24f402f86220a6407c80030016113c12081ad17860d942b68bd50a86114c22b82a100f2056c15a802f051614b403085d3054212dc183854306ca0204037810301d502062b3856b0afe0202030c0a900c223544b2895d007a047400884b512cd00be14c85430016114c22b800301f206b45e182a10ada2f5403c852d0152056c2b3856b06ca0904227857f05160eec25a84b70ba600bc12e811305a215040378103046e33940f4823302ee1234476402f815200bc0ad85670ad60a841b2857f0516150c59b8081186a01bc0e88103013233d40cf811f176502062a082d080f315ac062822704ea12dc29485410ba500460f482be8013041c14184088007002c2298543072a000c00580010012004403c808f061e000400580030012004403c808f01f229340ad8c7313b605c4040408f81f2113c1208365011605341bf8a2113b605f41848ab481030c1455a4011811e0c3c047800b08ae114c2a1801101020812008c00900f203e40ad8085011e0b1416180450006002c227845708a6150c18285d30b5e00441298597016b03242bf805480230044077807b131a2e3a059c95b1476293c0ee811a811f01e400480450016113c07c824106ca0a840458193032e023c1b081f700e9023e00180f90016113c004807904820d9404581c7034a0dfc0cb8193031e01141ec80010722023c03a833b04a2000c0058001077608c44f0800713a9023e07c819081170ad40ad40798ab6002600180f90016000403c80b30586022c1878919019a29340ad8009011d022e0458918816724641b280b3029a0dfc0dd8a20816729345a7808f82de276a045c15702a6097c5264081860a307c2e94079810201e4161800301f2002c1ec800105160eec187830502b6033400480d3015e076c104408180f2002c0a98157058a000c1ec83d108ae114c0008305010201b4209808b020a007c5d8809681170c1405a40818a86174c2bf8425016a09ac1cc407981f2002c22b84530a860a8403c8193032e02040fb808986c2048c2e9408180f2150c000800b000602041bf81f90166071c0a6818f0612092c00181a501f2090400584530002150c17881eb01120bbc4bd8007155102265128ab305962ae203cc5430002002c00180811786159c2b580f905420904227845708a615fc189815b00f2174c25985c305a101e61dd828b01f200042a1800b000602040578365169e01e415083d908ae114c10582b704b630d40d3809904ba06942fc83930a060432040c15702a601de03b82a900cd000e00584530a8631bc1868bc30502159c2b580f905420d9412081ad0016113c2bf854306220c1c040815b056a0c4407c85430afe002c0d682a1178615ac2b38281060e02040ad824107b2113c22b8453000609c40448be10a0a17142e9408980da0222001c3110a8615fc07c800b035a0a845e1856b0ace0a04183808102b60904227845708a600240018361011319fc134853d09660b42004c047024a2fd4209807480070c442a1828b0afe03e400581ad05422f0c2b5856705020c1c040815b06ca09041ec844f08ae114c1dd85d301160c4405483070a86026404780cf011209d410b80030012249204cc1150226042c4d9408b81d6030a044c1470112150412a808b02e2076c475408b81162482047c08f02de05d404c408f807a03b42fa802f14d217845da81cd0107047c072408187b2115c229822703da037c06282750046020c040808f06c219fc13484b31a5d023e5f0850504aa2c7c5ad83530022105419b407984fe229202bc97f157e2aec555820313b5002608c80ed0bf217bc004808f00f224f449b88eb03d2015a004c8cf119a080c44f4003822603b42fc85ef036e000c0478373001201e41c689390bce07a4491425f82d2288212dc97f04a3223c1b9897c847f) (ReplayFast.packedGroup 6 0x9ca02bca2103762462021c04300ad01f64f681891251018600184a500c1016e02d871680c32fec135857d00c101ee5168183125d01861d3839880b7096438d84610e31014639584610e5d013e0d184088007000c06a80030b9609ac0ca83db07a20e645e4403f809e00fc4c88293151d013e01f8291051e25b2024c17902ee24ba01fca8713120a54562400380020124001812d007d00465ce856e8007172c001812907c60044000804f0092150c60f807b00a212e462685050a1617142cb842500e6321401083130a862d2c02d404d80c2137c1c487e68007004460f804f0092000c026816506260f6c2a1800100f607cc642816500420094142844f028d01ee1b0866880f315f460f838b07da17141d38505183a12e2008c049000200441f183d501e217042d7856f05fa068a008c5c1000616bc00082fd002101de0b8816f125d019e033816b02ce2762033ca1f02e22692032c543071e1dba030c5430ede15cc2cf86890c92287441c405582e623c2026c003009a0f740ad404d80060582024c5cb0006150c026804900a7307c2be8c9f098230742828bb8809b172c0018001009a17042be85af05fa00441ea80f1189e15ba008c57d02ca004460d404d8b8215f400185af0002013c64f84c106c2142428582fd00a61094094816502b600441e881a90099014e2be85af074e1024144801118ce03c40b08685028d00462be816502b6113c02a8010809f000c024c3e107b2059201fc1f5058d00b6486802d137d00ce03982c6805b061c531402380462b2c4f982af1539008e01189e70556273a011c2ad05622a5a005cad103da2eba001c0030016053c0a98033071600b42e28511161e008a019c5630a5d00b600581530006053c17e80238ab20eb41d48d308017002c182803e8017172c2e380030a86008c0948049056e023c00580c7081d002e29b803319ce14e4033804f023207942a2805306c207c404a842b0016123c0164049860e00fe2ad800c804f23ec0bf88ea804700042d7815f07b60f4403083130b820bf45b985c30a86172c2e3808f0046024c04a84c3089e000c1dd853706de01941b08027082a1934215844308ea002c0eb80330092339c29c80b1007e013a032c5af18150186183802304ce3194006c00d0a6d008e00085af02be0f6c1e885430006172c26180230626170417e8b7301be0eec29b804900c2104c3268339164a0a2404b806b173a12fc267800b19ce14e403380b10066013c0f2803f80ca00fa030c5af04a6025c144856e804f16bc60e8b25004e0dbc5d782250a61008e2e5830715a2307c011802119420184209859706721932030cc1d193d016e17a806f0849014e0bb88fc806705b4019405184e6312201fc05100a5002e01f800a809f23e40b789a8808305dc46e403d91d60c544f9403382e626aa016c033016e00b2017cc1f002f150457940038b96000a004c16d1349000e1ef835907a60f641f080010006002400b80450849005e00083e107b20f4c1ef80030a86002404a812d0626005c01e400982be0c1c2e1804f077e0132001c54318b6000c00080df0082095c0178439000201ac1ef83d304a610245ce83e107760c140b9800902ee2342004c009033a05dc04d4053801203b2022c597183e0112024c113012101165a284028083037c2a1800307be0f4c0228041018a004e0bb8012808316bc25880410a5101161ef83d307b20f84000802f018a094c21c85970b5e057c02a840905aa068c02284ba805f0f641f084688007172c001825707be0f4c1ec83e10a86171c01784b500920254607815f16aa013c189812d03fa0222027c5af05fa1704022843305a1012600085af0a86171c01784b107a60f7c0208529053a000c62d80df04ae0adc0f889b903122422020c5bf0a7a30741aa8402805f000c12b8359000200bc0f381df165a2ce451c812d18920254222402f8a86316c001825707be0d641e983d907c200041dd8049012a024c0af8c25009a0c4c0968445074a33dc04e8b45008200bc53589b912c6043c53a404d8b5e0bf42e082a480930f641f0846907be0f4c1ec83e1000201ac1298597081201145ce84ba808b16bc28285090b8a10cc17e815f00aa34c2017c545005d010605c80aa800700042a180410b960d641f083bb18b6000c02284b5146a07846438a44808b013c0eb80b316720114024812d012a01d2001c1d706b20f641f085af018a0c3400b8003184a057c280808300ba01fc13382230452073c6448515063200aa022c04f149e02cc62481e28083172c02283e10776150c62d804112b626c4526838d046101062a183df07b20f840628017008101160228543014a103c026801787be0d641e983d907c216bc33f81fb0b2a11ec29e8b2502be11a45818055044608a419484150a62005c5988498808b150c052840f008a01361c88a4c808b02941ef83d907c20106234803d844e08a425d402f84da0cfc537402d868a1792008c289028d002e020803d11c1002600489c1052a278a004c2910526270a003c92102e22392001c1d70472020a000c0010012002c22780a70ab6037402940018016114c2a18099072a00bc001800b000203e414583bb008a063c0ab814d061e2f0c150856d17aa12d40e381a500b6001c4bf8aab01a20b94615400781f200bc001800105160e440038981111e))) (q (q (ReplayFast.packedGroup 6 0x25c007876a812f015c3b94087810e025c45d82191165025e10f821d14fd021e5468ab10436231a040c05708b1017e0a08b88800f001c4d98903030e294202bc5cf00ad004e05787e308f21fca004c00916ae004a002c1b3000a158c327405b844e146a027c0eb015900d622580350ba2016a01ac5cf0896340401a80e30ba2013a01ac0cd19aa112c68083810176038c04b819b0952105c20c85cb0a8600d428785130a12050c06180b10ab6027402f804d00d60a74189830300ce020403184bc80bf08b404381af00bd027604e8ad0818714246608143027e030a04bc0cd0a86025c0cc84a3167a0ff204bc0cd0896330425083af02b20ff460b8096819b150c225805b968202a463981c50d19012602d818d02f22402003c00702de0122063c0d5195a037202bcbab06da015c063837908da015e5d581550b8e0334655846100ad03be3aa845d0e950046103822f0a0e0042076c77d0f460ae441840ab95b60f8c05540eb815203540b2409399c605dc0b988d080af024c02b40318062058201ec03d06ea039e443889b02de229a039c07301cd038638e879305c21daa063c0c701c1039605480e481d30be417987b281cf15f41958c85193d039616c8287176d036e08181070766036c20440e3882201da070cbab01c2038c2e784ac81c72eac0aa84830a95038606681551756117c02b40df842a050421040dd98fe2f241e48bc481a70fa404140d181aa056a067c46d014903362e780a480af1fec06687fd0b9e11b402b40cd8b8e1fea023c047087d016602380588193011c10940c7808e09da061c047026d02ee02384348173011c27d40b7808e127a05ac04709390276023844c80eb011c224402b808e00aa02fc04700e9017602383b0809705cc4834047816e172c05a86c9016e011c23586e508c611f436a4047816e0174025804700be117423786d50b2e02743268426816f02d438984810d9102d62e785c703dd02ce29581c2816305841218164815f120423b8834815b03540b1409b8f16026c2e783688137026c3bd878b0b8e117c3c6409b8f16114458285b90aee1e2a03bc3fd01360e9c2168210807b039c03b803c81570f542b740a982421a32053c287027a2e22052c3690272015a04ec04716f5015e02b809d1001015e02b87bd0d9a1ffc13b837a80af1ffc16485c700ad02761b481390b8e1ffa00cc1c104ae006204bc08f09510226568815a8037022400d408f8b96112c22a808f057620d2047c47908aa11dc3f9401f8212041c00f8069013d013e04b83cc809305d44f2402d809e004c01685450091006e00d808f02e6269a044c179011d01ee03d818502f20634479407b811201ec508408982da05dc47b401b82da006a033c53f011100b60738545005901460338051136100ce03880328127024c3e2409b8abe15841ff4099986a2d242ed4097870a201203cc4df00f1025640d82b90f3d024e1c188328113083404440918a7e072c26d40798992196403c40198a820062047c01b1422062c4d1408b811610341b3408b83fe201a040cc49011d006e0bf8185136d004600d80110a65014e04080531669021604580850922124c52e408f8342093a045c08515d6125452f40898396093a043c095019902165788aed092e2982041c083010a12342478afa810b29dc2458a7281071214244848714e10206040817102de24ca040c9f702ea23ba03fc83106fa20d203dc183120d01960408064808301ec29b8173008101f6473890480f704c429c40798a321492032c91711c605f447a40619a2a11b4123405b99de292202bc36906f212ba01dc2a300761432017c1b9005d013e0278cf48027004c0804009801226d201dc37506e222a200bc03b002d015618f83b880870c6c1dc403b807625dc1478968807311043954023804600e40218ab680a726f40c3890a80a329240be8a0e807f000c01f404f82ee0152026c07f012d0116523817313ad010e11e8a92807f172c20f403b802e0a541488a7a806b0d64196402780da01a4211400982e60022011c03b0071006e2848bca8023141469c400380060c3c00184a5025600042a1806100220e9c209804508ae113c1ee83db07b2055c0a6839d06220c240cb80230856048c0fb8c47045614142858421049a006c050803f0086015a011cc4d00a2307c1d384050002327c6248b23081214142858289049a027401a805700460134013404580060c24001804507c2004420984a50256150c0278197024607dc029404f8022000c022814901e20f841f18001009e0146210850b1645013e1d3804f193d011600883a700c2000c184857d008a0fb2026c0010566096438e404385da016a01ac24b0a8611c41cf804c8037019400d81f103d6005c17780e112f500be2be864e804f27b4494818715bd005e53e8aa7052625e2008c0110006129412983090622304c5ca80730142027c2a08021010e3162008c003025612942e383090622304c5ca835900e63014041803500c2000401783e307aa052401a8405002e16bc0088027031a01ea008c04d193e160c008402f8b8e304c5ca835900e630142d7840500020eec03c844f07b60f440ab814d005e074c64f8b9d0ade0b642c1804d0046010c03e82b304b20142026c5170a8611c40f8838f009901e660983590a8601e2041c0030256129401a8c1306b2) (ReplayFast.packedGroup 6 0x2ec0108069013e00340208145002a004420e812d00b50046182812e801b01040a2801501ee053c07a812700fa339c18380970022003415c80e0805b02ec0128105099a01a422580710952327400c402b85f20bdc08f402988ee008e2e584610221003e04e800f0239005e027817f00a50056024804b11d205dc4db4005802a002c0028019002e033c00280470032018200bc005022600cc00b8029008e004a00bc023002d00a601480b901f611ac090402982360434179812901a20ae413c857302da03ac1d084730366164c08481070b3200b200bc02b05f61be2002c00500ba015c05c8479026d001602e8057017201542b9806f00ca01bc031805d00ae015423c84dd0172029c0b1827905ee148c00b8c5300a21a6423f805f0c4204c4014859903821364002833480df017402b80b900dd018e02a857300ba015c05c806300df11e407640638172019426f806280cb11e41b182f702c5018e05c84790255017602b800301720166075847701f50156001801d0172015202bc003003901560018054802f15f4611801680ab030c23c80d080a3158c2b387b68093012c0bc818d11bd000e2a180028087150c03d40398a86180a019c4e5010d00be2a18062805b0b3c043402b8a76021a011c51f010d006e2e4808680331744043400b8b92000e16b800305fa172c06480ef021d000e011830d05fa08d400c8087000615fc1c3833100022eb402e8b3f06ca015417a80430a163332001c00b0006006c01182fd01be172c040802c8017000c00d802305fa037c14282350622059402c850100f209bc1148563001604d4301400385fa037c00d82fd004600b409e82fd050a00ac2be82fd00360a1403a808700060ca41f5402d86222c2c044401b805a03c4043800300460bf414283110032171400d851102820544587802b06520f92016c02306220bf42e58087014a006c0a8806f01a61952011c087005a00cc17e8285005e09642e58235032e0f2c60f80c900e607540a68039004500ce17e85cb046a01e45858149188a052c1158099029a131c011817500062d7a016c2fd005a00642e28511015e0c4a016c0490b96042c60f8087062600cc14e8b71073600b2024c2350796042c05f402f85fa00bc024802f046a015c5ab805080af015c050856300d2036a017c235005e02f41e5402f8032021c017808b00060394032814d02922d7c1918b0e805f05140178bcd00c9022e04580e500c9022e2e580a9029a05d448e89df030e2ada025c18b0095021e04380e308ee0402043c087011600d40a1408b88d60402043c103088e03e42e584670285016e02d809680e700645b1406f81ae000c56d405b80fa339c148809280b307cc02d405388fa0422004c543001101160228182809f05fc07d4039807202b2022c23b06ee0dc444f403d81160292018c51309ad00be214814d1a79005e2918015014e114c591802f00e60ca402c802b02820f12006c0c702ad001e0ab800704b20452003c0b30a86001c004c08f02d5001e05980d90a860114004804f010e0c340038c650061001e10b806f001a026c0638285002e3284003828f0119003610b806f06a20034029803d04ea07cc0d6808d043e053c073403d8196031401e408d946e27140b7890e810f013c00480450166036410b831300923194043808d018e0a5c04d408d862607d46328285052e06fa027c0b30a86066c0b5400986120c1c004401781aa1a340af400981660c0c28c8305001203541cb809b002e06ac08b81150226080402785bd011a088434d40458166036410b80450a862ac403783110cfa295c49383bd02d21a3451540d987f603a43b3404586120c1c52380450c3e03640bb8914818f0b840a340b382aa045412c85cb06d21464059866d0c1e031a085c019065d031e09d82f3022d02be5c6827d171500662e580c7003216542cb856705fa04940918b99161e2f34057810e8103051404040c788ce0062057c133080101e617e8ba880af015c5ab82de8033165c2b3815305fa2ea40578079019a15cc04a80190b92040a00cc5950b2e042c0b081530b06137c293851919c2332c621801902b501e62cb856705fa2ea40578595021605840a98bd102b6172403c810280ef000c06380768307281c21d89fc8303114c0b2404b8312012a02bc20f1749004e02b801281df015c07740ed80ae03b2070c05701c105fe02b8b7e80ff015c03f417b80ae0e8a04ac0570129022e02b808a8073015c01c417580ae2daa0b6c05716f905ae02b85d282cf015c3c9416380ae1e8a0b0c0570f3d057602b875482b7015c3a8415980ae1eea0abc0570e6d055602b87f082a7015c40d414780ae1f3a0a1c057107904fe02b88228273015c3df413780ae20c2098c057101904ae02b88268253015c404412580ae1ea2091c0571071048602b8844823f015c3a2411d80ae1e5a08dc0570f69046602b8810822f015c3d8411580ae1d92089c05710a5044602b87ea821f015c3ae410d80ae1da2085c0571029042602b881c820f015c425410380ae205a080c0570fdd03ee02b87f281f3015c42840f380ae1f8a075c0571069038e02b882c81a3015c3c740cd80ae1dd2061c0570ef902c602b872a815f015c39240ad80ae1cba04ec0570fa901ee02b8d2c803701ec2ad80d10035007602b801c812f015c3b680570136)) (q (ReplayFast.packedGroup 4 0x28c42c8893a800303f4008803f007a000422780210046058406682eb012a2b2c18780848047008c2058116804300f4227803f0612020a00ac5cb001e00a409f817b0261003e2e58015004202942358159001e055200ac01508ee11ac09f402385d603fc4f94021889e01dc00d4015804603ca008c01b071e010c00d400b8026002c008401396ca002c00940118056046c179810c801b066c01a85cb001a02ec010802d0146010400a814506050036225800d0176008404f80c109523304036833700d600945b28019004e000434a85090022158c2b381a3012200e2008c44b001a02ec010809f018200642ad802d002200bc67984b5007605cc02240118896003405d8021013e0304254802700320004660806d066e156c01285b1017e006400085cb0492328c0c0859b0155003601680bb004a112c2d88041002a051400880330b960c1c0338031189e011c218800d0b3615f42b7400d805a00340208145002200da023c041028a003412280378caa0054182805a806308340d48031197500ce016800d0022010422583b7002a0c1c0188245006602ec010844b0366326c0268027095100ce0208655059900462258cc10176008405b802d002a0c140da8036801b02ec0108069013e005400680330022112c66080bb004202dc0968b328067) (q (ReplayFast.packedGroup 3 0x642358002800300040028015000211dc00b400580020044241844b016a003a000c011001a00240008013001602d4002800718a61a6c309847902ba02c409d80f2801311e400d40018002002200dc00100fd005e00080fa802b0004075401180020072001c0010242120408840018036000c000400f80020484007803500b1003e00b80018b960004007811908fa0442000c5cb0022003c01f80010272059c07f81470816323400f40018b9632342e58015001e004401f8001003e00f422780dd090a281a00fca0516ba2fec00f8a3114e205a449d4001802200fc000802115d60c240b98a70804305c40be818714e2) (ReplayFast.packedGroup 0 0x400c800508da000a002c001002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18003 : (runProg 6 (evenMask 217) (s18003,get4 s18003 0) p18003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h38 h47 h62 h64 h78 h91 h94 h96 h102 h103 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s18003 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),Z7274,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2240 u111 111),Z3470⟩,⟨⟨(R u65 Z207 65),Z6716,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),(R Z7512 u94 94),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u47 (R u15 Z2421 15) 47),Z3858⟩,⟨⟨Z517,Z6934,Z517,Z517⟩,Z1594,(R u53 Z2735 53),Z4671⟩,⟨⟨(R u15 Z719 15),Z7113,(R u15 Z719 15),(R u15 Z719 15)⟩,Z1990,(R u121 Z2982 121),Z5399⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5819,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,Z7337,Z1099,Z1099⟩,(R Z2291 u124 124),Z3575⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z6760,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1335 u94 94),Z7603,(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R u128 Z2497 128),(R Z4246 u62 62)⟩,⟨⟨(R u68 Z577 68),Z6983,(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1706 u113 113),(R u117 (R u114 Z2784 114) 117),(R (R Z5146 u62 62) u103 103)⟩,⟨⟨(R u65 Z843 65),Z7168,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2089 57),(R Z3074 u64 64),(R Z5481 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5850 u62 62) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1153,Z7418,Z1153,Z1153⟩,(R u38 Z2350 38),Z3675⟩,⟨⟨(R u68 Z367 68),Z6831,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1420 u32 32),Z7680,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u114 (R Z2611 u113 113) 114),(R Z4524 u103 103)⟩,⟨⟨(R u78 Z633 78),Z7037,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u4 Z1827 4),(R u117 Z2847 117),(R Z5215 u91 91)⟩,⟨⟨Z917,Z7204,Z917,Z917⟩,Z2145,(R u128 Z3244 128),Z5559⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6329,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1198,Z7457,Z1198,Z1198⟩,(R u47 (R u15 Z2405 15) 47),Z3786⟩,⟨⟨(R u65 Z431 65),Z6904,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1505,(R Z7737 u94 94),Z1505,Z1505⟩,Z2672,Z4622⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z7074,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R u68 Z1864 68),(R u121 Z2933 121),(R Z5305 u62 62)⟩,⟨⟨(R u4 Z984 4),Z7236,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2177,Z3351,(R Z5728 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5788 u62 62),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),Z7281,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2245,Z3495⟩,⟨⟨(R u65 Z218 65),Z6725,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1282 u91 91),Z7517,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u47 Z2458 47),Z3862⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z6940,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u128 (R u96 Z1642 96) 128),(R u117 Z2740 117),(R (R Z4722 u62 62) u124 124)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z7122,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,(R u38 Z2033 38),(R u57 Z3002 57),(R Z5413 u62 62)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5831,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,Z7351,Z1118,Z1118⟩,Z2295,Z3585⟩,⟨⟨(R u4 Z339 4),Z6785,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1340 u94 94),Z7634,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2502 u111 111),(R Z4342 u91 91)⟩,⟨⟨(R u68 Z587 68),(R Z6995 u94 94),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u114 Z1746 114),(R u53 Z2808 53),Z5168⟩,⟨⟨(R Z859 u113 113),Z7180,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u121 Z2115 121),(R u57 (R u53 Z3122 53) 57),(R (R Z5492 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5865,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1172,Z7425,Z1172,Z1172⟩,Z2375,Z3710⟩,⟨⟨(R u68 Z378 68),(R Z6842 u94 94),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1447,(R Z7695 u94 94),Z1447,Z1447⟩,Z2635,(R (R Z4548 u62 62) u103 103)⟩,⟨⟨(R u78 Z679 78),Z7044,(R u78 Z679 78),(R u78 Z679 78)⟩,(R u4 Z1836 4),(R Z2881 u64 64),(R Z5261 u103 103)⟩,⟨⟨Z942,(R Z7217 u94 94),Z942,Z942⟩,Z2154,(R u128 (R u96 Z3299 96) 128),(R Z5570 u62 62)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6471,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),Z7466,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u47 Z2409 47),Z3806⟩,⟨⟨(R Z462 u14 14),Z6908,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1564,Z7776,Z1564,Z1564⟩,Z2684,Z4635⟩,⟨⟨(R u15 Z707 15),Z7083,(R u15 Z707 15),(R u15 Z707 15)⟩,(R u53 (R u38 Z1881 38) 53),(R u121 Z2940 121),(R Z5312 u62 62)⟩,⟨⟨(R u4 Z990 4),Z7246,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2185,Z3357,(R (R Z5735 u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5800 u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),Z7298,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2269,Z3538⟩,⟨⟨(R u78 Z256 78),Z6737,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1300,Z7567,Z1300,Z1300⟩,Z2465,Z3875⟩,⟨⟨(R u4 Z555 4),Z6953,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u128 (R u96 Z1652 96) 128),(R u117 Z2745 117),(R Z4731 u62 62)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z7131 u94 94),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u38 Z2046 38),(R u57 Z3013 57),(R Z5424 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5835 u62 62) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1127 u94 94),Z7383,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2339,Z3594⟩,⟨⟨(R u4 Z346 4),Z6795,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1358,(R Z7643 u94 94),Z1358,Z1358⟩,(R u114 Z2598 114),(R (R Z4364 u62 62) u91 91)⟩,⟨⟨Z599,Z7004,Z599,Z599⟩,Z1782,(R u53 Z2819 53),Z5177⟩,⟨⟨Z895,Z7190,Z895,Z895⟩,(R u121 Z2123 121),(R u121 (R u117 Z3148 117) 121),(R (R (R Z5506 u62 62) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5871 u62 62),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1179,Z7435,Z1179,Z1179⟩,(R u78 Z2384 78),Z3737⟩,⟨⟨(R u1 Z392 1),Z6884,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,Z7707,Z1472,Z1472⟩,Z2659,(R Z4582 u62 62)⟩,⟨⟨(R u78 Z685 78),Z7053,(R u78 Z685 78),(R u78 Z685 78)⟩,(R u68 Z1851 68),(R u128 Z2903 128),(R Z5283 u62 62)⟩,⟨⟨(R Z967 u91 91),Z7222,(R Z967 u91 91),(R Z967 u91 91)⟩,Z2163,(R u128 (R u96 Z3310 96) 128),(R Z5586 u62 62)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6545 u94 94),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),Z7474,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u47 Z2413 47),Z3828⟩,⟨⟨(R u78 Z473 78),Z6915,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1568,Z7787,Z1568,Z1568⟩,(R Z2717 u124 124),Z4658⟩,⟨⟨(R u15 Z711 15),Z7098,(R u15 Z711 15),(R u15 Z711 15)⟩,(R u38 Z1935 38),(R u57 Z2949 57),(R (R Z5371 u62 62) u103 103)⟩,⟨⟨(R u68 Z1006 68),Z7257,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2189,Z3378,(R (R (R Z5750 u62 62) u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1087,Z7330,Z1087,Z1087⟩,Z2275,Z3550⟩,⟨⟨(R u15 Z301 15),Z6752,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1312,Z7586,Z1312,Z1312⟩,(R Z2480 u64 64),Z3883⟩,⟨⟨(R u4 Z563 4),Z6976,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u65 Z1692 65),(R u53 Z2757 53),Z5080⟩,⟨⟨(R u78 Z799 78),Z7150,(R u78 Z799 78),(R u78 Z799 78)⟩,(R (R Z2080 u102 102) u103 103),(R u121 Z3039 121),(R (R Z5463 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5845 u62 62),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,Z7409,Z1135,Z1135⟩,Z2346,Z3620⟩,⟨⟨(R u4 Z353 4),Z6816,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1398,Z7658,Z1398,Z1398⟩,(R u114 (R Z2607 u113 113) 114),(R Z4410 u124 124)⟩,⟨⟨Z618,Z7014,Z618,Z618⟩,(R Z1814 u103 103),(R u117 Z2833 117),(R Z5192 u62 62)⟩,⟨⟨(R u114 Z903 114),Z7196,(R u114 Z903 114),(R u114 Z903 114)⟩,Z2131,(R Z3209 u94 94),(R Z5538 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6213,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1186,(R Z7447 u94 94),Z1186,Z1186⟩,(R Z2395 u102 102),Z3756⟩,⟨⟨(R u65 Z424 65),Z6892,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1496 u94 94),Z7721,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2663 u113 113),(R Z4614 u62 62)⟩,⟨⟨(R u78 Z696 78),Z7069,(R u78 Z696 78),(R u78 Z696 78)⟩,(R u68 Z1859 68),(R u57 Z2926 57),Z5293⟩,⟨⟨(R u4 Z976 4),Z7229,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2173,Z3323,(R Z5721 u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6657,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1239 57),Z7481,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u47 (R u15 Z2417 15) 47),Z3835⟩,⟨⟨(R u78 Z485 78),Z6924,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u15 Z1573 15),Z7819,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2728 53),(R Z4667 u62 62)⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z7108 u94 94),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,(R u38 Z1945 38),(R u121 Z2978 121),Z5393⟩,⟨⟨(R u68 Z1013 68),Z7263,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2224,Z3417,Z5764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5781 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),Z7276,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2241 u111 111),Z3471⟩,⟨⟨(R u65 Z208 65),Z6719,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),Z7513,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2454,Z3859⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6935,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R (R Z1605 u79 79) u91 91),(R u53 Z2736 53),Z4672⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z7114,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,Z2000,Z2999,(R Z5401 u62 62)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5821 u62 62),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z7338,Z1105,Z1105⟩,(R Z2292 u124 124),Z3577⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z6767,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1336 u94 94),Z7616,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2498,(R Z4248 u62 62)⟩,⟨⟨(R u68 Z580 68),Z6984,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1712,(R u117 (R u114 Z2786 114) 117),(R Z5155 u62 62)⟩,⟨⟨(R u65 Z845 65),Z7173,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2091 57),(R Z3075 u64 64),(R (R Z5486 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5851 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1155,Z7421,Z1155,Z1155⟩,(R u38 Z2353 38),Z3684⟩,⟨⟨(R u68 Z371 68),Z6833,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1431 96),(R Z7689 u94 94),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2613,(R (R Z4542 u103 103) u124 124)⟩,⟨⟨(R u78 Z634 78),Z7038,(R u78 Z634 78),(R u78 Z634 78)⟩,(R u4 Z1828 4),Z2859,(R (R Z5219 u91 91) u124 124)⟩,⟨⟨Z932,(R Z7205 u94 94),Z932,Z932⟩,Z2147,(R u128 Z3246 128),(R Z5564 u62 62)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6353,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1203 u32 32),Z7459,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u47 Z2406 47),Z3789⟩,⟨⟨Z436,Z6905,Z436,Z436⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z7748 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2674,Z4623⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z7076,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,Z1871,(R u121 Z2934 121),(R Z5308 u62 62)⟩,⟨⟨(R u4 Z986 4),(R Z7238 u94 94),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2178,Z3352,(R (R Z5730 u62 62) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),Z7285,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2248,Z3498⟩,⟨⟨(R u65 Z219 65),Z6729,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,Z7518,Z1288,Z1288⟩,(R u47 Z2459 47),Z3863⟩,⟨⟨(R u4 Z548 4),Z6942,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u96 Z1649 96),(R u117 Z2741 117),(R Z4726 u124 124)⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z7123,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,Z2038,(R u57 Z3003 57),(R (R Z5415 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5832 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1123 u94 94),(R Z7353 u94 94),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u47 Z2306 47),Z3586⟩,⟨⟨(R u4 Z340 4),Z6787,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1346,Z7637,Z1346,Z1346⟩,(R u57 (R u53 Z2518 53) 57),(R Z4344 u91 91)⟩,⟨⟨(R u68 Z590 68),Z7001,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u114 Z1752 114),(R u53 Z2809 53),(R Z5170 u62 62)⟩,⟨⟨Z864,Z7182,Z864,Z864⟩,(R u121 Z2117 121),(R u57 (R u53 Z3123 53) 57),(R Z5493 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5868 u62 62),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1176,Z7426,Z1176,Z1176⟩,(R u78 Z2378 78),Z3712⟩,⟨⟨(R u68 Z379 68),(R Z6843 u94 94),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1450,Z7699,Z1450,Z1450⟩,Z2639,(R Z4552 u103 103)⟩,⟨⟨(R u78 Z680 78),Z7047,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u4 Z1837 4),(R Z2883 u64 64),(R (R Z5266 u62 62) u103 103)⟩,⟨⟨Z956,Z7218,Z956,Z956⟩,Z2157,(R u128 (R u96 Z3300 96) 128),Z5571⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6473,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1216 96),Z7468,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u47 (R u15 Z2410 15) 47),Z3823⟩,⟨⟨(R Z465 u14 14),Z6911,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u15 Z1565 15),Z7782,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R Z2690 u50 50),(R Z4638 u124 124)⟩,⟨⟨(R u15 Z708 15),Z7084,(R u15 Z708 15),(R u15 Z708 15)⟩,(R u117 Z1914 117),(R u121 Z2941 121),(R (R Z5325 u62 62) u91 91)⟩,⟨⟨(R u68 Z999 68),(R Z7248 u94 94),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2186,Z3373,(R (R Z5736 u62 62) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),Z7301,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2270,Z3540⟩,⟨⟨(R u78 Z262 78),Z6742,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1302,Z7574,Z1302,Z1302⟩,Z2467,Z3880⟩,⟨⟨(R u4 Z557 4),Z6967,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u96 (R Z1653 u94 94) 96),(R u117 Z2751 117),(R Z4732 u62 62)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z7135 u94 94),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,Z2047,(R u57 Z3014 57),(R (R Z5429 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5836 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1128 u94 94),Z7386,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2342 u111 111),Z3596⟩,⟨⟨(R u4 Z347 4),Z6797,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1363,(R Z7650 u94 94),Z1363,Z1363⟩,(R u114 Z2599 114),(R Z4366 u91 91)⟩,⟨⟨(R u15 Z611 15),Z7005,(R u15 Z611 15),(R u15 Z611 15)⟩,Z1799,(R u53 Z2820 53),(R Z5185 u62 62)⟩,⟨⟨(R u114 Z897 114),Z7191,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u121 Z2125 121),(R u121 (R u117 Z3149 117) 121),(R (R Z5507 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5872 u62 62) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1180,Z7438,Z1180,Z1180⟩,(R u78 Z2387 78),Z3738⟩,⟨⟨(R u1 Z402 1),Z6885,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1473,Z7708,Z1473,Z1473⟩,(R Z2660 u113 113),Z4586⟩,⟨⟨(R u78 Z687 78),Z7056,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u68 Z1853 68),Z2908,Z5285⟩,⟨⟨(R Z968 u91 91),Z7225,(R Z968 u91 91),(R Z968 u91 91)⟩,Z2164,(R u128 (R Z3311 u124 124) 128),(R Z5710 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6549 u94 94),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1223 96),Z7475,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u47 (R u15 Z2414 15) 47),Z3829⟩,⟨⟨Z476,Z6917,Z476,Z476⟩,⟨(R u15 Z1570 15),Z7789,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u53 Z2722 53),(R Z4662 u124 124)⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z7101,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,(R u38 Z1937 38),(R u57 Z2950 57),(R Z5380 u62 62)⟩,⟨⟨(R u68 Z1008 68),Z7259,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2193,Z3412,(R (R Z5752 u62 62) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5814 u62 62) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z7332,Z1088,Z1088⟩,Z2279,Z3566⟩,⟨⟨Z310,Z6755,Z310,Z310⟩,⟨Z1316,(R Z7595 u94 94),Z1316,Z1316⟩,Z2491,Z3884⟩,⟨⟨(R u4 Z564 4),Z6977,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u65 Z1694 65),(R u53 (R u38 Z2763 38) 53),Z5081⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z7156,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,(R Z2081 u103 103),(R (R Z3050 u91 91) u124 124),(R Z5466 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5846,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1137,Z7411,Z1137,Z1137⟩,(R Z2347 u111 111),Z3637⟩,⟨⟨(R u68 Z361 68),Z6820,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1403,Z7661,Z1403,Z1403⟩,(R u114 (R Z2608 u113 113) 114),(R Z4414 u62 62)⟩,⟨⟨Z619,Z7022,Z619,Z619⟩,Z1818,(R u117 Z2836 117),(R Z5193 u91 91)⟩,⟨⟨(R u114 Z905 114),Z7197,(R u114 Z905 114),(R u114 Z905 114)⟩,Z2136,Z3211,(R (R Z5540 u62 62) u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6273,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1189,(R Z7451 u94 94),Z1189,Z1189⟩,(R u47 Z2402 47),Z3760⟩,⟨⟨(R u65 Z427 65),Z6899,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1497 u94 94),Z7723,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2665 u113 113),(R Z4616 u62 62)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z7070,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,(R u68 Z1860 68),(R u57 Z2927 57),Z5294⟩,⟨⟨(R u4 Z978 4),Z7232,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2174,Z3331,(R (R Z5723 u62 62) u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6673,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1242 57),Z7501,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u47 Z2418 47),Z3837⟩,⟨⟨Z490,Z6926,Z490,Z490⟩,⟨(R u96 Z1581 96),Z7833,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2729 53),(R Z4668 u62 62)⟩,⟨⟨(R u15 Z716 15),Z7109,(R u15 Z716 15),(R u15 Z716 15)⟩,(R u38 Z1947 38),(R u121 Z2979 121),(R Z5394 u124 124)⟩,⟨⟨(R u68 Z1015 68),Z7266,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2236 u111 111),Z3418,(R Z5766 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5784 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),Z7278,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2242,Z3472⟩,⟨⟨(R u65 Z212 65),Z6720,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z7514,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u47 Z2455 47),Z3860⟩,⟨⟨(R Z543 u91 91),(R Z6936 u94 94),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u128 (R u96 Z1639 96) 128),(R u117 Z2737 117),(R Z4702 u62 62)⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z7116,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,Z2030,(R u57 Z3000 57),Z5402⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5822,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z7341,Z1108,Z1108⟩,(R Z2293 u124 124),Z3581⟩,⟨⟨Z334,Z6781,Z334,Z334⟩,⟨(R Z1337 u94 94),Z7621,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u128 Z2499 128),(R Z4306 u62 62)⟩,⟨⟨(R u68 Z581 68),Z6986,(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1736 u50 50),(R u117 Z2788 117),(R Z5163 u62 62)⟩,⟨⟨(R u65 Z849 65),Z7176,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2093 57),(R Z3078 u64 64),(R Z5487 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5852 u62 62),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1156,Z7423,Z1156,Z1156⟩,(R u38 Z2359 38),Z3707⟩,⟨⟨(R u68 Z372 68),Z6837,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1432 96),(R Z7691 u94 94),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2623,(R (R Z4546 u62 62) u103 103)⟩,⟨⟨(R u78 Z635 78),Z7041,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u4 Z1831 4),Z2878,(R (R Z5220 u62 62) u91 91)⟩,⟨⟨Z935,Z7206,Z935,Z935⟩,Z2149,(R Z3263 u111 111),Z5565⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6457,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),Z7462,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u47 Z2407 47),Z3799⟩,⟨⟨Z440,Z6906,Z440,Z440⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z7757 u94 94),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,Z2675,Z4624⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z7077,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R u53 (R u38 Z1874 38) 53),(R u121 Z2937 121),(R (R Z5310 u62 62) u124 124)⟩,⟨⟨(R u4 Z987 4),Z7239,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2183,Z3353,(R Z5731 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5794 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),Z7288,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2254,Z3531⟩,⟨⟨Z228,Z6733,Z228,Z228⟩,⟨Z1294,(R Z7522 u94 94),Z1294,Z1294⟩,(R u47 Z2461 47),Z3866⟩,⟨⟨(R u4 Z551 4),Z6944,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u128 (R u96 Z1650 96) 128),(R u117 Z2743 117),(R Z4729 u62 62)⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z7124,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,(R u38 Z2042 38),(R u57 Z3010 57),(R Z5416 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5833 u62 62),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1124 u94 94),Z7364,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2320,Z3591⟩,⟨⟨(R u4 Z341 4),Z6789,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1347,Z7638,Z1347,Z1347⟩,(R u57 (R u53 Z2524 53) 57),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u68 Z592 68),Z7002,(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z1760 u102 102),(R u53 Z2810 53),Z5171⟩,⟨⟨Z885,Z7186,Z885,Z885⟩,(R u121 Z2119 121),(R u121 (R u117 Z3136 117) 121),(R (R Z5501 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5869 u62 62) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1177,Z7428,Z1177,Z1177⟩,Z2380,Z3726⟩,⟨⟨Z384,Z6857,Z384,Z384⟩,⟨Z1455,Z7701,Z1455,Z1455⟩,Z2645,Z4564⟩,⟨⟨(R u78 Z682 78),Z7048,(R u78 Z682 78),(R u78 Z682 78)⟩,(R u4 Z1838 4),(R Z2885 u64 64),(R Z5275 u62 62)⟩,⟨⟨(R Z964 u91 91),Z7219,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2159,(R u128 (R u96 Z3305 96) 128),(R Z5582 u62 62)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6497,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1217 96),Z7470,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u47 (R u15 Z2411 15) 47),Z3826⟩,⟨⟨(R Z466 u14 14),Z6912,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1566,Z7783,Z1566,Z1566⟩,(R u114 Z2693 114),(R Z4642 u62 62)⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z7089,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,(R u117 Z1917 117),(R u121 Z2944 121),(R Z5338 u62 62)⟩,⟨⟨(R u68 Z1002 68),(R Z7251 u94 94),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2187,Z3375,(R Z5737 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5809 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),Z7305,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2272,Z3546⟩,⟨⟨(R u78 Z268 78),Z6746,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1305,Z7576,Z1305,Z1305⟩,Z2469,Z3881⟩,⟨⟨(R u4 Z560 4),(R Z6972 u94 94),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u1 Z1663 1),(R u117 (R Z2752 u113 113) 117),(R Z5058 u91 91)⟩,⟨⟨(R u78 Z797 78),Z7139,(R u78 Z797 78),(R u78 Z797 78)⟩,(R (R Z2077 u102 102) u103 103),(R u121 Z3036 121),(R (R Z5457 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5837 u62 62),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,Z7399,Z1129,Z1129⟩,(R Z2344 u111 111),Z3603⟩,⟨⟨(R u4 Z351 4),Z6800,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1364,Z7654,Z1364,Z1364⟩,(R u114 Z2602 114),(R Z4380 u103 103)⟩,⟨⟨(R u15 Z613 15),Z7007,(R u15 Z613 15),(R u15 Z613 15)⟩,Z1805,(R u53 Z2821 53),(R Z5188 u62 62)⟩,⟨⟨(R u114 Z899 114),(R Z7192 u94 94),(R u114 Z899 114),(R u114 Z899 114)⟩,(R u121 Z2126 121),(R u128 Z3196 128),(R (R Z5508 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5985,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1181,Z7442,Z1181,Z1181⟩,(R u78 Z2390 78),Z3741⟩,⟨⟨(R u65 Z415 65),Z6886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,Z7712,Z1485,Z1485⟩,(R Z2661 u113 113),Z4596⟩,⟨⟨(R u78 Z691 78),Z7062,(R u78 Z691 78),(R u78 Z691 78)⟩,(R u68 Z1854 68),(R u57 Z2920 57),(R Z5290 u62 62)⟩,⟨⟨(R Z969 u91 91),Z7227,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2166,Z3317,(R (R Z5715 u62 62) u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6553 u94 94),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1231,Z7477,Z1231,Z1231⟩,(R u47 Z2415 47),Z3830⟩,⟨⟨(R u78 Z478 78),Z6920,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1571,Z7792,Z1571,Z1571⟩,(R u53 Z2725 53),(R Z4665 u62 62)⟩,⟨⟨(R u15 Z713 15),Z7105,(R u15 Z713 15),(R u15 Z713 15)⟩,(R u38 Z1939 38),(R u57 Z2956 57),(R Z5388 u62 62)⟩,⟨⟨(R u68 Z1010 68),Z7260,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2198,Z3413,(R Z5759 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5816 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1090,(R Z7333 u94 94),Z1090,Z1090⟩,Z2281,Z3572⟩,⟨⟨(R Z328 u79 79),Z6756,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1328,Z7599,Z1328,Z1328⟩,(R u128 Z2492 128),Z3886⟩,⟨⟨(R u4 Z566 4),Z6978,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u65 Z1698 65),(R u117 (R u114 Z2780 114) 117),(R (R Z5100 u62 62) u91 91)⟩,⟨⟨Z833,Z7161,Z833,Z833⟩,(R Z2082 u102 102),Z3072,(R Z5476 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5848 u62 62),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,Z7412,Z1146,Z1146⟩,Z2348,Z3641⟩,⟨⟨(R u68 Z365 68),Z6823,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1404,Z7673,Z1404,Z1404⟩,(R u114 (R Z2609 u113 113) 114),Z4418⟩,⟨⟨(R u78 Z631 78),Z7025,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u4 Z1822 4),(R u117 Z2843 117),(R Z5206 u62 62)⟩,⟨⟨(R u114 Z908 114),Z7198,(R u114 Z908 114),(R u114 Z908 114)⟩,Z2137,(R Z3233 u64 64),Z5544⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6301,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1192,Z7455,Z1192,Z1192⟩,(R u47 Z2403 47),Z3762⟩,⟨⟨(R u65 Z428 65),Z6901,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1498 u94 94),Z7725,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2666,Z4618⟩,⟨⟨(R u78 Z700 78),Z7071,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u68 Z1862 68),(R u57 Z2929 57),(R Z5296 u62 62)⟩,⟨⟨(R u4 Z980 4),Z7233,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2175,Z3335,(R Z5724 u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6681,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z7502 u94 94),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u47 (R u15 Z2419 15) 47),Z3839⟩,⟨⟨Z493,Z6930,Z493,Z493⟩,⟨(R u96 Z1583 96),Z7835,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u53 Z2731 53),Z4669⟩,⟨⟨(R u15 Z717 15),Z7110,(R u15 Z717 15),(R u15 Z717 15)⟩,(R u38 Z1948 38),(R u121 (R u114 Z2980 114) 121),(R Z5395 u62 62)⟩,⟨⟨(R u68 Z1016 68),Z7268,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2237 u111 111),Z3420,Z5767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5786 u62 62) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1053 117),Z7279,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2243,Z3479⟩,⟨⟨(R u65 Z213 65),Z6722,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),Z7516,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u47 Z2456 47),Z3861⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6937,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u128 (R u96 Z1641 96) 128),(R u117 Z2739 117),(R Z4714 u62 62)⟩,⟨⟨(R u15 Z722 15),Z7120,(R u15 Z722 15),(R u15 Z722 15)⟩,(R u38 Z2032 38),(R u57 Z3001 57),(R Z5410 u62 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5830 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z7347,Z1114,Z1114⟩,(R Z2294 u124 124),Z3583⟩,⟨⟨(R u4 Z335 4),Z6784,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1339 u94 94),(R Z7633 u94 94),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u128 Z2500 128),Z4310⟩,⟨⟨(R u68 Z586 68),(R Z6992 u94 94),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1740,(R u53 Z2807 53),Z5165⟩,⟨⟨(R u65 Z851 65),Z7179,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2112 121),(R u57 (R u53 Z3116 53) 57),(R Z5489 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5864 u62 62),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,(R Z7424 u94 94),Z1160,Z1160⟩,(R (R Z2371 u14 14) u62 62),Z3708⟩,⟨⟨(R u68 Z373 68),(R Z6839 u94 94),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z7692 u94 94),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2634,(R (R Z4547 u62 62) u103 103)⟩,⟨⟨(R Z651 u79 79),Z7042,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u4 Z1834 4),(R Z2880 u64 64),Z5228⟩,⟨⟨Z938,Z7215,Z938,Z938⟩,Z2151,(R u128 (R u96 Z3294 96) 128),Z5568⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6469,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1210 96),Z7464,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u47 (R u15 Z2408 15) 47),Z3803⟩,⟨⟨(R Z461 u14 14),(R Z6907 u94 94),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1553,Z7770,Z1553,Z1553⟩,Z2683,Z4633⟩,⟨⟨(R u15 Z706 15),Z7080,(R u15 Z706 15),(R u15 Z706 15)⟩,(R u53 (R u38 Z1879 38) 53),(R u121 Z2938 121),(R Z5311 u124 124)⟩,⟨⟨(R u4 Z989 4),Z7242,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2184,Z3355,(R Z5733 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z7295,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2264,Z3536⟩,⟨⟨(R Z249 u14 14),Z6736,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1299,(R Z7525 u94 94),Z1299,Z1299⟩,(R u47 Z2463 47),Z3868⟩,⟨⟨(R u4 Z554 4),Z6950,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u128 (R u96 Z1651 96) 128),(R u117 Z2744 117),(R Z4730 u62 62)⟩,⟨⟨Z758,Z7126,Z758,Z758⟩,(R u38 Z2044 38),(R u57 Z3012 57),(R Z5417 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5834,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1126 u94 94),Z7377,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2330,Z3593⟩,⟨⟨(R u4 Z345 4),Z6791,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,Z7641,Z1349,Z1349⟩,(R u57 (R u53 Z2525 53) 57),(R (R Z4362 u62 62) u91 91)⟩,⟨⟨Z595,Z7003,Z595,Z595⟩,Z1765,(R u53 Z2817 53),(R Z5176 u62 62)⟩,⟨⟨Z891,Z7189,Z891,Z891⟩,(R u121 Z2121 121),(R u121 (R u117 Z3142 117) 121),(R (R Z5504 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5870 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1178,Z7432,Z1178,Z1178⟩,(R u78 Z2381 78),Z3727⟩,⟨⟨(R u1 Z389 1),Z6872,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1469,Z7703,Z1469,Z1469⟩,Z2649,(R Z4579 u124 124)⟩,⟨⟨(R u78 Z683 78),Z7051,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u68 Z1848 68),(R u128 Z2902 128),Z5278⟩,⟨⟨Z966,Z7221,Z966,Z966⟩,Z2162,(R u128 (R u96 Z3306 96) 128),(R (R Z5584 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6513,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1219 96),Z7472,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u47 Z2412 47),Z3827⟩,⟨⟨(R u78 Z472 78),Z6913,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u15 Z1567 15),Z7785,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u114 Z2695 114),Z4648⟩,⟨⟨(R u15 Z710 15),Z7095,(R u15 Z710 15),(R u15 Z710 15)⟩,(R (R Z1919 u102 102) u103 103),(R u121 (R Z2945 u113 113) 121),(R Z5366 u103 103)⟩,⟨⟨(R u68 Z1004 68),(R Z7255 u94 94),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2188,Z3376,(R (R Z5748 u62 62) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5812 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z7320,Z1076,Z1076⟩,Z2273,Z3548⟩,⟨⟨(R Z277 u102 102),Z6751,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1311,Z7582,Z1311,Z1311⟩,Z2472,Z3882⟩,⟨⟨(R u4 Z561 4),Z6973,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u65 Z1689 65),(R u53 (R u38 Z2756 38) 53),(R Z5071 u62 62)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z7143,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,(R (R Z2079 u102 102) u103 103),(R u121 Z3037 121),(R (R (R Z5462 u62 62) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5843,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,Z7402,Z1134,Z1134⟩,(R Z2345 u111 111),Z3613⟩,⟨⟨(R u4 Z352 4),Z6812,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,Z7656,Z1394,Z1394⟩,(R u114 Z2605 114),Z4396⟩,⟨⟨(R u15 Z615 15),Z7010,(R u15 Z615 15),(R u15 Z615 15)⟩,(R Z1813 u103 103),(R u53 Z2822 53),(R (R Z5190 u62 62) u124 124)⟩,⟨⟨Z901,Z7193,Z901,Z901⟩,(R u121 Z2128 121),(R u128 Z3198 128),(R Z5535 u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6212,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R Z7444 u94 94),Z1182,Z1182⟩,(R u78 Z2393 78),Z3746⟩,⟨⟨(R u65 Z418 65),Z6889,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1495 u94 94),Z7719,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R Z2662 u113 113),(R Z4610 u124 124)⟩,⟨⟨(R u78 Z693 78),Z7066,(R u78 Z693 78),(R u78 Z693 78)⟩,(R u68 Z1857 68),(R u57 Z2921 57),Z5291⟩,⟨⟨Z970,(R Z7228 u94 94),Z970,Z970⟩,Z2167,Z3321,(R Z5718 u103 103)⟩⟩,⟨⟨⟨Z175,Z6581,Z175,Z175⟩,⟨Z1235,Z7479,Z1235,Z1235⟩,(R u47 (R u15 Z2416 15) 47),Z3833⟩,⟨⟨(R u78 Z479 78),Z6923,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u15 Z1572 15),Z7818,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2726 53),(R Z4666 u62 62)⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z7107,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,(R u38 Z1942 38),(R u121 (R u114 Z2977 114) 121),Z5390⟩,⟨⟨(R u68 Z1012 68),Z7261,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2223,Z3415,Z5761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,Z7334,Z1093,Z1093⟩,(R Z2289 u124 124),Z3574⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z6758,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1329,Z7601,Z1329,Z1329⟩,(R u128 Z2494 128),(R Z4182 u62 62)⟩,⟨⟨(R u68 Z574 68),Z6980,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u65 Z1700 65),(R u117 Z2783 117),(R Z5141 u103 103)⟩,⟨⟨(R u65 Z840 65),Z7165,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2086 57),(R Z3073 u64 64),(R (R Z5479 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5849,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,Z7417,Z1151,Z1151⟩,Z2349,Z3674⟩,⟨⟨(R u68 Z366 68),Z6827,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1415 u32 32),Z7676,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u114 (R Z2610 u113 113) 114),Z4420⟩,⟨⟨(R u78 Z632 78),Z7029,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u4 Z1825 4),(R u117 Z2845 117),(R Z5208 u91 91)⟩,⟨⟨Z911,Z7200,Z911,Z911⟩,Z2140,(R u128 Z3242 128),(R Z5557 u62 62)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z6309 u94 94),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1195,Z7456,Z1195,Z1195⟩,(R u47 Z2404 47),Z3784⟩,⟨⟨(R u65 Z430 65),Z6902,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R Z7735 u94 94),Z1499,Z1499⟩,Z2671,Z4621⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z7072 u94 94),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,(R u68 Z1863 68),(R u121 Z2930 121),Z5297⟩,⟨⟨(R u4 Z982 4),Z7234,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2176,Z3337,(R Z5725 u103 103)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6714,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),Z7503,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u47 (R u15 Z2420 15) 47),Z3854⟩,⟨⟨(R u15 Z512 15),Z6933,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1588 96),Z7838,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u53 Z2732 53),Z4670⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z7112,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,(R u38 Z1950 38),(R u121 (R u114 Z2981 114) 121),Z5396⟩,⟨⟨Z1023,Z7272,Z1023,Z1023⟩,(R Z2238 u111 111),Z3422,(R Z5772 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18003 ok18003)
