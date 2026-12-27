import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s28515 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 837764097012875308) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 1022408384273760268) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 999902481436360726) (lf 1958091) (lf 1958091))) (node (node (lf 2885787659) (lf 98965106884660) (lf 2885787659) (lf 2885787659)) (node (lf 11068532859376786243596) (lf 8486484154289517969454) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122609573945543) (lf 1022408385615937568) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056371) (lf 990893084902883376) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 117656804884566) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 927843786141843514) (lf 1466515) (lf 1466515)) (node (lf 999917328870719638) (lf 1022431477776384068) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211535)) (node (node (lf 14698111123) (lf 927843783054671900) (lf 14698111123) (lf 14698111123)) (node (lf 103916332548268) (lf 963883578411368526) (lf 103916332548268) (lf 103916332548268)) (node (lf 827491) (lf 8191029986742780477454) (lf 827491) (lf 827491)) (lf 3260743))) (node (node (node (lf 1597575) (lf 113258757996572) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 8412679162496524402732) (lf 15503532199) (lf 15503532199)) (node (lf 15638077641) (lf 1022407284896333838) (lf 15638077641) (lf 15638077641)) (node (lf 1941677) (lf 846773497304055834) (lf 1941677) (lf 1941677))) (node (node (lf 81000834017446539126980612) (lf 102263641866298) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 837768495059386420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 124807187562532) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800663) (lf 936852088934760504) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980732527781374738436) (lf 8456503303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6936804533563976614036) (lf 981886981804605498) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844702937114) (lf 1044959922079203408) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3522845)) (node (node (lf 10805797007) (lf 963883575726948380) (lf 10805797007) (lf 10805797007)) (node (lf 4228325409) (lf 117656200593492) (lf 4228325409) (lf 4228325409)) (node (lf 134705543946405) (lf 5903633724897170210836) (lf 134705543946405) (lf 134705543946405)) (lf 3424599))) (node (node (node (lf 1613957) (lf 9060728860) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 810743596881182766) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 1022435872601735188) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 990888685782564896) (lf 16040714415) (lf 16040714415))) (node (node (lf 113809185431691) (lf 112158642372615) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015240155279) (lf 1026919677798547508) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 1022418282294476848) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 120959568150598) (lf 2056379) (lf 2056379))) (node (node (lf 1761431) (lf 837764092583575580) (lf 1761431) (lf 1761431)) (node (lf 101167016493206) (lf 963882476215369804) (lf 101167016493206) (lf 101167016493206)) (node (lf 14832845004) (lf 990874390789013516) (lf 14832845004) (lf 14832845004)) (lf 3375405)) (node (node (lf 14966513807) (lf 1026938369496236060) (lf 14966513807) (lf 14966513807)) (node (lf 1613893) (lf 981902374967394390) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 846773496901402644) (lf 57731273498697) (lf 57731273498697)) (lf 3440993))) (node (node (node (lf 1253511) (lf 837765197128482862) (lf 1253511) (lf 1253511)) (node (lf 11745468587) (lf 7896134300734210031662) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629901) (lf 1130525562327777302) (lf 130306960629901) (lf 130306960629901)) (node (lf 958563) (lf 1044956070567280672) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 119855827861588) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 1026919679543509044) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 1022435875017654328) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 1044957174105440350) (lf 3326211) (lf 3326211))) (node (node (lf 10805780629) (lf 95663954444316) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957909034) (lf 981896877409255500) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357932668993614) (lf 990893082486964236) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3391803)) (node (node (lf 10805772432) (lf 126452159528988) (lf 10805772432) (lf 10805772432)) (node (lf 98531217785703672605851654) (lf 119855224160346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 6789122477532624715798) (lf 893027) (lf 893027)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 918828890439909420) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 1022421578413490188) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 8191246163922941165590) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 1035926879268028468) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 95665833902126) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 1022421579755667488) (lf 131405666967695) (lf 131405666967695)) (node (lf 1126034062429536434) (lf 120958896963632) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12013707411) (lf 119855827910746) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 102261024522298) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 1022439174357893188) (lf 53332287348761) (lf 53332287348761)) (lf 3195157)) (node (node (lf 120409073868947) (lf 102261024309276) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685050028) (lf 981897976786665550) (lf 12685050028) (lf 12685050028)) (node (lf 1876195) (lf 990879888481452046) (lf 1876195) (lf 1876195)) (lf 3457357))) (node (node (node (lf 1335443) (lf 117656804573212) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 8412697176895033917484) (lf 15503581351) (lf 15503581351)) (node (lf 5302231115) (lf 1022431474152505358) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 855787293628678170) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 102263507877946) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 7896125296833490157620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632368042000) (lf 1022431475628900388) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007225) (lf 990899682509619256) (lf 2007225) (lf 2007225))) (node (node (lf 98966046916740) (lf 125352782102533) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857884217955877012) (lf 102263037886522) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350219) (lf 1044959922616074328) (lf 122610379350219) (lf 122610379350219)) (lf 3277089)) (node (node (lf 12819112087) (lf 1035941170838618140) (lf 12819112087) (lf 12819112087)) (node (lf 175926021652512) (lf 119855089664084) (lf 175926021652512) (lf 175926021652512)) (node (lf 9003074083391570215076) (lf 846761402273316884) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342681))) (node (node (node (lf 581639) (lf 94566926155820) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 7600896323561772761134) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1044959918052671508) (lf 1679437) (lf 1679437)) (node (lf 1941737) (lf 936852087324147744) (lf 1941737) (lf 1941737))) (node (node (lf 13892706443) (lf 981897977390645326) (lf 13892706443) (lf 13892706443)) (node (lf 131403384938639) (lf 8043744285419708792884) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 1022425978875985968) (lf 14698569875) (lf 14698569875)) (node (lf 208915598884972) (lf 999913479102775376) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3825410071) (lf 981879282806915100) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 1035940071327039564) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 990876589812301836) (lf 1826911) (lf 1826911)) (lf 3359023)) (node (node (lf 999887088542466190) (lf 119853210615836) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 97926681079912863791333380) (lf 117656200675414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257893) (lf 855787293226024980) (lf 15638257893) (lf 15638257893)) (lf 3424613))) (node (node (node (lf 1384581) (lf 963865986695086126) (lf 1384581) (lf 1384581)) (node (lf 11745452195) (lf 927837189206294574) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 1022413882771505178) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 972880884611612708) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 9060712532) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 7896125300132025040954) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110882003) (lf 124807321976894) (lf 122610110882003) (lf 122610110882003)) (lf 3383707)) (node (node (lf 14563942553) (lf 837768490630152220) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 1026932873683042380) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967038159) (lf 999902480765272076) (lf 14967038159) (lf 14967038159)) (lf 3522875)) (node (node (lf 11476967587) (lf 8043564137036567134252) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 126452159529056) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 990882088041611286) (lf 909387) (lf 909387)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 963864884029325356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 1022435872064864268) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 1044956069896192022) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 927843786745823290) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 1035923580129165358) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 1022435873407041568) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 990899681972748336) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 119855693938778) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741415444) (lf 8043744288718243676218) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12691792317210438467608) (lf 124809335324742) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227927)) (node (node (lf 18143888236557) (lf 102263037575196) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341871) (lf 113258019946574) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 990888684574605326) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 1089541) (lf 125353386082332) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 94566456492076) (lf 3288670247) (lf 3288670247)) (node (lf 6107521035) (lf 1022405086275698708) (lf 6107521035) (lf 6107521035)) (node (lf 8523735119) (lf 990900780007997466) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891447050372) (lf 112159112200268) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994319) (lf 927840484922605620) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448465) (lf 1044959919126413348) (lf 14027448465) (lf 14027448465)) (node (lf 1777849) (lf 1044956072177893432) (lf 1777849) (lf 1777849))) (node (node (lf 10256777027746147745798) (lf 126452763689062) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 1035930177198932026) (lf 12416606359) (lf 12416606359)) (node (lf 121510733373595) (lf 5903597691702104670220) (lf 121510733373595) (lf 121510733373595)) (lf 3195173)) (node (node (lf 14966841505) (lf 119852807913500) (lf 14966841505) (lf 14966841505)) (node (lf 97322144410151951708749891) (lf 8322285652) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798886) (lf 6789122476433113088020) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755))) (node (node (node (lf 1630343) (lf 1026915279751708679) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 837765194645454894) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 124807187447830) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941681) (lf 1044938478381236256) (lf 1941681) (lf 1941681))) (node (node (lf 1187857) (lf 1035941173053407310) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 963869284625989684) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 138003474677808) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544902529086) (lf 127558114312296) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893717) (lf 94566321848348) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 963882476886474828) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001999) (lf 7674566187574735667212) (lf 53332690001999) (lf 53332690001999)) (lf 3424565)) (node (node (lf 999903581216882830) (lf 119855223881756) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 918844288368394372) (lf 1026940568519573594) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257833) (lf 1044938477575929876) (lf 15638257833) (lf 15638257833)) (lf 3359079))) (node (node (node (lf 1646737) (lf 95666437881902) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 95665833803822) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784583) (lf 1022425977399590938) (lf 52232238784583) (lf 52232238784583)) (node (lf 679987) (lf 1044956070835716132) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 981902375437156438) (lf 11879456909) (lf 11879456909)) (node (lf 3959840803) (lf 8486421110491804434490) (lf 3959840803) (lf 3959840803)) (node (lf 119311441649815) (lf 124809066807384) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 32437539397651) (lf 963869282075574300) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399583387) (lf 113256140800078) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332689952801) (lf 990906276626694156) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 1351717) (lf 810742497369554988) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 125352782299236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 8191147084731138834454) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 102263507337244) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 94566322176044) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 1044959917515800588) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 990879889286758426) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 963872583764852794) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 837768492375031860) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297806) (lf 1044959918857977888) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007269) (lf 999920075367235632) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 8926494816) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447573) (lf 963872583295090746) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 1022435876628267088) (lf 119311374549144) (lf 119311374549144)) (lf 3162395)) (node (node (lf 1279039888305635340) (lf 112156629106716) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564859) (lf 113258154393678) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280612) (lf 972880883135217678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597))) (node (node (node (lf 565253) (lf 8926494748) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 94566456721452) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 124807187431444) (lf 14698520779) (lf 14698520779)) (node (lf 1958095) (lf 990882088712699936) (lf 1958095) (lf 1958095))) (node (node (lf 9961448974183116652550) (lf 1026932871938015239) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155307) (lf 927840487741177908) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 1022425978204897318) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 999903583498125374) (lf 1040507) (lf 1040507))) (node (node (lf 14429659287) (lf 8456732677) (lf 14429659287) (lf 14429659287)) (node (lf 12819259559) (lf 8043708269816829296716) (lf 12819259559) (lf 12819259559)) (node (lf 9224371956933029609626) (lf 6493920523659648335884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211559)) (node (node (lf 12819062927) (lf 8322187292) (lf 12819062927) (lf 12819062927)) (node (lf 13624729795) (lf 8456732756) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999238) (lf 846766899831537684) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3277151))) (node (node (node (lf 598033) (lf 94566926483500) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 837765196658720814) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 1022435872735952918) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638077617) (lf 8191246169420499304480) (lf 15638077617) (lf 15638077617))) (node (node (lf 5435957263) (lf 113258154016775) (lf 5435957263) (lf 5435957263)) (node (lf 3288719405) (lf 981883683269722164) (lf 3288719405) (lf 3288719405)) (node (lf 52232775721031) (lf 1022421581366280248) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 990910679236673616) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 927837185984806940) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 963882478899740748) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 846773496364531724) (lf 69825364451415) (lf 69825364451415)) (lf 3211577)) (node (node (lf 6509830173) (lf 8456503324) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878649892996) (lf 8486529214475047567450) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241449) (lf 990910675210141716) (lf 15638241449) (lf 15638241449)) (lf 3309929))) (node (node (node (lf 7379454317793767374980) (lf 95666438111278) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068262641749675245580) (lf 8486466139891008454702) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232104501263) (lf 138003474497562) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007251) (lf 936852087726800934) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 1026938371710943318) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 7896134307331279798330) (lf 12148170915) (lf 12148170915)) (node (lf 999917878962176198) (lf 127558584074344) (lf 999917878962176198) (lf 999917878962176198)) (lf 3195149)) (node (node (lf 50031738707979) (lf 1035926877187244060) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150619963546) (lf 963883576398102606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457315872) (lf 990873291411587086) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 7896044227642150830124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 1022399588180606988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 891816090379272214) (lf 1941707) (lf 1941707)) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 918828887621337132) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 1022413881831981068) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 990896381692985366) (lf 1958059) (lf 1958059))) (node (node (lf 1812062219) (lf 963869285229969460) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292645) (lf 981880384600621102) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 1022413883174158368) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859795) (lf 855787295105073200) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 117656670683222) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 927843786276061242) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1022435875822960708) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 12550627467) (lf 102260219002908) (lf 12550627467) (lf 12550627467)) (node (lf 103916332548268) (lf 981897974907617358) (lf 103916332548268) (lf 103916332548268)) (node (lf 843875) (lf 6493974567954688507918) (lf 843875) (lf 843875)) (lf 3342663))) (node (node (node (lf 1204363) (lf 5637373959) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 963864886579478572) (lf 11745419427) (lf 11745419427)) (node (lf 15638143177) (lf 1022413881966198798) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 990888685379911706) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136398098436) (lf 1035930177802911802) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 837768495193604148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 1022421580024102948) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 120958897029176) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 9060728928) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 1026922976333529146) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388194831515674) (lf 124809335472216) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178785)) (node (node (lf 12819112091) (lf 981897974504865820) (lf 12819112091) (lf 12819112091)) (node (lf 4228259873) (lf 119853210615892) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229124) (lf 6789077440436839301140) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178841))) (node (node (node (lf 122887) (lf 783720902088310828) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 810743598760230958) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 124809334915092) (lf 14698504387) (lf 14698504387)) (node (lf 1958121) (lf 846777895753285664) (lf 1958121) (lf 1958121))) (node (node (lf 11745239183) (lf 113258623828046) (lf 11745239183) (lf 11745239183)) (node (lf 131404458762415) (lf 1035926877187506228) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134467) (lf 124807187660848) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756268) (lf 999907981544636486) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1253401) (lf 918828887084204060) (lf 1253401) (lf 1253401)) (node (lf 104465954029718) (lf 981896874993287244) (lf 104465954029718) (lf 104465954029718)) (node (lf 1810650) (lf 8191029985643268849676) (lf 1810650) (lf 1810650)) (lf 3440941)) (node (node (lf 14966841495) (lf 1035945568885194780) (lf 14966841495) (lf 14966841495)) (node (lf 55531042021443) (lf 1026938369496318038) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498665) (lf 990888684977258516) (lf 57731273498665) (lf 57731273498665)) (lf 3490145))) (node (node (node (lf 1646727) (lf 918829990421299246) (lf 1646727) (lf 1646727)) (node (lf 11611234467) (lf 8043708253324154880046) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 1044959918186889238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 990888686051000356) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 125353251864660) (lf 5436088337) (lf 5436088337)) (node (lf 11879702673) (lf 98964503232564) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151174) (lf 124809335210040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3416479)) (node (node (lf 12416393365) (lf 1035923578652311580) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909018) (lf 1035940071327137868) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245099727) (lf 855787292689154060) (lf 122610245099727) (lf 122610245099727)) (lf 3440955)) (node (node (lf 2617548835) (lf 126452293746716) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1035953265466703968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 846764700942467094) (lf 893003) (lf 893003)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 7896134299634698403884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 1022424876948422668) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 990906277297782806) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 98964972994612) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 95665968119854) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439695047) (lf 1022424878290599968) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 999902483181191216) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1035947770123173978) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741530148) (lf 1035930175722389562) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287332377) (lf 1044959921273897028) (lf 53332287332377) (lf 53332287332377)) (lf 3277077)) (node (node (lf 120409073868939) (lf 1026922976333217820) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 981897976920883278) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 846767998940528654) (lf 1892579) (lf 1892579)) (lf 3490125))) (node (node (node (lf 1597587) (lf 119855827861532) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 981879285223211052) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 124809334865934) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 972880883940524058) (lf 8523735143) (lf 8523735143))) (node (node (lf 774698310208405636) (lf 102262903357447) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 918833286473154612) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 1022435873675477028) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443449529) (lf 8191246182614638837816) (lf 16443449529) (lf 16443449529))) (node (node (lf 98966248267908) (lf 125353252077668) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857885867424645268) (lf 8486529196882861523002) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610379350171) (lf 124809469722718) (lf 122610379350171) (lf 122610379350171)) (lf 3359011)) (node (node (lf 14966595735) (lf 113258019799068) (lf 14966595735) (lf 14966595735)) (node (lf 175926021586976) (lf 119855223881812) (lf 175926021586976) (lf 175926021586976)) (node (lf 65427989127207) (lf 990876590349172756) (lf 65427989127207) (lf 65427989127207)) (lf 3359067))) (node (node (node (lf 1171591) (lf 963864887183458348) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 837765193840148526) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1022405086409916438) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709713) (lf 972880884343177248) (lf 15906709713) (lf 15906709713))) (node (node (lf 113811198697611) (lf 981897977524863054) (lf 113811198697611) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 963869282746941492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 981902380672499858) (lf 1022431476434206768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1711436586065756268) (lf 120960776110168) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893719) (lf 94564442800156) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 112158508220492) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034775) (lf 8191048000041778364428) (lf 53332690034775) (lf 53332690034775)) (lf 3457327)) (node (node (lf 999903581619568790) (lf 1026940568519524380) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 97926681115943860034904068) (lf 1026938371241181270) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257893) (lf 972880883537870868) (lf 15638257893) (lf 15638257893)) (lf 3457381))) (node (node (node (lf 1646725) (lf 963865986829303854) (lf 1646725) (lf 1646725)) (node (lf 12550791339) (lf 963865983540953134) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 1022418280818081818) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 120958896865316) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 8926511188) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 8043699252721969889338) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 138001461510206) (lf 119311441748167) (lf 119311441748167)) (lf 3178761)) (node (node (lf 14564139161) (lf 918833285130780700) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559979) (lf 112158642765900) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610177982670) (lf 1044938477039058956) (lf 122610177982670) (lf 122610177982670)) (lf 3309887)) (node (node (lf 12013838499) (lf 783720899605282860) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 126452293746784) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 8191093041535610290198) (lf 909355) (lf 909355)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926511111) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 981879282807242796) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 124809334849548) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 8560289131788860375062) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 927843786880041018) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 95665968349230) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 124809335013408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852564565) (lf 8560172052492199690288) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 119855223881735) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995749) (lf 963872581281824826) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691792317210304249880) (lf 138003474858054) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3277079)) (node (node (lf 15944730714125) (lf 112155823800348) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 113258154164302) (lf 69823216705583) (lf 69823216705583)) (node (lf 59930430971941) (lf 846777894545326094) (lf 59930430971941) (lf 59930430971941)) (lf 3260753))) (node (node (node (lf 106501) (lf 126452763508764) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 8486529189186280128556) (lf 3825541159) (lf 3825541159)) (node (lf 99739700883462732043010058) (lf 1022407285298987028) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735087) (lf 990906277566218266) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891648401540) (lf 963882479369502796) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770711055) (lf 7896134304032744914996) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 1022413883576811558) (lf 14027432137) (lf 14027432137)) (node (lf 15638143161) (lf 936853188714823742) (lf 15638143161) (lf 15638143161))) (node (node (lf 1252047977019793414) (lf 126452897906790) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12819308711) (lf 1035930177333149754) (lf 12819308711) (lf 12819308711)) (node (lf 122610245001371) (lf 6493893502061884063756) (lf 122610245001371) (lf 122610245001371)) (lf 3227941)) (node (node (lf 10403111055) (lf 6443139100) (lf 10403111055) (lf 10403111055)) (node (lf 13356277955) (lf 8456503380) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 846764700808249364) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490139))) (node (node (node (lf 139271) (lf 1026915282100977708) (lf 139271) (lf 139271)) (node (lf 15637881001) (lf 8412553062806469427246) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1022424877619511318) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906513073) (lf 990896382364074016) (lf 15906513073) (lf 15906513073))) (node (node (lf 1140973581) (lf 113258624155726) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 963869284760207412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 1022439173015715888) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902398014) (lf 999920076306759742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825475609) (lf 94566456066076) (lf 3825475609) (lf 3825475609)) (node (lf 1515701) (lf 8412679180088710447180) (lf 1515701) (lf 1515701)) (node (lf 69825498701911) (lf 990879888347234316) (lf 69825498701911) (lf 69825498701911)) (lf 3473717)) (node (node (lf 1318945) (lf 125351037239324) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1035947767908532314) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 990896381558767636) (lf 15638257865) (lf 15638257865)) (lf 3424615))) (node (node (node (lf 1384601) (lf 95666572099630) (lf 1384601) (lf 1384601)) (node (lf 6862972516324592599178) (lf 95665968021550) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523106831) (lf 1022431474957811738) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 846773498109362214) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 981902375571374166) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 918836586887086138) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631495) (lf 15235514556) (lf 122609976631495) (lf 122609976631495)) (lf 3293449)) (node (node (lf 32437539397643) (lf 981883680853491740) (lf 32437539397643) (lf 32437539397643)) (node (lf 105015911211163) (lf 113258019848270) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 990910674673270796) (lf 53332287299617) (lf 53332287299617)) (lf 3522881)) (node (node (lf 55528894308389) (lf 810742499382820908) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 126452293927014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 846777895082197014) (lf 1958125) (lf 1958125)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 102263641554972) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253702) (lf 94566456393772) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270277) (lf 1022398488803180558) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 8191075029336124031002) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 963872583899070522) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 7896044232040197341236) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 1022408385884373028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007221) (lf 1044956071641022512) (lf 2007221) (lf 2007221))) (node (node (lf 46732801155093) (lf 9060712544) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 981886979791339578) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 124809335406672) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 1279038238836817932) (lf 1026932871938015260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325103) (lf 981902372551442516) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 120958896685070) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473749))) (node (node (node (lf 1155205) (lf 9060712476) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 7600869301964008489006) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1022424877485293588) (lf 13758980235) (lf 13758980235)) (node (lf 1958063) (lf 846768000148488224) (lf 1958063) (lf 1958063))) (node (node (lf 9961593089371192508422) (lf 112159246745676) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524510351) (lf 963869282075836468) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 1022431475763118118) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 1044939579771912254) (lf 1007707) (lf 1007707))) (node (node (lf 14429659287) (lf 8926511228) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 927853679867445324) (lf 12819161239) (lf 12819161239)) (node (lf 9224362949183415074970) (lf 846758103201513484) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227943)) (node (node (lf 14966546575) (lf 8456405020) (lf 14966546575) (lf 14966546575)) (node (lf 14161600707) (lf 981902372954128470) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999206) (lf 7231862348601457147924) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3318163))) (node (node (node (lf 335897) (lf 94566321848327) (lf 335897) (lf 335897)) (node (lf 3020251171) (lf 918829987132964910) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301325) (lf 124809334931478) (lf 121510062301325) (lf 121510062301325)) (node (lf 1712305) (lf 990906277968871456) (lf 1712305) (lf 1712305))) (node (node (lf 2214731789) (lf 113258758389838) (lf 2214731789) (lf 2214731789)) (node (lf 3288702993) (lf 1035926877187604532) (lf 3288702993) (lf 3288702993)) (node (lf 65427317923927) (lf 1022424879901212728) (lf 65427317923927) (lf 65427317923927)) (node (lf 3195139) (lf 999920077514719312) (lf 3195139) (lf 3195139))) (node (node (lf 10805780631) (lf 95663149137948) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 981896875395989580) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451407) (lf 7674638245168773726220) (lf 69825364451407) (lf 69825364451407)) (lf 3277113)) (node (node (lf 6509830169) (lf 1035953265466703900) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1026940570130219098) (lf 1630279) (lf 1630279)) (node (lf 1908937) (lf 999920073488187412) (lf 1908937) (lf 1908937)) (lf 3342697))) (node (node (node (lf 1138699) (lf 95666438127662) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 963865986091106350) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465414) (lf 1022439171539320858) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007219) (lf 120958896881702) (lf 2007219) (lf 2007219))) (node (node (lf 7674638256168252850316) (lf 1035945570965700694) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170899) (lf 8043708259921224646714) (lf 12148170899) (lf 12148170899)) (node (lf 999917878962176150) (lf 1022424880303865918) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244301)) (node (node (lf 10404224881745549475850) (lf 98964368424988) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224218816401005428890) (lf 8412679181188222074958) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457250336) (lf 6124994650483552600078) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260741)) (node (node (lf 125905424130211) (lf 837764095133827116) (lf 125905424130211) (lf 125905424130211)) (node (lf 1646665) (lf 1022401787203895308) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 936852086653059094) (lf 1941675) (lf 1941675)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 7896125292435443646508) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416069) (lf 1022418279878557708) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 8191210135125922136086) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 963869285364187188) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511147) (lf 981880384734838830) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 1022418281220735008) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 936852088397889584) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 117656804900950) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 963872580610719802) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 124809335308356) (lf 53332287348821) (lf 53332287348821)) (lf 3260687)) (node (node (lf 14698111115) (lf 963872580610506780) (lf 14698111115) (lf 14698111115)) (node (lf 12685099188) (lf 8412697195586731589710) (lf 12685099188) (lf 12685099188)) (node (lf 811075) (lf 846764700405596174) (lf 811075) (lf 811075)) (lf 3244363))) (node (node (node (lf 1335435) (lf 9060384796) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 963864886713696300) (lf 127005338427555) (lf 127005338427555)) (node (lf 8560262142083443769540) (lf 1022424877082640398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 846777895350632474) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743115) (lf 1035930177937129530) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 7600977391653600460852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396576851988690042896) (lf 1022424878559035428) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007273) (lf 999902483718062136) (lf 2007273) (lf 2007273))) (node (node (lf 83572884127876) (lf 1035953267547095140) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759956) (lf 1035930175722487866) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825607806998102042) (lf 138003475005528) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211553)) (node (node (lf 14966595739) (lf 113256140750876) (lf 14966595739) (lf 14966595739)) (node (lf 3825606689) (lf 1026940568519524436) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229092) (lf 990874391325884436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211609))) (node (node (node (lf 188423) (lf 918828890909671468) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 810743598894448686) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 138003474448404) (lf 14698504331) (lf 14698504331)) (node (lf 1958097) (lf 990893083829141536) (lf 1958097) (lf 1958097))) (node (node (lf 13892722831) (lf 963883578881130574) (lf 13892722831) (lf 13892722831)) (node (lf 131403519221903) (lf 98964368687156) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1022421580829409328) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065756268) (lf 972891881338503248) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910037) (lf 94563637493788) (lf 1677910037) (lf 1677910037)) (node (lf 104465551376534) (lf 112156629172300) (lf 104465551376534) (lf 104465551376534)) (node (lf 14832845004) (lf 6493947545257412608012) (lf 14832845004) (lf 14832845004)) (lf 3457325)) (node (node (lf 14966841487) (lf 117656066375708) (lf 14966841487) (lf 14966841487)) (node (lf 55531042086981) (lf 1035945568885276758) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621353597059530792) (lf 846777894947979284) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3514795))) (node (node (node (lf 1187973) (lf 927837189676056622) (lf 1187973) (lf 1187973)) (node (lf 12550774955) (lf 927837187193028654) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 1022405086678351898) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 990893084097576996) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 126452763508820) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 7600977394952135344186) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151126) (lf 138003474743352) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3514795)) (node (node (lf 14563877013) (lf 95665833492508) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957843482) (lf 112158508318796) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967070935) (lf 972880883000999948) (lf 14967070935) (lf 14967070935)) (lf 3473723)) (node (node (lf 87650737709102135901454371) (lf 8456732700) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 113812943986883) (lf 125352647884896) (lf 113812943986883) (lf 113812943986883)) (node (lf 892971) (lf 990879889018322966) (lf 892971) (lf 892971)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 8412643133699505373228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 1022425976460066828) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 8191291199919214952470) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 98964973010996) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059277) (lf 8486529190285791756334) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 1022425977802244128) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566565) (lf 990896383437815856) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111059) (lf 119855828140122) (lf 10403111059) (lf 10403111059)) (node (lf 11363716797751741530132) (lf 102262903570490) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103971162662587912732344344) (lf 1022431477910601798) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3162391)) (node (node (lf 981886983751221386) (lf 1035930175722176540) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341807) (lf 1026933971449806926) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 846773496498749454) (lf 1859779) (lf 1859779)) (lf 3457359))) (node (node (node (lf 1597603) (lf 6442680327) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 1026915279752134700) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1044959917650018318) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 120958896783386) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 102263507894330) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994343) (lf 918833288352202804) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448525) (lf 124809335046180) (lf 14027448525) (lf 14027448525)) (node (lf 1908953) (lf 990910677626060856) (lf 1908953) (lf 1908953))) (node (node (lf 1237015) (lf 125352782102535) (lf 1237015) (lf 1237015)) (node (lf 12819308723) (lf 1026922977944174650) (lf 12819308723) (lf 12819308723)) (node (lf 121510733439179) (lf 138003609256030) (lf 121510733439179) (lf 121510733439179)) (lf 3424547)) (node (node (lf 12819112079) (lf 113258154016796) (lf 12819112079) (lf 12819112079)) (node (lf 175925618933792) (lf 125351037239380) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731273252903) (lf 8191048004439824875540) (lf 57731273252903) (lf 57731273252903)) (lf 3391835))) (node (node (node (lf 1237127) (lf 963864887317676076) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 7896044228741662457902) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 1022407285433204758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906709681) (lf 120958896832544) (lf 15906709681) (lf 15906709681))) (node (node (lf 13892968591) (lf 113258623926350) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959783715651750) (lf 8412679166894570913844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1022435874480783408) (lf 48933972254741) (lf 48933972254741)) (node (lf 208915598835820) (lf 999917877149286488) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214797333) (lf 1026915279751708700) (lf 2214797333) (lf 2214797333)) (node (lf 1405154423310975000) (lf 112158642438220) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332690034767) (lf 6493974566855176880140) (lf 53332690034767) (lf 53332690034767)) (lf 3309873)) (node (node (lf 999903581619568782) (lf 1035947767908483100) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 125907840311491) (lf 1035945570361720918) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908967) (lf 120958896734228) (lf 1908967) (lf 1908967)) (lf 3506533))) (node (node (node (lf 1253521) (lf 981880385204600878) (lf 1253521) (lf 1253521)) (node (lf 11745452171) (lf 981880382318870574) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 124807187480602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 990896382632509476) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 8456404999) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 918836585008037946) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 124807724630084) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 7969822190145161576596) (lf 927840484519739420) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559963) (lf 963883575726997582) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018385) (lf 990896381021896716) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 11476983971) (lf 8412499018511429255212) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8456732768) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 8191102048734865047574) (lf 811051) (lf 811051)) (lf 3539315)))) (node (node (node (node (lf 1138821) (lf 95666437472284) (lf 1138821) (lf 1138821)) (node (lf 10846892702916925472774) (lf 94564443127852) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 138003474382860) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 6493974574551758274586) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 102263507550266) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511117) (lf 7527109350565335220276) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 138003474546720) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852564533) (lf 8191246178216592326704) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 119855828156506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 8486466146488078221370) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384969) (lf 1022439174492110918) (lf 14564384969) (lf 14564384969)) (lf 3293463)) (node (node (lf 18143888187405) (lf 963882476215304220) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432213954964701230) (lf 1026933973194670158) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 57731139018789) (lf 855787292823371790) (lf 57731139018789) (lf 57731139018789)) (lf 3342673))) (node (node (node (lf 172037) (lf 126452897726492) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 1026915281362780204) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 1022408384810631188) (lf 13893214411) (lf 13893214411)) (node (lf 7449731119) (lf 990910675612794906) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 112159112298572) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 8486430114392524308532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 1022418281623388198) (lf 14027432081) (lf 14027432081)) (node (lf 134155989614776) (lf 972881985733853246) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 118207768879251) (lf 126452763705446) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308695) (lf 102263038115898) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956933029675210) (lf 990869992742436876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309861)) (node (node (lf 12819062935) (lf 125351037141020) (lf 12819062935) (lf 12819062935)) (node (lf 13624713411) (lf 125352782102612) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 990879888884105236) (lf 128108608413863) (lf 128108608413863)) (lf 3539291))) (node (node (node (lf 204817) (lf 1035922481221517356) (lf 204817) (lf 204817)) (node (lf 8560118009301034123428) (lf 8486340039101441851438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849485) (lf 1022425977131155478) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908945) (lf 990899680899006496) (lf 1908945) (lf 1908945))) (node (node (lf 2214731791) (lf 113258758373454) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 981883681256456244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1044959919931719728) (lf 1761367) (lf 1761367)) (node (lf 14093884496544365527102) (lf 1044956072580546622) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972959257) (lf 837765192095219740) (lf 5972959257) (lf 5972959257)) (node (lf 1515689) (lf 8486466156383682871372) (lf 1515689) (lf 1515689)) (node (lf 69825498701903) (lf 8191075021639542636556) (lf 69825498701903) (lf 69825498701903)) (lf 3506485)) (node (node (lf 2214830105) (lf 126450683084828) (lf 2214830105) (lf 2214830105)) (node (lf 1026930679425286276) (lf 119855089713242) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908965) (lf 990900779605344276) (lf 1908965) (lf 1908965)) (lf 3457383))) (node (node (node (lf 1646745) (lf 1026916381478387758) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 8043744282121173909550) (lf 1417261) (lf 1417261)) (node (lf 61029271347279) (lf 1022435873004388378) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056437) (lf 846777896155938854) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 117656670437462) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 918836587021303866) (lf 1482931) (lf 1482931)) (node (lf 122609976631447) (lf 16846127292) (lf 122609976631447) (lf 122609976631447)) (lf 3326217)) (node (node (lf 50031738724379) (lf 98962489376796) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 113258154065998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315920) (lf 999920072951316492) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 55528894341157) (lf 7527109346167288709164) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 1022395190134030348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 8191183113528157863958) (lf 1941731) (lf 1941731)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 112155286536199) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 8043744281021662281772) (lf 11342766243) (lf 11342766243)) (node (lf 15638012101) (lf 1022399588314824718) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 990882088310046746) (lf 1941733) (lf 1941733))) (node (node (lf 80999653353768227677749252) (lf 981886982408585274) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 837768493180338228) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092016033906830) (lf 1022413883442593828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547829) (lf 855787295641944120) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 8456503301) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 8486484160886587736122) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002698) (lf 138003474939984) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277083)) (node (node (lf 1279039888305586188) (lf 112158642372636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564847) (lf 117654187327572) (lf 1564847) (lf 1564847)) (node (lf 128108474179749) (lf 999902480899489806) (lf 128108474179749) (lf 128108474179749)) (lf 3490133))) (node (node (node (lf 1220741) (lf 8926511132) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 810743596075876398) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 1022425976996937748) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 846773497706709024) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593105863934074886) (lf 112158642372613) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105015240155303) (lf 981883680853753908) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 124809335062566) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 120959433932868) (lf 1007675) (lf 1007675))) (node (node (lf 1237139) (lf 8456732679) (lf 1237139) (lf 1237139)) (node (lf 104465954128038) (lf 927853681746493516) (lf 104465954128038) (lf 104465954128038)) (node (lf 9224371956382669815962) (lf 990873291277369356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260711)) (node (node (lf 14966841499) (lf 981902372551442460) (lf 14966841499) (lf 14966841499)) (node (lf 14161633475) (lf 8412697199984778100822) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 990882087907393556) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375457))) (node (node (node (lf 79791760605869320014184452) (lf 94566926499884) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 7896125293534955274286) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323533) (lf 138003474464790) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469257216176) (lf 990910676015448096) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 3288473613) (lf 117656670355540) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 98964368785460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 1022425979412856888) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 999920078051590232) (lf 3227907) (lf 3227907))) (node (node (lf 12416393367) (lf 963865983540641820) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 8486484170782192386124) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 990888684440387596) (lf 69825364418639) (lf 69825364418639)) (lf 3309881)) (node (node (lf 6509830161) (lf 125352647884828) (lf 6509830161) (lf 6509830161)) (node (lf 56630687948871) (lf 1026940570264436826) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908905) (lf 1044956069761974292) (lf 1908905) (lf 1908905)) (lf 3359083))) (node (node (node (lf 1006739467) (lf 95666572345390) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 963865986225324078) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912858300615) (lf 1044959918455324698) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056419) (lf 999902482510102566) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 927843784262795322) (lf 1532083) (lf 1532083)) (node (lf 972895731106496662) (lf 124809335259198) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260685)) (node (node (lf 10404368996933625331722) (lf 98964502642716) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9224227823600260169882) (lf 8486466157483194499150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401054597152) (lf 7305586271203111387150) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342661)) (node (node (lf 99517413499043) (lf 8412553061706957799468) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 1022405085738827788) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 972880883672088598) (lf 1958115) (lf 1958115)) (lf 3441021))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 125906229469349) (lf 918828888426643500) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 124807187365900) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 8191237156723686408214) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 1026919680013271092) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 1035923578652721198) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945487) (lf 124807187529760) (lf 122609573945487) (lf 122609573945487)) (node (lf 1728691) (lf 972880885416919088) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 119855693693018) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 981886979388637242) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 138003474841668) (lf 53332287348809) (lf 53332287348809)) (lf 3178773)) (node (node (lf 14698373275) (lf 981886979388424220) (lf 14698373275) (lf 14698373275)) (node (lf 12685099180) (lf 8486484171881704013902) (lf 12685099180) (lf 12685099180)) (node (lf 811043) (lf 7674566188674247294990) (lf 811043) (lf 811043)) (lf 3375437))) (node (node (node (lf 1597579) (lf 117656670355484) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 981879283209945132) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1022425976594284558) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 990893083426488346) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 102262903357445) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 918833285667848244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502259728) (lf 1022425978070679588) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007257) (lf 990896383974686776) (lf 2007257) (lf 2007257))) (node (node (lf 810731505810817156) (lf 125353252061284) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 102262903668794) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350227) (lf 1022439175700070488) (lf 122610379350227) (lf 122610379350227)) (lf 3244321)) (node (node (lf 10805764239) (lf 1026933971449659420) (lf 10805764239) (lf 10805764239)) (node (lf 175926021652528) (lf 1035947767908483156) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003056068993060733092) (lf 6493947549655459119124) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277145))) (node (node (node (lf 319495) (lf 918828887084204039) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 7527109347266800336942) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 1022439171136667668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958065) (lf 855787294031331360) (lf 1958065) (lf 1958065))) (node (node (lf 11745222795) (lf 963883579015348302) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 98964502904884) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (node (lf 208915598884980) (lf 120960239239248) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 2214797335) (lf 963864884028997660) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1026932871938080844) (lf 1515577) (lf 1515577)) (node (lf 1810636) (lf 846761401736445964) (lf 1810636) (lf 1810636)) (lf 3522861)) (node (node (lf 855771900466610318) (lf 117656200593436) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926090784102505085681668) (lf 117656066457686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621353596925313064) (lf 990893083023835156) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3375461))) (node (node (node (lf 1253509) (lf 95666437783598) (lf 1253509) (lf 1253509)) (node (lf 11611234443) (lf 927837189072076846) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 1022407285701640218) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 855787294299766820) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 8926494804) (lf 9731956877) (lf 9731956877)) (node (lf 11879686289) (lf 918836584202731578) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038389123694614) (lf 1044959920468590648) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3547567)) (node (node (lf 12416458905) (lf 95665967710236) (lf 12416458905) (lf 12416458905)) (node (lf 11585104749883086422042) (lf 112158642536524) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070927) (lf 120958896668684) (lf 14967070927) (lf 14967070927)) (lf 3506491)) (node (node (lf 11208532131) (lf 6862972516317008347180) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 125352782102624) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 8191075027137100775446) (lf 909411) (lf 909411)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 927836089694666796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 1022431474018287628) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 990910675344359446) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 98965107228724) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 1026916381008625710) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439662223) (lf 1022431475360464928) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566549) (lf 7674728336952530599984) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 119855223881733) (lf 14161207443) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 102263037788218) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691760790363645214744) (lf 1022435875957178438) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211543)) (node (node (lf 18143888236565) (lf 102262903357468) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 1035941170838765646) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 7674638246268285353998) (lf 1859747) (lf 1859747)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 9060483100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 94566322274348) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 1022401787740766228) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 990896381961420826) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046280383705464964) (lf 927853682350473292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 918833288486420532) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448521) (lf 138003474579492) (lf 14027448521) (lf 14027448521)) (node (lf 1908921) (lf 999920075904106552) (lf 1908921) (lf 1908921))) (node (node (lf 1252013892092182534) (lf 125353386295396) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416606375) (lf 1026922978078392378) (lf 12416606375) (lf 12416606375)) (node (lf 121510733439131) (lf 127558584336488) (lf 121510733439131) (lf 121510733439131)) (lf 3178789)) (node (node (lf 14966595727) (lf 117653516222492) (lf 14966595727) (lf 14966595727)) (node (lf 4765294659) (lf 126450683084884) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 6493974571253223391252) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440987))) (node (node (node (lf 1368199) (lf 1026915281966759980) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 8043618181331607306286) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386380) (lf 1022413882503069718) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941713) (lf 999902482107449376) (lf 1941713) (lf 1941713))) (node (node (lf 7600842263877932630150) (lf 113258758144078) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 8486466143189543338036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 124809335144496) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14093884496544902529118) (lf 122060556173406) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825410069) (lf 1035922479140667420) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 8043744298613848326220) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 846764700271378444) (lf 69825498701915) (lf 69825498701915)) (lf 3375413)) (node (node (lf 999903581619536014) (lf 119855089664028) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 125907840344261) (lf 117656200904790) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257865) (lf 999902481302142996) (lf 15638257865) (lf 15638257865)) (lf 3539301))) (node (node (node (lf 1384593) (lf 981880385338818606) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 95663954755630) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 1022424877887946778) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 990910676283883556) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 9060728916) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 8412634134196832010298) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881943) (lf 124808529936464) (lf 122610110881943) (lf 122610110881943)) (lf 3227913)) (node (node (lf 1269787) (lf 98961684070428) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 981897974504915022) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690018337) (lf 7305793435686459179020) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 8338730055520019054755) (lf 7896017206044386557996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 1035953267077333092) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 990888685111476246) (lf 614443) (lf 614443)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 95666571690012) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1026915279752036396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 1022439170599796748) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 846764701210902554) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 102263641767994) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 7600896326860307644468) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781587041621250719886) (lf 1022439171941974048) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852433461) (lf 8560226095687728234544) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 126452897726560) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 963872583160873018) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 1044959921408114758) (lf 14564384921) (lf 14564384921)) (lf 3326231)) (node (node (lf 1279039888305635348) (lf 981896874993221660) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325103) (lf 1035941172315209806) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 936852086116188174) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375445))) (node (node (node (lf 303109) (lf 8321728517) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 1026915281496997932) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1022413882368851988) (lf 13758980291) (lf 13758980291)) (node (lf 1958119) (lf 999920073890840602) (lf 1958119) (lf 1958119))) (node (node (lf 43433863553039) (lf 112159246516300) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510375) (lf 927840487606960180) (lf 97318524510375) (lf 97318524510375)) (node (lf 941365585509941392) (lf 1022424878693253158) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1024123) (lf 120959031279678) (lf 1024123) (lf 1024123))) (node (node (lf 1253527) (lf 126452293746695) (lf 1253527) (lf 1253527)) (node (lf 12416508055) (lf 927853679062138956) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956933029675162) (lf 6051198665889813790732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162407)) (node (node (lf 14966546583) (lf 126450682986524) (lf 14966546583) (lf 14966546583)) (node (lf 14161584323) (lf 126452159529044) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 8191075026037589147668) (lf 131407143297191) (lf 131407143297191)) (lf 3162463))) (node (node (node (lf 335889) (lf 94566321848325) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 837765196524503086) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1022431474689376278) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908913) (lf 990900780410650656) (lf 1908913) (lf 1908913))) (node (node (lf 3288473615) (lf 113258624172110) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 981883683135504436) (lf 1450033) (lf 1450033)) (node (lf 52232775721043) (lf 124807187726392) (lf 52232775721043) (lf 52232775721043)) (node (lf 115457101795695841518534718) (lf 990910678565584966) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5973155865) (lf 918829986595848220) (lf 5973155865) (lf 5973155865)) (node (lf 1515673) (lf 963882478765523020) (lf 1515673) (lf 1515673)) (node (lf 52232909938767) (lf 990882087370522636) (lf 52232909938767) (lf 52232909938767)) (lf 3178809)) (node (node (lf 2214830097) (lf 8322285596) (lf 2214830097) (lf 2214830097)) (node (lf 1026932878448541828) (lf 119855223930970) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241481) (lf 990906277163565076) (lf 15638241481) (lf 15638241481)) (lf 3228009))) (node (node (node (lf 1646761) (lf 1035923580733145134) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 963865984212058158) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 124809334964250) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007267) (lf 855787294433984550) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 117656804655190) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 927843783457488954) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 124809469460574) (lf 118211661586583) (lf 118211661586583)) (lf 3178765)) (node (node (lf 50031738707987) (lf 1026919677798285340) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 8043744299713359953998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738332016672) (lf 1044956069225103372) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490115)) (node (node (lf 88253503491431971867082756) (lf 837764094328520748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 1022398488668962828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056429) (lf 855787293360242710) (lf 2056429) (lf 2056429)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 112159246352412) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 963864884700430380) (lf 11745435815) (lf 11745435815)) (node (lf 14564335817) (lf 1022405085873045518) (lf 14564335817) (lf 14564335817)) (node (lf 1941709) (lf 990883187821690906) (lf 1941709) (lf 1941709))) (node (node (lf 81000833945388945089052676) (lf 102263507648570) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 8486340042399976734772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1022418281489170468) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 882808893406216248) (lf 8523800679) (lf 8523800679))) (node (node (lf 83417800140907063963435012) (lf 8926511200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 981886981670387770) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844703002650) (lf 1022439175163199568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3490077)) (node (node (lf 10805797015) (lf 113255335444508) (lf 10805797015) (lf 10805797015)) (node (lf 4228325425) (lf 117656066375764) (lf 4228325425) (lf 4228325425)) (node (lf 130307497435301) (lf 990910674807488526) (lf 130307497435301) (lf 130307497435301)) (lf 3539285))) (node (node (node (lf 1351813) (lf 8455946247) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 7896017207143898185774) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 1022431474555158548) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 7674638256163890004000) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 112159112544332) (lf 9731956875) (lf 9731956875)) (node (lf 97318524477583) (lf 98962489638964) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1044959919260631078) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 972886383780364358) (lf 2056411) (lf 2056411))) (node (node (lf 14429642899) (lf 9060728956) (lf 14429642899) (lf 14429642899)) (node (lf 104465954128022) (lf 927853681880711244) (lf 104465954128022) (lf 104465954128022)) (node (lf 14832845004) (lf 8191020978444014092300) (lf 14832845004) (lf 14832845004)) (lf 3309863)) (node (node (lf 12819030159) (lf 117654187327516) (lf 12819030159) (lf 12819030159)) (node (lf 8338874188302428700867) (lf 981902374833176662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 990883187419037716) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 1187975) (lf 810743599364210734) (lf 1187975) (lf 1187975)) (node (lf 3959808043) (lf 918829989951537198) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 1022439171270885398) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 999920074293493792) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 119855693643860) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 98964503003188) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 1022431476971077688) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 1044956074325377112) (lf 3260675) (lf 3260675))) (node (node (lf 14563877015) (lf 981880382318559260) (lf 14563877015) (lf 14563877015)) (node (lf 32439015923739) (lf 981896877275037772) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756520526) (lf 846777894411108364) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3359035)) (node (node (lf 10625756950164750401552) (lf 125352782102556) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98530627489893313900199942) (lf 1035947769384976474) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 990876590483390486) (lf 909421) (lf 909421)) (lf 3457387))) (node (node (node (lf 1812045835) (lf 98964972666932) (lf 1812045835) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 981880382721572910) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858300559) (lf 1022407286104293408) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 846777896827027504) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 117656670666838) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 8486430117691059191866) (lf 1466531) (lf 1466531)) (node (lf 999917878962077846) (lf 1022425980218163268) (lf 999917878962077846) (lf 999917878962077846)) (lf 3162383)) (node (node (lf 12550627475) (lf 918836583665713180) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665325) (lf 963883578277150798) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859683) (lf 990874390923231246) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 125905692565667) (lf 8486340038001930223660) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 1022407284762116108) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 120958896750614) (lf 2056431) (lf 2056431)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p28515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c1a2504d8d2a1fa63f887e90ce51c8e39186ff8fe61bfa825c7ef0e4d41263fa86f8a08f070c1a0504582820d02821c169208303d403c503f809a013c1a04bbd8a9e2ef281ec0030dd91bc602e86f10f4d40ee37787ef0f2140e61738078a06f012c16a47338fde1cca81ac92b125e01e2819cef3074d40c60b580788f671a842ac84bf0a3e1ecc3e28767101e0d942f586d69e6f18cc3508f36a05f09741b2502d85be40ae31d82d08ec73be43478762a05313041dd83f0a04f08dc0fb502584c600ba811c1d91c99408630c86c8a03f0c141818fb8a03b1da43ba87b49e833d043d546d58d76153c36a47a18fe21e8280dc0f900f140663ba87688fab1f8c3ea46d5871e1b5280bc3ef0b712016402875f0da31ae4368866b06c140563df8578a0273d0c3fb5011897e152c28e500f8ff61efa7cac5831f29403634f862b0d9d402e30286830a7540261ee85ae9f6b1f0c7da5007895a125a7e0c2d907553bbe20e80789dd71b04775837b1dde0c0c1828fc08e331fcc38c50058de20172775c6c10c1a09bc1388eea8ebb1eec3ae46e98dd21d023efc7ad0d9d17c63ef85f0a007188421f8fdea00318ec1664fff8d6e1a843694fbd8d821a1c18183051f7a14f2371c6e30ff13e4617e8f9c8f5b1aec40288090dd21b8c3fb87ad1f22178c3644ffd82de3f9a7d3c6bb0856185c7d34ffb84d6183a7fccfb90c1d3fde3e188011f963ed27fac0cd09313fce40387aa9f6b1aec290851f0bd23ed27f8c6b90da93fbe31886d49fdb1adc30c82d90d920eac7f5c7f90ff61dc27a7c6391eb11f0e35b880510121ba437187f70f5a3d3a372c6e50f853c163608f049fd309c40c18fb187323ec2272c50509c93f9e36082fd07320dda7e9c6191fa61b3a7f2c6c1030e3eba7f1c14106893f860a084fe9fbf18e43074fdd888210f401746c38d721b0c7cd8fdb8d721a7c31586d08b67160c2d94fd98b1618f41f785bc9faf10d47d44fd58c2e1b3634786cc9fa73e6c3644fd18492090c2d24fcf8b16163c11547dd8dd21f742f84fcd8be21fdc40387dc9f971b943d94fc98c2e3f1e2ad86b91f8a1b0c3fb86e90f5620147914fc58ab610b431886b90cbe198c3678f3f0a393f0e3fd87ac9f8311147de4fbf812a06247dec443005d3eee1328f938d820bf47c94fb9887610dc0174f3f9e7e1eb27dbc095077a044c01747d38fa6202a7dac6690d9d3ece2c6858f005d3ec636082fd06f93ebe26085650a793eb6350855d0d9d3eae3ff87898fc61e227d4c6271eb13e9e40486e30f5a201437487f70d86198c28e4fa58d721b427d1c0cd1f4309ac1cd82d09f3f16243128f589f3b050419f4f9b9f0e20127ccc6870a013e1635c8f848fa71fc43e94f9784be0ad27cac3dd0b653e1612c839105b21b5c7c282b49f270e641ba4f378d76097c1c981751e6e1b5a7c8c6bb0a3a198c3634f8f8976138a7c6c4c10aca050428046cf8d721b3a7c5c7ab100e1e1a7c4c7ab1f0f201c3fb474b8fc61d2a7c2c74b0fc62032378c7e10de13e0e1808689021e0cfa7c0c3b307e50cae01f824303ce083a190c3210cf60caa7bfc0f503c102ae01d829501553df63fa87249ef7130429b4f79821604243444f7785ee0dd27bac63b016602ac30f808b04da183a7b9c2f5067d3dc601e869b025513a627486889edf00f40b180789edb162c2db860e9ed7079c1064f698d360c927b3c051077210d41f84f65809e0984131822a9ec7091412182a09ec332341ff8c8e9ebf122c1dc83f09ebb07b41394ee59dca3d6c1fb83f509020ecc2314f5b8822104c2314ee589163b927acc6c104ca183a7abc63d086a183a091c10702453d5613086271ea710e430744f389e61a227a8c051082e01e23bfc29b00191cc600680ad0c4e0a82006c03b0155000e3fa873080030034001800100ba0f7c37587f30efd1b2e37487f70d953d3e28f85210cc61d8e2f186ca8bc3178436587f70dd21d7c3f283610bda19ca2f0c5e10bca19cc1b087e90fe21d8a7a6c10502513d2e03685189e9312ec28284e29e8f190424e4f45830206140174efb89821afc77d853d08860fca7a1c8070ebd3d0640387bc9e7f1b8c4044f3d8282074279dc4a10852113a774cee90a793ce6250857a9e13186c7844f379e1e0d92781c5810d2a18547814f35823a1342799c2f706513cc63d584bd078a1ba43cb84ce9e5f14142ba4f2d8b12168a795c7110fde1c0a794c1f105ae09ea793c2d704f93c9635f84390a753c8e35c8631085a1b3c334851c9e4307d408e8db88ee720441d586e78dce1dca78fc2fd0d113c7677887bc9e371b242f283609e330f340174f17840601e278ac6bf0982158c21f85349e271afc2608563087e14f2788c6910c321b12785c6b91e211d8635c8f0b0dd21fdc77f87610dc62024788c6d30daa197c2ef86c49dff0d8c3328efe9e1f2024786c7fb0ec13c2e35c875f100a0d8c33586d29e13026c13f4f0785da0d82782c2fd04d60dd2781c1f50b353c0625085749dff0d942f286c49dfb1ae43d587ad0dd21b8c3fb88090d86177c3674efb887e130429e4ef98d7612f428e4ef78766104434c83d49deb0b643198391074e1b44779c76f1de3201c4024eef8a761a1c1bd4eed81360662775c53b1dd3131c264802e9dcf162c31f82290b793b961dc83f89dc7154421483dd08f5) (ReplayFast.packedGroup 6 0x1782774c6b71e353b962c490b28f671af43d947638d6e1d8a771c03b1ee9201e35f8ee88e6300ec39847fb8d6e3bfa3fac6b91de91fce35190088fe318cc7c247ef80a23b923f6c0511df51fae2ad8f228fcb18b477145b18b0616c23f1c6bd1e0d1f86022905c8fb7013c83047d984a21fea3ebc6b9210d1f4635e902e8f931aec80847c5806e409a3ddc6b720410d9635e83648b2f16042cb411f806a047a2d7c5830b5d07e601b81f883ef00dc0fb43c980720f221e3c039078d028601980a0813b00cc04e409f8066027a051c033014504c6022813082670114099412f808a04ba05cc043017102ee02180ba817b010c05e4217808e085a10cc047043108560238214879700e41e5421b808e086a090c03502410f8602483e087c701241f143df80920f7a369c6b90da51bd640386f48de7201c37947b7900e1f4236fc7e10dbd1dee3f0877a8e7b1f8439e46fd8fc21bf2382c7e10e091e4e3f087928f031f843c046dd8fde1b723bac7ef0fad1cee3f7873a8e231fbc38847478eea1d1a390c7750e410ec63e283b08f3b1f143ce478b8f8a1e2a38fc7c50e3d17c63f185f083cb1fc40f247518fe21d423ccc7f10f311df63f887c88edb1db43be47a98eda1f6a3cac76d0f511e163b687948f071db43c147798f761f623b5c7bb0ed51d363dd874c8e7f1eec39f47358f761cd236dc7f50db51dde3fa87788db31fcc36c47378fe61eda396c7f30e6d19ce3f686728e571fac33946f58fca19ca219c78508650ec63bb83b083cb1cb40f246f38e56079202ec6f500b91bb6379805c8dd71bb402e46e18dd60172009c6e100251b7e36f80128dbb1b7400946db8db6004a3b4c7690eea433e40886d69fdf1ae47f743618d7a0d821b4c6bd06d10d8e35e836286cf1af41b346c98d6e1b2236bc6b90dad148635d85208a4b1aec292451d8d76147228fc6bb0a3d148e35d85228b3316042cc459b8b02166a85ec051217911f6028847ca14f163485350718b1641c2850c4ad214140a60289028a05b098481640ab81e202aa7e8c5891fa13e060288f809f4719047d14fad8c623eb27d7c6bf1f5d3dee35f8f7a9eef1b047bb4f5f80a23d7a7b5c2431ed5048e01e8122a19b021c3bf422b809e08aa1fac05107e90fe602883f887e701441f943f180a20fc21fbc05107ed083601f820c8a731afc29c45378d7e14da1bec6c106f914f635f853c8a6b1afc29a453b8d7e14ea058c03b016102b601d80ac83df163c0f743bf8b1a0efa094c03d0251049601e8124819f012c06745bd8b1616f27a6c03d1e9902be01d80ae816700ec0594127807a049a095c03d025516962c485a48b4f16242d345bb8b1616ea2dcc58b0b71082e01f820a841f00fc1074211807e08421e9c04107a50f4602083d087af01041eb43d580820f521ecc04107b10dd6360837486ef1b041bb43798d820de21bdc6c106f53c4635b8f108b5316242d450b58d6e42d22d1c61d0b4542063109080a0171afc8054fcf809e3f3a77bc0411ded1b6636c8012a197024430750c987ea16341dd8688a18f1a2408a90c0a18b181c138826f0d12430e26184c5005d430630390c08a27054401c8512a183181404b8fb2a08f411c19e50bf877a111c01184ca8b6318ac2d8447d88fa42f61dc83f2a177012c02782cea117162c114908aa17318540fa827aa16f0bf41cc8fe2a16b1aec35c8be0a02f18e42c585cd202d42ae855805109fd42ce2c78607041e0a8a858c69f0d422f3284fc357213d42be85785550aa62dfa857cb910aba2f1a856ce550b2a38e2855c4ff09f60eec1f950a982d20782853c41508360efa852c18f032a3522851c51709f9428631c84350931427e1aa8078a13b376c0ca8d74a1370d5c09b833ea1071da43ba90828d971adc365500f8d1a097c7c3c3931f0d1fe680787f89f0f18cc3afc6b71f0d1ba6374875ea1331a3430886c58d6e1b1284bc58b211542563a987458fc61d12849c42d1df142460c98c64a11f30e4650830919ad42361ee8d149c2b1a3430886c29b5f38546d781931a993bce77983a88d8f1adc3634f0784be3c1a845c5cd20e14226142860ea10f12fc2ac851e9f0f1b14402cf8710091e363f1878c9c2f0e441c788609a9f15643674d479a8e353c0c98e169a8f063c0ca8d468d971b2c3af508590061b9c1d34513899a144a275c4eb0d11420e4088fda8f971f2c3f18752a10300ec01f82df04c20a8a83fc7c90fe21d0a83ec88b20f31a6c83c506d85b241b283dc385054d41e601e803f05ea41e23a4c8070e9141e61a98326a0ef08bc65f505fa0be017283ac05d20be028a839c26b072e0b526dcc03d007e04741c48db8a0e318dc2dd506f9e861dba836c25905691eae3d588070f7a15d22d1c5890d3217542d1506b86a60e22834c7e30f951bbe3f786ef00b9419e253903ba076017281ec05d207a07da832c68d0c22160419381f10b321b14831c7c90fe21ff2830c2bd045541063d1870d8fe61c323fdc16720811f9e3fd87e70ce5412e0ef904b0e21144e28981210f4a1c263fa87088a27101c289505fa0921bb282ec0ff0261416e1ee8beaa0b341642a5854d0a9e2e0282cd0591726155c5e450598ab2156c5bc5057970615745dd5055978215445c550538aa615545bb4f7d97da2f542ac8bc68df33df437c5051871e0e34549504f809a)) (q (ReplayFast.packedGroup 6 0x456c3fb8ff31de240344b1901712b21fac2b2895ea4971c1438e5243a486259a924c6a1097e3bf2923c5251f96203c7d652438d42490c2a486cf10121b8c90b86c712c949168ad895aa487152490b89670d4218c44ac856712be12fc77e8964a48312fc91e47f38b061fca91fcfc3201148f63628f89201148ee3d590088f6f1edc3fb4fbd8a7a11147de5239898213e291bc4c70992061c1be826f04e200ba91ad0fd1f49353e3508d4e88f710a423d52339fca061c306837ca45f154c917895ca463021c1bc522f8a9e15544af8959098245aa7abc58b1ead48b621c8faea4571b443fb86c6a2d7061c8e94fe18ad23f82888cfa51fb61b4c314863112c6154c4ac895d222219548b551119fb61b4c4b185490aa6153c4ae895f087e4442914c1871fcd489e7d285eb06c1489683487b0a447165c22692218f161f3290fc78d08f54876804921b9f962004364506fa0de0e9a90cc25d06c1485e4b2868f12b53cce17b8f330646058c09252159de23e92909c2a9054a07f4133802ea4230d4c7b9520f82ca146289ec625227904d60148023026a469a906cf792411462e1fa83f11ece462a236c63f0599119690286e088c311b42fc846488ab118422a860ea4170c0c137837aa4130584092520781c61c9c0ef52058e1a04ba901c101031e0482704c69d0b51126e3c18716892b125424d474d8092011470442dd8dda1d3416e520180ee01cc28c51ff825e003c10a51fd82ce07828fdc07103c147e60828124a3ef03bc85451f5a336049434d8f78a3e7100c37751f185ea0cf27ccc1411f323f8a8f7c63f045216ea22ec5f90c1a0a82229c45308ba183a8f6c239006e01140a49004a3d7137c09851e99186156c46f411182221a228f3c2f50d1107ae0f5820ea3cb047c004809ca3c7041c092433186621a223dcc7050f71478604380ac8e0301f405d809f20921c028efc301005d46ce8d987028e33040c0be81310e221c6a37bc07f013a05f438c86f68da33bc47a186d0a3bb1a141a051db8d7a47642f88765101a1b428ecc6670cde475e7d291d59e1e0d828e9c43f0ace14f28e8c24b041d473e7ee918aa39b093410651398a9e44e28e5c147236e040c381871102613bbe0208eeea393102c2b980e320cd16762ce83d8a38f130427d51c58a9e29d28e1c63314fd392e7668ec50ae2392a8e0c5530ab22f428dfc66b06c146f61999070a377040c09751b981ae035471f51b7810602ea8dac0e301b2360a8d9c711025d46c62058d20a35f078c10c51ad8dda1de42e351ab83b2277a8d4c6af0cb9469e86184faa1f71a4487d51a58d0e13ea78dc4111e35468e0f181f6a3430a441064bbd97962ef45e1519f858203ac174519d808200ec2334f1d9fe23c742bd4f1f8d823c7a8cdc165025546661328378a32f3e6c364519585fa45fa8c9cf9b0d8d4646282811d097613427c2cf8505a1463e07780b2a31b18f411385bca31718f430751898c661b5a186c11d0619461e11d9004a30b1a3c86d51838a0a15e28a6c6132299460637e870aa2ff0e5c135837c88a310ac228517d823a134a287d0410a1d1f063e08578a2f743141ba51798d421b4a8bbc229068945d630b86c8a2e719a42f4851ca2e30d4c8b1516f901e2004785516d8c7a45ae1f785b8a2d307d434a8598a2cf19ac36b51658c663fc28b1c2f51ed1458635285b8a2bf3f2c8aec80122b71a3c36351598bca1b128abc2f506a60c8a8aac2610549454e13082d0a2a307d4185514f897a147a8a6c3c50b3508261048328a2973f7430750df8d3a437a8a4c6c51f361b4a888c63d2221451e34e8f2ca28b0214017514382ea1eca8a0c6910d8944fe30c827aa27b08242d2513b85ee0dda89cc7c30da544de34886c6a26b1bd43fb51338dde1c0a272c4bb09c944c60778466a25f01c41e9512d893e15ea14ec29d0c1d44ae31183d4a2531a3c83a8f891e0d449e1768366a24b12ec26751238d42141436991219e3a15e288fc26506e9447617b8688a0771a3c28286c70ff215e2252d03b0949446e34686c4a23309947bb511781120032880c4bd2201445640091138e3e0662888c3ef0925443e34786a10a0a441c2bc510d8d223bf2885c3b707a13bf677e851d0bc617a4884c6c51f361b3a880c68f0ec63bf428e88092201138e3fe83db09c5441e3df87bd0dc63bc4882c6c50bbe1b3a881cef10a3a44062f486cea1ff3f2c28f50fd9f361b1287dc11d09a61b1487cc79d100143de1d983f0a04f41d42509027100143d636290f3a0260d8a878c4cf089a1e243cd50ef9f96203c80650ed9f861472875c3c70eda01721e7c623079e3cb27e9c3c51fa543a628290158ec64052873c163024d43968308520a1c70bb41b150e19ef2049a791c6131e453f4e7e98f06a1bf082419150dd90123f0c78350db8c321b123b1cfc30dc61d8a86cc3c50a0a12ec34984cea1af04c486ac70d0dc1434e21587c89e833d042bc50d18b2e42ce26790878f3a1f3283ac6170d8941967c486c68fcb12843f250218c2e4084830cf890d8941768098364a05f1e343d850278dca15d2810c4bf202310ac28e5009885a14727e9c4cf0f321eba7c2c0e900f13dd626085349e470f142cb44e38f42138a24ac60109293c6e1d983f49e0f10ac77c4eff806641d277dc6b720c936e61838db89deb1adc7e945e18d6e) (ReplayFast.packedGroup 6 0x10ac226511d8d8244729c8c42908994e3e2c6858b0d0613e48d9c41307e50b4e8db810323650b2e16986030595172e2e591eea71b20447f85385a70a118a895d12b08d14e2e043800ca46f1a1c91b5389814e099c04b5387a15e2fb29c2c627001a11829c1c6370b714e0629d81a50a694dfe31b865ca6fb3bc47d64f758aca3dd29bdc61d0b491d5e1a692050ead4de61f885bb07e94dde03e9376a4c701cc931537781a6027a0fcc6230b49004600881f8a6eb0c241a6537388a602b200bc01f002e059420f8078a6e3105403c532f81064cba96ec03301c6051c96e536f8d563de29b6c16126d703dc0f046f98df2027a392c72503bd4da680287a70a214d9e22c80aca5bb011423242a981e64b72089c18f03bd04460898110853f0a7c2fd82a8a6cb1354098536389360f8a9b0c3010d114d7e2958542a6bb064c9a6535b883a0f529acc41707e9496e105925b041d4d5e22f80aca6ab03bc0565353876610441e8535188b212da9a7c41b0a314d3603f809ea097051c8258130a697094c03c534980fa4d1e06980baa68b10541f85343810a039c0565341865a1a2299fc107263547ce02491f2a67b005c00f8078a677005400e8078a66b4cd409253399ef204928f2d04923c94cde09393359ee23de2875c049075e43aa2ddc63d0b75439e18c90e6a407053490153338112022c307533188ee02ea92ac24324a94cbe23980baa65b0abc05c532b804e0f42090c03502410f861d785ad07c14ca6073800ca64f00ec077807888ff11fc244860ea64b1c7437e809ea6470e343f153218ace14d2162c48d0922183a15dc2bb058a183a140c1010612047a050c277014109e613c85e5050142f620b85b521794c7e0f180470dd61bb4001873f03ee0b6410a4219808e100c2d686ed0e7e08628c3c037029601142079186a63b051c081904b025d4c6e0b281249e9701c47a55319811e0aec0675317857e08ac01280cea62b020c05c431d863a4a02989c3a119d14c4630385890b1e4bfc056806f01e2083c150530f89be318a986cf630fb60cfa985c35325014c260468fb2a60f1a0c8e951cb89be03548e5530598ea15cc6395265a58e499297fc60725fd48ee25e923aa60715cc670530181aa30a297fc2a723a20a9297ec35324d94bee0ac8c4aa5f330c40a88c90a5ef051407f812ea5eb04f486052d98d0a06b40d38344a5ab4b5468584051a4141de96c907719614bce0aa814d18810486802870b02414bc66368191180d47e630386850b12163c33b82a50542499c8fc52ef81b64bb603f809ca5d7335c1d28cc2a3a316242c791d0a3f701d48fd51f9864a083a0acc15923f14ba607a92e782c20782972c16125c703bc0f052e1827a3eca96fccef0ae633c296ec45b01594b6e2c4858d25954b6611d823519354b5e01c803719494b5620684091a0140f60f1903ca5a730e40c78c6ca5a3058c8f14eff88963bfa967c0db01c6303a8f2c70923c94b360118124a597117c1eb52c9980e065461c52c7803a017c05652c5863649b2961cd210ae634a2960c085019d4afe1ce82cca57b0e7416a4cbfa57a33541188cbea57b08fc11a8cb289db10542764d279a3e324464b856d191d347e6938d190ade347a693c5730ae2349a95dcc410ae630fa394d0050e52077a63dc18f18f54ae6645818f18dd4ade0808512a56b068c0cf833ea567058409552b1820e04a2957c19101b601fc04e86f98df2077a956c419251d49b62c4858f24d94aae7a1874ea553008c05652a78b2a322a952c32b23b94a8e0a38130a54301240228c54a53f0e94663529d8d06162c2c684fd09f612041f9529b818a126294ccc93252f346c2b98d22a52b16242c7824f041d434630983c521a14a4e64584cd19214a462a584bf0a3d4a3e2c4858d07a903e6032806f01e603e4772528da51a32023bcc7790dd913b62c5858d09da0fd2946c5ad19194a2e15782dca513115c20c83d2a07f1a1481f5267807a499a943c1e100e6056c942c6850b16163c19f8341073a08aa941c06500ce0782940c16302551db61848cac879701743b683caa4ff0bb41b05269a4d225ba93ec39321061f8a93dcc13032a310a93cc1a7067d339e67383a519a949de2c4858d24eb106c1ea5273993e165466d52719926338c1d28ccea4df059c03281e0a11b06140c08fb2922f17f430286830b1601340258051122e140424e88f7211a233a936c24d041d49ae34a85950615415e82c9056a4d3321463f83091861345668a8d2709be317a933c10724cb021c7d9526380de0782930c7b520320d8a92fc42d0a4142362ae908ca27b1a7489e525d8ab2153c58946f19622154c58d450f8a1e04c2286c6f10a19496e3128f2ca4b30ecc1ea5257887e126292ac1e7041539ce078800c85670acc7395243860609bc1ba522f8b52093c7965161a2c21a2290bc0f101f2119a898c6a90d11444607b913092b7013402581d0902f061c7de8816902b259c40a8960902f061c929837c902b48bc4ad895d0d42490c90b8815102e2594924895f030e494c7de837d071649147cd91109f7b1a1c7de52538c1a09bc1388806a4a303d4854524d897e1492911c3c52445256e4b0924d12b5493e21c8534a49b25948ad8967245e1fdc778900d12c63fcc80b895921263fbc4af838b05fa48ca921c967248625744ad854912ca))) (q (q (ReplayFast.packedGroup 6 0x1e643ff8789284a1142a43c6050d1152167d894839fce52061328388a8ff12f40ba8522a8fb18f42dc547ba7361a22a3cc5ed0cde0d82a3bc43f0a7151d60968213068951ce9598dcca8e3136c3f4546f82b24842a36c69b06a61ad21bcc37d06f20bdc1c44e819d1a3a021e4c595079151ae0c98d52a8d30f149c8546784d651960c38fb0a8c705bc7d854618cf61ad2a2fc3170709517631a85f0a8733d0c7f984bd02ea50e2a2dc04f00a216f239ec2150e7a1c4a9f8c0770455113e215844e89a70f142694e8da7e23a32a2cc1e70681515e0f3822aa8ab02eca29c72303bd1be603f80db03221be2a28c39f074a394a3c7c101023d1cde595913d153d15862b087370f1d508e2c19422a89f0e840cb544d9ef204a20f7c2ff03dd512e1368269005d512621f8ff4a10f421c2cd5447844647c28abc69b22ad51161ce9176a8870e747ce5441871a097c1b2416d826e05b29f6c39d27d948869108450a87f026c6b3472b899e1e74395543d89821a22a1dc62d0fb948be01683cd245d50e629194378bde0d92a1ac087031950ce1ea8460a86305d4a09542f81c6412aa16c0e3263950ae088818ca8531d1413e54279d464a046e645d38ba6504aa12c19309a5508e35187e8a7ab084c1a3833c883b0be413193d487a338242d2841d07a1508621a846884131a741044f538c3e3d4aa0fc09b0c3609f2a0ec3992231506e6e68d67032a3932a0cc61b0be1111e12882e8876b0ed4223541784ca0bdc1bf837aa2330dfc88c5415885a14927ded2531f7a0dea78cc69d1e31370e6e18e2303263572a04c693078a5024a09c4bd281950461328fb0a81f389c72281911ac150362158522a8174ccc0565409a44a166aa03c0f1016550162f9860108c5500e1da83d6a80309ac1cd83789e33188c7968f190b490806100802e9e0b0e5c7824f7787363dda2d3c5a50b4e10441d9862307a14ffe7208dc3031e388a9fecdc71c4e064c6b053fb80a20fb401753f981e64e2a9fbc22321854fd63548f1ea7e70564193446d845211b29f8c3a11c814fbe25e8522a7db0a949a19152a7d7013402581cea7d30ef42654fd19fa208aa78cc2011e3148be2d4922f04154f9e16f8fa2a7cb187c31c84352142124c994925908cd3fd63208ff4a7c710d430f90a1265211a2876cd4f097e15648768808a7c3021c0584f7784d63dda0f7c269044607ba9efd0990fee3d0c778868d0c2243d41b2866b0bd63e922ccc6110d1a16629eec4390a714f6e29b85390992111401753d9898e110c29a53d788723ea29eac1fd03dd4f4e16c825921714f4631d826105be1884166832b0541175e3fb85eb0bad4eee13086210c1d4eae77391ef2463105c1f84f4f8c4210fc7a750e588564392044c0b1011248c29b0c74710054cc68a090130fc548661769218a39f162c8e7517b8d8245ea875c3fd21d51d5e0a48756843308d410c51f98bea47e290ec54d243947260aa91c8a247154c89150c58d824312864c05121914cb620793aaa24b1a3c892504b8206412a988cfcf26c14b7608192dca4bb020c9964113828e044a378d25d0de147662fa9310826b019c09a45e78bce4762874c54b21d13f4e3498fd29dcb17d4772532f82964eea010c41900410a060a78280a62f036499740a181ba0282932c0d926610f8620483e0a3d7052c8f5470180764992379c0eb262d161e069870083cb161c0f245858b0e1bca1d8c58507614ece20b93b2a71310ec9c45321887e4c828d1c22f234503e62fa80f8a5ff17d497f52ef83224bba8f8c35323e11fce31687f2a343092c8d051b981b246e28dac0e5236916c634f85b08fc305143f047db848a1f6a4aac81512a94ca60429328a63303ac98c525988224962960c0e7258143de20890f688fb104c23e4f8188223e027b5c03f1ed54f3e32080cd05a94e6e17d939aa79b06546e253cb8ece3f2c291506f871a41bc99153c985be45529e3d01910061b1a2ebcf4306c10f3e2eb83ce968b2d145d953c582ea14829e1cbad2457175489e4b45968a2c245d8838f0bca177c9e1866524554f0e1c7813b0d3e2ebc8458a6f27862ec28b0c5d50b4618dc7cfd3530b712d167cf8b450c2e2ec27cfd16104ca1b042ef8bb10c222eb42c4939716e2175489e8abf0d224f145d184391f3e18ec31b8a6f175e0e4434f9193a3263e929e2c55b226e1eb43fb8ff30fd546362ad8520a2c3285430c8bb08ba740741b344f59e7e1b5a09dc5df0bca475a060c63d07de16f4110918d22da0bf4360858b0d5e45842e9833f098a13d4861813b1fba1274060933aa78718cc1c8825f0da21fdc9e1865f0d8d4f0e1c8863304be1b443fb8fa510123c341b086650d8d40c61289030a783092c105431d82c60c720fcc3d103f20f529dfc40b01ca1b829dec0f301650c7618e9338a777137c0818130a77301140a586eea28f082c8a3820ca76f1a642d250cb81d6033c98c90caa76b15a427f53b38b6a0fca9d8c6390cba4ebe2fc8498a75b190424b459d883a16729d5c24102ae1bba9d4c6210cb94e9e092812b00464cf4101800ca74b03c49c553a38c06183424e53a181e6116c8f0539f82ca005c0924021808203cc22c807900420f4a9cec0f72151025604a80930c1d4d9e0799366a7370be4017539981da12da9cbc639086a187c3075395900e062401753938c2e) (ReplayFast.packedGroup 6 0x228c2b483e71e7a073c062909e9e7b050419f856902ce01e407481d1031a1afc26094e30d561a2252ac1410ad21904066839d1e7a073c52a8f8b0446087ca2591a71fc213ec04983e70d0e0b443ec833ea89705a403c8415276b107c24a4f8b873a15a47cc8fe3279e0fa413691de94ab033432080f701ea53ba227c44f14aa18cc599444f966618c457f8f8b163a113ca244f8baaba146c7c59043804a00a40c64f8b9f162ccc3188aff019a15a431488a3114a0e740a081cf276a0f9c22784990c1a11041689043234d113e599863115fe229445180cd1f1605042b4839d039e4ed41f3955d21422bc4314849f096211f45928079089e05a4168865328953e2eaae8b330c622bfc066856921422bc431482e12ab6127c592844f043e546a227c16f166618c457f80cd0ad217a42ef88a3114a098413493a313fe0fa47a28b1d131a153c04d85211f16113aaaecb330c622bfc06685691e79556e17080cd09324ec430682492a354ed62b493b5092a107c0b484b100f155660ec898caaaf033424b503d845e40f28ffc7110e7647faaaac07d0171554e14a93a4aaa31a24088852f0319553e20d8041009603ac8184723832a144a089c0d502261c8c98a54a5a94a4262a81cf23078a48823aad5030ea9553621a84ad08c5552e30f917f0d0a407ca574d779aee501c74d5549897e155c80455478b32418c84c554582ea497e2a6925ea5df0264793505fa0be4bbaaa1c0ff0241550621585f0a95f1b04a5743c988120f22917c623245d3d4e35f8f52a4bb035c92e52498a9e492209ac0610269528e30e94a2a2271a848894be38d7e2f8a8a6c693229916ce34f85b2a93f187ca4f54918c0e5242791c6931e4551262b39448a2d318548b4553f808e1192287c14b0a1d4c7e01b931eaa77184ca9d509da13a397a25bc41f096d54f62568492857b0af4a54553b878a54caa9cc7ff0f1254caa9bc6e906c154d60668f46aa6712849c8553184be0d82879d0f30d8d54be5b7854f16e154b683186c4aa570b7c9d4552987660f4aa93c639092d549624f865caa2b151ca6d4f398aaa3ce223dc4a108f5528e31b94a2a29718e48a5523faa2a156c91f551b8c82546aa91c2610c760b7c1665521a03220443b38fcb097e156436b951f8bd21492a8ec54f2021546e06682ceaa3305d4a064f018aaa3c02a8bc3ef0a015456318855b0dad444e318855d0dad299e3198a668527444c3b3428385060a4c3074a678c62299a395c581078a1caaa89c5470a691a7630e82018d3a0802a88c13b246953de21a94f697c7162ca1e4b6397c60f145b14f3393f63c4454e432985ee0ca40838f32aa1f0fa41df550d809a012c0e3550b8d0e14eaa84ca650d9d541e25e84bb17753dee7cd8fac8ed3130429e95071ef50da63b48368a2b33c34371915906c1541e21c8546a8331af412e8429283143be2ac90ef0fad541631886ceaa071e7426855018c6653fe3eb8f3f1a9d4f9625693e4a9fb3dac1a054fba0fe42e29aac08726a953e60fa91690f960c3aa7bc639095a523ca7ad25908c54aae176825d03ea0d9c955830ea9e73f441a051d7872618cc12f91d6a9e3159c9f154ef9fea18341685013a0264612a2ec42d28b953b631082a2a9d71a1c8ef84430a7953a63fe879909a1489e7788f43244d50ee2c1943a8b6718ac2d94f8784ba18647c354e79e0a490c11554e5900244da82ed05d0d8d1bce12286f2a9c713040a0856509f5477e17f91dea9c30e3c3b054df878a3952a6dc43f29b553764cc83c513a5536e2b38538a027404c3e851db84ba476a100c3d104010c4e1898688a9b33bc43a054d7807e00f419451db8c6210a48ed54d59e864862a69c39129794fde9fb8f1ea9a302c49f082711f613e7e31b8f9e9e7b0e7479e4f9f8b923e7c79654cf819a0b2a179c2f305e21b6439781f6a99b0e749e854cb9f963c1aa12c3c52849532607791fca98f061c8bf50938ab6424aa62c265272d530e31c84ad0cb917b635c85eca90751940c394828fcf1af478687e6a983156488054bf819a4282a5ec6331f4952ee0c08114a91f12b4a4794a0a973035c1694a658c662992a5bc9d72132274aa5ac39d1ee53d5635f863b1ea919ce0e780cd215517b62f386730fd2406440592268bcf17b42f354b3a9562ca41c88a50a47f48fc40454b1839e072c04680ce9ff3013c360861f0c764654135822302fe52447fc4a658c6229929e3d3c70fc5464e3198391232552be31d8ffaa77718ec9dd54ada5820722a55c38f071a2a2aa54c24505d14c7606a931ca89713ec27f867f0d06131426180512895529e3f18a88a94b3fac1d45481a9020df29f1c4ad27c51f9ea3c87e6a947172432e544ba896183aa50c61f095a5082a4fc4ad086a119a591c3c516455276191831d065150ae04a942a9e833d048a743d988360f623d5c4a10a9a1eac78343d1808200fc2d4420184020f42a4dc54d21253f4e25e8fd2a933359c29c84450161525e02f802e9f7f09ac31d82df2176420435f8397232a0b340c5818904463ecc7df93baa92b079c151542984ca51929f6c61921b60b6412c94290ffd3ca631d826105be4fb22d2c61d0cba3ca42d2549383fa0a8aa48c2fd07323ec40c1904f02fe3ecaa47d329092d5236a319412a917096416c941ea9134ccc05854258fee3fcca0984bd0ffa)) (q (ReplayFast.packedGroup 6 0x36946de8d791bba36d40a3813301aa461c3894395806a05441ca8e031c2237946f48d7f0476103c1d1804301aa4da46f785730cb6382a1cac1510d820d7407f87e10e2a1c4c38b876b0f2a143c6c88d891ca60ac41ca4d918746038473691871da9143e2878e9b1cc6364472080d5230d143e31083470c8e0b9c3078079084e0fec287851122b61fdc4018ff30dce3be4ab083ac8ce70e643548f9086ef52041bb4371805a089c1f9426f82fe060c00a90b707323e44123837104de4feca7344e98d5613a21f3c3991f221ac400a83991f22050490882fd213642dc123904f09f613fc33c90c522f63ec40c190c30712088c11381e70ce60f9c84f80c5039e4c9c07b87d9054617cc9d74673a15601c48fe94b0802b05041cc82fd003245dc782801500d63e44937959503761ac433955958282484481683889e43019c032803d007e01ac41e888d206a3c84475401987323e4400c90b7048e08ac31b83990282006485b8f91048e08ac7e7806505fa1b0480b85b923fa52c435484f2a4df0e649378f90802b01941cc8f9105fa05048bf91fd00ca0054aca80cf038d56ae8ef8688ab53176c2ee8078912f01840318519112e566c343804f009a1ac41a0524f8982493aad3c4c10a015696260959aa0eb3f0c37190110cc641d2803c06300c2146244ec63900a2012c21a9006912f225c449806100c615a428c48979142152403080630a06146444b8565113a526c7f987bd131a206aad1c42d21d9568620a841f092554d67fa95852a69567e31c843f0ace124a9edd3d91e8a4f6a2dcc5cd0b71567630c8391232e52f2acdc04d00a21402accc68f23251ede3db8f94a8ab065403e9454ab2f02b40598621266556562b481caa6e301449b8429381360a4c3e855939d7a37342668ecaab230e3c90c46e9a6461ba49e9558f84ba0e4cac6c6330ebd54863509520ab171a5c186558986da0cfaa75c38f2b01505619e81b506812f8e25f94148fdb1fb45f18faf088a53aaac3cfdb0fa616c2ac2c41307e9560e33286c49f2b1a8c7ca547b8d361afc302844528f5521e35f94870a7917b625d86a10bd91b5e34f86d6ab0348647879112a24f1104064849c9f9b05d489346cb8b0218447e690988cdf1b2c1b345e18cda1984333866f0bc155fe8349168a3ab09741c7875f8ebe55fc33291d4aaff3e9432f875ea237184c88d557d9f96203c3da90192a3555ee127820ca42b4ccc0554feb8c663f047f5876f0cbe485288ad1151e2155e621b8f34aaef3fcc77885210a3e17a433486d6aa3f08a49e74d4f9de23fcc25f85592a3e353a7cac62d1f2955d633086c4aae71a7c884557188860efaab7c4bf0ab21a8477e518d885a4632ab6c697023a0c3a86fc617228108261bf941705ee082496890deaad7021c01755698c660e4436b543d8d7e50f2a88c6710cd2198c2ebc38f027704eca8885d70d89559e34d803f007a0c9a82ad05920a9527634d949caacb05bca06553d886a54f281ec04720790dce1b99252a94b0764a524feba1b63fac7e05563882e0fca2d7c62f0b5d4f2631093c8aac307644e84f6780e23d9c90b54a98aa226b2892c0eb057e52a23f6d4e31f1a10543f650f9878a3f5487c9124952324c452a8a90aabf18e424954f58c3e10d406684ad29ea4eb2a60c27f01ba09ea2ccc2390b31440e21c8f451f5d40967f991029e7f526c79f8b2a87d347bc53d4093a982512c8e985011ea64f94049818107d24092aaec7f71e863bc4a8d555b87224592aacc3911fdd546e1c791beaa2f3e6c7f854ef8c221b32a3acef91f9645ba8dfcff10da617ac8df448d8c1a123416a44e7a8ea139aa2ec25f28b94e4e84c87fd0f321ffc3c484bd078a44a49c9856d099d52be25d94ae89a712f426954c1a3a6159c0d990a1289552be28284cea2cf1ae431884290be21d94406916706c148861e2922122994f7e1c793dea897151c990534b82de3c9290ec6a1298144b625e923ca21f12f4308923ca1bb12f42a6923c9fc718ec7a94fe1887e14f27e9c1412a2d3e2e21c853c9e83119c2a34f3d8c66097c1c98805900a456a79ac61f295d2cce1c78b319f4a2cb67cd915a965718c42ad86ce89eb156427a87d695e310b45784b25965a3f4c57947798ef2171258ecf07244a453258ac493161710541fa4aff88424d2a578c63121d92a7e21f953493ff12842a88f2e931b07642bc421d843a2c545988b251666154c5859559221d2296372912c8e6f12fc90e421d843a2c92227c5bf22d10876598821d089e2ccc2aa87370ffa1fdc3cc8ff31de23fbc36787eb071619a432f8b1d0282538c908898d0a062a7c79a8b0a8e6f2c2c347909921b62cac4ff85d5226e1cda180c54f2201087657f844f166608741c58b2506022bc458588a5163a153c86e8ff0914b151c78a430195fe2c2c5988b33043a2c941c58569089e0c0458e8f1303724282180c54f1fe21d8c404421d966605042b488a3114a08747cc8fe307d21a1c18082ff005e13ec06481d1039e05bc7a281d3163a2c942818f40843b2ccc0a085691146229479e8247043a3e74343830109f6140428183e9005e03240e881cf02de3d140e98b1d164a3d062a78f4116153cf645288a314aa05042b48fcf0456009401482ff1f163e3427f8fe10a2a3cf27f0c141005200942b4818d03953e2e0a0833f114a) (ReplayFast.packedGroup 6 0x12cc25784130d620d4c97e821f01f2127c1a39491061a0eb45ba8b4d0aff184430385f52a663cec2ca809905460e0c65043ad8ffa1d443ff87890c222b7c5948b9316ce0bb49359390861b1ffc3c48611061a2e4ca348b66861b1ff43a8868d075a2abc57a82ed061a26721d6c7fd0f321ffc3c4868d2a764e4c1e294af17160bbc5c040f98b7e17d42fe80310cba087c2c4892b125e0d4c3588be7176a456c3ff87f710023fcc37280f9213e104c25784b3172a2da4a4d89ff17ba2f2c177c565247103e62c5858917de24ac2bf84b101f212d45ca8a3716d218b4a0c893880630b5c1a3821f0c0a16242fa858b05de01040188813125624d4358865b0b86426448f919d0ffe200c47588bf0f121b9c1e2953b075a340c8e48d008e47421484c42ef86a64bf416b8347043e1624358865b05de0b7c3918ae1151e41bc49c4723843e4bf41a986b10cb60bbc1a386110d1a524416f82d70e462b7c594906f15151c8e16b86c510061b9c1d6838525bd0bbe16b8347127a426440186e705de2b7c18583ac85df200c373868d0c220eb41778a3106170e2496f42ef8ffa1d443ff874520d207d46558ca90b3609e418583110ae60bbc391493d8b122f9c5708a370d22436c40186e7075a4b7ca4883829273524459742dba1b64d849e9421f8b7e16245f8858b17e6170c2e0893b127e17f42fa8bed043e2b8c1a9946d14863a6c32e8ed7273a0b6c0ec89e485b72b8c3428677064e24f449c8c83190a30c40a7834d0eb6401416d80dd14720a6c5fe4ed78bfa17d42df865d17da16245f8831f273a279493b81d91b113a6e2df893f127619dc10f8ae3148651b41a9868519120c9c6cf81052635367e342858b0b1e0cfc3ed91dc9b134a9c63f4a43a8da0d4c33b86850b12162c2c783250646367c12591a1041a0b7c521822b020a36226cfc5fd0bea19749ce8cc4843f16242df86070bea0c1c76b821f068e49b46cf82a11d3632826cfc93b0b122fc416b9491166a41bc3b58a9305be28e23cad2df190d087e18386770d6a087c8e8919b211d087e49d893f0b122fc42fe86070d0a17d432e841f198a05a46cf80f700f2087ca488a93166a0e343748a3919d23d8c3ca4cd98c0e1a142fa82a31dbe0b7c172834119b235fe09e8d7e9dbf181c2fa82a305be0b947e74ed7860e24ec76ad49107093a6e5f881f514711db6621876d19c539be06484989cdb54b42cb4e6385da0c2a708c2ed0de9383e61b84cd198d382e34186850cfa19dc0d481a3218d380e5e48beb0fe62e4a6f7c5890b1a4d6a6f4c58b0b1a558a6eed1ab17cd367e34281ad24f136462a58bdc9b130cf46bc8d7f837e43026bcc68528293366342858b0b1e08aca0a4a438c0e1a142fa858b0b1e290a160c68505820afc19e4cc5a5d6321a644c5890b1e0a3c125820c976f3f3c168c5fd0c0e0e7494281a705a12b0e34289b894874c348ee4a3d84ba0bb41d283a12a6e42e24dcc33d0f2b06a41a0476b85da1a5412e81f521724254185471788d20f5a355cc8b181631bc06d814d20bd19ce08693088b6717f43038f851f9d143e66c8cc5074a322210fc5fd0c0e087c16744f395c6279408e8bb887cf18ec7d0439581ea111a137d00d0fa616ca060c0c109e61a3c1f38399216e0bf49198f91002a52441ca826f028209947d8816f0ce6088c0f386c70fee3fcc77886ab0e2e099436086b10c42073c28784fe8d5715242b4914f201a2e1caac8a808ce70e6417e8f91002a524413782651f62060c827876a89e70f9c1cc90b705fa48cc7c88015213652441ca826f02824844360933704ca3ec4060818302de413c2a184f30ce6076435582230ed7430c9fa46ab848e08ac0f386ab0e2f47f407a80ef29d91aae7298db50722047452143e784de09947d8817f03060054a4882fd0732413c7c890b70282089c9fd90c307ce3c7a339c9cf0a9e453c7e5880f201a2784a22955b12c9143e16286f325820a8a279c399216e0bf49198f91002a426ca48839504de050490886c1266e09947d880c10306413c2a189d715ba04746e983910d524fdc54440c185fa0e64919814124220054a48839504de09947d8816f1f2213cc1a380c117622ea40ec854f0a1e147c25c93f48a1f1ed47e586e7101e0ea48068391176e511453840c187320bf4919814124220e5413782651f6205bc0608abf157a153c3e18fb5201a3f2c561916f288a0e4451e40c18d220bf41cc92330282484400a839504de09947d8816f1f22413c2798347226e1fdc4018ff31de21b9c0608ba303b20ea41c88a6d14aa45dc5b78ba70aaa4032060c015073209bc17e9233209e0e541328fb102de3ed48c6854f2a5e2d1452a8a6f07221b0c0608bae89e726cc4d889b912de153c34890651f6909be1378399028213a6908838884df005417e8399209e3e440a08fe71f2645ec137867907cf1aac27e4395872a0054a488bb905fa0e64919814124222b8c7c8904f216e1aa4862917b1e3e2fb47d884c3098a060c968802f0a860e244f281e70c4204740ec8db523fa03d407782a2872b0054a4883991f22050490882fd213642dc123904f2466135436083e70a9213a433990c522f63c7c2798fb1098613140c192d1034a06ec01785430712079c35783951c1e367c76b8dd91dbe39bc72e8045028a1f8406a8403006a08ec86a4395872a)))) (q (q (q (ReplayFast.packedGroup 6 0xa8a096c0310cae326207cd06b014b181c34285f5014a04b407c8cc503aa0a8c1c483872ace52420eac12d01f20294662803b03ae087c0ea82750619087e09680f9198a00ec1838ed483af00ec81f86850b1e163433b9267010e0c9c0178385021a56220eac03b025a03e4662830d025a03e418880310d061a142c4858b0cee49c40ea948703ae27944ef89e321321ffc3ea85670aca26b43f989c683af04b407c80a524e21a1433b8683290e00c42c4858b0b1a4b2c0eb81d917da2f9c84c85670aca1ffc3ea8e0283af326463f8c851906322c32a86ad017e0e7c6478c910a1e03942028157263e0d34640875b067647b462541d58076029409680f9198a1a1433b81d5064e3b520ead0b5025a03e40528cc5006216242c6811725964b5c10f81d513ca277c4be86110d1a4264aa3837f0ffe2644834874b02f2165c0eb8ce70caa0bcc66f86ad26062762179c58b13c60e940a983a11996143c0718405073a40f44b3862f1f2d075e2c489df21321fdc7a1858b13c620fc6428c83017e0e7c287839d12ce18bc12f95310d9610bc17941d5813200ec09680f9014a00c42c4817503aa0674390880329222cd484c8b2e83ab4b5c67381d703aa19541d68cc1193e337c66d83a3080a143c81e833d19690eb632a92d7074a0e8464e8ccb198e143c202903d19660cf619d824925090c466348c6b074a319210fc589022e02645ee8be113a24264400871f033a07645eb416d849208aa07cc03102da0294342821f052a3b7c19e839901f10b468488c3081f31a1410f80a501f2559c1c2421f9b3e0294342867727e60e22096c58b0b1e04b46cf8ac3048a08ac16f821f070e067c8ca421f825a00c40b6c65719f104b65618685025a0cfc0ad928303c201c40378310825b0cec9319284817f08e411e8c9c814b162c2c78677043e1ad494a85dd0cae029405f831f02da2b0c168822a817f1a1433b832502c23312052c677043e1ad42ee92850cee087c35a803f207e56a432b85890b1e55ec2ee85db252a04b4052829b027a3ecc18880bf01f50c4681f8ac3067616ca052c03f0d0a19dc19281050149087e096803f207e17f42fa86ad0cba47446448a42825b0864272812c843319dc0edc6550d6904b6018812d0caa196c673412d8caa3262018c58b0cee16fc10f80310d6a140c0968219093e0c440ed83ad17d6426440086e50af9139601f841f207e1a1407b816900f2090c4dc43ad8cee16fc35a865b03b607c401f841f093e1a343088503207e170c2e083ad09ca0c1c521831f053642643ff880120d21b942cd8039273a32146418c3117fa053c06e834d0eb640142be8920875b1a142c48f6b0759139620f86850b120cac1d6c33d06820e9c0d4928c83b7196c2c4858f03b60844195868506820cf40e9803f207e331414d8d791afd076e0f885bf0cee1ad420f865b0d1a184484c87ff20d2166c01c840903b6080c942814102be14620edc6850b12162c2c7820d1ed608b41a083a7075a24dc2e28beb0f5207740ed805c875b0eb41d28cc90b5a32ca1d6ccb50b5a3372188c3110b7e00c433b86b5273a0862188c6770b7e00c410c865b025a1ad493b92731b120e9464e8595198d0b0622c83d2843304b433b85bf00621ad481f85fd0bea19746cf815f06220e9c160927704310b062c4858f007e092c81c820c843317f42fa85bf0cba40fc30286850b16163c10c824504560b7c17182c100f24eb4ab3888d233a247c42e88d703ea22fc2508ca8843349cc2df92d51b3e1a1419e81a904310e9e2c5858d09e20fd2188c5bf006219dc35a85fd0bea19746cf815f025a162c2c7806b00ee0fec20d841506221f6c0d483a7043249ca1d3c58b0b1e1f6c6cf903f0d0a162433b91d1191246841928105037e5054860421984824b5c6c48153074e011c10c8ca9194e038c2d68778843316540f18d0119fe038c10c43a79936165465b43118bfa17d42df865d0d0a16242c5858f067a08ac16f820d24e60e9c2ca831119f50e9e65183119efe0e846c4412d8cee16fc01886b5043e17f430286850b1217d42c5858f17de0c4403a80770a2a107c20a8bb517961974096833d042608ac16f82c1146e4eb43dd87b7172904b62fe85f50b7e19746cf812d05ae162c2c48bef0d462f9c49689290716456c2bf87fd10061e8437384e50ae20eaa188c21f0062162433b85bf17ce24b449486b50bfa1a142fa83110cba0b5c6cf815f075a28dc3dd88030dce15fc2068813067a0e2c1d583a701c6076c12091ac902716242c5858f048a40d4171822a8aff16fc66f824124ee4b547bf8c8f03ba076c8d643ad85ca0b9c81a4311843e00c42c486770b7e2f9c35a8503093e0eb4188857c875b16246ee43118f7e1b8c8ad8bb4861b52441c340f9a07e1a1416f82e5052a3f3c66c833c814b3ecc2fa858d2426029478b40318bea00c4358835325fa087c07c868d0c220d1c30390990ffe1ff48348751061a00ec44682a310ba23ac0fa8cab0b361334188430d875a16fc2fa85fd006203e432e8347043e15fc84f84b5061915fe342904f12460e2ca528840861b0eb42df85f50bfa00c4358835301f2197424f8347043e162c2c6909f09620fcc2bf9491061915fe3ff878900620d4c97e80f9043e2d345ba8bb3292215fa1d6c0f9043e42643ff87890bfa17d42df80310cba) (ReplayFast.packedGroup 6 0xa040d98c6e84a303640718c25034e322a10ac0bd0e1e0852117c245057e3f3a10ac0bd1a0206a405d8cdb029e00d433b9005009233fc10a8415082e1ad210ac035017a34040d480bb19b6053c8028043184a012467f87930b1616341f983a708de123c6818d090ada129a0d4c3fb08160ffc5978d0282bb01fc06e809c817b02f464580f7006102f605d8cdb074a057205dc215209202ec0d48cc70806322c12880e10afe053405e80030e120e8c67d8ced06da08bc9c590cd04ea32941c283070f8a003c08f422f817a06a46638403191633b41d18cfb06da0384128814d042a1c2482486070bea302c117809d23ca002418389b905460e022bfc0f301da302c612822f00fa0272201c0bb01ee47f2128c0bd0176065460593a11a09091eaa98cec817b08548248c6f017a302c0c982470352331a123c0dd045e4bb20d4c65b0175057632d8cc6817b31bc0808bef0176085438481a919164ae40a6811f060e49b4652815d017a08dc11d8cc70cb2342a0aec0bb0b1616341fd805902ba1acc6858b69080632cc67f871307e61c142378485236e30920aec0f30076340c2bf89370802342c0ae8cff04a63d420d4c0bb01e647f205ec0bb01e631bc08082150e12322c95c814d023e0c1c67680bd198e094414a82e9232a0e0205ecc8b029a31bc01a80e10dde1c0c05e8c25262a0abc1588cb7066633ea05ec0351916053407086ef0e4e4ae401d81170d061a142c7858d009602140178115038234240ef856f0d62340a05dc117006a1a0c342858f0b1a02f465b80470e1e02ec66382310352322c0a683a319f6091c1578c25009624f4355803b010a1de401746ab927a06a405e8cb70176331c118804718d600d4605822f0d5524f605d8cc7017a32dc01a80470e1e08c40d48c8b029a0e8c67d8247055e06e4612424798d61bbc38182dd04ea08bc6768c0b2652309498a8c6f03ab0db41c341a9a3fa02ec66380bd0352085438790490d0a03bc0748c0b184a08bc03e809d0326075463741a9817a32dc05d8cc704621c3c0238c6b006a068c63781a9035a314c612814522664972117c5890b1e09d413b91cd194902ee05d85c1191502ee1238c251936302c03e8215017a32dc387804718d634048248035029a24f40ca8ca526ee08bc37787270e0602ec25081de9937091c6128251017a32dc387804718d600d42c4858f234203c4652822f19da0a54aa982e918de0aac04191fd1916053437787030171091e12386050bea119c2a38d048e1f340407280d901be331c6128c0b048f290c67640bd98d634041238fcf017a039406c8cc7057e309205ec0bd066e314c0a28bef006a401438992f6817b091c7e782ab0b12163c64d87130e0a1c3c66382bf184a555405e8c0b08de11cc8d08cff194a37a411d8d0a8e1f162411b8ca506560c5c67642158e1e326c10a4cb398a6162c2c683fb18d624dc3598d0b080633fc1fa84d50fc124de1fd86850cfa162c33b8d0308024a7449b4c6b9a02102c96a86b31a05085665b873918d60cd43578d0b046a32cc10a81e325fa3292659ccfb07220082635c70f18d5328e26a858b0b1a13742708d03161633fa64dc33718d74bdc6294bf3808e08d43754bef808e011465b833718a52b0e109834715852da61fd857f08062cbe1d38cfe864b1a1433b8c89064a4742547c29b2651290e04280aa93734b149368c3b060e06540a6811e927b3224676493980fa162c2c69265268e34042378479236633fa49bd0c919fd24b61d28c8a8ee71dcc7ed492981aa03846114813a626335a3dbc6050bea485c233933b01551396272804f0bfa181c1cd903709cb1a1427247a9807a163c2c6808d020e00ba3bcc1bf022916ce2d98c8c8d971b2c207840d1a311b2e8d88d288b8b16242c692888b83059c7bf45b3990216b464c457f8812103c681450f8b1616341fa856307e513c62ca8cab099a30ca272c30d22fd10be9498c30867b0c64940433b899a3122188cd8919310c360bf81831f650b467078ccc81f30b44052c195032230ba018d1fd250d008605286af062202941a9835706aa03e401885fd0b1217d419e8c4919f20cec32e80210d62342c1868d28867b02941a9835706aa03e401885fd0bea33e4873833b0046197419e80f326790cf603884b301590c46052930b062203e405285890b1a0d541a9835700420eb419d935b06790eb62fe85f523510c4607c80990076029401885fd0b1217d41888c491a160cf41a9833b0cba1ac40798d29099a2ed44778bb30c22426484f87ff096612bc3c48b4d1e762dd219dc0f1052a554c19d8382867b00c467c433ba32a111a188c6af01490c362668bb885e7301c676844b19dd03e607c80a506a617d430392fd20f602941a9803107061abc67c40f981f2524441e81d9123d075e840885c81f3029401880f905e647f4052803103ad0bce17183e701d2075e3578c9881f3029401880f904ea075c35785fd0bea32641ca80f70cb9075e13a8607088e075c1c4834f062e3f3c10f8fb10d0a0db40ea421f97fa320c13b8c7e83af181c7c9412d8b1e1634032949681f3029430385890bea163c07c81d7025a49b4126820f841a0c5c15241d78c0e1a141288fcf07323ec40eac19f068904b630385f505462174a4840f9814a00c430385890bea163c64c8c8704a603e41bf812d041e)) (q (ReplayFast.packedGroup 6 0x1c3e0a295428b0f4ab4647442187b604b405a85fd0c0a127c24b8421000a49dc1ed85890b1a1c3c9ad85868e1f32441ed8683189613f426f89a08b0f162c4d486770b660cdc35a4421800a1c1c21043d3a3f60f4a210c005025a18141ed85fd016a127c24b858724ee069434184f9033e10844d04587800a0f6c30285fd016a127c24b88210082430438780b50d0619dc4108685008219f486385890b1a0f5c93b899f089206ac27c89a10b0e14144d2470f87b61a0c2c4858d24ee041427e89a107ae267c4d284490a0a161e2c38c108807348c26f8c5a825b0014201812d0e1e4b6c649470f8b12163433b8bfd01f249dc643833d26b61ad2096c403000a1c3c096928f00e24b9a096c005016a1814303809700821a0c342867d0cee1c6408a90c7025a1d6e03081e08e3302d4020804d25e91c462c492588e1f0014383c0ef03c21aae03a928e858316242c684190581100e24784028b2f0e4c010455fa0a6415a23bc68d08ed123e2c480050b1a47ec1ea44778c2239b2210cd150842136426e8c548843343c2708c58880710842018043016a00142fe86050d0616242c58c97186200d42478499191e3e0406c8477191a3d8493b8c911a4e13e40a884d916f62df45bf86110d1a42643ff90690b2e170c833450f8b121634043845f225e4d5a086c04d021a003a247c5c5192510860d2935f1925100e00283fb820e4a3c03a812484a31634002858907ad091e205851083531a0c026805109f902ee0259144800b02ec0028c3b0b161634128851b048e34142958c6f0352322c0b083fb0ace06bc0d583f9184a314c67f8083020605f438d871d0e221c148f593171a06340420f851887f702ec2b282508353001461d83fb035108ce119834c87f7100c681815501760944682852b18de091c28d856507f6143c67f84df137e1c642b9807b00fe34041548c0a87f702ec1288d050a5631bc08184031a06091c0028c3b0cee0fec209842119fe342c35a84df23d64b144df8713194a07748c343fb87f6100c68180bb04a234142958c6f0b16163468085730abe159c1fc8424880702ec1288005187605942b28519000a30ec0ac8c5323360c1c98d80fd0846342c20186b119b5100e1208756848f34142018005187619dc123931b19da439c0ed4247817609442958c6f0806001461d80230552302c0c882468807001461d840319160584971848f0aff18142fa8f408a770a8c1c4448f8806322c12880bb0c0a1a0c0d2853a8807341405d82510a5631bc67681d90322302c68080051876100c681840b091e06a42afc1550206157c28890412545157e2c5858d09aa137c9ac8cfe891f001461d8677067a1ad2201c00518761ac498d8cdb004602ac94f43a788b6151a1c0c1051f6509462a18d0483670c1c7a640bda59a003205dcd051a12001461d80bb017a06cc99f825083671a1433b868303650946681856f048f4db464540bd9a1202ec05e8d0304a2001461d86830d0a19dc2a1851b290e4e846058281048e3092140c04b0f51094626a84d9042a33fa123cd090b161634123938f16f20fe423c8cfe848f342423789390f72157a10ac58b0b1a56120fbca1f01362d4205ec0bb000a30ec34186850cee059499f9487017a4dac64540bd800a30ec0fb8c0b02ca107c28c84d5267e31bc05e80db209606a20fbc45b0a8102f60c8854108b6302a05dc6830d0a19dc0d981f7191608546808d09000a30ec01e8107267e340c0aa80bb017a1e8c37f870d048e01343398fb3184a01ec93242479a0605540998c5283ef08546808d09000a30ec2fe86050d06162c2c6816103c201c407481f7184a1264637847707e6067c67f850118a613845bc42159a0234240028c3b0d061a1433b856d1a064cfc0d941f78d061a1433b816f0367521c2a141a982b2314a0aed04925d902f66808d09000a30ec2058511194602ec0828c52817734240028c3b007a17f4302858b0b1a135465184d918a633fc02683f91cde3eca002c0bb19b60574663892d000a302c0778030800b02ec05e8005032631bc0ca8c8b0d0a4ad20aec0bd000a05746058195191603d4018415d8176336c01d80f102ba2b0c65b804f048a367c0ad91fb00f1057605e8005048e4ae205ec0bb19b6045c11e8239198e0c946524005817a340405d8cdb029e001462980ff0352302c0d9811f02ba03946cf8cc6836702ec66d85890b1e0c1c1848ca519da0a6c10841a9800a314c07f80bd1a0202ec66d814f0b12037c0ae811f060e0c249528ca482bb03fc0228d010176336c0a780350b161634383870b0e1a40141fd83ff19fe4d941fa40058176336c0a782150eb600149ba8ca4801f163c2c6803b2ad5001605e8d0104a200d40d480bb19b6053c0028c2500861bac82482150e16013408b85fd0b1217d42c7858d007e0c940078307023e03f40048101005e31bc0438c0b013a09d4abd865c801f02ec08b8325198e010c66d814f006a16242c7832b042232dc13a928a800b02f46808251042a1c2c0d4804d0176336c0a780350b12163c0d98cc7000a329401f867318de040408f830706564a541088ced196e342c13a829b17e6302c824815c800b085438581b3198e02f468082510352013405d8cdb029e00d41848281023e31bc002800f0ce61bac01d8003181609dc0fb41b38176336c08b8325194a) (ReplayFast.packedGroup 6 0x28a089c685045e1e8a051c58b0b1a46ca050c65b00b5018e0318130811b1cf409740638e261e041ef405b81c2038c494873f199602141548cce800b036c9019181127100060029277000a16242c6935b020a000402d92fd00c5016e00280a10b1216349658001022608d40518105000a02842e2808d023e32ec2b9805a823f028c000811304760414116823f0366015c19b811e8367181c2c485f50b1e3274107926c823f162c2c7822b055608bc97e8c3317fe313461095551e564bda02dc05b00ae08b42c4858f186a300483b819524da08341838275023d044e0518001020a001405085c5011a4b0c624811324da0c5c67c411fa3ca1c92089c057011a001483b858719620aac11b833719aa318c11792f7185a1c4c089870518fa55542878c188147000408280050142171404685890b1a4b2c962816324b241dc8f1833700c6028c9618c1907f606ca051d2c520ee0cdc02b823b05822ffc3558c4d18ce15cc0c8904a80c734a411d8caa8003041400280a10b8a1b2c04685890b1a000468c80632596058c60891e318ea4b740ac8c5880c700043888d0f0146023400280a10b8a34640718d290b1216349798c41006a47cc39383d708be018c60840a3800a162492c8105068e1ee420180011822023400280a10b8a346407186cb126e0944224928f014631d496e893918b21bec377815925e5028e00280a10b8a1b2c00087b9182204141a38403126e0944224808d1a32038c03a91e325e64aec375819520921c2404f80a3001209d408f83070615000600280a10b8a02343ec808d0002041400280a10b8a1b2c38889370f8a05542c4858d03be00d4375904907ae001405085c5011a15cc68f81550892117c60781950e2e4ddc0dd8c2883bf02340008573020a001405085c50d961c4449b8155068e16242c692bb2596058c1eb87190806303c224805d8dd6412449c4001800a16242c687a9000a02842e2808d0fb2028400285c50d9604143888001126e02340aa8347094624f420181df0dd601748248785127211cc61e92d118e111ce2e2847302c612a438c4473987e30bc2398471183606ec62341df926e02340aa8347080601743c281de927b4b6c00244a3814200142e286cb020a1c4449b808d02aa16242c6803500ba1bbc3c2872700c64b2c0efc0050b8a12a46074063811a06540ef4001926e02340aa8347000a171402085890b1a4a3c1eb806300ea117c96784030dd6017482487850946343460789390e3231cc0ca809f26ee000461484df0ce6315a49cc1912699100e01a80370066100c5fb49378e660cdc950492d831e04823ecc0d108f24b3c04293568f8b00142c49259011a001405085c51a42038c96181550d96345c02487b9183200cc1fd87288f73001496d80a08243040409043fb811a00140ca819118920fec63e4719987e478c63947118e22001238bc08d032a001405085c501b64c1438c807f006616242c691f30df61ea404f40a1800a4ab4050470784a63bba355d2c520ee329c26f83371899100e5ff92c51809028600285890b1a17d405086050e2d0b06120823b19be4b1465440a1811a001416080a101c6346a050c0a11a5e1c1c2c480050d061aac92c808d25e60b0405086cb252e348c6218d11006a01243e28c77021a13f420187b88f8b162400286ab24b234440248c43006a348c1608d1b0e0e023497992970f8a481c8f9932d046a338c19b8cbc8f7316242c589c30f7227023e2cc5b0806412a383c0050d564a3c038858924b20284160808d1a5e1c1c3bccc77031e310a383c10d27164a8438387788f73170c9b44779a52e348c97986cb188600d4679829b195a08ec9b446ab8d5604ac050946c870301341c046ab8d56001239fc0e101b6300a399c049008e32e2383c4031a211bb60a98ce08b0f08b47e7907688f3038c98041b398fa3484631942f1a524c3c68b41058cee1ad205ac22f25b102360028479011902866f78004811b02d400285890b1a307c9ad92ad1932161c63f823b006e012c0208c8f081a023493b8c910dda320c38380e501421ccc9dc8c4b020a3ecc042821f066e32040d991a281430a0463286fb192616242c692cb07ae2ff4224807f01411bb62c68c8f0dda037c5fe85892596324a376c587045e023464080471932323c2068c7f047600dc3bc86ed0e7e320464c823b0b1249642d991ae8ef349dc648814b25f5023664c8c8f081a30c43bc8bfd01be1ee4046814f02a23214aa78c90811b161c63f822f1902011c64c823b006e01042c4858d0dd641240468c650f524d72046c22f1902012c2c7858d011a19cc0178c4b01fa54fa3dcc5fd0bea19723d4c44907ad1e8e0dc83448ef34d0c22f8c928e0f19dc28186b48b0f161c33b92770d69161e9368317190d123e18f9294825b1a0c34281a70342045205ac005016a123c0964479a3f64a3a210c46f0aaa415a1e9cc0d08f2305a096c58b08de3e0464684730b0d02d60968005084202d42c49259191902d600292ad0b121634002935b0bfa17d405a81611efe197205ac7070e2230f468b85890b1a0f4c60680350e32103430285fd016a125c06c80430b12162c224937724ee26a44d386fb1a1e170c0a886ee8e33162492c8d0c884304b405a8005008217f430285f50cee0f6c21085871bde4ab424b927710421ad432e91fb0fb1))) (q (q (ReplayFast.packedGroup 6 0x6c1fa8a9f03be231447c88fb08520f1430990811096078ca1d87c71e0641e444141e384ae0974a32889883bf028c03c812f036607062ae8553119906ce00d83f5007601042a48903126a24ac1e281b312222a7c46b83dd1ade075c04d883c8367152c48f412f873a006c2a491ef0c7e3b9c11493ab091a03347fa812d8cb20b2a08fc2ed0d2e185c87a41138d360bd4a1e40ff878a3c0a05dc69b05ea535a051c5490096014405180bb11b63d1c1ce80b4817701442a480a3009e0e747cc89050aa2248a05bc04f009a1a1c1a240b5809e012c306860105a9028e0288ee7009e012c0268549014602d41ce82cb039e256c16b81d30176234446385591196061c05b88928177074c2ae855b11fa23cc0c3889b016f0e3c3b940b580a2013c02685490a021a1c1ce834481470144027804b0a9219049d192bc8023165400883c880b7016c30f805b0e9a187405180bb1c1a011c6f680b700b618747b58deb016a350c2258847117209dc2ca8df10c9a384a05dc0471bda02dc02d861d1ed637ac05a8d430e9a104c329864b2a5237c47098e0704ee165442840b78c42016a05ac05b0c42010c9948d808147381c049c4112a51016e0218d8100b603a46f380eb1be2011c6f6809306660e946fa40938086360402d80e91bce03ac6f883a31c09016e3a680431b0231840238ded0126028424280a30b6a317c24882c50cba010c6c080471bda016c89240a38e9a011c6f6809318c2010c6c080a118be0b140f68491090a08ac12282490cb902860678027004a023c0488f6d27e20fca049c0431b02011c6f6874d18c2317c16382bf05920b1430790bd0cba47bc23e407b82fe0c148bf405b850a380202cc2bf058a1bcc2db90ca80af260c4c7869900b6261402b89811322262440d88190cf219dc31c9017043a1a7c02c83010a92024c4c3405b9312016c282898280b7264435089890aa6015c4c086390d3201644c789831316087425d94ef09c616e202bc057130a264434c898f1306262c7bd94ee80af26244c885550d1619dc33a805700b6087434c898f1306262c813910f29de25fc4c38801087218dc2e685b90c3e1b943078ef70aea127c32e8467242e018e143911680b726244c8855500b3264434c898f1306262c8068f9b29dd015e2818989132215543458699131e260c4c5910f29c6261a02ac6132445014e2a38f8b0a85004e01e8013189601640688001078218142fa805518ae036460e93432652118c0f0816100a5015602c83a718b6004e06880310025014e030868500761a0c053854329763eca009c059007a1a0c34285890b1e01ec632810300aa00f403d8c650206018c01e8c6500b200ec06885890b1e016c60f80d70106320c8d0865918fe014c0098051042a104c08f807680a7163c02d858b0fb6071a009c001007a32341d78c9900a6015c01c8c810b66078c00986db0f061ce41f080b7042d01ee01e8059014201ec64740a1807a03640728c1f0226320a03dd3a11925018e01e805900460aa46494055991e03640728c1f1906016c99491a1022a09d4031803d18fe08bc6408055060e468c902872e80c74a046cf405b8076163c2c680ba80b3016406e80a100b601dc10a80a31992313c06e8ccd09be00041d780d3184600f464186830d0a19dc05a828118d2040c0d7806300f6334a05ac0dd01a6308c01e8c8300020f0461b82d1135e064c0d08c688147196c02d40778d0601dc27e40a180b2028406f803d191e03749288cca81430344854805901ba00f432d8c8280b7016406e80d301be00f46478c29016a332a02cc05b181a00f45fe805909da06bc5fa80d9181e085403bc4132539016602d8c0d007a2ff4341858b0b1a01dc27d8059082a0fcc0508bf501ae494460140a180a200f45fe858f0b1a04b406480cd005e01a405040778bfa1814342867d0b16163433b821507f2432424c8ff500ee02867e792d880b72fe434183db00b22fdc07f805b0a921404270854900020ebc1ed803d17fa1a0c342867700c60f4c5fa81a100f7521c210802080b700f45fe8c1700b606bc5fa405b807a2ff406880d901ae303c60181e10cb219dc0b381690d69016601e8bfd02c203440f0403d80b2000406d80d500b602849678bf50cb208bc60c8c01014630341d785ad007a2fe40d98bfb020601ec09783e309364a8a097c0a3181a135426f8c11083e483a03dc0a101b600f45fc8059259e03545fa805b045e300432c8c19014630342d6807b00020ebc02580d117ee04bc26f8c11083e047a0d9c001014630341d7828103762fdc60b84e1025f4d8c3f0403d81b6028402d92cf0cb2306406a8bf5045e30040518c0d0b5a01ec0258673007901ee00085890b1600fc03d8924807b028406d803d180d01ee2ca8bfe807b01ec01e83810142036c02d80d517ea08bc60092cf0cb230640518c0d0b5a00046448bff0b2a06fc30386850b12162c604837d043a031c2cb8a8c80f7036c0508bfb00b603545fa822f18024b3c32c8c19014630342d6804b000216242c58c0719122ffc2ca807b124a4b8203dc0a101b6016c06a8bf5045e30045ff81e300024b3c32c8c1917ee04040c780a3181a16b41d7805300b200e403d80130dbe1e0c38e81c107c20f8c0be8557182d028602d80e3014211e45218cee80c7015402c8062823f40c46cf40a3890a) (ReplayFast.packedGroup 6 0x354c72d844b1ca9123674a8e59074a3aaa23ecf07244a3c8a23cd0d3205e1f92239c2df26510c9e34d832688db005457f405d80660172227c03301a61b82208c0cd0c8241ca201c5552a090fee354811087c705948fa43e1976a07d434a861505da09741f0916929f21f1c3e78f430e8e0d9c13f819313750f865da8615177223b48a0812184ba0bb40fa86950c2a1ffc3fe87f720d21d143a88f431e0609eca60827f1cc60c3c1b38409047a064c0a7812087bf0054340901f1ff50f5e013802b03190f4e34d837f06450ebe0a581491d5904c60a58130819709b4065809686171d9c80c8fcb1006148c16dc5e30d910b361cb863b04d60b32035c61d0baa4eda034c33f0fb60d02033c68f20c24fba032d48b0e8a1ffc8ba40418e8a1ffc3644015a0f2005200dc60d08cd005600a801b111900ee25f85228037005449d80410b46005400d806700ca00ec034806b0d22008443d903511d6184418588bf0c3e527c46b915b123e0b6c3fb90dd10ba3d0c4889323087222b47ac864508cd0c2e00a806900ce019403580410b4640d4308801b10f60084348830b10ba1b143ff87f70f123d0c991891f115a54ec9c988d71e9e244216dc69105b50b069b08f08848b06540c78d44841f1a548a8403f85da475a00ac03f002a41f201fc03f041e0e443198015048a1a7c49882c1212e4f4c10987410e9241b2122c20f007e0054a69880d0e8a4f4c160403f841e18cc00a88590c4224641c8803f20f2222c17687e323ae4064350869f102223fc4988ff1202e1554469403f841e0e4400a803b007e22a413282a310720b5c0ec83ab0ede3bc4a5e86a1075d083e00d801510f102ee1c9824480331a841eb4015a0f200641ef83d30c6602ec00a86170d8a48d43fb86a111ba030410743df8d2221fa1e9c0190036219a05dc01907bd005600c8015017622c442483d307bf006c1c8886687a701041e986110b46238a1e9c87f0d220f7c87e83d287bf00ec020949f00361a7c43388c311ca4cc47e3858b0c6e22549eb88de868b18dc2dc40bb802a006401f8041068a382442480bb06fe0f7c30888e287bf006c43388e3201e2252122c25f2b19005600c80150d3622c412288e30d1a006c43382d907223e1c3918895068e0bdcab340158c32006400d886710fe18cc12c869107221d7c91a88950d42005446e43d78aa61b3a1e9c01b00760104a5e8fa510c618c4a4f88648033006483c915b0fee3d0c778868f0036385c7ed820f10c2217c43b91bf05da17b4434901710ca1554438420f9de2006c70b8fdb0c66534c7f886a1041e097c368420f9146226480b88910aaa227a00cc01b007601042d1907922b61fdc7f98ef1041e21d442f801910ca18e4a4f8863078a0c2c00088430c423d647a7842710da3be42a788708033006c7d6801910d1083e83c820f29a600543508882841f18cc02085a3002a0e44a698ff10cd21a8410788f9116618441e290fb104d0f4634f94d287930e4c3f143458c3e1884422430b878a0d1200dd0790035091601f80410c4616a20efc6110d1e509200dc24500360c2a097d0331fe1006e12281df21321fdc7789081025e019c032806900d6006c845900d10a90ebe47f80c111510c2e8408858848b077c122830b1072422c034806700ca01ac00d812f1e221fdc778900d10650c2e0fa82751b720c2a155c26b072e11b2122c88b03be0c2c34990db0fee3bc4097806700ca01a4035801b2116403444441df8082077c2d1888683bf09140ef82aa848b091416043818a9e55f4a8e42459e221fdc778812f00ce0194020806900d6168c00d908b04890d1678890631e050c2e83c806900ce0194035801b025e21fc473908110923c443ff87f720d23bc480688e50b9647bc22788e28597084c84b42c985ae3e8a160c0410b46249a15fc0450e1d0aae840884e855310ac8764281808a435a128c26b2a3d09168068924846b15543189108842f160482641e38c2e43920ebd2610a3d07066da946b1c3106ce0ba92aa825f41e402080692102075c2d183891e4104b68568e60814734ec6d981911b51006e0518079025e23ac0d9812f014601e40e0801b11be156446e401b819a0e7400d854928922a7c1fa91ef045204b20e0c1b3019a0e742a4814103c2073a0d9c12f014601e40e091e90a92028c03c801b073a085c0a081b31f1a078c1f94217838204bc05180791186157446e41c1825e028c4758078825f0e740518079003615240978141042e06cc0f183f31f1a070446b891f0a9a24420e0c1c1120e1554464422d8d26434210bc12f014601e42a480cd073a050494181ce83c747bc11486b3068507062a7855b119906ce0a084fb21561a1ca22412f814601e401d8041025e06cc0f1822d293e085c01d8041293e0702116c8bf0aa622d210bc8d70aa2247a0f1c39d003622cc47c81e323de08a49d585bf279e033483c825704c20b2c441884b05ae53ec8b441e3803615240f184352a69078e0f18902841f240c01d8041293e078e462855511e906ce09780a300f2078c0d988b283c7028c03c812f0a92078c2ae85cb003600fc02086990b5217e43119535115d078e45f81b38c4606ca097c0a300f204bc0efc0410b4506ce34c83d0825f028c03c812f0366077c0f185530ab2241a0f1c8f10a9e23d20efc549014601e409781b30d72)) (q (ReplayFast.packedGroup 6 0x19fc27d9251125717fc2fb89298d5a19720adc67f02b605a427d49278d7e150c68e49258bea1814233491f81be1b8437786ff0df64d24250809e923308dc732491182be210a483c1b709f1028e6a380a280130abc00447b19e9642a2336c54f1379198e1a2821c8cc3186412c86b7085a18d433085f10f621ffc804866321b519863368661247911e64af896112ae25644ae847912c5240e0c69571005d23fe12e86192b060d8247ec69722f923ee34d858b23cd11b60b380f708d9189613085890c4a183a1efc68507bd23e68a78f8923091d7e12e875e86271a6c18948f58c32563a105c1e9041523c6081840b0261125e30285fd092d23b6079841926a123ae0ec90e889470bb434884a28e0740943fb870291cf0e3c891475585da04743aa956c91cb07d485c907f2299238e320955691bf14ac0e348c391ae230c51348dd937e15644e448db94ee156453f48d791ae153c2a98a1c91af28ac2a58a2491a72c642a58b2091a335d471b81931bb52336026804f068507464ad81d1039603a403c48cb8f7a15e2464c54f10a2202480648c58d263cc4a0948c38ab2287a45fc5f90be6012c028849c917322e42a78553159122e656a8559159522d656f8ad90a962b4a459c6930d2e2b82458c5590ab626823e5cd691b9e0654727420f841e1f2c78148af8b2a1992451c2771ac90f865638a1b07c22c3a2afd0590abd21d60ba88748abf157c82a8bd6836704740d948519e1a3f0c0ba93c50a3e17bc428489f8bc6198c28e48998c72495a44ac80f0dca3ce2332c66514690c267338e9d06123722332c89513fa19945164895946e2254514946713da0e4444c4895945a225432f8663129a28dc2a7889f204a28843de898d0a0a285a44aca3505fa225444cca17129a28dc51681d92246226244aca37072203044f68a21298e55bc5144853a3e23dac4464665946e0e3c4298a210cca28dc44a8fdb114628a4519855510ee2832456cf6b22ad22a617c820c86cb097c1c9836491473fbc7ed8a0d202e28ca429c85310121b8c8ad8a1690a7154c3508853201a3eb4ab48a33141a0b544f6489f8a9e22544048fc31e1a03044fe838f02ea50dc9e248958b320e3c44a48998182288244ac0c113f9211622188448ff315ec3fc86c89127159c40b4891a43e1ec2446c2f506a60c9a445c4bd08560f148a68b1d0f821f342b6878b08991f061e290b32299094e3cc87c0849f093c12983269113185c90d90d28e4f54d41ce860d0e4e088c9e748878b7e16ca441c62b10b121fe16a821c842f0bb410b45b18b7e084c2d842d584520b52240c4810ad50c5e18b820a90f703cc1458879a6664dca200c045265e100486a4131829614448208130860b0dec9058685060a206243bc4c10ac63f4a0bec10302f921d61f4854f21fd21c61f4854f299521b6ac5811d289d1c0e36486c70bbe197c3ef45998a9e0fa43698ff11f9645ca05cc2410b31023631293b680170bd41914009846247fc38180b90012002c046486982ca4d3a16ac63d0b7a0fac066839d05aa09b413487e5005e04f4a224867872646221f4c3e9101e20042a78f0a8daf104c242939887d3153c4078fef07d2153c40786d7172e422c43343e990d221b4407854f10e217348bc83e890e321b42a7880f21621b4a436c54f101e1b5c80b8933152221a62a7880f22c91f460ba87d090cf299c7f846d78c561b5a425c17520b9090e12194568617510480c830b1006212a2e8c4b1253502be99980ae844308842e8907087df18f4a2d8fd907de050411391270e921402432c61700823c223b5c69503ea28f43b58e63074653543a748638c3a175432e48618d76550242fc437077d21760198037007200d46de8d3708be36ea42cc38f1f4a19964048f0d0dc61b1c3328ee88fa71fcc3e98fac90ab1c840ec819c90a319c41b3484f861e425413f484b8cc61b1a272c6112132418c01b80390d1a166a00ac01509c90c3600a830c909300547054847802a56a2422c01528f5210e00a9370907b0054ad547ed802a1fb241cc01527b520ce00a910286e700541b94827802a552a40cc0152295205e00a8816900f00547de47e5802a477a3edc0151e891f6600a8ff88f8b0054a4847b9802a3c623d4c01527351e8e00a93948f0b005491b4783802a494a3c0c01521191dce00a91ce8e9b00548d34749802a430a39fc0151dc91cf600a90c68e7300547db472f802a427a395c0151dd51c9e00a8fdc8e4b00547dc4723802a3eca38cc015100d00be00a802e80f3005403c44f58c6613d238bca5d05b22812388c36d07091c3e00a8681060a0c0c132914a8e0b005452a46f38bca17aca8b86c48db7005420f901a8d97152c92046b98d264e4a02cc22f00b1004611d801083671a540d944f189e2000227ac6a109e91ace35d945c8d571a3c896468b8d1e43722dcc6390b7119ce33f83e28ca71a4473144d38d26134a326c6132a051106309922087a7184ca04439785ee0f4a065c441019509461cb82508c97159c54f46238b1a55e22f6c4c32a1d175e34d911c86471a6c191405b808a016a2e2c6930e5516e621a948e8b6f187ca7b45b38d363bea194c69b065116b634a92aa8b531a449e345978c3a3e7a2c3d4511d19148e01c90ea8a1f153c77e44e38dc63c3417691410bca0d82251c6a10bad126e34b91908923) (q (ReplayFast.packedGroup 6 0xd7c430879a967b187c61b8b9115fa456c1c787f71de23f6c61d8b8e96732cf480b8b39078a2e1259ecb5d078a2f6243fc89715f6405c10e869f29a61c1452746678a7e0e0428b8515163e2e24486838f202e15a45ef8fdb101e1b9433385f90c3a18842e883d90706211c06d869b0c9e22fa333c639121a140c356865d0d62127c258857d00f2199c046806a8ccf2d7c1ec8bdb078a3a441d28ea88703140c2a7838122b644043b19129202a1fdc34f880903a63fcc2cc914f07160e3c523816f2a1a21fc57243818a9e12f428a85030cce0e3c1c083e9167a1b942b48c3d8af23a643588bf7874a3aba333c6671602168c2b48bf698770d1431b85cd0442210c25a865c986f1ab460d4c35986a2f5458d868f071e2164363866b0d3e1fdc5e98f43211654c453f4c358ab6424c3f5957d164d30366198c0d0c6e5492619c55529363cfcabe869f043922fe2b48639125619749d493b10bf222fc1c180c909261ea42754bf1897a2fc45b5869308560f1430990f09837187ca6147aba9361eac7e5915d16d5081e5f08bdd16c2306c8ad408d811a081a617c38d2a611ace84c86110d661ffa616c93f125e2454308868a98532c8459a915f29352fde0a08bf68fd73f1436387f71fe63bc43f54c258c5655ca611c38b02824842610d1211fdd1fb62b295a50fd9307e428838f18391da62b28769030e306260ec8090b31302625e887490cf3c3c4334b2598122a22090c7ff024255fa333cb1f0a9e2c9230dc6310c36097490c91672032199c8674b25964a2c7a60dcfab2a7530461c8838d132111a660884689833044c1c24c11886e50ca2f9c6010be60b0e2a1846885730ae4161860e83a305040e84c0f9816151a606c54d2475302e916854298132fb45938add24fa2fa2602c7e5067d1c3e342870e909306b4424414d829a30123f6c5650fd9060e0bf81828ba318e42e8444f8086113a499c3911fd50b1e04782c68bdb03bc49944ed89da2fca2ecc6392a790c5e1268316811b176404640db887a17b202ec0db00b9301606d94548cdb31143368c949803064460948b9a66622e25ffd329051a11fa5fed28507c52fee364868f29d12fe607481e0840f081c1c14bf7a2164d4c28044ef838e13bc0e64bf5837a48425f9c6050bfa12621b7c6c106de0c343444bef97de2fcc4d6854f13452fce2a6855513a12fbe4ec89a50ab627222d3d18b03da4de20bec08302f9120e539855314d50c0e92c84830606169a45cc8b90019235e46188d714610b1e1638f5c948f0e441c78a468eff0a6c3bf806f041922c65f788b1134615744de4bef938e27442ab89ac977b2ef48e08d9117cd2c562c6858b0c0a17f458a48dd96ce2d6c2ac8b508cdb063c63c43c78cda27641e389c68cdb23741e3866c972f3734726818f1c592df671b8ddb031e397a5bdcd751c6e064472f4b69a74a506a597c14d1b8d2bfe0ca8d70840b305464a819518890236102808c8e6300940f68730820f041c0c64933a55248222cfc387070a0a6c19340e181c224ca181c20b0b3e183a0b5c16b0a31060e0c18303005d2b86853851894ab0edc26548b98c4e0a343074245848a36ba070c0e1117124d60c98d66926324d449840d781ae29524c5c98b1c99048e09381090245267e14a94068383267c0e04ac39c66375c0c78e5a86f30de41c34a9f9bae35c40c98e32948738f45218dc095230e947444a8d870e506a52ac1490011290e0ca8d58803717ec00d4a3da4ee28da230c461004e10ec89540978876025a4c5cd67032238b207cc0f91ca109164c58245032234e251bc5f50c0a118a51ac5f50c0a11aa454cf6911520c82519c04d030a1f92516c52b0a8928a61318838822b1a1434181149443098c38c4a1787423a8a409c813190d28369698c8693fb1ea47b448af808a22ba4f6c41b076e07e24dcc3a31d4d269e14b908886270c4c0f5499fa14a36ac0c88d3c931709146d340f99ad606546e840a581f22ff40528bf7031e2fea276c4ed092d24f64c58e489277029c05493848247048c1bb8384854f17d430382a685330a1c14c860e925b17d430382a4920f4e140564145927605121fbc41507ed0a76144829c842307a410843bfa14e0efa188c14d125907ae92d81eb134d037618880dc915f01244574145828a36840a48db08623038449e40dd927a039406e8d50843f0c4410f86648e47241c11c82411ce1045608a8722808f0114023498b93163a821fac495087a0fd249ac0e1126924c649889349277053449d493181ca24c24abc99f12ad269e2c78688933f10142068e9293170e9474243cb806e165420483ca808f011c0218d7a920f399411d8eb089fb241c27e43bf87ee0efa0a2c14f029a05146f049579d2e1024747494d82061d5a49ec93d01b6038c6ad493d9a9a037c71f49339266360c0698d4c9277054c0a38da29273012c0738078926b46e48da8d8e9267036c06a8d328c7f18fca2d493181ae361a457c0431af909de13b88ae9173035c06e8d308ef7187caa6470b8d323cb20b4c6bf02d222e42a18c94878f154c2a589d0800f0534901892d0e16001c3bd83c691731afc49a86bf0a8624c245ac8b9116924c62b88d1c924f1a0419f41699262249c35f86090bfe24e42b6855f127605a4499493b8d7e150c69249398d7e24d62a18d2c9267568428c49318282) (ReplayFast.packedGroup 6 0x15ac2378e4d1fce4f840dd81bd1ace366c75b814d142e4b446e6444f9d9e157c46e86391d9e235c2af808b287e0f1a057c271040e1b047658e4d02aa15cc2b78ec71d9e196c32a86450c9e15ac24383051d123b44057846f1b3608fc2078d6726921bfc22740af81e602ba182c6c104ca18843878305037a447a138c2070fde09c476747ef8d8215242af94c527c51ece7e2924884e3187c360856b0c724e5ca508fd704e216e473987ef0b9a306a3b0c1f100d51206a0b81bd2231081e1038ecb1c9a15cc2b78ec71d9e196c2b58481090e3a242378ec11b360e8c75b81bd038638b48e58dfe86171734a3642079d9639340aa8207178e2c9c5ea8bed0d4212fc2ac838f247e3b3c75b87b3228607146cd80d528a646da103c20716262ca458d88c50d424404584420791aa393467a869b040e2f5c4ec81751c5a0c2c545863b28da1924a1542078ec22eec350946d10b217341034761871e3adc3b083c711d11d861c78175061623bc3b048d591aa2c4c5948b27153a2c6c46286a1097e443246ace4d216a23545e38bd517da0e3c8a189d691ab23544858bc915be12fc17686910d8e1ff43fb94231e862fac991908b1515242e46a838f1d6e242c3b0817511d1242e45a85a911df0e7446d48e99d6e3b3c3b081c3038a37fc98e8d9a91c3353c3fb48d595aa2eec2518bd6918b1bc4594484b89462afa291c64510950f2e3108fde816300041e58523194d022e99480b1277a022c24c48bfa13a4e2c5be48bb98f232540c88c14913f374c71781931ad9225e1c88ef329a521fe5b3809b146120ce4198db71aaa064c70d4833906636b40c88d3e906706540c78d4a8b0f161c4198e4490fb1914a024871817629ba437d4a715b9218611e89189097193c30740938126528c7c048338b0e26e474047ab8c5618c45328ee7171d1da636988091e1a1b8c3b1876909c623fc4f8476995ba486451747639e662c9a36acbed08ee2f9a211c423083e1972333c6390939197e000840907fa345a1c0c6050f023eba00ec01d0c0a163c2c68381003a1ac481f801d0a861ac435685170a2a1f142fe85f50cbe19749ce9270870315941c085652b4a20ca00ec769003904bea3a87630bd2019e4048ff0803b030409780670a2e14542a1865f003a007c417818d0156049492881c08b8b40649c643d18096014424a4383844e00ba171c5d7071104be060806705ae145c28a86670b8a0f4436a853f070604bc170c2e105c601e236ac89711c20b6c474412f825e1b5416d8a1311ea29b236acb0713ee292c3dd83911f361662097cba91432308c5868a710a9e18cc36a812f101a0d1c3a582f520da084c82243d18a2a145c03386670b8a0e1c17282df05ce14fc4218897068a0e3c3d5915b05b61fdc437890b1de20f423d5c90d10e230cc45d889d11a91e6e80b821c8ccf1594ad2865e8b8b019c28b85150b8a23bc32fc53f070d171603385170a2a17141c382df245614fc497889710fa245449f88410d260e3412f884a8b8b0e0c16f853f112e21f449f888f0aef0e342d4453f85ca0b9c03c43d98c2e12843fc43818982544a1afc3c517c9081e3158bd280cf030403341df8d92227c36340db8d222afa061c6a706dd023631d80c322a5019e0338c19011a0e141c3922b01b62eb44d98b0917622e8c0ba93de81b7036c0ef820705b623845b78c370e0a2d0c536861701750b6ea88838f0a9e1664abe88090a3a1b8c16d4207960e2bdc2a79017186e08745738fa72019077e2818b0d17522dcc1c7854f0ad230dc1f4853f0dca30f206dc5550c62036c3f58b07071e04b642c8fef0cbe19ac8ac880881b715542818b0d17520e3cabe83e920121b9433486711e0215d48eb8b4b093e29c430f863b125102365878bb911de2ecc5d58385070e26ec9158175176a0c2c84c8a730fee3fccaa2870516e9019e60c85170a2a140c85a8385070e150c9158067040e036c096808d17aa2e0c58d8bd1202e0e3c70a8bd2825b140c1c086670d1e456c3fe87f70f323bc443f838f2a223f6c59c84ce81b70e141c3922b00ce081c1ec869b0a86140c09680db0d5a22fc24f939d06be2fb44ec8bd717ce2d9c0ef915a86bf0d7c4e88b6117ba0764a6f435f97e2456c40086e50afa07644ef86b91339081e28b8503186e04b459e820717122bec5c28f3d071e298c70a908b170d081e2a782070ec6405440481d90b320e3c4c042079356308c6048b00825b2e545c58b03173226b484c87f7184650e2033c385070e48ac31085170a2a140c0968067040e27645948bd717ce2d9c0ba88c4840f1eac103412d8c6230d42aa812d06be456c3fb88011de21b947f78579071e07644c3435f8aaa273c61181d9184104b661985cd1819019e1c28387245604b45f689d916522f5c5f38175085a1844033412d870a0e1c91586210a86140c6148c2d06be2f844e88bdd03b2456c40086e50af215f424f847108d247dc054829b1cae211c92c812c86bf1534a4d87b51f963fcc39088010f7a0d7c8ad89e486bf07640ba85770332127c04c8468811b12f4046868f22b61ff43fb87991de2133c1e085a306be0e3c7ed85c5202e2d8a2e2cb3b078a2e321afcb2315d902365b28b2712362e4431c901717d2160c315869f06be2f94035861d0baa023432e84b100f10d7e25e8693078a184c46285c5099e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fc0298547098e30dc3b59345134a2ce4246417d8d7e401c353836d07c603747a587b107ee1afc80386a706da0f8c35686b101ba1ec402985470d0e30dc30f84a91066116c32e863b258207341cc859f02f912a606e8053098e151c61b9345068a14b434386bf200e1a9c1b683e30d5a1ac43d884a9014614d432285230f060e141c3829d064d14d630f86871e961974233863b083649d428c815f0392033c01294f28953151c61b93870d6e187c06e80530d0e12e43d8845b08be19742d186290c764b040e6838b0732167c4dc8f69150e0d8436387fd0fee1fa4778866b05da3e9456f417d82fa393a1fbc1c1094214e21b6c68315d90a8640b837328c90756350959881bb1ec406e88a30a864cfc7a586b10d4e075461b855f040b3a645fb8e5e83ab150c8f08b3b040a506c2af858724e218e41b681d50c4250aa06ec16f030e03744ec89bf136607ae4c480f993ae0e3c38d877481bb245c99f92011e96401c3d88b3d01ba10e430f86bf267e03e49ec8839117e098c0ff852324ea118a07cc1850302061c35f852f142e07ac3e540dd8f62401c7a5933f167a10e448b86b10d5a1a9c06e88390a6a1a1ca0a81e703da27b443e8f5281bb1a9c35686b10f62401c7a5933f167a30dc0c389b9270e10e448b818503021afc0b792010a5e554450b82eb03d603e4521892f047e0374291825706ce4064401915b168a1b2206ec4390c3e11247a58915127a03742338fe3081a106c87b80cf095214643c8814302be22bc37741eb8d4e1ab430f8c3727164e8422f89150cba168c150863703d607f41fb4a17830e1afc50b4b3d830e151c8f0883928360e1c1c2862104c6524a59dc54123c242721b2cf0f06c92bee9008afa96730d141ee89d489630e94672408b8a8a18e40e0934301160fd431084b10cda502a38dc4a327be1c6a514d3e11d9e28a46b349178042245c3c04b23853622321fbc3f712052bee7a5851910864ed24dccb1313722ca2543cbaf17d63cf454347e98b061fa4a11869f17912bb63428781290d2b066ce8ea51c023a2c06b8e7c9453237404d88d6942f121c1c249f78abe3b3a24cc609093126e62ae8afc91df38a46e481931ac51806744839f1d4517e66af8dc503263892250c6bf0bf2180421c940a82fb3a941d28e8a81a7034c169408381060364477817d09424c92492c00107822492497c035006634ea24ac6670b9a43221fac3f5092a4ec2494c5f90c0219721fac63909324ec42e683f4812f09b404b420ba4aa082a48dc5cd02d9246622d816908a924562fd86030cb92436562850515a1242e35f85290ace4c6430748ef81a605f492591b691d31afc294856727764b0246dc6bf087e28841e5476b8ed62762462c8db1515228e4eb89d9137e21c64e4921d1365041e0438106892b105c24a47e7973a2ecc2ac8ba28ed726fc2ae89a485530aa45b2472b83fa002a383ce6911463a1a37cc29926511a763bd8707183519d621692468c9f19d435a45d18c82189224ec6a50d11082e10582ce890f1a6c8f343a3977214145e743618d1e1a343488ac0815f33cc057435fa3b2021c97f4303871e450a10bc35322ae07ee7b59046825b056409641dd9bca395c26f8e5c836b0bb43f3414d8d7a085a096c2f506a653f48ab40af815e121c0ee80af0d7e053409689fb16262ca459386a10f761fdcace8ef114a23eb457e843f0ace3fd43958838825b07740a68e4d015e1afc0968bc9146206d45c983a321ee3af42d18be717661dac1e28adf16ce51b417a84390c9d06d64ec843f0ace536c2e894f1271621fc6b3412d9d9639340aa86bf071e0d7c0968ecf03f606d471685390bf2180421c94892932262c95786f9134a18648ed41b5871e3adc0da88711bfe168c26e90f7143e1eac41b41fb907200a40128ecf27b20e3c75b86bf087e18e499094db29e219e40dc887124ae127403585d50b461a740fd830286bf0e3c75b8ecb178e0d7c2b394db1d9e06d426e8dfe86bf2f1c1b08b90829b0774057884b029a2c4c5948b2715fa3eb440486e322b62c220a6c0af109618840ee835f029a2f245c983a321ee3af42d18be721321fdc7a18bb3078a2d9c21c8f551eb62a2c814934b28810e8e760834520b505367658e4d02aa1afc0968ecf107200a40ff88710a6e14e434384392806053475e8129074613346e64871871e3adc0b781b527be37fc26e8bc283ff07fc035412d871e3adc2a481c3038a53846ff8d9b01aa0b4c318812c86bf3b2c5e38bed215e0e3c7678eb7038606f46ff835f09be10e47928ec11eb640a2425c6bf087e159c51483ca86bf2f1c5b28bb109be3b0487b8ebd0b460d7a41bc61923a91dd6809894a86c328bc12e838f0d7e18c4ac0911315ba20344048f0d28f20d84a0c82eb16ca10e4327946c8e3725d42e3d22b13a513965a288708747212c5ce41dd918a02bc28d8ecb1c9a15cc0ec81dd1d8e196c32a8e891da20e8c11f840f1d6e070c0e281bd1bfe366c716817d0e361dd49dc85c709ca20da46ac35b06b21bfa462cecb1c9a15bc76747ef9d9639342b98ec684e31fbc138856f0ae23b623f7ce5d1cbe15b472d472b84d2148a37fc4b5096601e2327c6af0c8619242ea83230c1e07a4abd4487830e1caa227c263005d09c676d85731db9081e35f9002829b07f4a4e40af840e09c40578fbb089e) (ReplayFast.packedGroup 6 0x2a1a0dac08d001a0e2c2f3839d09ca173479e946d036907ae5bc87eb1775073684c86c50c321992046c1cd001a07ac90891f128da013409b85d5108e195c0468387115907ae0e6908b022a0e3c06181eb0bca177c4028b4483d704ec91a82ed0c562b6a0e6c1eb001a073490891f128da246c0f3824582b222320e6ca8709ca160c0e641eb801a1734a59946d0bce13940e6cf3d036b29dc3508f3d01b60bb4520410b953a047458440db8d6e1a3c25d913522b5030e34780da8167014c29b40a3870a028a056d3df13a5029e40c82230821006e34b81b4801b003400d850313ae26cc4df89d9243a07342b389c8801b00345e489230186006c3d8850317da3d2c9008bb30d1e12ec05380ad146246143fe879909a2045c0e08b9701660e1c41382e915160b649ff40ad8a06029c5d98bed021612ec34780ad0ffa1e642688117023a07045cb8b2315bd029e5d984bb17da1a3c2a186bf0a4e029c86d8a31015a042ea088b28815b1a3c86d8a3121322f9c035922b03e21d5456f40a7897600843fe879909a204742438ade801b029c36080c30f6202b47a5920103d600340e081651ee24e7c092807b13160ba419e940f07c6042c1d28c92801b029c056800c83d7006c3d885430a8e14a4293861f001a07ac9008f4b10d24e7c233400d9e963fa400641eb8146029417140ad814e030ca0840a7814e030c3d88543015a0e1c5cb8cf519e60f8a056c01b014e15ac2a180c30f6202b20afc779192502b631086b10d4e0ae40568c37294210d4148829503d60c82056cf4b02be2e5c056898a82bf0ae480386210c72057c0b281c10b3e033c14686810d0a09120afc5190846057c4cf812511763de415dcc93180231da122c2fb1031029e7a580c30f62029c12242b9a3360e145cb4245a0161afc35883e303822e5c250950b0b3d029e2a3801b0a5248047a5856701861ec435880a7070e091415c886908be028a15cc61f0b4622a40b2939f017a119a122c3871e96006c2a487b12336028c0068027268a0d1408a87690f561b3c40486e3071e1d8a08ac6a10d3e2f12053c01b0a4e1afc06187b10572029c93b8486814f151c30f85270a5248047a586bf014e119c9cf8244814f1ac42a392011e96401c35f80a702b22ff2053c0a70d62149c08a891110be27f43d4859e8573151c9008f4b200e006c2b380c30a921ec48cd83850146117c2d18115038624449e8834514ca2c941b082b90d8d0456053845f0d4e149c29485670d7e045434488e9038e0ce43f29097077d0ae63fb8ef11fe24034a55821c848b029424341eba4023d2c434939f08c506ee1c988670fc5042e3569201048a05644348165024a0f8c4ab810b262231a46418c03197e332c96e8c4e815b02b40b292cc832b2eec350848c811720243d686e3011503e63ef8ad48187030c4ec89bf01f226240c3819481f3030c4ec89bf02de03e44d940c3803606dc0de816f0a92401c0f5856b03762ecc5eb914f0f5e1ed43a887212032148c59480c3146223e45f641bb8f62006c0de90071e9607ac2b5933f036e06ec061938b26be13a4a0d40c3861a05fc31c8621060a3d649f480c28377006c0f5816f0a9206ec17c83648377006c0de81eb037605bc2a4902d05720aea291d21115be12de176886d21c507ae99f8f4b200e006c0db81bd02de15243d886bf0a56159c0c385330f02148c0f58b29295612dc75b4523a7763b8c54641eb83d607565848b271626075452841eba9c20e3c5e38b9103d62a2225bd211070912a643f93e11acd12365ad8a2714fe55a4a6c948a87ef1a843ef8d4f0bbe1fdc364436593f62c6c5938b130fae3e243dd42f9a9c20e3c5e38bd5145e54843e842bb96362c4ca808a50857353845e38bd51e6e2a220f5c3652225022e84c8bd08037022c4ec89bf003606564e489b3243a275a0afc5410382267c5cb40dd992e311c0ca8c168117006c04587b10a0603747a5854303d61f9c2af8f7d2a0e057ca5081c111ba045c30b8bfa82bf480415c815f02ca072c0e48b97052a467a15cd2011e96210c57d85d9268507ae5bd8ecf16fa0a540b280bc81bb006c04587b10a06150c99f80dd0fce157c7be95070d1e456c3fe8799099e0f042d1877b177a0f1446e40dda13a554c767401b81ba006c4d990070116140c0e694771fc2151c26484c7087e1afc35686a70cb6191c328836d2b422264249860f011e169c01741cd937e2764350876b134a3eb440587a11f1e0f6c59c40dd803626cc4df89d902de061c0f5401b9e96401c04587b10036037429b900b0ce60fda06ec54700a61a0c339864701b905f60e683350391037621c86bf1ea61e0c06e8387222e028a06ec2850532028a00dd33f122e061c7a590070d7e022c3d886b10c8e006c41c80cf28362da42508298819f0e141c382f903fa0c9a00dc08b0ca2191c32d86a70d624cfc48b8185030e05bc9008f4b0d7e1ec429885472aa2037430782eb05d20a1c4d3828300361f2c03583210836496428c83450926057c59280cf1372073c1b0838b21e503760c281870d7e14bc298955105720aec0e7815f15c228ca045c7b101ba05f44518543091a157c61b808a891b2df46968d2b07c5022e2a186b124023d2c2af927101164e7c49583e287ef402c1fb417d81ba3d2c3d886b10d5a05f424694770a7210e425b8928891b)) (q (ReplayFast.packedGroup 6 0xf1c81089c8803700344eb897513b226fc2518988801b00340448bc9003600ec518806505ee02d407c917f1516096416c8bed022a46145d9411597ae2fb430c87ff0fee1d147f9827d2a9202645c98543294103e6044801b001a00ec03280b517ae2fb4518816f05e223e45d940b58042248c36083990f0a121a032c089007600345e4801b15be520ca428bd717da28c430c91410fee3fccaa48b93097e05bc28f854905c500ee0448bed001a00845e4801b00ca2b7ca0b820902de061c5f38bd70c221a3436287f71fe600ecaa48427172618e47d44065801a006c132808928523ec45e48bd7097e2fb413280210d8205bc9cb855f0a3e3f2ca72400d81122d9c5e4801b17da003451880f917ae12fc05a82f7022a45fc0328a8a822b2fb45b3816f281a3f2c4009174816b03e42a28b67071212a405a40f997da28c45b386170d6e061ca8a8b93085202d417b94c715160964a4586350e821d143ee87ff2ae902d65188bed15be0e2486f94010ffe2a2c3a2948a801b0224491801b001a50a42a280b5282e44641bf81a3015d02d60448bc900362d9ca148bd7097e2fb41328adf21be1fdc7f99463281902460ff85a3079a00ba045c69103c502260b98091001a022408a801b05ee1b040ca82b903ee0054135807b0736188c79a917f272e109c21d80b502de022c5e380f917a9022e0f583f717063eb404585d50f7107de0fb822505922f5454484bf04b20e4416c94d3101a202440887451f861b9c1d5851d0bc609f40c882f88593186436482fb0fed0ae60068115223212041049417071605bc0dc86d3214220247e1808b178e2f545f18b9083ef28bc51389eb0c661f7a0cac173012200340448115003615242af94bf214207dc88c81b9282d05ce00d8089030e505c17b94c70122003408a819502e61b3c40486e305920ae4544915b14dd0b26517915b142905ce3188a650ace05ca15cc7f1042607561cc91f0832b15240b9855d044905ce0c384390a7a1a0c0da838b0d8205cc1b58783067a233a0b9cf53272e18a45c88b3116e1024600d80890122003408a82f70a8a07540b9917f02de065415c8bc7143e2eec7fb87ba85730c8416485eb0c5618c41b08d4f07ee1d045b282b917210d865c1825117a50c8651783f7144d0656006801b011202442a281d505ee04540b9917f27c205bc7be855f0842230c46e8fa3019a1eec04d82d70ffe20046b98d350e8a1c7c021865b0cae09e4776819b15fe35dc01b823b239105ce0fb8195044a0bec0b987f70bbe18cc3648a88844b2f1c50f959d14ed07de7be88c32b3a23120ead119282e0dfc1c5839b02de068c05788f7121213d44394091801a045417b8187298e505c048411586160452048c1872a2a089440688090e8a1b8c0ea87bb012107565179175140d03e625f85251f96203c7d6900d27562e3a046c3990369022600d808d0712022407c801500f60e6c79a9243016a1c9207cc089011a006c1b081d5071203e45e38f7d1ffa0be207cc1d50f761fdc7f982f105f62b2c5dd8a770d223ed4499819127d90226046801b06c207541c4800d0a8a03e41cd9401011228a46b381a5013622dc05740f9803602341b081d501f22f1c7be8a890c660b2207cc08d0712006c1b0854519e6075436083210bf6180ca448d6703ee026c46e80f886c30e24914433d830e159c44e880681232d94a458a88811b02440468621003609943608361067a2f1c5448bd50c66518ca7f43618c420994360801500f60e6c31d82df277640b4a9190bb07be1c941bb81e703420a8c229845512521abc2c3433d867a03e45dd8a770f5a556a07cc6a105f61fdc36491370bbe03e219ec55f116a23147ab8691022a464a048c08d003609940488321178e2a245ea86a10c6605ca190c321067a1fda048c62104ca1b0400a839b05be4eec9f3902d2a4602449a183b50546168c195433d9de23fcc19e82fb17762d4453b95690cd2404219ec8b511ba231434891930cd21a847d89565177508965329509044a3e92190d175226e2aaa182c187260e3d3a17dc6a11de21b3c3198a7f097e409217cc2f90fee1eec544950117a90be63508ef11a9e470c36742f18a92157c171c54327c507565178a27143e07544f842c98d421b3c0b9880917aa1b8c3dd42b98592507a154c44508860aa205bc0b70f090aa605a802e844b15241c581b483ab1a44ab741b5830e256c40b41738ab21f7c154408da852006e00d8b2916262284593808d161248748ad8b1b0fee1afc7788fad15fa033421f85670c96512485084af2896151c33c8687098e20e424a90c9044a4de2046c01b03aa2ca200dc00d011a2f1c5f68bb109761a840b9839d21162fa4315838f1f4a203440487d500362b74a3685b123e105ce3508a89072652f4406880920d21f54786886f28da16fc2ea85cd17ca2fa48a18f230fa616bc5ea8b6517220f6c2b385d881b718dc2e793a908264e0a046c6bd001a02345e4891d1242036c1c58bb322b617843ff87f70faa3d0ca1c839d1516510412f8c2f0b5205cc0b882f115be51b42df85d50b9a1b545f38beb078a0f0c308862f0fe61b7421985f081b702345e4800d036a2fac2c186a31766036c17582ed15be4844a36835302b216fc2ea85b317cd06d6046800d2116173454594b328da16a456f408d811a06d408a839d1106) (ReplayFast.packedGroup 6 0x16c0ee93e70a8a0e647d8816f05c60e4453d8a5d011629d20eec26503b215142b58e5f07323ec40d08ed3205a0e4452e826314ea3f24530405b801a019c132807303d6076414c93e70d42094c2a286c107321f147d883cb05c60e445388691220e016c2bc81a5036e122c28181dc85c7394c0d28ed2853300342a2856b00b7076472f826504ea0e6417e8fb1256a3b4c9aa819f0d5e1ac48fe83911aea016c7708edd01a20b9c74c8033047e141c28482dc83d701cc03381eb061a157a0f5c07300ce003418681eb04ca3ec4171816f04c644dc3fb8ff31de23ed453a955916ed098e5df82fb16fd07ae18681d904a61a841328fb105c607ac0f191370d221fdc8c9849883d705bc53383b480e750a4033c385001a076403380730a8a39340f58ecf0a9e154c3788bbf071e16a475b839d14e907ae0d7826303623adc8168391071e291c52b8889149d05ce2b589f680e7019c006807303d605cc2a4854f0de252fc5df8a75071e16a20b9c067001a01cc1c281d902e507ae1c281d90aa605ce2a181728377154c35081d903760c0c25f88ab14ae229c81286330722225c3b787bd1e3a0eac1a58349131a039428384a482e710d431c846f19ea3b3ca508cf31c9a06940d581af01520a648fb8e2d1bfe366c8fe8e89075e52e2039c067070a00342b5855f19ee07ac767807305ae13440b941eb870a33dc3508ecf00e60d7c0f18691094607aa1afc6a103760c0c05ac0b5160101ce31d826105be10ca033c07300cd0b5e58b8a7b14ce118a135c6211e51098e0d881af1d6e40b42574067870a00342a380670ace10fca8a842906be212a033c547070a076413180671c9a0474a39426383b2154c129826b1f5a2024371913709522d2a039c00d03b201cc2b384ad113a4284a5f80c90212098c89b87f710023d0c38f82d7023a065c0ce816f0132249446d42d7960a0f24535410983b2154c12982d7079e128c525407388721afc1c2800d03b2139c033811d00e615548578af91e7a13945304073870a13d47278c871b663d549408129025600ac014810900ea01cc1f883450456411a27ad2b31b9e30e40d88f55095e3722274cb7f15f244dc1c787f70de63d0c93f406796da2c145cf85550c620bb41c7869122b2019a273c38503b2154c129826b1f5a20243719137079e139631d8625299909ae57b84a316e5017e02f875a814f064c6ec401591e60054135807b014d13662b3843f22d618e40da84290d060dcc30744d1983e13443198a7489a30bb460f83cd14e912be1c8838f149912a644a8fac89334df453144958a9605d442892910f7e1ed42bd8721093e066404c942089274094465448d91a62c3c129c49b0a0a094a231c2ed0799026e50e809b169d0fae76485731c9d0f3e16b8a70879b0e4c2e29530816b18c405a4361879a0bb412e83670ece406438f880303320d8404d8b56879b2ba458b809b222907de30f84ad113a10d435f8567113217649f280c90b121a641e7922f0baa169c0fb430d895a227431c84351fae0004186892507820fac0548543120d0ed6a7f8ba884c7189c2b386bf086a2b4453d8901162e00fc85882631eae0fac51042d78d42154c31986cf10121b8c4058799007e126c89b8b0c83772a0c0dd8b1e85832c845f08a2b16c209741da8463058109e634883b50ffe1ff43a28799093609e42a59021169909e65158b61079a118c784827904b20b5c7d18a8488c707c40fa806b17b9114e59a8a3905da09740ba8367203a4a4221ec7fd0f32126c5d543cd879a28aa21dc4d909c237f21ebc3d7119a063409e8c048867189c48c82a48853012c028866687d703249c442638c4e06140c08567087e1afc31e8f5704c620e43ed852f07d6240c22b849288431fdc7f98fb102de4a42208cd5f279a390a1fbd2b128350f7e9f28b60879b026c5b0417f84a205fa1dfc347256905fe1cc82fd06ee05fc3e28fa30c823c143938389087a0a5c7ac4305860a0e2417c4383a8fa16ec1f58382876b3c4486f8a0887370b6412c827a86d707c40358b9486cb05bca424361a1be3c44502433da8de223201dc3dd0ffe00ec3fe432187223f0217dc63104ca3ec40b78b9f21261ebc3da8fcb0ea21c844078b2b1fe219ac43642f9830e201a171c39b0fb2548a164c19504390ae61ce944684fb18e4acb934309310896a2f82a283ef1f6c38c41eba326293a0f1c6a10ab212fc38141958c7e0b520b9cb110fd62be208ac69f10b103e67618ebf09ba37e205ad5a3163d0226318885880cb1604359403b8faa1e8401d401ba0ca05d400d85e30a4100ee2738f9480371b143fb8ff302ea148428f85ef0ce219ba006c00d1146006c01d82f7001a275c4ec89bf0d42061ca63941712c2252c31994d307220b6412c8619101a48d43a2868d04f61d844e9403b801a275c01d894b0c32262441789d9071e1d7c47a862b0c6225844ea82d5134900ee00689d7137e2764438800d1312006c34d89d7137e20bc4ec86bf00760e3c03285490ed60db421f83cb04ce236a032cfff10121b8c84c85c6807700340b7898913ae26fc38d89d8803700eca42801a807700344eb897513b226fc0b7801b030e272401d894b11c23c4201dc00d137e006c0c389c9097e0f1c417830d0d8200ec0b789d904ca4e5c33a89a4807700344eb89750d2226fc4cc801b030e))) (q (q (ReplayFast.packedGroup 6 0x841c280730a9241542a588d317c244dc3fb8f4326462a1432080cd297e151467a82c10c424eec16f93c908ba21ec1fa4073870a003400a806703b2022489b88010dca15e42bd850900e611bc04685451d9e39340d781a50356366c7168dff01b20b4a046c00d002a019c1c281d904a601cc30f8543091a12545d5408997c22cd425f845305da05d40eb851f20a21ed4390819901324f22033c01500ce24140448549054202242a4800d002a019c5e7913710021c7c3fb8f430ffa1d440ec8b19264629f417689051742047425b956d033a05bc0f88099016607bc26384c9107200bc2a380c7012d0226a41800d002a019c5e7913710021b940ec857b093e1fdc7a187fd0ea2008458c82ed264629f4a248b8107b22d647aa8ba1144a55b40f881f500d62f2a033c0890a92023400680890aa2019c89b87fd0f32126c3fb8f43002a2dd404d80b5161e4c8c24140b5887e1afc010864b27764d4c2d183e0813715245879323297e29ca044d483001a019c89b88010dca07642bd849f002a00841c2809b0ace0f447278639113202240da409b801a019c89b88010dca07642bd87fd0f32126c3fb8f430ffe1d1400a809b016a034c1ec8af52646297a069cb03264629a205ac00d002a44dc0ec87fd0f32126c05a83d9169902d60068015226e0e143fe879909362cfc46c8b0304d6283c12e886502420daa04dc49f00422c3c9918a731eaa3f8c31d83e11436095c2ea85a300d6168430c85a480cf0054006805b0aa22e642a4893f0d7e00840ec8bb909e60e8c24d879f0e42065c0b791d30cf2513415083851b661ec46e5405b802a00340ec8253177100560338015001a016c45a8ad115921eb43f5900d0b322acc5678391032a28fa033c00d002a016c45a81d900ce078c81d8abc80cf1a84006801500b622d456b84bf204a1ef4486898c80b70054006805b00ce061ca8a809b0aaa154c559409b801a016c03381872a2a00540ec809b15a22aa41ec8ab28137061ca8a81d9013640ec05a84a9154d02d63508aa522ea1fdc778900d2ad22ad48458a3a81372ab42548ab680cf016c35f8015001a076403385550aa62acc5688aa9153610fca8a8617071e05bc05d93df052628fc56685d113dd019e00a805b001a07640338ad115522a6c1ec94e103762aca033c38503b2019c04d8a9507b2185c54b86390ff2127c0da409b8d420e3c42c8fff0bbe465a033c6a1070a07645508aad071e12a43698ab7101e18e445281b480b70054006805b0a9215542a98ab315a22aec033808d1535019e8ad87f71de222141c78f3d1fb628fc16a8ace80b7520c00a805b15a22a6c55d955d22b5016e00681d9002a0e14033856700b633dc727903b11024284044c1f70192068446d40678d42076402d903b15320224558405b9542239c5624015801a076400a838900b6019c2a281731c9a11bc8c78d67016a153c2a9809a816b359c0ec8e4d19e633d476781af034a06ac6cd8e2d1bfe24d40698dcd028605240a581271d464dbc7654067802a0e24914805b002a00340ec8067226e1fdc7a1817f0aaa154c05a951502de0d844fc838f21c505fe006801500b6019c89b88010e3e1fdc7a18ef10d220764a8d817f15d227e41ec8eed09d206ee0b7951482ff003400a838900b6019c89b88010dca07642bd849f0fee3bc435086cf0c5205fc0dac5672a2a495c0d08e4e82ff003400a805b00ce1a443509193226e1fdc7788fad1e86546c806821d21162922033c1d900ce154c8578a232a2a05bc1b0406783b2019c5ab8b1714460e3c1b0861b02de54545bf406783b21a841298b0d05da0e3c01f92270da61dbc3de880907560ea42bc857b1e1a5644072834b0692102c42b885b05b9016e00a800d03b2016c2a4854f0aa6019c46b855f11e62efc78889330fee29d47a1817f2b221bc2033c00d00b6154c2a48015071207640338187036a0be4a00838b109a24047f6886a80cf003402d85530aaa00540ec8067226e1ff43fb88010f323d0c38f80b503762c14ac88a10837704740cb819d02de02648e984b911fa0f04a4f40b595f25644505406780b600540fb90ae80b700541c4800d03b2016c03380b5226e2004372871f0af6127c084cfe71f2605bc2fd860d0332026416140b5801a00541c4805b00ce076405a8bbf14463f9c782816f14f60e4419095770edd02d600681d904a600541c4805b00ce3f9c782816f1752540453840738a8605ca033c1d900ce44dc34887f71de23d0c806951b043a01cc588889b13f21fac49984e905aa2932039c6910d4255bc8c9908b149d019e0338b17183e2efa033c1d908921a84033846f086a12b40dd88e3073a06541ed8f1b293e0264039838f163e280410e84bf0c5609bc81290ed04261d042f794cf0bc63c9a039c61f19d6391c67491111dc5019e2b5835f073a3ae41c780b480b700541c49229001a00540fb861f03b2016c89b87f710023bc47a186e5201a546c2bd821d093e162c31b85cd068a422c1108f53122a43dc7b382e880b7003400a81f700b6042416b405b801a00540fb908b00b62c5c5118bcd2b223c3c806405b83b2094c5868b7329d6286200ac00d03b2019c360826500e607ac2a2805b0a9e154c2af8bbf11e644dc40186e70c4200543878a7507220e647d88e53077e0ea202dc073001a07ac033826503b2) (ReplayFast.packedGroup 6 0x2432886570c8e005427781c70c9e04147a69215172d00d623992c08063005401880150182070c0de80090362196c26a8385172e466c3f78e2d1bfe3b1c4788eca806306f46074009802a002401886bf09821594a718f7527b2566c30284450d4e20f2018c0150182050400484d5008e016c01880e102161abc35884ff032e13ec33f868300e60e148fd91fd0242026c7448ed101ee03a4230823f006a4ec4049410b802a002401880c1070a04a2070c0ef23ee0382018c01501820e1401840d783da5252018c015008e016c01881a300120324045403181de47f4060838501de0e740a091f70062078427f819709f6056c343904501ae009404486b480b7016c023801501820024085813f029f0e141fb413f818250d4043801f0d6204fa085c047002a002408580c90381042e00a8141008e0724025805b0012031c08e934301ce2e5c0b1869c80b70054060838500b5031e0608384811316d40b6405b8012042a023c01501820e1406381b1034a011c02d83470111016e00a8f9d0cf60504493868500e6016a023c0c7002a06c407791fd1f3a050417f8343035e011c07791fd23ee246ca3040c7802a03040048385029e06f495880c700460f5c67a8cf307f5053e00a80c1070a00245cb8cf51c9a3a24679933702c60e9475141458e1a4efa094c6011d6d042e72680d395223a8a061c0c302a62cba061ce45029e36d2031c0f310f1011e8169117205500262a38047001200540a086ad26be471c2a14009802a002406181a50346034c03184b5273a03868fe812680c7067c03140d3a3ee538c2a14009802a050400a8009008e042c027861f00c6191422b870b26be150c19586bf0982061c1c08f53070a038414f82c680c7187c32e819d01a64d7c031410b9836187c22d865d0bfe17f431d92c10a8613042b2814101c3140427d81cf06721a9c27540d39836187c22b937f1f01011e6058014801300540a0861f001218ec32e84b308ae12d400a90711836030c385935f0a8642acad283811ea63d54358813504220952004c01520e2306c00484b303a2011c9ce90aa808f074400484b308b612d4322801520e2306c26a94b1018606e407090ab01921c442a186a70d62290c35f84c12b4a2bb40a28129008d030e6078014801300548388c1b0012034c085861f0cba306c061410ba3f647dc85540d3801200540d28c0e8013005483881d10c3e197460d8009018706747c08063ab4e17ca004c1d103ae187c32e8c1b01324b040e7838b126205bc2fe85ff002a41c42a187110982061c06984fb0a021a9c27586b100c60bac0a28ac1001215c459280c30d8e1fdc4008f430e3e0d8c085819a83af187c32e8c1b002a48b40e492c10be5074600a85650a8504261568108839739dc74182af1b2902d672580b507d506ee02883b30fb506d6060942a833b187c4948466819b181425040359d9e564c6e68e891b363b2c763803502a20394021856d0199066627f80510e99065e33c84fa8117359c0458e2c82ff03245cb40d98d0e131406c41739baa063c718413fa0861d3409f818c826b145c28a807882530e94004411d828204740e54127828246947ce4121a3f6498c0b381d0823b05041ce94ac82234bc464340639d4237ec74280631b2d04261588d8a81af4114344804f0e9203560f3873080c7035c73c40099b0a378c71d80091c79011e02381451c8637146c984111be639d401a80d52742117c03187e11d423a7c73f8713080a08c480240d9810e0dd40c640d39e9a466c27d40cd88161432064c12b0252466c09a40c7870a0634043941a816b15bc2b68e488137410c0c68cf3003e0444353874c812f3b3426f8e00811b0acc6c6406381e2018c22a405b8bf2016c1cf88ee8117064c6e640898a86509c6b381931c5901ce0b090e080cf17d4302800100620f04888405b9b8235640c98e208037135ca384015801a076400a801b15a62b8c044805b003600540338aa3001a2b8c447802103b212b431c80730ace22647a99449158e032412b8a450d1e0e3482e8fed02de236c4f9407395c62b4c0ec88b500e5016e006801500362b8c56981d9155e016c006801500362b8c557917510021c7c3fb8f4315a6222456c86bf00ce2a8c01081d9087e54540b78eed288227cc9dd8a4480cf003400a801b15c62b4c0ec806701132ae42a8807280cf00340ec801500362b4c571806700e740ec5634067911e152418288b480b72ae42a883d88037005402d800d00ce2f045e7913700e61a4400d8b190fee3fcc0448b8106ca497a044c01500b600340ec806717822f3c89b80730d22006c58c808916b22004372857b093e1c7c1868389021102265e78365011501ce006801500b62f3c033913710021c7c3fb8f43178207640398385163205d47e693230332097453e809927922892039c015001a019c82a8073061a0bc2039c01500b62d640338bc1179e44dc3fb8ff3290a05bca098ba080b7003400a806700b6152c5f0843d226d016e039800d002a019c0ec805b011a15140448ecf1c9a05cc0d881a5233209e2044c1d9226e1fdc7f982530d8200841c4826501120f2c21387c9175502260ec808917160f645b0408d801a0764033805b226e2004372857b093e1c7c0398109001a005403381d900b6094c039838904ca2eac044c421226d01ce006801500ce)) (q (ReplayFast.packedGroup 6 0x4241c580210216235441a88311c2a20ea085c6070bea49b429d41098c0e1a142fa837d044a0de205fc035017e0002007c00f2532003c054c001078228dc01a80fc801f0424007935f1a4d003e084810b006a20bc07e89250152003a085c035000216242c789b313a603f449280d909e21abc19d8d28821304243ca83ad0a8e249414a906a82131a0c34286770a86521c2a480350b12162c4d989d313aa275c3498611184a008207ec0010b1253744d940f580020f042fa858f049a451a018c031000103c61538001078218142fa84670b120bcc650899b12d607d44a14013802600041e08cf918723284628959304760afa054c0fd015102fe6488c31256e3192054c035000233c42898c38814f042c05f8237193d026e08e86ed192101260248043184d01ce0008405080e3462037d2f325f1016e1aa83530021011e00083c1085d00d60378047006a1a142c4858f0d624944004832300b624b4053406f806a00743d8804680b7011c8fb8034808f00d4023805b0136016c03783a719e5016e01a804702ca01bc20f801d0a31011e037804700b628349d08cf2808f00d4037841f003a01cc0b5804701e61a140af90cd064e0022039c54300e600d400e80a58cee401c1b640a382120e12039c073014a06f40db8087a4220022039c3a700df00d4039801d19e600d4039801d010e4cfc088816502561454051800107821a142fa858f0d620c8c9d3806f228e02a42a3409ba67e0442039c6850cee1a0c0398035010e4cfca438b150a86157c695407380e600041e086050bea119c00485470576026c5fa4073801200d435886850b12163c03985f50bfa028c01a80870cba059407880bd852a02f2043c0350012049c07a803500020f0430285f50cee021c02384670d62151481f836c810f002401a86850b12163c043803501ea2c5434186850cee521c2af8122824f00748b840f581ea002401a86850b12163c0938087810e1ac47b4877f064d049e01a80090d0a162450686b1064e0a6c0fd4123992e31ec62340f580020f0430285f5008e02942338a2c81471ab401a4093853655ea039c3232342331201ac121020a00d4030c159012500d63428073006a4ad403985fd0bea47f407b80f5235100d6051803500020f0430286830d0a17d433b948702460864233854100c1048e34286770d0600d4a4380a300e600041e086050bea162c2c691fd00e203a407b911117e615041f988d109f2157a051c0730d0a16242c780ef23fa04140918008806b01cc0d28073006a1a0c342867d0cee06ac051403580e61a142c4858f2992041401a8123849e0c9c0938f6881bb181c34281b1024501ce000868300e604a406e80471a46043427d8c431a56324c62d84cd0ade13745ce40dd8a8603740d4838081bb04c403981390a8619542a380dd0cee008432d8c1b001a0db42a98555118d04e6098813580020f042bf4131825201cc34183a7021a349c27d800c825301cc34186850cee521c2a1815e80e701cc33b86b502430d4c004407380e61abc10c40738242011c0af8073021a000469184070782181449d870101fa04a426a8c9318b64a5c09841298242011c0af807300020f040438605120e24ec96380f100e21c049a185fd0d0a19f42c586772192125c9d480f100de1a1435791f90b3e06242b5412182420e9c9af80a482434d7c2a18547181e283405286850b12163c09081050012093c193812785360832091c37d0b3d04865068001078217f42fa858b0b1a1abc004856706b60d641fc865d084a1eda08ec15702aa3212085c0bf19810426302858f0b1a062c3d140118e7e0e22001c0030eee0042070c01f24cd036614d8316819308fc11b92fd1961018663b8c130326310a00fc01f00c20492063d4c90d0a16242c783270536029e931820c8147017c0d7873c8137056402340938d0a4a141248340811b35cc0538e3480e700041e093e127f228da02dd2c9190d011e93d8c9280630ff42038d0e802b042404640098012011c2e080150062002402381410d6219443238073002a303c02d4073832e538c27d867f0d0606d2023c03100120054023807324a2068c0934073808e005403980c1029e0054060814100e6011c018800901e24e948f0808705ca493c0c69043003e04d40cc4073802a050403980470062002432886570cb6191c00a85430a8e1afc2608531124a13ec28084670c1e145435381bb076607a40fc4073808e00c400486570c8e005407893a523c20a1c17285431ea6569409a8104808f00c40048657002a011c9288141032e1ad2023c04700b700c400a80c702fd011e0188009002a011c8fd80f524a2498c02f80790272471c27f812709f606b41ce868705d241142a0938921420dc43a640478062005402380c1014604747898542808f00c406480148063005401a81d10062069402380c72835011e9588031806a074401881c10012170402d403183a200d401880150012195c974898b0246058c1c2801d28c20dda01ac031002a15a42b2800901e200d4023814123fa071c9d29553050e03643238565274a03c48f085430522194432d86b10d5201ac27e805124b228dc49d8609086e1a240c1942a808f011c004805b83564944018865700b5011e0e88009002a15a401a80f10062195c02381b7274a0b9402d88cd0269016ea30833e808f) (ReplayFast.packedGroup 6 0xe3412f8b5911ea281489e815707922aa20abc6330eca40643a588111fb60ad41658b5482ab25940aa87f7248905564aa815512be259c1c789611de23d0c7ed951b12c6154c2aa895d10ee25620aac95512ce258416d896482a706c400481ab2421053e004800d05ea41120a5c267089d03e62b9942c812f03e421d809680c72734128895e80030004031413f800213aa09cc00104f904d600090e082630004485412b80021272094c001040d049e00083ca82470004243411d800244c2089c0010df104460008bfe821b000445c410b80020a72084c00106250416000887a81fb000414140f580020cc2079c0010ce503c6000811281c300041f140dd800250f206cc001293903260008f54812b000404a40c780023d4a061c001277502fe00093d6817b00049cb40b18002175a055c001266502a6000847e814f000499c40a580020b12051c0012681026e000933481270004906407780023de2039c0011f0501be000860e80d30004344406781820032030c0c11161011e1a9804680bb1aac4d6405b8ac2129a029d1951029012631d952a808f0bd41a04043805201a201ed46d001100e6000831c806b000478f40318c660f32010c6c109b1007e0a094b4802f052411940138086247a008c14b0801001e349888a800b1a4c3e04003968e38545a440018002017c0014001800e000c002939d0022000c92880010022000c35880350c0e1a142c485f50b1e47dc93182a5041a0c8c0784011800233cc002c005020a195c001800500ce19dc0019263176e1a142a2904706d9001e0008cf2800b000c35780010c0e17d48fe85c101de0a9407a8111198500060018005273a0002002c001000600148fb89250a8e000c8fb89250b16007401a85fd0c0a1a0c30390a924a2498c0749381176e13b4167801108f100163588001800619dc00080f7000a47f435a40058006000423682188003000433b80050d6a170400140058cae00062fa80010bfa1972000c003006a00041e085fd0c0e17d43578007146e00140b0848f0bda0a8c9318bb703c203a41678387102a00466678cbd055e30aa002c007000a000c35786850b12163c193824f041a0a6c4248ccf19c60e7c67e4007800a000c00392e50269001e0638134800b1abc0019295000a4acc00083c1146e00d43b6801e800b1a0c33b9263070a00441b792e501ba014a001c005207e005c0028685000e00c419180030026059412586db0b12163c8d080210d5a00d48f1800107824b5430285f508d6324c6978ce31a36304c63b81530482112c40e805c8063004c7a680308043000c0098005002e001c0104031802e00146cf402182ca1a142c4858f23360c8c8d0824b0db604d200fc0010b1225dc4b783c512d5004e0028017000e00d4192908f0d0a0c9c409838b0026008200bc007000a3312003c00300020f0430285f5000e005c00f8165006228d490b80bc8063000c00b8c89000e00d44cf86ad0cb600042c48d1b195a34bc60985950896266a00fc017000e000c00f865b1479007e003858b0b1a000c00e8b0b002e00c401a86b10d5a196c32f8c89133e1a141938001071209d46498d1b0186304c391803d1dfd005e00186b124e2001e001801d00020f0430285f5000e05940928023003e02ac7a59201002e3d0200fc007000605942fe85f5001f108c28c40078006001c24f801d001e00d41e385490149003e281803500421624007858b201a276c4ea89c313c215d4350868d220d003e404880f0dc61b942ba94b6800f00143428007064a0c9c00083c10c0a17d41c482951e81001e2fa85fd0cba1ab400140058d62000e0078007000600d400083c10c0a17d401c801f24ce086423380048073000c10c800f000e00041e086050bea03847a0400f801e001c00181050072086494c4039a6be1954693400f8006041401a8685001e3da494a908f12e9003e0038003020a16fc01a800f043202a2007c6850b124d7c4e9882f0a86275c2d980a2800f000c082800f0cb2001c938400f800e00d400083c1001d00c6024822f0e65001e001800700c20412009c5890b1625dc4bc8e1512f5001e0038003198a000c32b8104800f000c10c8001078218142fa8f41000604142c4858f0a8e112432b8093006a000c018803d00e6029c003801280631a14193804724d1001e053807300020f0495d9305000e133416883a519c1004e001809b006a000401c80bf105a1ca2007ca37000b4a6407e4003a616042464986af02120014007806f0006004c01880f50cb624b2018c0310cb6330a018c2a70d5e0442009c10900de003c002810d00061abc01a92fd00ee0854018801280071abc001865b00b5000e01e80350b12162c2c780f3021a554c06c93f923c201dc13a8449042a24dc0188d2f000602c44db85c31369000e000803907820b4406486eb000632b2084c1090cb6003a084c6af0216001400793a100020f0430385890bea042415280f5043d04460008589180e328413b8cf88217003c32d800f000a04249d086070bea0a9435780f5006a4d7c0858cf10ade33da085c5891366274c2788cf88213196c9d0805a800b0014007865b19260014357803d006a00046918c4318ee333c20384cd0192208c18840058a8e112400783a7021200046438cf1187231b460384cd000904262a3800f074e196c01a85890b16)))) (q (q (q (ReplayFast.packedGroup 6 0x184c3ee89bb078a001c8a68441163a00143e6840f09b61e2c22680df08ea016a029c055041a1a542c885810d76014c1f084bd01fe230445e8a0915ea18540fa82ed04ba06cc0f3814d2172530413f823f023201fc04f811b0df60c3c2d6873b0ea61d3c0bb90691e861bd42cd921907861b742c282ad042105363a287ff1e222daa08cc1b304ba0bb40fa8615097a1a5437786e10df61cb41038119041e09fc3a187410efa05347a1836702f21ba4108859b03ca0f0c36c42118b56086a107c1b300fe027a103c25d05da07d430a86950b5a213c0bc809e83cf12f4207840902b901fe03f843103cd03fe2c8805307c2083407f861303ea001c1038b2881ff286c51c86b91461014e1068009137626744a981f501fe0f4c3e7816f0e8e4f4c029405583a201540bdc0091339015625e820d0d2a160435d842b078a184c326847d1e4608b402a87c70f9a102c2b68ff30f3a504c269820911fa01fc08c8921041e1e9c38e851109b638440bd420f81be00cc3c986fd094e027423a84710fba0ec412d86de841b00244be4209897a0f142698151099d081e12e82ed078a03fc472820f0f8e0e7ca6a41e7897a097417693cb06cd074600489ba838f292c52b81c70fee456a0e3c19b038e29340e880f1149d07467788ff314a2292c0e38a4d14b2153c849900d0f3629220e3ca5702aa002452c8a51038e074452541c78f7642640e341d18aa61a843fe87f70f423bc47a4900d07b6198a0e3ca532456279a0bfc0a3038d05763499087099d03660ae87a481630d3c101800a815713040f385471ee9000e10880ab14b62d345a4862f0d3e0e445a58fa510121b8c10c8aa700061eec5014003841a2b9c10480028157081c0558ae7169608345a640ab82fe2d340558b410082078c5a540ab840e2d2c10f804101562b9c06c8b4c81572d2c0af86c1016212e426284c3169a18ec1088b490d3e153c287900d0d1a3f143e18b47166e05bc30e80ab03a1087e5a5869b01ba2d3417b820d15cd086689b8b4a84232d345a5834526a6168c5a386110d1a422c52d815f0722084401f86a10aa64522108c21101822b9a108cb4b041b0e3c10c88091fb62d241068211168d08661c78f0d0dc6138c47f9099154e280c9158b468423184405d908b14b508361068809071e3f6c8b08b48841b0e3c78686e31696138c47f8aa72456280a103c009132504560a0944481b3010416d815e80832ea45d580d910120104583838f041a02ec7ed8a6d21162e9a06cc041160e3c343718bab071e081c47f8a12808326c41088a6d022a284c16c8ba9142618641088a6d04b2002417b82190d8203640f88041227d04565d58115001108664d8800917560844536837f1752284c49981d900cd08465d589b100123ddc1bf8a13175203041088b9b001a1a842a98ef4842b1a4430b9234841b2ea430c8611142608345d242118c5618c45d3819516dd04560af854313620454583941706fe44640d19022822b081c3fb8ef11e8604545d4420d841a00244d8420d840e1fdc7a18ef1175208245838115aa36152408a4207975242645d2913724562af208ac15f0aa615545cd8b6f03ba0fbc5368ba70c660452100c12b082e1a942da84f7219107ee1768030827b51bc8b84047808e04f20a5c047029502460238090815f011c05741f9808e1bfa0fbc04705c107be023853e83db011c44941eb808e211a0f3c04710890776023870483af011c3f241d1808e08020e1c0470fb506f602393268377011c3b941b9808e1d2209dc0470e7101e6023872e80bf011c7b7402f808e00ba028c04700f1012e0238373018d011e02580470011013e34f813a809b13fc265404b809620ea023c04f009a011a025c05f108220bc0dc804b009a01440e493eb106a05bc1c5869f0c5644e47d2882b1012061c78686e30ff6206a0dcc1bd104206e40dd41bd8a9221040288835201a202444e8567103e41d441541bb905220bc2a4884100a220d4806880b0f421a7c1ee8f49104906e642085650fd620aa028c051009e18dc2de41b78c6220da0dac619035702ec0aa41a98c2e54e436640cb8a9a4022055c0ab019500068aa8001275103b600e8f4a814303b436b84850c3e02820cfc1472375066e004815483333dcc004419789ba15b4478418d860e25320c5c0270772241a0bac17510ea0fa433486711f964f142f785e906d1062635087f127aa1fd20c1c01d0d69057e0af8067161105fe17b94c682db03847b4415f82be2eca0b5c2431119057e5d8815f157e2d1405d8a6f071e422c5d7862b106e38549e18a1482bf0c1c0b5406582be15242b2856902822e4c5eb9211073a2a2c5f6806517ce48ac3308a3082d700244d941638b9241c492a937a82bf00244ec413d898221147d7407ba8fa01441c1403f96b22654004807b140a00fca0e8ae8807f2654004807b140a2d4401f839d057247c49088229027a2d544648b4f0d7e0aa4061407b932a00245a8827502be0e2c1c7839115d2297417e919506a6426c908807b29a2531c95a8125036e2d3c2a2854f2139057e0b1815f0ee1058e4ca81631fb62d540ec8321211629720b1c80902bf1b8c3dd8b5682b7068ca0b41578a9e124a01fc35d15d229745ab803f16a6184405d8b58807f2d5c5748a5d0d3217540ab8717227a2aa45ac803f0d3e165c5aa41578baa) (ReplayFast.packedGroup 6 0xe6489d933f05ee1ac47b4409f82ca02ba04ec15b223102361c78940810f1ff44059104810b1e5c3cc8ef10ffa4412040c547015d01a6542854b14f9017e4ef899d08fa2742029c141033101164bd8053008a25f2029c97b00be014c4b8405f92fa25b47d68b2d12dd011631c805b12de1a3c02989710a0a55bc350855312e6441c35f843f1e5e127c022896b21f225dc30e805900dd011621f86bf0c7202f402c89770c2201148a4405980d6218c0f480fd2781014e4b7897d00b2014c4b6405980b625ec02c896b03520f041e285a312ed01664be897b00b225cc21c805b12fa017c7f2896880bf15541c78b2d1fdd01663f5897a808b0e2c0f6804480a725ec80b89790d3e18ac0608b3312d101161c7896880770bd402940398a9e05d2019c6a30075004e0198012802f005c01c804500122a3c122404d8766062a022c039034e05645cb4039810e005c99493430c4e039c01c8009035a07140df8081073a4b040228e5f1bca01340588b9700b201a42558489020a017c005406981620bd421a86272abe3d6c02f8340809b040c9a184352652189c0738a8f051a0a5408681111c72029472094051cb600dc11b8e5701ca138400883ff1cba0a0420d8143029224e41a78e44808b005c01c80092686039c0e29329037e505c1ce82f5258210d404093dd0d36189c0c78085051a043408880a5280a0114046806900ee03841db804c811b167c1998dbe808b005c1ce92c126524d0c3138081010a044414680a5052a2a3c01c818f035a06fc109808d10ba4ffc0b98ac31b4a08c41ff81470089023600482f5037e0c641a040858072005c0d69329001206fc1ce8081060e09d45cb8dff033e1c5439a80591cf6468c735831b0522034a02cd32901624b0434d93430c4e039c199805901aa002c1158077051606ea040c017035a4ca40048cf50cda325414a83190962334201cc01718f24d0c0e28e37035a3864004869b26520214073839d2582020471380a306660d441a7841d00a206e4255800d007215c45614081868e0e947118291052a002a02cd343073a4b0421a86390225005e00b808118f200240468e1913160c5418c8e27013a05640e2809f001a0e9471180eb208a048c15e80f3052e0a1402c84fe813f020404681d91c310276040808d1c32005c004898b0632389c1d08e2e811b023400b40918cfe13ea040c017010202360b08bf88103005c004898b063e023418c940f047206340408159002d023671c81911aad02066a081911bc9005e0e081a701d2005c04090a9011a36940d788d1035a374c8fe819727fa2a7c1cf865b1b8502060e081a7002e03a40c990a9011a35040d681af11a247f40cb8a9f0cb6020200bc1c101d235246d581a71bbe005c854808c811713342258002802f054408b8099038203a40458193035a002497b889f060e1c543ae809102ce4ff41cf834d002e388c11c8e1f1c3a0a3c8924091822e02640f081c08113064c3c740819aba35b41cf8d6080ff105428c404582060114071846480c3106422c932b26cd01769d9802d0111016e00680c100c205544c489d900ba272400689d7071e016c097815e80c326244ec89d71e7a057a02ec9d9001a159426080b3030e26241c7800d0aca13040598187131206140c0816f02be275c02e901312960244056405d801a159426080b3030e26240b7815f13ae2664055811f12e9016e0ee8bee80a723ec8f78ee7022a06541dd9230800b277c00289d08037271c029801b138a26141c789bf05b626f406481550c66097c36887f722b626ba029c01b0c3e27144c28947036a18ec41b81b70c5626844e184ad0b9a425c4df865d05b60adc06389bc8037271401f805302aa006c4e0868d0c2e26141c786c300ab422c4e140538c2e02ec4c2401b8c2e26140d5898500360e3c41b89470b96270c34f8215245625c200dc62b0b96270a002c009000a1fdc84c89e4800b006c4c8897d03a200144ec84bd0b22146c7f98f4301964c8c4d681550a8653d200dc0050a361b04004801b00a6099405e806080a7006c2a480090a3600142c893e500c1006e00489e50c2207442c888b3000a014c132801a80a7279436084bd017a48f44d6401b8a36150c00480050b2216dc5f7800913ca18440e880050b2216dc02e4007873e09ea002c1d1000a001c0048990800f05ec1e2820d000e1ebc7e587991002016c88d89e4800f014c132948d02f5001602a820d000a1654003879700362d344ce805b897a23f200dc0070f2e1e1c02a80050b2a08340f98593006e0bb402982750d2a10ac0e884bd08a223f410484cf089a037c207883f0dd64124976809d0102174a003c1d1041a01541768005006e164c0f98595000e3fcc7839431097a10ac34a85810d7620fc4f28fd50ffe1ff43c48799089a114410484cf081a15b406f801b26d1001e7a18ff3169a26747e685ef28fd001600285ef00b63fcc0038b4d28fe2672003c05b000a17bc2f2820d05da014c13a869503a23fcc2c086bb097a0f1400383d3229a110458e94310dea05743e684db0f161e74226820901be0364123405b841a1f1c02d914d03a1001600284bd03a1001610682ed0d2a160435d807f000a1bd203fc20d0f8e016c8a689bb2a3240747e6405b8e9e0bb45a6956d133900161068f431f9a26741068f431f9a01542c086bb0856)) (q (ReplayFast.packedGroup 6 0x436ca9387f726fa260202bc98300a2006c2a9804d131e1a3c04387a11e920f6c8838f2f093e0c044c389ff2b3e2602028c983131e0134180898700a21fdc77880570a8e3c54201898080af015c4c1898f009a0c044c380dd05ea1afc34784390086250430c8235130218e42b180bd095a01649f240519306456c4c7404d93061a7c10e86a10036263c80b908b130205542aa8b2d2ab5010e4c1898f0602261c064959902a900fe06089c4806f097c1c986330da100be7e186e303bd00ae788915b1289009e13286c10c420b7c013849f1f7e0aac1f3919513a2278c054816f135a030431680d3138d009e16f86c101860124166919505fa088c09d812a800700dc015800300862bd2001c00315ea00dc01386a10d3e00fc10e94e31f1a425c1f6822703861a9c3f6400395e61a3c001402795e62bd401786cf10121b8c84c8aef21b627d49158026808700fc2a9800c806f2bcc575800315ea00dc2a4855b0ab22b9401f83ef03ba08740e3869f2b3100de575800315e62bd490e812f0fd600fc52381dd15c900be57a86310c6618ac57282c9038d00ae0788027801225fa011c6990baa1ad2003c25d0c32001c329401f83ea097490c8653073e42e200ac9d117ae150c5f081d9004e13540118009003e243c4898e5d008200548ad850b14561ffc915906917ba0504a3683531bca195c32a8e450266390472d80b90289009e011801f178200340ec854301c63972011c543003e008c00681d91782140c5f080411e961a3c8ad903b0ffa20042a4855f0f321b94a57857d0782127c3bd813909222d82011c01f17ae0074811401f97ae0024013809d16422f84020915b10061b9c3fb8f430a86008c34d830703a648ac5ee82f502820d4c908801f07162a14a5283ab288208f40b8875718ba37fc04988870305009e5158027002a2f02013c04109aa009c5ee8be114561eec3fe87990d1e52bc1e085a2804f074c0118be12132200437287fd0f3216445e08041230643642a483df0abd008e0078008802b002434d82750a8603041c3902319ea0352009c387016900461a9801100260e6405b401380221aa401a4011870a1afc35486b100220d5c00986470ca2538c00a84c701ea028c01a86bf088601bc016802700563dfc057802302624c641f2955e8047237c0e740158d62538c00986510c8e0d5c35f86a90046075c08e801500de14b47bf80ae802b1ac4354801300461afc0eb811d099200bca71814b04d20e5422380af002a03ac293817c8047538c32886470d7e008c222809500de052c136808f072a05f4057852701ea05fa015c1ef03ee09ca00ac6bf0d521ac408e80dd0a5e02ba009c02b0d621aa400886af122a51941ab86bf0a360024a718037001a04d400d91fd23f6034407780e9002a141c2848013066a0cb48de81b12192025a009c915205605546088e831d663aec6b18d95047e01f400940159b963b146b28e2b1b32040404186f71bfa1c1c19a8337019600540aa4037801200ac00886b129c602bc35486af122a519435f800d016a149c07a811d01460cbc80081551822391c7598eb51bee03e4714402b8d620044357891528ca0024a71805b006e00ac05740378036016c0d081a3034a0fd481580b302aa304475c402b8a5602d2008c6b129c6004403c80f706ae0d540fc86b101010046358841305de1ac4038807509660784040400f80220d4c8b1800f05360a3c0158143006e01d417a813721360e741a08243014218dc1a28f5f021500de1a982f5060e1afc2a18c4519ca334460a823d069a1d641d28709192a022495a8c788057003c1a9801122c60a3c14d828903fa48ac310869b00561ad40f583530d361ad42ed80ad006e1afc2a18469188a30546928d1d0b3a022c68340378bb60d4c34d81230162010c2a18469006d010e1de84c9017500de1de84cb217e01cc06283f5036203ea015c00f06a600448b1828f053607f4101862105ea03b428c81eb03c2106c20f80db08460674494863b0c72151c1159415208e070429c88b104090046007831f03fa080c1a9862105ea1a6c0ac83410022029c015860b0d7e01c41738f4b054a150c0de80ae8023059400886b50a8e150c064891a80570bd41a981590682003c18f81fd0406188434d80a703d601442ff860b0d6a03cc2118345261900460b0809e801f0d4c17a869b064e003c05686b50cae17342ed801126b24324015860b0d7e53b4092854300da0132008c00f06a61a6c35a86430bba173432b80ad072e0bd4193862102b20d047b294ed0022048c04d807700de01b406693e88023056435f8543020e344c6688caf1a3a218463c8d2518ba00dc0728010801f0d4c17a832702ca01fc1a2800f024a0564021400f86a60bd4193816501c217fc310800e81430bd41a983412456188434d820301ce090c48d8637068a1ad4079916305120a3c9d4939d24b203f4084806f014204ec0e440fd8d7e150c66884b1192903ce20a920e81cf0bfca2c40958c8e194404a40e38a0a010206fc2f5042d03661c790832b2103560499170802b00540e540d3885a0f742ab88912499032e31d824d0d5e4ea410540c78d6205b2032c065165102ee222802e8167154ca5440b18c86192403740ab85ee0ca41bd40a5814a1a6c055835b03b502b634d81da80d301a42a991c4815745c4360809a814b) (ReplayFast.packedGroup 5 0x29a42a8903b14e500460c3863903da159c008404b80862a1400680c114fa05544758a728087066c00686c10096010c2a7802f0fd6078c0038809071603047f4812324224034530810f14f2173403d404b833601263608399016e048a021c00d0336010c4f480c10f7601a453a815510021a840ec8ef50dca15e4315850306162a02021c2f70d8212041bf809d014a031c05a40078a9e001a01bc4ad18364bbca10401180965452006c6c1018229ec0cd839902aa2a4c00681d9024602dc541801114e100161bf8004803f0d4c056401b8aa60622008c4bd0d4214140ab4007805e3072002c2650d82048c05581fd0371000e1cc813c8003000c0008387000a0554008838d060e1f8c80c8803005627944a886e901b227744f0869902c5001600083870006422c00d8005008a0bb4348801f00d607c40038953129e023402740079e221ffc3fe87f70e8a1d447a180072431007e34881cd0ffe1ff43fb87450ea23d0c001801f12a619944a7808d1c29007eac8801f13bd006e84589e512a2278406c8011808a00168b8812d22e20d4c2d1802310d2038407880568003016c001800113ca001402283850022168c2ea801b139e153c0fd804902a9006e0ff85d50b461a6400182ed0c42016c00d803704c204a40264037800605547e88043006100460018001000a01144f280110037006c84b815524fa278200dc63b05be098495f40118002000c02d89e5000a0e1401b89cf008a0bb41c7832b299a00440aa801b0aa600c2008c0110d7e538c7c686a701c204fc19c8308806f01142a781fb00c100164f2838f0d36003c17a8353208a084c002818300b100162df85cd2b0e2782000c62100a200041c2800f01e2150c02d838506a60074056869b0306173400285db0b7e03c41388549070a0d4c17a805b000600dc2cf85b308d2266c4da9129139500de1a982f5063e056419e83410716084c01b8611213211dc3fb83c11de23d0c8df89d113761a2c02f877b135900de4ef958713b500161a982f50d36510c8228f9d048606c4446816901250006028805b0006000435286550d5a0014007917101e2150c3f7805701250016022857700c10006310800300b2011400286bf0aee055431d82df04c20002002c00300b201440228691000a1b1c3fb803700c353340aa4059801e51b417a80f1018e015e2a18cf480a348ac1c285d50b460144024c04900c24f22028c045000615dc0aa404d809223b49e440438aaa154c4d5916d0035000e02d8991131e260c347804d0602261c028801b0aa612ec2829107010a3cbc04384cf093e1e841e08f4907b6015c001861f0872010c23389412652))) (q (q (ReplayFast.packedGroup 4 0x2794008895105fa0e6400d4011800250a400289cf000a279401f82650d82001457889ab024e109c876863327ce0552002c00100220014003c187009250a41c48fe6800b001402d8043078e26f4003802f072220240aa900d00a9004602d80190022008401380050aa61a8400081e312923bd4319862b00c5004602d80050aa60004008802b0fee3bc48068fad2ab626a484581548057000400c802b0092011200cc00104ca51940008265000a016c3608021004e049c05e93e7084e0554319801921da20244cb86e322e9009e00281e31345008600287b31f5a2024371915b0081001600080211fd200141cc80c100b60bdc36089c712a618643dd8049242247c43ff87f713a2150c3a28ff321a61cdc3e4899d135a17bc30f8037040216e2010c001004e03040104027871201144a98619000200ac3ff8745004e277c03581f107360032013c7ff0e8a00049e9800c8043011434880010c4209944e3805b004200cc4f183450c6e009a019c00100b618841328021016626b417e94290732274425f8033226d008600086c1017a00844ce888913a1009e1ed8001004e05544e389ad21ee02cc31a85a313be184484c86cb0ffe27443c680bf08f62672021c0c100010016002800e801b3c1403380430336012c0c3804714fa00340aa81d90022) (ReplayFast.packedGroup 3 0x160059587000a0874335803900622a02005c0150a3a21543da4005ab0e1b4c10e880900721b8c5ef909917b1000e00491710012000c00286bf00ad001600280090d360d4c8ab80e10d6a007c011800d01be002a006c35305ea003c395944312364112005c0131ed6053a002c00905ea00142fb80c70c9200f2002c16126da04840ac800900163dfc073800900160bd47b9839d0682090c48d937e80030004002800d000e273a006c00513ca00640aa83910c6600444a8805b0a9e556c406874b20da084c0ea800c803300144f2800d05ee1b048bf816f018200ec4e290ef13c10036002803f00b600441c4800d000a)) (q (ReplayFast.packedGroup 2 0x1a6c1a98007006a426c0398a55014e168c42940058006002417a869b070e18841a9922b001e03c40a0801d0306014ca219045003e16fc32b85cd0bb60e2c109891b0a8600b40128029019e035c821801707aa049408b8099039201b42a48569120e017421390a3097200140328a652b0e3fc45e987ad17d1) (q (ReplayFast.packedGroup 1 0x1a6c0028153000e0e1c005800d073a003c1a9801d0306411404885cd012605aa006d211001705040074005800a001e06083990012000c1bf86c105ea) (ReplayFast.packedGroup 0 0x4001800905ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28515 : (runProg 6 (evenMask 217) (s28515,get4 s28515 0) p28515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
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
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h112 h120 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have good : Claims4 f s28515 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,(R Z5113 u126 126),Z899,Z899⟩,⟨(R u4 Z1827 4),Z5978,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R Z7254 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4276 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1102 u30 30),Z5287,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2008,Z6298,Z2008,Z2008⟩,⟨(R u121 Z2941 121),(R Z7639 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4616 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5540 u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2241 u123 123),Z6606,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3384⟩,⟨⟨(R u79 Z638 79),(R Z4815 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5724 u127 127),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6914,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4008 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z952 91),Z5159,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1863 68),Z6046,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7333 u30 30),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z251,(R Z4396 u112 112),Z251,Z251⟩,⟨Z1124,(R Z5338 u126 126),Z1124,Z1124⟩,⟨Z2032,(R Z6362 u30 30),Z2032,Z2032⟩,⟨(R u57 Z3011 57),(R Z7691 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z462,(R (R Z4671 u112 112) u127 127),Z462,Z462⟩,⟨Z1335,(R Z5565 u127 127),Z1335,Z1335⟩,⟨(R Z2319 u46 46),Z6666,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3458⟩,⟨⟨(R u79 Z733 79),(R Z4850 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1612 32),(R (R Z5760 u106 106) u127 127),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2606,Z7038,Z2606,Z2606⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4048 u78 78) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z5201 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z6150,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2848 117),(R Z7430 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z311,(R Z4511 u127 127),Z311,Z311⟩,⟨Z1163,(R Z5376 u106 106),Z1163,Z1163⟩,⟨(R u121 Z2121 121),Z6450,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7750 u30 30) u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4754 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5663 u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6760 u46 46),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3527⟩,⟨⟨(R u79 Z749 79),(R Z4870 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R Z5795 u127 127),Z1712,Z1712⟩,⟨Z2669,(R Z7108 u30 30),Z2669,Z2669⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4198,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),Z5259,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1970,Z6224,Z1970,Z1970⟩,⟨(R u57 Z2916 57),(R Z7484 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4560 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1215 120),(R Z5407 u127 127),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2207,Z6514,Z2207,Z2207⟩,⟨Z3327,(R Z7849 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4777 u78 78) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1469 u30 30),(R Z5686 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2426 u15 15),(R Z6835 u46 46),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3591⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4896 u78 78) u126 126),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1788,(R (R Z5837 u126 126) u127 127),Z1788,Z1788⟩,⟨(R u53 Z2722 53),Z7191,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R Z5137 u127 127),Z908,Z908⟩,⟨(R u4 Z1834 4),Z5994,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z7275,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4294,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1107,(R (R Z5296 u112 112) u126 126),Z1107,Z1107⟩,⟨Z2013,Z6314,Z2013,Z2013⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7648 u30 30) u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4624 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R (R Z5544 u106 106) u112 112),Z1302,Z1302⟩,⟨Z2249,Z6618,Z2249,Z2249⟩,Z3413⟩,⟨⟨Z644,(R (R Z4819 u78 78) u112 112),Z644,Z644⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5730 u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6942 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4016 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),Z5166,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1874 53),Z6078,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,(R Z7353 u30 30),Z2806,Z2806⟩⟩,⟨⟨Z270,(R Z4414 u126 126),Z270,Z270⟩,⟨Z1128,Z5354,Z1128,Z1128⟩,⟨(R Z2056 u56 56),Z6378,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7708 u46 46),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4689 u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1339,(R (R Z5571 u112 112) u127 127),Z1339,Z1339⟩,⟨Z2323,Z6682,Z2323,Z2323⟩,Z3472⟩,⟨⟨(R u79 Z737 79),(R Z4854 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5766 u106 106) u126 126),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2611,(R Z7058 u30 30),Z2611,Z2611⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4150 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z5224,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R u128 (R u120 Z2896 120) 128),(R Z7447 u30 30),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨(R u79 Z322 79),Z4522,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1174,Z5382,Z1174,Z1174⟩,⟨(R u121 Z2128 121),Z6466,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7756 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4760 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1405 32),(R Z5667 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2401,(R Z6775 u46 46),Z2401,Z2401⟩,Z3536⟩,⟨⟨(R u79 Z753 79),(R (R Z4876 u78 78) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1735,(R (R Z5801 u112 112) u127 127),Z1735,Z1735⟩,⟨(R u120 Z2693 120),(R Z7128 u30 30),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4218,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R Z5267 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z6246,Z1974,Z1974⟩,⟨(R u57 Z2921 57),(R Z7526 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4584 u106 106) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),Z5523,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2216,(R Z6534 u30 30),Z2216,Z2216⟩,Z3341⟩,⟨⟨(R u68 Z590 68),(R Z4785 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,(R Z5697 u127 127),Z1473,Z1473⟩,⟨(R u79 Z2445 79),(R Z6845 u30 30),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3596⟩,⟨⟨(R u65 Z843 65),Z5065,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,(R (R Z5845 u112 112) u126 126),Z1802,Z1802⟩,⟨(R u53 Z2728 53),(R Z7211 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,(R Z5148 u106 106),Z915,Z915⟩,⟨(R u68 Z1848 68),Z6010,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z7288 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4378,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1114,(R Z5305 u126 126),Z1114,Z1114⟩,⟨Z2022,Z6330,Z2022,Z2022⟩,⟨(R u57 Z2953 57),(R Z7663 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4646 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1314 u30 30),Z5551,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2267 u60 60),(R Z6638 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3425⟩,⟨⟨Z654,(R (R Z4825 u78 78) u127 127),Z654,Z654⟩,⟨(R u32 Z1562 32),(R (R Z5736 u112 112) u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2560,(R Z6978 u46 46),Z2560,Z2560⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R Z4028 u78 78),Z35,Z35⟩,⟨(R u4 Z976 4),(R (R Z5177 u112 112) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),Z6110,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2820 53),(R Z7379 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4474 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1137,(R Z5363 u106 106),Z1137,Z1137⟩,⟨(R u120 Z2066 120),Z6394,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7728 u46 46),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4702 u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1370 91),(R Z5579 u126 126),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2330,Z6716,Z2330,Z2330⟩,Z3489⟩,⟨⟨(R u79 Z741 79),(R (R Z4860 u78 78) u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1680,(R (R (R Z5772 u106 106) u112 112) u126 126),Z1680,Z1680⟩,⟨Z2635,Z7071,Z2635,Z2635⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4167,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5228 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),(R Z6194 u30 30),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z7451 u30 30),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨Z334,Z4536,Z334,Z334⟩,⟨Z1179,(R Z5388 u126 126),Z1179,Z1179⟩,⟨(R Z2159 u46 46),(R Z6480 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3233 u64 64),(R (R Z7764 u30 30) u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4766 u78 78) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1423 91),(R Z5673 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2406,Z6787,Z2406,Z2406⟩,Z3566⟩,⟨⟨(R u79 Z757 79),(R (R Z4882 u78 78) u127 127),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1760 u106 106),(R Z5817 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 Z2699 120),(R Z7135 u30 30),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4226 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R (R Z5275 u106 106) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1982,Z6266,Z1982,Z1982⟩,⟨(R u57 Z2928 57),(R Z7562 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4590,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1253 57),Z5527,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2224,(R Z6550 u30 30),Z2224,Z2224⟩,Z3355⟩,⟨⟨Z605,(R Z4790 u78 78),Z605,Z605⟩,⟨Z1481,(R (R Z5710 u106 106) u112 112),Z1481,Z1481⟩,⟨Z2463,(R Z6870 u46 46),Z2463,Z2463⟩,Z3615⟩,⟨⟨Z864,(R Z5081 u112 112),Z864,Z864⟩,⟨Z1813,(R (R Z5862 u126 126) u127 127),Z1813,Z1813⟩,⟨(R u53 Z2736 53),Z7235,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3994 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u27 27),(R (R Z5155 u106 106) u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),Z6022,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z7303 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z4386,Z228,Z228⟩,⟨Z1118,(R Z5330 u106 106),Z1118,Z1118⟩,⟨Z2027,Z6342,Z2027,Z2027⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7682 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z450,(R (R Z4666 u112 112) u126 126),Z450,Z450⟩,⟨Z1326,(R Z5558 u127 127),Z1326,Z1326⟩,⟨(R (R Z2290 u106 106) u112 112),Z6654,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3441⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4842 u78 78) u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R Z5752 u126 126) u127 127),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2582,(R Z6996 u30 30),Z2582,Z2582⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4042 u78 78) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5192 u126 126) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),(R Z6130 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7407 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z302 u15 15),Z4491,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1157,(R Z5372 u127 127),Z1157,Z1157⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7738 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4729 u126 126) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u91 Z1378 91),Z5655,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2345,Z6736,Z2345,Z2345⟩,Z3500⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1698 65),(R (R (R Z5788 u106 106) u126 126) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u123 123),(R Z7085 u30 30),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4182 u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R Z5234 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,⟨(R u120 Z2904 120),Z7471,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4551 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1184 32),(R Z5396 u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2194,Z6498,Z2194,Z2194⟩,⟨Z3317,(R Z7833 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z574 68),(R Z4773 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1435 124),(R Z5679 u127 127),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2413,(R Z6819 u30 30),Z2413,Z2413⟩,Z3582⟩,⟨⟨(R u32 Z774 32),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1764 u106 106),Z5823,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 Z2707 124),(R Z7163 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4246 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1097 u30 30),Z5280,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1995,(R Z6280 u46 46),Z1995,Z1995⟩,⟨(R u121 Z2933 121),(R Z7591 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4598,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),Z5533,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u123 123),(R Z6562 u30 30),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3373⟩,⟨⟨Z619,(R Z4794 u78 78),Z619,Z619⟩,⟨Z1497,(R Z5718 u112 112),Z1497,Z1497⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6897 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3633⟩,⟨⟨Z887,Z5106,Z887,Z887⟩,⟨Z1817,Z5962,Z1817,Z1817⟩,⟨(R u117 Z2740 117),(R Z7250 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,(R Z5128 u106 106),Z901,Z901⟩,⟨(R u4 Z1828 4),Z5982,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z7261 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4278,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1103,(R Z5290 u126 126),Z1103,Z1103⟩,⟨Z2009,Z6302,Z2009,Z2009⟩,⟨(R u121 Z2942 121),(R Z7643 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4618 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5541 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,Z3385⟩,⟨⟨(R u79 Z639 79),(R (R Z4816 u78 78) u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1548 u96 96) u126 126),(R Z5725 u112 112),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6934,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4011 u78 78) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z954 91),(R Z5163 u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1864 68),Z6054,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),(R Z7339 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z254,Z4402,Z254,Z254⟩,⟨Z1125,(R Z5339 u127 127),Z1125,Z1125⟩,⟨Z2052,Z6366,Z2052,Z2052⟩,⟨(R u57 Z3013 57),(R (R Z7693 u30 30) u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4672 u112 112) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1336,(R Z5566 u112 112),Z1336,Z1336⟩,⟨(R Z2320 u46 46),(R Z6674 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3469⟩,⟨⟨(R u79 Z734 79),(R Z4851 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1614 32),(R (R Z5761 u106 106) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2607,Z7042,Z2607,Z2607⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4122,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z5206 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z6154 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z7434 u30 30),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4514 u106 106),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1164,(R Z5377 u106 106),Z1164,Z1164⟩,⟨(R u121 Z2123 121),(R Z6454 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7751 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z546,(R Z4756 u78 78),Z546,Z546⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5664 u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z6761,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,Z3530⟩,⟨⟨(R u79 Z750 79),(R Z4871 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1720,(R Z5796 u112 112),Z1720,Z1720⟩,⟨Z2670,(R Z7114 u46 46),Z2670,Z2670⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4206,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),Z5260,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,Z6226,Z1971,Z1971⟩,⟨(R u57 Z2917 57),(R Z7508 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4566 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1218 120),(R (R Z5417 u126 126) u127 127),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2210,(R Z6518 u46 46),Z2210,Z2210⟩,Z3331⟩,⟨⟨(R u68 Z586 68),(R Z4779 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1470 u30 30),(R Z5688 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2438,(R Z6839 u30 30),Z2438,Z2438⟩,Z3593⟩,⟨⟨(R u1 Z814 1),(R (R Z4897 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5838 u112 112),Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R Z7192 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z911,Z5139,Z911,Z911⟩,⟨(R u4 Z1836 4),Z5998,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R Z7279 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4306 u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1108,(R (R Z5297 u112 112) u127 127),Z1108,Z1108⟩,⟨Z2014,Z6318,Z2014,Z2014⟩,⟨Z2946,(R Z7649 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),Z4632,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1310 u30 30),(R Z5546 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2255,Z6622,Z2255,Z2255⟩,Z3417⟩,⟨⟨Z645,(R Z4820 u78 78),Z645,Z645⟩,⟨Z1553,(R Z5731 u127 127),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6961 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4020 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z5171 u127 127),Z966,Z966⟩,⟨(R u53 Z1879 53),(R Z6086 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),(R Z7357 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4415 u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1129,(R Z5356 u112 112),Z1129,Z1129⟩,⟨Z2057,Z6382,Z2057,Z2057⟩,⟨(R u124 Z3094 124),Z7715,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4690 u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1340,Z5572,Z1340,Z1340⟩,⟨Z2325,(R Z6690 u46 46),Z2325,Z2325⟩,Z3477⟩,⟨⟨(R u79 Z738 79),(R (R Z4857 u78 78) u126 126),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5767 u106 106) u127 127),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2622,(R Z7064 u46 46),Z2622,Z2622⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4154,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5225 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z6174,Z1937,Z1937⟩,⟨(R u120 Z2897 120),(R Z7448 u30 30),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z323,Z4524,Z323,Z323⟩,⟨Z1176,(R Z5383 u112 112),Z1176,Z1176⟩,⟨(R Z2131 u106 106),Z6470,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7759 u30 30) u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4761 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),(R (R Z5670 u106 106) u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2402,Z6776,Z2402,Z2402⟩,Z3540⟩,⟨⟨(R u79 Z754 79),(R Z4877 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1738,(R Z5806 u127 127),Z1738,Z1738⟩,⟨(R u124 Z2694 124),(R Z7132 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4220,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R Z5268 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z6250,Z1975,Z1975⟩,⟨(R u57 Z2922 57),(R (R Z7527 u30 30) u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4586 u106 106) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,Z5524,Z1235,Z1235⟩,⟨Z2217,(R Z6536 u30 30),Z2217,Z2217⟩,Z3351⟩,⟨⟨(R u68 Z592 68),(R Z4787 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1475,(R (R Z5707 u126 126) u127 127),Z1475,Z1475⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6846 u30 30),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3611⟩,⟨⟨(R u65 Z845 65),(R Z5066 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,(R (R Z5846 u112 112) u127 127),Z1803,Z1803⟩,⟨(R u53 Z2729 53),Z7212,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3971 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5149 u106 106),Z917,Z917⟩,⟨(R u68 Z1851 68),(R Z6014 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z7290,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4380,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1115,(R (R Z5312 u126 126) u127 127),Z1115,Z1115⟩,⟨Z2024,(R Z6334 u46 46),Z2024,Z2024⟩,⟨(R u57 Z2954 57),Z7665,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4647 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1319,(R Z5552 u112 112),Z1319,Z1319⟩,⟨(R Z2268 u60 60),(R Z6640 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3427⟩,⟨⟨Z657,(R (R Z4839 u78 78) u106 106),Z657,Z657⟩,⟨Z1568,(R (R Z5737 u112 112) u127 127),Z1568,Z1568⟩,⟨Z2573,(R Z6982 u30 30),Z2573,Z2573⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4030 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),Z5178,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1893,Z6114,Z1893,Z1893⟩,⟨(R u53 Z2821 53),(R Z7384 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4478,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1146,Z5364,Z1146,Z1146⟩,⟨(R u120 Z2068 120),Z6402,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3098 124),(R Z7735 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4704 u126 126),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1372 91),(R Z5580 u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2336,Z6719,Z2336,Z2336⟩,Z3491⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1689 65),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R Z7072 u30 30),Z2639,Z2639⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4168,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),Z5229,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z6202,Z1954,Z1954⟩,⟨(R u120 Z2901 120),(R Z7457 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4546 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1180,(R Z5389 u127 127),Z1180,Z1180⟩,⟨(R Z2161 u46 46),Z6482,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7791 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4767 u78 78) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5674,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2407,(R Z6789 u46 46),Z2407,Z2407⟩,Z3568⟩,⟨⟨Z758,(R (R Z4883 u78 78) u112 112),Z758,Z758⟩,⟨Z1761,(R Z5818 u112 112),Z1761,Z1761⟩,⟨(R u124 Z2700 124),(R Z7141 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4228 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1070,(R (R Z5276 u106 106) u127 127),Z1070,Z1070⟩,⟨Z1984,Z6270,Z1984,Z1984⟩,⟨(R u57 Z2929 57),(R Z7568 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4592,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1254 57),(R Z5530 u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2226,(R (R Z6554 u30 30) u46 46),Z2226,Z2226⟩,Z3357⟩,⟨⟨Z607,(R Z4791 u78 78),Z607,Z607⟩,⟨Z1487,(R (R Z5715 u106 106) u126 126),Z1487,Z1487⟩,⟨Z2472,(R Z6874 u46 46),Z2472,Z2472⟩,Z3619⟩,⟨⟨Z879,(R Z5087 u127 127),Z879,Z879⟩,⟨Z1814,(R (R Z5868 u126 126) u127 127),Z1814,Z1814⟩,⟨(R u117 Z2737 117),(R Z7238 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3996 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u27 27),(R (R Z5156 u106 106) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1859 68),Z6030,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z7304,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z248,Z4388,Z248,Z248⟩,⟨Z1119,Z5331,Z1119,Z1119⟩,⟨Z2028,Z6350,Z2028,Z2028⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7683 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z456,(R (R Z4668 u112 112) u126 126),Z456,Z456⟩,⟨Z1328,(R Z5559 u112 112),Z1328,Z1328⟩,⟨Z2295,(R Z6658 u46 46),Z2295,Z2295⟩,Z3445⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4843 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u79 Z1593 79),(R Z5753 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2585,(R (R Z6997 u30 30) u46 46),Z2585,Z2585⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4044 u78 78) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z5197,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z6138,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7413 u30 30),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4508 u126 126),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1158,(R Z5373 u106 106),Z1158,Z1158⟩,⟨(R u57 Z2086 57),Z6426,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7739 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4730 u126 126) u127 127),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),(R Z5656 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2346,(R Z6738 u30 30),Z2346,Z2346⟩,Z3501⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1700 65),(R Z5789 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u123 123),Z7087,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4183 u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1030 53),(R Z5248 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1965,(R Z6218 u46 46),Z1965,Z1965⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z7475 u46 46),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4552 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1196 32),(R Z5398 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2195,Z6502,Z2195,Z2195⟩,⟨Z3319,(R Z7837 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4774 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1436 124),(R Z5680 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2415,Z6823,Z2415,Z2415⟩,Z3585⟩,⟨⟨(R u32 Z777 32),(R Z4889 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1765,(R Z5826 u126 126),Z1765,Z1765⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7167 u46 46),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3800⟩⟩,⟨⟨⟨Z175,(R Z4250 u127 127),Z175,Z175⟩,⟨(R Z1098 u30 30),(R Z5283 u126 126),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1998,Z6282,Z1998,Z1998⟩,⟨(R u121 Z2934 121),(R (R Z7593 u30 30) u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z384,Z4602,Z384,Z384⟩,⟨(R u121 Z1271 121),Z5534,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u123 123),Z6570,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3375⟩,⟨⟨(R Z620 u15 15),(R (R Z4797 u78 78) u126 126),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1498,Z5719,Z1498,Z1498⟩,⟨(R (R Z2478 u46 46) u64 64),Z6904,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3637⟩,⟨⟨Z894,(R Z5108 u112 112),Z894,Z894⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R Z7251 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z903,Z5129,Z903,Z903⟩,⟨(R u4 Z1831 4),Z5986,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z7262,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4280,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1104,(R Z5291 u127 127),Z1104,Z1104⟩,⟨Z2010,Z6306,Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R Z7646 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4620 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5542 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z6614 u46 46),Z2243,Z2243⟩,Z3386⟩,⟨⟨(R u79 Z640 79),(R Z4817 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z5726,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6936 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4012 u78 78) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R Z5164 u127 127),Z956,Z956⟩,⟨Z1865,Z6070,Z1865,Z1865⟩,⟨(R u117 Z2786 117),(R Z7343 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z257,Z4404,Z257,Z257⟩,⟨Z1126,Z5352,Z1126,Z1126⟩,⟨(R Z2053 u56 56),Z6370,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7694 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4674,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1337,(R Z5567 u112 112),Z1337,Z1337⟩,⟨Z2321,(R Z6676 u46 46),Z2321,Z2321⟩,Z3470⟩,⟨⟨(R u79 Z735 79),(R (R Z4852 u78 78) u112 112),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1623 32),(R Z5762 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2608,(R Z7049 u46 46),Z2608,Z2608⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4142,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5207 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z6156 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u128 (R u120 Z2893 120) 128),(R Z7440 u46 46),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨(R u79 Z316 79),Z4518,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1165,(R (R Z5380 u106 106) u126 126),Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z6458,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7754 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4758 u78 78) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5665 u106 106) u112 112),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6767,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,Z3531⟩,⟨⟨(R u79 Z751 79),(R (R Z4874 u78 78) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1729,(R Z5797 u112 112),Z1729,Z1729⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7118 u30 30),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4210,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R Z5261 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1972,Z6234,Z1972,Z1972⟩,⟨(R u57 Z2918 57),(R Z7518 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4570 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1221 120),Z5521,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2212,(R Z6520 u46 46),Z2212,Z2212⟩,Z3337⟩,⟨⟨(R u68 Z587 68),(R (R Z4782 u78 78) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1471 u30 30),(R (R Z5691 u112 112) u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u79 Z2440 79),(R Z6843 u30 30),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3594⟩,⟨⟨Z833,(R (R (R Z4903 u78 78) u126 126) u127 127),Z833,Z833⟩,⟨Z1792,(R (R Z5841 u112 112) u126 126),Z1792,Z1792⟩,⟨(R u53 Z2725 53),(R Z7198 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,Z5142,Z913,Z913⟩,⟨(R u4 Z1837 4),Z6002,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7280,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4310 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1110,Z5298,Z1110,Z1110⟩,⟨Z2016,Z6322,Z2016,Z2016⟩,⟨(R u57 Z2951 57),(R Z7656 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4644 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1311 u30 30),(R (R Z5549 u106 106) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2264,Z6630,Z2264,Z2264⟩,Z3422⟩,⟨⟨(R Z650 u78 78),(R Z4821 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1555 32),(R Z5732 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6972 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4023 u78 78) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,(R Z5172 u112 112),Z970,Z970⟩,⟨(R u53 Z1885 53),Z6094,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),(R (R Z7358 u30 30) u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4418 u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1134,(R Z5361 u126 126),Z1134,Z1134⟩,⟨(R u120 Z2059 120),(R Z6386 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7723 u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z493,(R Z4691 u127 127),Z493,Z493⟩,⟨(R u91 Z1368 91),(R Z5575 u126 126),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2326,(R Z6692 u46 46),Z2326,Z2326⟩,Z3481⟩,⟨⟨(R u79 Z739 79),(R (R Z4858 u78 78) u127 127),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5768 u106 106) u112 112),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2623,Z7065,Z2623,Z2623⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4156,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z5226,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),Z6178,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2898 120),(R (R Z7449 u30 30) u46 46),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4526 u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1177,Z5384,Z1177,Z1177⟩,⟨Z2151,Z6474,Z2151,Z2151⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7760 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4762 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z5671 u106 106) u127 127),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2403,Z6781,Z2403,Z2403⟩,Z3550⟩,⟨⟨(R u79 Z755 79),(R Z4878 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1744,(R Z5809 u126 126),Z1744,Z1744⟩,⟨(R u124 (R u120 Z2697 120) 124),(R (R Z7133 u30 30) u46 46),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4222,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R Z5269 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,(R Z6254 u30 30),Z1976,Z1976⟩,⟨(R u57 Z2926 57),(R Z7535 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4587 u106 106) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R Z5525 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,(R Z6538 u30 30),Z2220,Z2220⟩,Z3352⟩,⟨⟨Z595,(R Z4788 u78 78),Z595,Z595⟩,⟨Z1476,(R Z5708 u106 106),Z1476,Z1476⟩,⟨Z2459,(R Z6852 u46 46),Z2459,Z2459⟩,Z3613⟩,⟨⟨(R u65 Z849 65),Z5067,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R (R (R Z5852 u112 112) u126 126) u127 127),Z1805,Z1805⟩,⟨(R u53 Z2732 53),Z7224,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3982 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u27 27),(R (R Z5150 u106 106) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),(R Z6016 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z7295,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4382 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1116,Z5328,Z1116,Z1116⟩,⟨Z2025,(R Z6336 u46 46),Z2025,Z2025⟩,⟨(R u57 Z2955 57),Z7670,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R Z4648 u127 127),Z436,Z436⟩,⟨Z1320,Z5554,Z1320,Z1320⟩,⟨(R u124 Z2276 124),Z6642,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3428⟩,⟨⟨Z663,(R Z4840 u78 78),Z663,Z663⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5742 u127 127),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2576,(R Z6992 u30 30),Z2576,Z2576⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z5181 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),Z6118,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2822 53),(R Z7388 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,(R Z4486 u112 112),Z281,Z281⟩,⟨Z1151,Z5368,Z1151,Z1151⟩,⟨(R u120 Z2072 120),Z6406,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7736 u30 30),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z523,(R Z4706 u127 127),Z523,Z523⟩,⟨(R u91 Z1373 91),(R (R Z5586 u126 126) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2342,(R Z6727 u46 46),Z2342,Z2342⟩,Z3495⟩,⟨⟨(R u79 Z743 79),(R (R Z4862 u78 78) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1692 65),(R (R Z5778 u106 106) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R Z7078 u46 46),Z2649,Z2649⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4170,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1018,Z5230,Z1018,Z1018⟩,⟨Z1959,Z6206,Z1959,Z1959⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z7464 u46 46),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4548 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1181,(R Z5390 u112 112),Z1181,Z1181⟩,⟨Z2189,Z6486,Z2189,Z2189⟩,⟨(R Z3235 u64 64),(R Z7792 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4770 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5675,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2409,Z6790,Z2409,Z2409⟩,Z3569⟩,⟨⟨(R u32 Z770 32),(R (R Z4884 u78 78) u112 112),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1762 u106 106),(R (R Z5821 u112 112) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z7154 u46 46),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4230,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,Z5277,Z1076,Z1076⟩,⟨Z1985,Z6274,Z1985,Z1985⟩,⟨(R u121 Z2931 121),(R Z7578 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4594 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5531 u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2228,(R (R Z6556 u30 30) u46 46),Z2228,Z2228⟩,Z3359⟩,⟨⟨Z609,(R (R Z4792 u78 78) u112 112),Z609,Z609⟩,⟨Z1495,(R (R Z5716 u106 106) u127 127),Z1495,Z1495⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6878 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3620⟩,⟨⟨Z882,Z5103,Z882,Z882⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨(R u117 Z2738 117),Z7245,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4003 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z945 91),Z5157,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1860 68),Z6034,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7316 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z249,Z4392,Z249,Z249⟩,⟨Z1120,(R Z5333 u112 112),Z1120,Z1120⟩,⟨Z2029,Z6354,Z2029,Z2029⟩,⟨(R u121 Z2981 121),(R Z7688 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z459,(R (R Z4669 u112 112) u127 127),Z459,Z459⟩,⟨Z1330,Z5561,Z1330,Z1330⟩,⟨(R Z2316 u46 46),(R Z6660 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3446⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4848 u78 78) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5754 u106 106) u112 112),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2602,(R Z6998 u30 30),Z2602,Z2602⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4046 u78 78) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z5198 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z6142,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2844 117),(R Z7424 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4509 u127 127),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1160,(R Z5374 u106 106),Z1160,Z1160⟩,⟨(R u57 Z2089 57),(R Z6434 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7744 u30 30) u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4731 u126 126) u127 127),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5661 u126 126),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2347,(R Z6744 u46 46),Z2347,Z2347⟩,Z3503⟩,⟨⟨(R u79 Z747 79),(R Z4868 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1703 65),Z5790,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u123 123),(R Z7091 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4186 u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),Z5249,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1966,(R Z6220 u46 46),Z1966,Z1966⟩,⟨(R u120 Z2908 120),(R Z7479 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4554 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1205 u56 56),(R (R Z5401 u112 112) u126 126),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2196,Z6506,Z2196,Z2196⟩,⟨Z3321,(R Z7843 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z580 68),(R Z4775 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z5682,Z1447,Z1447⟩,⟨Z2418,(R Z6825 u46 46),Z2418,Z2418⟩,Z3586⟩,⟨⟨(R u32 Z778 32),(R (R Z4892 u78 78) u126 126),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1782,(R Z5827 u127 127),Z1782,Z1782⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7168 u46 46),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4252 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1100 u30 30),(R Z5284 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2004,Z6286,Z2004,Z2004⟩,⟨(R u121 Z2939 121),(R Z7594 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,Z4604,Z387,Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5535 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2239 u123 123),(R Z6586 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3376⟩,⟨⟨(R Z621 u15 15),(R (R Z4798 u78 78) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1499,Z5720,Z1499,Z1499⟩,⟨(R (R Z2480 u46 46) u64 64),Z6910,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3641⟩,⟨⟨Z895,Z5109,Z895,Z895⟩,⟨(R u4 Z1822 4),Z5970,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R Z7252 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z905,(R Z5131 u112 112),Z905,Z905⟩,⟨(R u4 Z1833 4),(R Z5990 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z7269,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4290,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1105,(R Z5293 u112 112),Z1105,Z1105⟩,⟨Z2012,(R Z6310 u30 30),Z2012,Z2012⟩,⟨(R u121 Z2944 121),(R Z7647 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4622 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5543 u106 106),Z1288,Z1288⟩,⟨Z2247,(R Z6616 u46 46),Z2247,Z2247⟩,Z3412⟩,⟨⟨(R u79 Z641 79),(R Z4818 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z5727,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6940,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4014 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R Z5165 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R u117 Z2789 117),(R Z7349 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z264,(R Z4413 u126 126),Z264,Z264⟩,⟨Z1127,(R Z5353 u106 106),Z1127,Z1127⟩,⟨(R Z2055 u56 56),Z6374,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7701 u46 46),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4686 u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,(R (R Z5570 u112 112) u126 126),Z1338,Z1338⟩,⟨Z2322,Z6678,Z2322,Z2322⟩,Z3471⟩,⟨⟨(R u79 Z736 79),(R Z4853 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5763 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2610,Z7056,Z2610,Z2610⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4143,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z5223,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1919,Z6158,Z1919,Z1919⟩,⟨(R u128 (R u120 Z2894 120) 128),(R Z7444 u30 30),(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨(R u79 Z321 79),Z4520,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1167,(R (R Z5381 u106 106) u127 127),Z1167,Z1167⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7755 u30 30) u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4759 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R Z5666 u106 106),Z1394,Z1394⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z6769 u30 30),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,Z3534⟩,⟨⟨(R u79 Z752 79),(R (R Z4875 u78 78) u127 127),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1734,(R (R Z5800 u112 112) u126 126),Z1734,Z1734⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7124 u46 46),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4214 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R Z5266 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1973,Z6238,Z1973,Z1973⟩,⟨(R u57 Z2920 57),(R Z7522 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4582 u106 106) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1224 120),(R Z5522 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2215,Z6526,Z2215,Z2215⟩,Z3339⟩,⟨⟨(R u68 Z589 68),(R (R Z4783 u78 78) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1472 u30 30),(R (R Z5692 u112 112) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u79 Z2442 79),(R (R Z6844 u30 30) u46 46),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3595⟩,⟨⟨(R u65 Z840 65),Z5059,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,(R (R Z5842 u112 112) u127 127),Z1796,Z1796⟩,⟨(R u53 Z2726 53),Z7199,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R Z5147 u127 127),Z914,Z914⟩,⟨(R u4 Z1838 4),Z6006,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R Z7283 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4312 u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1113,(R Z5302 u127 127),Z1113,Z1113⟩,⟨Z2021,Z6326,Z2021,Z2021⟩,⟨(R u57 Z2952 57),Z7661,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4645 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1313 u30 30),(R (R Z5550 u106 106) u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2266 u60 60),Z6634,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3424⟩,⟨⟨Z653,(R (R Z4824 u78 78) u126 126),Z653,Z653⟩,⟨(R u32 Z1557 32),(R Z5733 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6976,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4024 u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z5176 u112 112) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z6106,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2819 53),(R Z7366 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z277,Z4470,Z277,Z277⟩,⟨Z1135,(R Z5362 u127 127),Z1135,Z1135⟩,⟨(R u120 Z2062 120),(R Z6388 u46 46),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7727 u46 46),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4692 u127 127),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1369 91),(R Z5576 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2328,(R Z6694 u46 46),Z2328,Z2328⟩,Z3488⟩,⟨⟨(R u79 Z740 79),(R (R Z4859 u78 78) u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u1 Z1663 1),(R (R Z5769 u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z7070,Z2634,Z2634⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4166,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z5227,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u46 46),Z6186,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z7450 u30 30),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z330,(R Z4528 u112 112),Z330,Z330⟩,⟨Z1178,Z5385,Z1178,Z1178⟩,⟨(R Z2157 u46 46),(R Z6478 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3232 u64 64),(R (R Z7763 u30 30) u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4763 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1422 91),Z5672,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2404,(R Z6783 u30 30),Z2404,Z2404⟩,Z3563⟩,⟨⟨(R u79 Z756 79),(R (R Z4881 u78 78) u126 126),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1750,(R (R Z5816 u126 126) u127 127),Z1750,Z1750⟩,⟨(R u120 Z2698 120),(R Z7134 u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4224,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R (R Z5270 u106 106) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z6262,Z1977,Z1977⟩,⟨(R u57 Z2927 57),(R Z7557 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4588 u106 106) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1245 57),Z5526,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2222,(R Z6546 u30 30),Z2222,Z2222⟩,Z3353⟩,⟨⟨Z599,(R (R Z4789 u78 78) u106 106),Z599,Z599⟩,⟨Z1479,(R Z5709 u106 106),Z1479,Z1479⟩,⟨Z2461,Z6856,Z2461,Z2461⟩,Z3614⟩,⟨⟨Z859,Z5079,Z859,Z859⟩,⟨Z1808,(R Z5856 u127 127),Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R Z7234 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3984 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R Z5151 u106 106),Z940,Z940⟩,⟨(R u68 Z1854 68),Z6018,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z7297 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,(R Z4384 u106 106),Z225,Z225⟩,⟨Z1117,Z5329,Z1117,Z1117⟩,⟨Z2026,Z6338,Z2026,Z2026⟩,⟨(R u57 Z2956 57),Z7676,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z440,(R Z4656 u112 112),Z440,Z440⟩,⟨Z1325,(R Z5557 u126 126),Z1325,Z1325⟩,⟨(R u124 Z2278 124),Z6646,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3430⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4841 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1590 91),(R Z5745 u126 126),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,(R Z6995 u30 30),Z2581,Z2581⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4041 u78 78) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z5182 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z6122,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7392 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z291,(R Z4488 u112 112),Z291,Z291⟩,⟨Z1156,(R Z5371 u126 126),Z1156,Z1156⟩,⟨(R Z2078 u112 112),Z6418,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7737 u30 30) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4707 u127 127),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1375 91),(R Z5653 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2344,Z6734,Z2344,Z2344⟩,Z3498⟩,⟨⟨(R u79 Z744 79),(R (R Z4863 u78 78) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1694 65),(R (R Z5781 u106 106) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z7079,Z2658,Z2658⟩,Z3750⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4181 u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R Z5233 u126 126),Z1023,Z1023⟩,⟨Z1961,Z6210,Z1961,Z1961⟩,⟨(R u128 (R u120 Z2903 120) 128),(R Z7470 u46 46),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4550 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,(R Z5395 u126 126),Z1182,Z1182⟩,⟨Z2190,(R Z6494 u30 30),Z2190,Z2190⟩,⟨Z3237,(R Z7823 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z566 4),(R Z4772 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5678 u126 126),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2412,(R Z6802 u46 46),Z2412,Z2412⟩,Z3581⟩,⟨⟨(R u32 Z772 32),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1763 u106 106),(R (R Z5822 u112 112) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 Z2704 120),(R Z7159 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4234,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,(R Z5278 u112 112),Z1088,Z1088⟩,⟨Z1986,(R Z6278 u46 46),Z1986,Z1986⟩,⟨(R u121 Z2932 121),(R Z7588 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4596 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),(R Z5532 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,(R Z6558 u30 30),Z2230,Z2230⟩,Z3372⟩,⟨⟨Z618,(R Z4793 u78 78),Z618,Z618⟩,⟨Z1496,Z5717,Z1496,Z1496⟩,⟨(R Z2476 u46 46),(R Z6879 u46 46),(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3629⟩,⟨⟨Z885,(R Z5105 u106 106),Z885,Z885⟩,⟨Z1816,Z5958,Z1816,Z1816⟩,⟨(R u117 Z2739 117),(R Z7248 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4004 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z948 91),(R Z5158 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1862 68),Z6042,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7328 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z250,(R Z4394 u112 112),Z250,Z250⟩,⟨Z1123,Z5335,Z1123,Z1123⟩,⟨Z2030,Z6358,Z2030,Z2030⟩,⟨(R u57 Z3010 57),(R Z7689 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z461,(R (R Z4670 u112 112) u127 127),Z461,Z461⟩,⟨Z1331,(R Z5564 u126 126),Z1331,Z1331⟩,⟨(R Z2318 u46 46),Z6662,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3456⟩,⟨⟨(R u79 Z732 79),(R (R Z4849 u78 78) u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1611 32),(R (R Z5759 u106 106) u126 126),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2605,(R Z7027 u46 46),Z2605,Z2605⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4047 u78 78) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5199,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),Z6146,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2845 117),Z7428,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4510 u127 127),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1161,(R (R Z5375 u106 106) u112 112),Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z6442,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7749 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4732 u126 126) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5662 u127 127),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6745,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3505⟩,⟨⟨(R u79 Z748 79),(R (R Z4869 u78 78) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1706,(R Z5794 u126 126),Z1706,Z1706⟩,⟨Z2666,(R Z7103 u46 46),Z2666,Z2666⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4190,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z5257 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,Z6222,Z1968,Z1968⟩,⟨(R u57 Z2914 57),(R Z7483 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4558 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1212 120),(R (R Z5402 u112 112) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2198,Z6510,Z2198,Z2198⟩,⟨Z3323,(R Z7844 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z581 68),(R Z4776 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1464,(R Z5685 u126 126),Z1464,Z1464⟩,⟨(R Z2423 u15 15),(R Z6829 u30 30),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3589⟩,⟨⟨(R Z780 u15 15),(R (R Z4893 u78 78) u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1787,(R Z5830 u126 126),Z1787,Z1787⟩,⟨(R u53 Z2721 53),(R Z7184 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4274 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1101 u30 30),(R Z5285 u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2007,Z6294,Z2007,Z2007⟩,⟨(R u121 Z2940 121),(R Z7633 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4614 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5537,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2240 u123 123),Z6602,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3382⟩,⟨⟨(R u79 Z637 79),(R Z4814 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1531,(R Z5723 u126 126),Z1531,Z1531⟩,⟨Z2507,(R Z6913 u46 46),Z2507,Z2507⟩,Z3642⟩,⟨⟨Z897,Z5110,Z897,Z897⟩,⟨(R u4 Z1825 4),Z5974,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R (R Z7253 u30 30) u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28515 ok28515)
