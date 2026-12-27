import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34007 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 140750239547452) (lf 90117)) (node (lf 8412526040113757855876) (lf 1026919677798498356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 124806381404208) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 999903580813508628) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1253509) (lf 3309929) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 1144037459110920276) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353681) (lf 138003609157712) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114734831) (lf 999917874599100438) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812111379) (lf 12482723845) (lf 1812111379) (lf 1812111379)) (node (lf 11289668610479358230546) (lf 1022424876948422668) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 103972048106303450790821912) (lf 1153040261258608652) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564533) (lf 122056528592928) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832378011) (lf 15436128358) (lf 14832378011) (lf 14832378011)) (node (lf 1564735) (lf 140752723296278) (lf 1564735) (lf 1564735)) (node (lf 141302345474265) (lf 8117423154432903200782) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326217) (lf 1044926379994841126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138823) (lf 3211591) (lf 127558247841852) (lf 1138823)) (node (lf 3288670247) (lf 1026919679140855860) (lf 3288670247) (lf 3288670247)) (node (lf 6107521035) (lf 124809334456376) (lf 6107521035) (lf 6107521035)) (node (lf 1080992018976014504) (lf 693636810013884438) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10403029131) (lf 3424627) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 125358687682646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995624981) (lf 17181728990) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419363505) (lf 999890387076431898) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46732801122323) (lf 123151745449991) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661720085) (lf 1022407284896333838) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388194831515674) (lf 675618013457858574) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 66528440295481) (lf 7969930276531855818784) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214780943) (lf 6641611587432091074604) (lf 2214780943) (lf 2214780943)) (node (lf 17248542881) (lf 1022407286104293408) (lf 17248542881) (lf 17248542881)) (node (lf 811043) (lf 8117540248023215046670) (lf 811043) (lf 811043)) (node (lf 3227927) (lf 96761050234928) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3408215) (lf 8560280146579838173246) (lf 1220741)) (node (lf 3154485291) (lf 117660227125306) (lf 3154485291) (lf 3154485291)) (node (lf 15906611397) (lf 14898978876) (lf 15906611397) (lf 15906611397)) (node (lf 1941675) (lf 738672806287671318) (lf 1941675) (lf 1941675))) (node (node (lf 3154255887) (lf 3441023) (lf 3154255887) (lf 3154255887)) (node (lf 8781442908838841073806) (lf 126458870415456) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788950) (lf 6493974566855176880140) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974965) (lf 8560262112390119358490) (lf 974965) (lf 974965))) (node (node (lf 14429642899) (lf 1008926169741606919) (lf 14429642899) (lf 14429642899)) (node (lf 16577257623) (lf 140752723230734) (lf 16577257623) (lf 16577257623)) (node (lf 1810651) (lf 720654009731645454) (lf 1810651) (lf 1810651)) (node (lf 14093884496544902529086) (lf 792723698397610020) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15100813465) (lf 126455380754476) (lf 15100813465) (lf 15100813465)) (node (lf 55531042021443) (lf 1130524463487221792) (lf 55531042021443) (lf 55531042021443)) (node (lf 134705543946405) (lf 7010483405318030360596) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326245) (lf 1153035865627951152) (lf 3326245) (lf 3326245)))) (node (node (node (lf 598023) (lf 3342685) (lf 140752388145222) (lf 598023)) (node (lf 26941055131685) (lf 1080983764853276750) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920480632667160590) (lf 1022431477776384068) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1974509) (lf 936831191234347030) (lf 1974509) (lf 1974509))) (node (node (lf 3288604689) (lf 95666572296238) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 139654083887216) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 999895883695128588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 7674638256163890004000) (lf 2056439) (lf 2056439))) (node (node (lf 10805780629) (lf 1035953265466703879) (lf 10805780629) (lf 10805780629)) (node (lf 34638576115739) (lf 1044959918052671508) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287299617) (lf 1153018271159943182) (lf 53332287299617) (lf 53332287299617)) (node (lf 17248952545) (lf 999903581887250468) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274378863047984037892) (lf 117659421818926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 124809469263908) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 792714902304587796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 990899676335603768) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3178813) (lf 122059078811708) (lf 548871)) (node (lf 10846892702916925472774) (lf 963869282075836468) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 1022431476434206768) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205487591464) (lf 1153029266679037972) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1384593) (lf 3457387) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907596) (lf 15301640276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 124809469689944) (lf 6107603027) (lf 6107603027)) (node (lf 17114718383) (lf 1153042460952985622) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422773267) (lf 1144016568389681159) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 1130522263121756172) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 5534689832924518449166) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523817079) (lf 7674701306558673305632) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805747853) (lf 16107217008) (lf 10805747853) (lf 10805747853)) (node (lf 8523341871) (lf 1022413882771505178) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474209) (lf 7305793436785970806798) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293453) (lf 140748628918310) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3408207) (lf 999907981678657598) (lf 1204363)) (node (lf 3825541157) (lf 1035926878395613236) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 17181925432) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 1153006177068728342) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155303) (lf 14362280022) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972254741) (lf 6493893502061884063756) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347121) (lf 140747823579162) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83418980840614172431630340) (lf 688133) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 78071969841166) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610245001371) (lf 8117243010447808053262) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543863466164280) (lf 8117540257918819696672) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228079639) (lf 8486313016404165951532) (lf 4228079639) (lf 4228079639)) (node (lf 17181425824) (lf 124805307629600) (lf 17181425824) (lf 17181425824)) (node (lf 1859747) (lf 1153042460416114702) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 140749299974192) (lf 3408159) (lf 3408159)))) (node (node (node (lf 122887) (lf 3178841) (lf 1153049060707205182) (lf 122887)) (node (lf 3154468875) (lf 8855464078357723643962) (lf 3154468875) (lf 3154468875)) (node (lf 990906280788394124) (lf 127558583386172) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1958059) (lf 7305658333195195957270) (lf 1958059) (lf 1958059))) (node (node (lf 783705509597364358) (lf 810742494416699399) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450033) (lf 1035953266674679908) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 7969714092754625363980) (lf 119311441748119) (lf 119311441748119)) (node (lf 974947) (lf 1153049058291286042) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 14630821978) (lf 2214797335) (lf 2214797335)) (node (lf 135251876954262) (lf 1022405086275698708) (lf 135251876954262) (lf 135251876954262)) (node (lf 140202833862871) (lf 8117288046444081840142) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358953183) (lf 8560081973902582349860) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3422855203) (lf 810743596075876398) (lf 3422855203) (lf 3422855203)) (node (lf 97926681115941660810297348) (lf 140752723378208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 999887088138846228) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309863) (lf 140752387964976) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598021) (lf 3490145) (lf 999920077514702928) (lf 598021)) (node (lf 26941055082509) (lf 126451891093582) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412305) (lf 140752723673156) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941677) (lf 7674701301061115166742) (lf 1941677) (lf 1941677))) (node (node (lf 10805715087) (lf 1144009971924451374) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 1022398488668962828) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 140746884055052) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 1153018272367902752) (lf 2056419) (lf 2056419))) (node (node (lf 3959644179) (lf 1080989263955099748) (lf 3959644179) (lf 3959644179)) (node (lf 94905178115550791936065562) (lf 1022405086409916438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401054597152) (lf 122055320600590) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227907) (lf 1153030367264423972) (lf 3227907) (lf 3227907))) (node (node (lf 125905424130211) (lf 8486529190285791756334) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466154191170060422) (lf 124805710282790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 855765297222058004) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 990910671452045368) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 122059749982268) (lf 286739)) (node (lf 15503532199) (lf 12080283700) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 1044959919931719728) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 8560262109091584475156) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1646761) (lf 3408241) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 131949449314388) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698602707) (lf 140752723837016) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 6493974574551758274586) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 9060679758) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 138003608600588) (lf 12550824099) (lf 12550824099)) (node (lf 119311374549144) (lf 999880490666328078) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523800663) (lf 8560145022098342395936) (lf 8523800663) (lf 8523800663))) (node (node (lf 87971266199692) (lf 1089656) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564847) (lf 1130507970409906202) (lf 1564847) (lf 1564847)) (node (lf 141302345375905) (lf 999907978457432078) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178773) (lf 1153030367398641702) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3211601) (lf 999913479236878398) (lf 1597587)) (node (lf 7046897705) (lf 12080578612) (lf 7046897705) (lf 7046897705)) (node (lf 14832722117) (lf 108858295500860) (lf 14832722117) (lf 14832722117)) (node (lf 811083) (lf 720658407778156566) (lf 811083) (lf 811083))) (node (node (lf 9887652990688889487364) (lf 3473785) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403519221903) (lf 123159932829786) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632852) (lf 5903624713299868942348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 140747823611930) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147925139) (lf 139647037456468) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 1022424877082640398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 6493947546356924235790) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 999920074293477408) (lf 1040507) (lf 1040507))) (node (node (lf 1288063580436119566) (lf 11543363628) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 4765294659) (lf 1022421579755667488) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 675621311992741908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 122057602334768) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1171591) (lf 3342681) (lf 8560262135479863541828) (lf 1171591)) (node (lf 11611234443) (lf 12483231802) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472298741900) (lf 17181925436) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 2056363) (lf 7969786155846221561878) (lf 2056363) (lf 2056363))) (node (node (lf 1187857) (lf 11543085061) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 15301804132) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 7010501415318493364236) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 999889287967440928) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 1026943869403299936) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119897) (lf 81370504724500) (lf 66524279119897) (lf 66524279119897)) (node (lf 1144037465621479638) (lf 7305649321597894688782) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099734106334) (lf 990882084149461028) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013838499) (lf 1026916379263615022) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 124805576065060) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118798918) (lf 7231862348601457147924) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457325) (lf 120952453562424) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598041) (lf 3424613) (lf 1153049061915164752) (lf 598041)) (node (lf 33538124849165) (lf 17046683726) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226540187664) (lf 124809469542470) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584211023) (lf 1153025968278323222) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456909) (lf 98964099989511) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 1130491476795719692) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 140746884087820) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 972865486348288032) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 15301910628) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 124804636573718) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212065) (lf 972855590743670798) (lf 123710025212065) (lf 123710025212065)) (node (lf 3514795) (lf 1153042461892509732) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 8855473078959908634670) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 1022425978204897318) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 990873288056438804) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178809) (lf 140752253059128) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1044953867785797692) (lf 1138821)) (node (lf 15503581351) (lf 8486511179185817124916) (lf 15503581351) (lf 15503581351)) (node (lf 8560262142083443769540) (lf 124807723647032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461608) (lf 1153049057888632852) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1812045835) (lf 3506545) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 8265123247394833252438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 1044959922884509788) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488242360368) (lf 7969714100451206758426) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 1105998) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 1022398488803180558) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696388745191374922) (lf 5903633721598635327502) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2089207) (lf 999906880153747488) (lf 2089207) (lf 2089207))) (node (node (lf 120957017686156) (lf 17046683653) (lf 120957017686156) (lf 120957017686156)) (node (lf 140200551866543) (lf 1022438072027676698) (lf 140200551866543) (lf 140200551866543)) (node (lf 9445746396616225063072) (lf 8117504219226196017166) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3293461) (lf 999917875672842278) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3375445) (lf 999917877283455038) (lf 172037)) (node (lf 11879653541) (lf 963872580610719802) (lf 11879653541) (lf 11879653541)) (node (lf 14027366541) (lf 118753900298300) (lf 14027366541) (lf 14027366541)) (node (lf 1958125) (lf 8117288050842128351254) (lf 1958125) (lf 1958125))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 105015105872015) (lf 131956025983066) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 1153003977374351372) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 1153025968546758682) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5838675991) (lf 14362001413) (lf 5838675991) (lf 5838675991)) (node (lf 12013854871) (lf 1022438071222370318) (lf 12013854871) (lf 12013854871)) (node (lf 1567305453124927572) (lf 999883789201260558) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 2056411) (lf 140752387833888) (lf 2056411) (lf 2056411))) (node (node (lf 6509830169) (lf 123156845821996) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 972865487086747680) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 1153006176934510612) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 1153025970023153712) (lf 3195173) (lf 3195173)))) (node (node (node (lf 57349) (lf 3473755) (lf 999917877820325958) (lf 57349)) (node (lf 12550758563) (lf 8053751886) (lf 12550758563) (lf 12550758563)) (node (lf 61028197523471) (lf 1022435875420307518) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194661) (lf 972859988790149142) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957263) (lf 95666571952174) (lf 5435957263) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 15436021862) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 999890386136907788) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 999890387479085088) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 15033171975) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 1022431474555158548) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 1153012773601722382) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 972867685371576356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 963865983540953134) (lf 1351717) (lf 1351717)) (node (lf 47834057990211) (lf 1022425978070679588) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 1153011674492731412) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440943) (lf 122058541875256) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253511) (lf 3408231) (lf 1044957173837004888) (lf 1253511)) (node (lf 97318390292645) (lf 1026943867054456916) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079633) (lf 140754334302278) (lf 16175079633) (lf 16175079633)) (node (lf 8523735119) (lf 1153030366324899862) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027202705) (lf 12080701492) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 124803965452300) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 8560172032700990390284) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131109) (lf 855771894291857440) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698373275) (lf 1080990363466727526) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 1022438071759241238) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345490641) (lf 140747018305550) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211529) (lf 999895885439959078) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 11677925422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 1044959919260631078) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642341) (lf 936830091722719252) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309881) (lf 936853181466918972) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 972885277557686332) (lf 90119)) (node (lf 1368103) (lf 1035926877187457076) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 855780692867924016) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 8560145015501272629268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1384581) (lf 3342697) (lf 1384581) (lf 1384581)) (node (lf 792728653582860428) (lf 1035953265466703956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898621072) (lf 1044959922079203408) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175194287) (lf 8560262110191096102934) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 12483338298) (lf 3422724115) (lf 3422724115)) (node (lf 1482931) (lf 1022425976460066828) (lf 1482931) (lf 1482931)) (node (lf 103972048137830297584074776) (lf 999920072951300108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852433461) (lf 1044923081459990560) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403094669) (lf 15435874311) (lf 10403094669) (lf 10403094669)) (node (lf 4228341807) (lf 140754333909014) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961569) (lf 999903580410855438) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195149) (lf 140748628885542) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3227975) (lf 17181687868) (lf 1204359)) (node (lf 3825541159) (lf 125356405981236) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 16846143544) (lf 1663171) (lf 1663171)) (node (lf 909421) (lf 7010456384819777716246) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 3506547) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510375) (lf 1035945570093285462) (lf 97318524510375) (lf 97318524510375)) (node (lf 46734814781461) (lf 17181925598) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507191877809) (lf 1153012774407028762) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801155093) (lf 123154362794068) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 1022408384407977998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610379350227) (lf 7010438366023221690382) (lf 122610379350227) (lf 122610379350227)) (node (lf 66528305946681) (lf 999913477223612448) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228128791) (lf 95669054717996) (lf 4228128791) (lf 4228128791)) (node (lf 17248428193) (lf 1022408385615937568) (lf 17248428193) (lf 17248428193)) (node (lf 1876195) (lf 999917874062229518) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 855780690384846896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3424599) (lf 1153042463637340222) (lf 1351813)) (node (lf 3959791659) (lf 8855419042361449857082) (lf 3959791659) (lf 3959791659)) (node (lf 14832672909) (lf 15235530812) (lf 14832672909) (lf 14832672909)) (node (lf 1958115) (lf 999889287296352278) (lf 1958115) (lf 1958115))) (node (node (lf 5301739535) (lf 3473791) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959783715651726) (lf 131956428636256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511405016791359471638) (lf 7231844329804901122060) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958563) (lf 1153040262198132762) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 1008926172358901850) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 104465551376534) (lf 140754333843470) (lf 104465551376534) (lf 104465551376534)) (node (lf 1843421) (lf 7010483402019495477262) (lf 1843421) (lf 1843421)) (node (lf 1720444884832141374) (lf 7010555471708161441828) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1319057) (lf 131952938975276) (lf 1319057) (lf 1319057)) (node (lf 55531042054213) (lf 124809469231136) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 7231844334202947633172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162407) (lf 999917876343930928) (lf 3162407) (lf 3162407)))) (node (node (node (lf 139269) (lf 3318163) (lf 999917878491414608) (lf 139269)) (node (lf 26941055131661) (lf 14630469710) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1022435875822960708) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 972859988790181910) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 11678031918) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 17046683768) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 1153018271025725452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 7969786161343779700768) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 1035953267681312868) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 140752723279892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401323098192) (lf 78069352562702) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304291786976) (lf 8560145024297365651492) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 88255274414891845003001860) (lf 8855419035764380090414) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 1044959919126413348) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 7969786154746709934100) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244337) (lf 122059078811704) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 140750776483900) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1008905279020630068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 1022435874480783408) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 999907978860085268) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1646737) (lf 3539307) (lf 1646737) (lf 1646737)) (node (lf 1062944631225090188) (lf 1080990361923141716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 138003609223256) (lf 6107619411) (lf 6107619411)) (node (lf 1144046262788341934) (lf 1044957169407819798) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10134659219) (lf 123154362794062) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 1022438071088152588) (lf 1532083) (lf 1532083)) (node (lf 123159866687688) (lf 666610814203101198) (lf 123159866687688) (lf 123159866687688)) (node (lf 8121147495) (lf 7969849211738563002400) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832378005) (lf 16107044871) (lf 14832378005) (lf 14832378005)) (node (lf 1564859) (lf 124804904976410) (lf 1564859) (lf 1564859)) (node (lf 141302345441489) (lf 8560172033800502018062) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326221) (lf 999903582021468198) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3440975) (lf 1153030369009254462) (lf 1335435)) (node (lf 7046766629) (lf 126455917625396) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 104460248924220) (lf 14698504331) (lf 14698504331)) (node (lf 1007727) (lf 6125039690877872898070) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 3408249) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 139652339056726) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 7674485122781442850828) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057660081) (lf 855768595756974106) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645284720644) (lf 1089620) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 99517749035156) (lf 124804099702798) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224371956933029675210) (lf 999881590177972238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543863466033208) (lf 999917875270189088) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228079631) (lf 98967589650476) (lf 4228079631) (lf 4228079631)) (node (lf 140750240481440) (lf 87967574491168) (lf 140750240481440) (lf 140750240481440)) (node (lf 1876069) (lf 1044957168870948878) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 855780690384879664) (lf 3490079) (lf 3490079)))) (node (node (node (lf 188423) (lf 3211609) (lf 7674737355146901635140) (lf 188423)) (node (lf 11745468587) (lf 125356808634426) (lf 11745468587) (lf 11745468587)) (node (lf 1062963874826322060) (lf 17180680252) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1859787) (lf 999890386807996438) (lf 1859787) (lf 1859787))) (node (node (lf 79174434898054) (lf 1026915279751708679) (lf 79174434898054) (lf 79174434898054)) (node (lf 26941189365777) (lf 126459138850916) (lf 26941189365777) (lf 26941189365777)) (node (lf 122610110881991) (lf 999887087601975308) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 738678303577374752) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 14630469639) (lf 3825410071) (lf 3825410071)) (node (lf 135252682260630) (lf 1022407285298987028) (lf 135252682260630) (lf 135252682260630)) (node (lf 140202699612375) (lf 999887087736193038) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887647) (lf 1153018272636338212) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3422871587) (lf 8486313017503677579310) (lf 3422871587) (lf 3422871587)) (node (lf 11953940565910645915652) (lf 140754333990944) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074083391570215076) (lf 1153009475469443092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326247) (lf 1153049059767681072) (lf 3326247) (lf 3326247)))) (node (node (node (lf 204817) (lf 3514795) (lf 8560280156475442823248) (lf 204817)) (node (lf 33538393350157) (lf 15435874382) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434513) (lf 1022431477910601798) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 7969849206241004863510) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 98961684070407) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 1022399588180606988) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 855760899175579660) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 87964957212704) (lf 2056403) (lf 2056403))) (node (node (lf 3959644171) (lf 125353252028516) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124557991190806554) (lf 1022407285433204758) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025212121) (lf 140747018272782) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260675) (lf 7969930278730879074340) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499043) (lf 8855464071760653877294) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575462789254) (lf 91266109374502) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454243941) (lf 882786895388934164) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375413) (lf 122060286918712) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 140751447654460) (lf 548883)) (node (lf 11745419427) (lf 963869284357554228) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 140754334122032) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388489) (lf 1153040261795479572) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767374980) (lf 3441009) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 16107044948) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 140754334449752) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 720660606532976666) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 638981) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1044959917515800588) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 8559955861018387841038) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798679) (lf 1153025968949411872) (lf 7986798679) (lf 7986798679))) (node (node (lf 120957017735316) (lf 983047) (lf 120957017735316) (lf 120957017735316)) (node (lf 2089151) (lf 1022424877887946778) (lf 2089151) (lf 2089151)) (node (lf 8302034753247350751392) (lf 8560181040999756775438) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195157) (lf 999913477626265638) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3244369) (lf 8560226103384309628990) (lf 1597603)) (node (lf 11342766245) (lf 139650057355316) (lf 11342766245) (lf 11342766245)) (node (lf 14832722061) (lf 124807857881148) (lf 14832722061) (lf 14832722061)) (node (lf 811051) (lf 7010483406417541988374) (lf 811051) (lf 811051))) (node (node (lf 1206973497100812292) (lf 3506553) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015105904807) (lf 125358956118106) (lf 105015105904807) (lf 105015105904807)) (node (lf 102762974708232082422267924) (lf 6051198665889813790732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419117745) (lf 7969849208440028119066) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147957909) (lf 1035945571099918422) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 1022425976594284558) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956382669815962) (lf 693632411698937870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 8560280130087163756576) (lf 1007707) (lf 1007707))) (node (node (lf 1288063580436086798) (lf 11543412780) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 13356277955) (lf 1022424878290599968) (lf 13356277955) (lf 13356277955)) (node (lf 107598678058756990325784612) (lf 7010438369321756573716) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244321) (lf 140749300006960) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3359067) (lf 140752388128836) (lf 1237127)) (node (lf 11745452195) (lf 139650460008506) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139655) (lf 1022424880303865918) (lf 44535523139655) (lf 44535523139655)) (node (lf 1663147) (lf 999895884366217238) (lf 1663147) (lf 1663147))) (node (node (lf 1140973581) (lf 11543814188) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672361) (lf 1144039658134372452) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 7969732107153134878732) (lf 135804250415255) (lf 135804250415255)) (node (lf 679987) (lf 1153011675298037792) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 1035951068658057312) (lf 5972893717) (lf 5972893717)) (node (lf 1405154423310975000) (lf 124804502355988) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139653010940122) (lf 8560027918612425900046) (lf 139653010940122) (lf 139653010940122)) (node (lf 9445881521099734106302) (lf 140748494667812) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11476983971) (lf 95665565319214) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 90166597746724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 7674584206371291693076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522861) (lf 14898659384) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598057) (lf 3457381) (lf 999920078051573848) (lf 598057)) (node (lf 90673421238059478307651620) (lf 1026938369496236116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078722576) (lf 138003609075782) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584210991) (lf 999906879482658838) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 12080021509) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 1022407284762116108) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287332425) (lf 999903580276637708) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 122056528560160) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 15301640199) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998013082) (lf 1022424877619511318) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025179345) (lf 990869989521588238) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 140752387866660) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 1035923579860729902) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 1022431475763118118) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 140747420925972) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211577) (lf 127558247841848) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 140751984590908) (lf 1204357)) (node (lf 8486285992611741450374) (lf 123157382692916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 124807857881144) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 5903651740395191353366) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812062219) (lf 3539313) (lf 1812062219) (lf 1812062219)) (node (lf 91277957880799342247591950) (lf 8855419057754612645974) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 981902380672499858) (lf 140752723869788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312604388730732592) (lf 999887088541499418) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161240211) (lf 139647037456462) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 1022399588314824718) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191374874) (lf 6124994650483552600078) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16577781975) (lf 1153029267484344352) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214813719) (lf 17046741118) (lf 2214813719) (lf 2214813719)) (node (lf 17114325167) (lf 138003608715290) (lf 17114325167) (lf 17114325167)) (node (lf 827491) (lf 999913476015652878) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 1153040263003439142) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3424597) (lf 8560262132181328658494) (lf 303109)) (node (lf 15637749925) (lf 102262635135034) (lf 15637749925) (lf 15637749925)) (node (lf 15906611409) (lf 124809065988156) (lf 15906611409) (lf 15906611409)) (node (lf 1941731) (lf 999887088273063958) (lf 1941731) (lf 1941731))) (node (node (lf 1187981) (lf 3359103) (lf 1187981) (lf 1187981)) (node (lf 131403384938639) (lf 14630715482) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 1153006176397639692) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107209818288) (lf 999907979262738458) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5838659603) (lf 14362386518) (lf 5838659603) (lf 5838659603)) (node (lf 12819161239) (lf 124809469083662) (lf 12819161239) (lf 12819161239)) (node (lf 191321466445914) (lf 1153006176531857422) (lf 191321466445914) (lf 191321466445914)) (node (lf 2056379) (lf 1153049058693939232) (lf 2056379) (lf 2056379))) (node (node (lf 6509830161) (lf 125355869110316) (lf 6509830161) (lf 6509830161)) (node (lf 14161633475) (lf 1022435873407041568) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 6051252713483388846100) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227941) (lf 1153029268558086192) (lf 3227941) (lf 3227941)))) (node (node (node (lf 139271) (lf 3490139) (lf 8560262136579375169606) (lf 139271)) (node (lf 12550758539) (lf 688206) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551622) (lf 138003609010238) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194605) (lf 122055857471510) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 981880382318559239) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 1144040757646000230) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 1153012773467504652) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007267) (lf 1153012774809681952) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 15033491552) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 1022435872601735188) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 792711603501269006) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304358904033) (lf 990882084149493796) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 55528357437477) (lf 95665565368366) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 1022431475628900388) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 8117315071340380995604) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 1044939574134423608) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384583) (lf 3424615) (lf 140752388292696) (lf 1384583)) (node (lf 97318390292621) (lf 1035951066443415636) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 1022435876628267088) (lf 15101206673) (lf 15101206673)) (node (lf 8523735087) (lf 7969930271034297679894) (lf 8523735087) (lf 8523735087))) (node (node (lf 7674638256168252850316) (lf 102263641718842) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3557187603) (lf 76972458213388) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 999907978323214348) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131093) (lf 936836688792485920) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983751221386) (lf 126452763656294) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1423171021246464044) (lf 124809469149206) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123710025113761) (lf 7305766415188206534670) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227913) (lf 8560081975002093977638) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 139649654702126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 140754334040102) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 972858889278554132) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326265) (lf 972881979022753852) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 990899676335603772) (lf 155655)) (node (lf 56628003282983) (lf 98964100202548) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 1022424879364341808) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 1153025968144105492) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1646725) (lf 3359083) (lf 1646725) (lf 1646725)) (node (lf 1062946280693907620) (lf 1080989262411497556) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 140752723771472) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1153040261929697302) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 1022431474018287628) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297449857048) (lf 140752387670028) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16443547829) (lf 140748226265120) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832328853) (lf 15436144742) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705583) (lf 1022405086678351898) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345474257) (lf 8560145012202737745934) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244301) (lf 990883183661121574) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3293511) (lf 140753058463804) (lf 1335431)) (node (lf 7046766631) (lf 9371972909123995729972) (lf 7046766631) (lf 7046766631)) (node (lf 1794251) (lf 127558583386168) (lf 1794251) (lf 1794251)) (node (lf 893003) (lf 7969687076654419230742) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3539315) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155307) (lf 126458199326806) (lf 105015240155307) (lf 105015240155307)) (node (lf 51133264076869) (lf 140753059471464) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507057856689) (lf 999895884634652698) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182836929063844724740) (lf 8053751815) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 1022413881966198798) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610379350171) (lf 7674521152677973508110) (lf 122610379350171) (lf 122610379350171)) (node (lf 66527500640313) (lf 8560226086891635212320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228128783) (lf 6862999537914772619308) (lf 4228128783) (lf 4228128783)) (node (lf 12752126112) (lf 1022413883174158368) (lf 12752126112) (lf 12752126112)) (node (lf 1892579) (lf 1153040261392826382) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 990888681219227696) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3473751) (lf 1044957172092174398) (lf 1613957)) (node (lf 3154468899) (lf 119859250413626) (lf 3154468899) (lf 3154468899)) (node (lf 15906611341) (lf 16846143548) (lf 15906611341) (lf 15906611341)) (node (lf 2056431) (lf 1153011674626949142) (lf 2056431) (lf 2056431))) (node (node (lf 5301985295) (lf 3506559) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715618958) (lf 15033368672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419007622332438) (lf 7305631306099873546252) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958547) (lf 1153042461221421082) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 1035947767908483079) (lf 1253401) (lf 1253401)) (node (lf 135252682358950) (lf 1022399588717477908) (lf 135252682358950) (lf 135252682358950)) (node (lf 123710025195735) (lf 7674566188674247294990) (lf 123710025195735) (lf 123710025195735)) (node (lf 1720444884832075838) (lf 7969786163542802956324) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1843361) (lf 11543707692) (lf 1843361) (lf 1843361)) (node (lf 11953868501719538221060) (lf 138003608764448) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9003074085041039229092) (lf 7969714097152671875092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211559) (lf 1153040263674527792) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204805) (lf 3375457) (lf 8560262142076933308496) (lf 204805)) (node (lf 33538124898341) (lf 15033172046) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 124809469526084) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941733) (lf 122055857504278) (lf 1941733) (lf 1941733))) (node (node (lf 5436219409) (lf 11677319175) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 16845135932) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061472918) (lf 882782497342423052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 999895885037305888) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 1080989262411497477) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 140754333892628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401323098144) (lf 891790796243009550) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162371) (lf 1153025969217847332) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044227608580) (lf 119858445107246) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 963880284776317062) (lf 140752723410980) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076843046387410583718) (lf 8117360107336654782484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260721) (lf 122059749982264) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3309885) (lf 972891874627551292) (lf 286731)) (node (lf 10847144904496058220550) (lf 1026919677798547508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 1022438073504071728) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659657) (lf 999913476418306068) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 1062946280693858444) (lf 126451891093588) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151171) (lf 1044959922616074328) (lf 5839151171) (lf 5839151171)) (node (lf 1974385) (lf 140752387751958) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 126452897726542) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1130524462145044492) (lf 1466531) (lf 1466531)) (node (lf 1008925627905540248) (lf 7010429358823966933006) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 8117423164328507850784) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832377997) (lf 16107233392) (lf 14832377997) (lf 14832377997)) (node (lf 12819325103) (lf 84669039607834) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 1153029266276384782) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162383) (lf 1153025969352065062) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3457359) (lf 7969930293024530235454) (lf 1597579)) (node (lf 3825606697) (lf 1080962874669400116) (lf 3825606697) (lf 3825606697)) (node (lf 14027415749) (lf 107758783856700) (lf 14027415749) (lf 14027415749)) (node (lf 909387) (lf 6493974572352735019030) (lf 909387) (lf 909387))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 8412724223781565628506) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726248130400632900) (lf 999877191997177868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314385) (lf 936833390257602586) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268876947) (lf 688135) (lf 10268876947) (lf 10268876947)) (node (lf 134152566751396) (lf 855762001170251790) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956933029675162) (lf 1153003977508569102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543862660726840) (lf 8560262115688654241824) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228046863) (lf 9371756731943835041836) (lf 4228046863) (lf 4228046863)) (node (lf 140750240481440) (lf 124805307662368) (lf 140750240481440) (lf 140750240481440)) (node (lf 57731139018789) (lf 140752387686414) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522847) (lf 972874282441343024) (lf 3522847) (lf 3522847)))) (node (node (node (lf 319495) (lf 3227993) (lf 999907982081310788) (lf 319495)) (node (lf 11611234467) (lf 126456320278586) (lf 11611234467) (lf 11611234467)) (node (lf 1062970472298791052) (lf 17181728828) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1859755) (lf 1153012774138593302) (lf 1859755) (lf 1859755))) (node (node (lf 95667176464518) (lf 1035922479140667399) (lf 95667176464518) (lf 95667176464518)) (node (lf 62125695688749) (lf 9371981942711529554020) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653084887) (lf 8560009903114404757516) (lf 135804653084887) (lf 135804653084887)) (node (lf 974899) (lf 738678303845810208) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 14630838362) (lf 5972893719) (lf 5972893719)) (node (lf 1107989973884518550) (lf 1022413882368851988) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1144037465621479638) (lf 1153009475066789902) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358756543) (lf 855774093315080228) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11208532131) (lf 98967723868206) (lf 11208532131) (lf 11208532131)) (node (lf 13490495683) (lf 1022408385884373028) (lf 13490495683) (lf 13490495683)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 104457765879864) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335889) (lf 3375461) (lf 1153042464845299792) (lf 335889)) (node (lf 59927477755949) (lf 16107044942) (lf 59927477755949) (lf 59927477755949)) (node (lf 62128917192777) (lf 1022435875957178438) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 8117423158830949711894) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940559) (lf 98965106884660) (lf 14026940559) (lf 14026940559)) (node (lf 16174686381) (lf 1022401787203895308) (lf 16174686381) (lf 16174686381)) (node (lf 48934106603593) (lf 972854491232043020) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056371) (lf 855771894291824672) (lf 2056371) (lf 2056371))) (node (node (lf 6107389979) (lf 125352379449351) (lf 6107389979) (lf 6107389979)) (node (lf 105015911211163) (lf 1022413882503069718) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212113) (lf 855761998687207438) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293443) (lf 999917875538624548) (lf 3293443) (lf 3293443))) (node (node (lf 125905692565667) (lf 1026916380605972526) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575395639430) (lf 855775195309785126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755045) (lf 936830091722686484) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 1044953867785797688) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 990910671452045372) (lf 548899)) (node (lf 127005338427555) (lf 117659824472116) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 6644269112) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388457) (lf 1153042460818767892) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 983124) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 124809469722716) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 720660606801412122) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 1089614) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 140752723214348) (lf 1482805) (lf 1482805)) (node (lf 123159866572952) (lf 1153002877996924942) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114783975) (lf 7969876233336327274528) (lf 17114783975) (lf 17114783975))) (node (node (lf 120957017735308) (lf 1106040) (lf 120957017735308) (lf 120957017735308)) (node (lf 17114325167) (lf 1022431474957811738) (lf 17114325167) (lf 17114325167)) (node (lf 9445746397716005191840) (lf 1153030365788028942) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227925) (lf 8560226090190170095654) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 1153035866567475262) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 102262635085882) (lf 11879653543) (lf 11879653543)) (node (lf 14832771269) (lf 114355853721660) (lf 14832771269) (lf 14832771269)) (node (lf 614443) (lf 7674566193072293806102) (lf 614443) (lf 614443))) (node (node (lf 1206988890464952324) (lf 3187075) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 96218744414351) (lf 8855473103149164445786) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726246480931749908) (lf 1153002877862707212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464107210014928) (lf 999903581216161818) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 810731505810817156) (lf 1080981567373705302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134152566636692) (lf 1022431474152505358) (lf 134152566636692) (lf 134152566636692)) (node (lf 1810525) (lf 7010456380421731205134) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 1153042461624074272) (lf 1007675) (lf 1007675))) (node (node (lf 1288063580033433614) (lf 117659287601196) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14161584323) (lf 1022425977802244128) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 999881590580625428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 7969849220534656024624) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3391835) (lf 7969930297422576746566) (lf 1368199)) (node (lf 12550791339) (lf 117653516222542) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 1022431477373730878) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 1153018271696814102) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731791) (lf 11543085063) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672337) (lf 139653278580836) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631447) (lf 999889286625263628) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 747685502832132128) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 15033171973) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 1022424877485293588) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139653010940118) (lf 1153011674090078222) (lf 139653010940118) (lf 139653010940118)) (node (lf 9445881521099733975230) (lf 855774093315112996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013887651) (lf 11677581358) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 124805576097828) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 7969732111551181389844) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359023) (lf 17180360760) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605869320014184452) (lf 3506533) (lf 8560280160873489334360) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 14362001492) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101206729) (lf 1044959921408114758) (lf 15101206729) (lf 15101206729)) (node (lf 8523735143) (lf 1153029266813255702) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 12080685108) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1022408384273760268) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1153025967607234572) (lf 66526963769429) (lf 66526963769429)) (node (lf 9224480056518695862450) (lf 1044923081459957792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627467) (lf 15301927012) (lf 12550627467) (lf 12550627467)) (node (lf 1126002723126591642) (lf 1022425977131155478) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345490649) (lf 122055320633358) (lf 141302345490649) (lf 141302345490649)) (node (lf 3383707) (lf 1153049058962374692) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 126455514972206) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 1022435873809694758) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 855765297222090772) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227961) (lf 17181687864) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 122060555386940) (lf 1335429)) (node (lf 1384489) (lf 8486529193584326639668) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 124808529051704) (lf 6107553867) (lf 6107553867)) (node (lf 1049465172316979368) (lf 6493947550754970746902) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5033385995) (lf 3359091) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 119861129461846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133264076883) (lf 140754334482524) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192074417) (lf 1153009475872096282) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 117656804573268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 1022401787338113038) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191309338) (lf 6493929531958414721038) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2023655) (lf 999907979665391648) (lf 2023655) (lf 2023655))) (node (node (lf 2214813711) (lf 17046683655) (lf 2214813711) (lf 2214813711)) (node (lf 12819243169) (lf 1044959918455324698) (lf 12819243169) (lf 12819243169)) (node (lf 843875) (lf 8560226076996030562318) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 140752387883046) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3490133) (lf 1153040264614051902) (lf 565253)) (node (lf 15637815465) (lf 12482936890) (lf 15637815465) (lf 15637815465)) (node (lf 14832771213) (lf 120952923586620) (lf 14832771213) (lf 14832771213)) (node (lf 2056429) (lf 1153009475603660822) (lf 2056429) (lf 2056429))) (node (node (lf 1417357) (lf 3383707) (lf 1417357) (lf 1417357)) (node (lf 7010555477762724118670) (lf 139652607492186) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713788998) (lf 6051252709085342334988) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445818464106941382832) (lf 1153035864151556122) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10256777027746147745798) (lf 14362001415) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454247) (lf 138003608616974) (lf 16577454247) (lf 16577454247)) (node (lf 15101305051) (lf 6493974567954688507918) (lf 15101305051) (lf 15101305051)) (node (lf 2089087) (lf 1153012775078117412) (lf 2089087) (lf 2089087))) (node (node (lf 1297089471455625232) (lf 8855473077860397006892) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8338874188302428700867) (lf 1130522264463933472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 720657307998093332) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260709) (lf 999907980739133488) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204807) (lf 3539291) (lf 1153040265150922822) (lf 204807)) (node (lf 6862972516324592599178) (lf 117655797940302) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920481182758551566) (lf 1044959920871243838) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693613) (lf 140747555143702) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 1008901983103090734) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 139653412798566) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571270) (lf 7010555458514021908492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007251) (lf 792721499105919008) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 1144037459715145824) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399003) (lf 1022438071625023508) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555800609) (lf 7674638246268285353998) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249067249) (lf 122056797028388) (lf 17249067249) (lf 17249067249))) (node (node (lf 55528894341157) (lf 11677630510) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1022435873675477028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1153012774004375572) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506479) (lf 140750239547448) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1646727) (lf 3457383) (lf 140752388325468) (lf 1646727)) (node (lf 97318390243469) (lf 1080987063388209236) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948497) (lf 1022438075651555408) (lf 16174948497) (lf 16174948497)) (node (lf 7449731119) (lf 999913476552523798) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 1008908577555300359) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 124803965485068) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769369) (lf 1153035863212032012) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131061) (lf 972865486348320800) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797013) (lf 126452897874022) (lf 10805797013) (lf 10805797013)) (node (lf 173726931304492) (lf 138003608682518) (lf 173726931304492) (lf 173726931304492)) (node (lf 141302345490593) (lf 7674701296663068655630) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260681) (lf 1153018272770555942) (lf 3260681) (lf 3260681))) (node (node (lf 8412526037914533249156) (lf 8412553066105004310580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 124806381371440) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 990873288056471572) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359035) (lf 122058541875260) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286727) (lf 3522875) (lf 140750642249788) (lf 286727)) (node (lf 56628003266595) (lf 12080234548) (lf 56628003266595) (lf 56628003266595)) (node (lf 14027399367) (lf 1022425978875985968) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 999906879348441108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1253521) (lf 3391851) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 125352379449428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1022438076188426328) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 999920073622388758) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 12483354682) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 1022435872064864268) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509769) (lf 1153049057351761932) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443539636) (lf 7305766425083811184672) (lf 16443539636) (lf 16443539636))) (node (node (lf 14832328845) (lf 16107044869) (lf 14832328845) (lf 14832328845)) (node (lf 8523341883) (lf 1022407285701640218) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 1153025967741452302) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260685) (lf 122056931246118) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3342663) (lf 999906882167013438) (lf 1597575)) (node (lf 3288670245) (lf 8855473082258443518004) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 17181728824) (lf 1663115) (lf 1663115)) (node (lf 892971) (lf 999883789738131478) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 131955757547606) (lf 97318524510351) (lf 97318524510351)) (node (lf 51133264076821) (lf 5903597691702104670220) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303419347153) (lf 1153018271965249562) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981044251920580612) (lf 9060679764) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99517816152213) (lf 124804099670030) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 7969669057857863204878) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164312) (lf 1153035864554209312) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127759) (lf 810742496564248620) (lf 1812127759) (lf 1812127759)) (node (lf 17181425840) (lf 1130500274231050272) (lf 17181425840) (lf 17181425840)) (node (lf 1859779) (lf 999920073085517838) (lf 1859779) (lf 1859779)) (node (lf 3359007) (lf 1044931877552980016) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3490135) (lf 140752388079678) (lf 1105927)) (node (lf 3959808043) (lf 123157785346106) (lf 3959808043) (lf 3959808043)) (node (lf 1062970472298791108) (lf 127550328954940) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1958091) (lf 747680005273993238) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 139653010145376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110882003) (lf 7674566187574735667212) (lf 122610110882003) (lf 122610110882003)) (node (lf 958515) (lf 140752387784730) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 14630469637) (lf 1677910037) (lf 1677910037)) (node (lf 135252682358934) (lf 1022401787740766228) (lf 135252682358934) (lf 135252682358934)) (node (lf 140202833862875) (lf 7969714093854136991758) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093884496544902529086) (lf 999895885305741348) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2617548835) (lf 139649520484396) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 1044959918857977888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8707908163813707907236) (lf 8117288049742616723476) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260711) (lf 1153042462697816112) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335877) (lf 3440993) (lf 1153040265822011472) (lf 335877)) (node (lf 33538393350181) (lf 15301640270) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 1044959921273897028) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 140747555176470) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 11678048302) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 1022395190134030348) (lf 16174686383) (lf 16174686383)) (node (lf 9076798001593970114710) (lf 1044912086343680012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 8560081971703559094304) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1080989263820882020) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1022401787874983958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401323032608) (lf 990869989521555470) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195139) (lf 999907979933827108) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063587) (lf 123156980039726) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035937878814244998) (lf 1022413883576811558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 1153018271562596372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 140751447654456) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 990906273405468732) (lf 548875)) (node (lf 11745435815) (lf 98964100251700) (lf 11745435815) (lf 11745435815)) (node (lf 14564270277) (lf 138003608895536) (lf 14564270277) (lf 14564270277)) (node (lf 128108608659625) (lf 999917874464882708) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1646745) (lf 3375473) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 15435874388) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 140751984681048) (lf 6107586579) (lf 6107586579)) (node (lf 62129722499121) (lf 1153049058022850582) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 131950455947342) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 124809469067276) (lf 1466515) (lf 1466515)) (node (lf 123159866687640) (lf 8117234003248553295886) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523800679) (lf 999903581618815008) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832279693) (lf 983045) (lf 14832279693) (lf 14832279693)) (node (lf 17114325179) (lf 124804905009178) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441441) (lf 7969885230639977381902) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244303) (lf 999907980068044838) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3490127) (lf 8117504245614475083838) (lf 1335443)) (node (lf 7046832169) (lf 131953475846196) (lf 7046832169) (lf 7046832169)) (node (lf 14027415693) (lf 124807723647036) (lf 14027415693) (lf 14027415693)) (node (lf 909355) (lf 720658407509721110) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 8855446081551400173658) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762089264516544363790356) (lf 1152999579327774732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314353) (lf 122056125939738) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 99516071190675) (lf 1106004) (lf 99516071190675) (lf 99516071190675)) (node (lf 134152566751380) (lf 1022421578547707918) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029609626) (lf 5903651735997144842254) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496542763149099064) (lf 1153040262600785952) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1288063580436119574) (lf 102266124582956) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 17181311136) (lf 855771896774901792) (lf 17181311136) (lf 17181311136)) (node (lf 107598678076773038304280644) (lf 1153049057485979662) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 990888681219260464) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3277145) (lf 999917877686108228) (lf 581639)) (node (lf 12550774955) (lf 131953878499386) (lf 12550774955) (lf 12550774955)) (node (lf 1062970471896088716) (lf 17180876860) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2056395) (lf 792716001547780118) (lf 2056395) (lf 2056395))) (node (node (lf 95667109314694) (lf 1080958476085460999) (lf 95667109314694) (lf 95667109314694)) (node (lf 62125695688745) (lf 131956697071716) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881943) (lf 1153009474932572172) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 8117306070738196004896) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 1144034161180262490) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119913) (lf 124804502323220) (lf 66524279119913) (lf 66524279119913)) (node (lf 123160269373654) (lf 738668408241160206) (lf 123160269373654) (lf 123160269373654)) (node (lf 140203773386943) (lf 936838887815708708) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11476967587) (lf 102266258800686) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1022413883442593828) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 7010501419716539875348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 114354578489400) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598033) (lf 3391845) (lf 140752388227152) (lf 598033)) (node (lf 59926672416781) (lf 983118) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502259728) (lf 1022438074980466758) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523751535) (lf 999903580947726358) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715085) (lf 981883680853491719) (lf 10805715085) (lf 10805715085)) (node (lf 16174686377) (lf 1022405085738827788) (lf 16174686377) (lf 16174686377)) (node (lf 66526426882133) (lf 122055186415628) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 936836688792453152) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707979) (lf 15301640197) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004372998078634) (lf 82470016352278) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 141302345490653) (lf 936826793187835918) (lf 141302345490653) (lf 141302345490653)) (node (lf 3416479) (lf 1153040262869221412) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436579) (lf 125356003328046) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1022424878693253158) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 972858889278521364) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473717) (lf 140751984590904) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 122060286918716) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 119858847760436) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 15234203704) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461640) (lf 140752387735572) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 17046683732) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 138003609256028) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 7010483408616565243930) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 638983) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 140754333827084) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794139) (lf 5682272792713718054926) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 8117450185926272122912) (lf 17114783959) (lf 17114783959))) (node (node (lf 120956615032972) (lf 139646433427463) (lf 120956615032972) (lf 120956615032972)) (node (lf 17114325179) (lf 1022435873004388378) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005126304) (lf 7969930266636251168782) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277077) (lf 1153035864956862502) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3342673) (lf 8117540274411494113342) (lf 106501)) (node (lf 15637749927) (lf 12482887738) (lf 15637749927) (lf 15637749927)) (node (lf 15906513093) (lf 124808529051708) (lf 15906513093) (lf 15906513093)) (node (lf 109412288176133264657432618) (lf 7969714098252183502870) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11610988683) (lf 3219847) (lf 11610988683) (lf 11610988683)) (node (lf 105015105904783) (lf 126458467762266) (lf 105015105904783) (lf 105015105904783)) (node (lf 102762974726248130400518164) (lf 999881590043754508) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818464107210014896) (lf 8560145018799807512602) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237015) (lf 117656804851798) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 1022435872199081998) (lf 12819259543) (lf 12819259543)) (node (lf 53332555817045) (lf 7969687072256372719630) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089211) (lf 1044957170078908448) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 119858310889516) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1022431475360464928) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 1153003977911222292) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178789) (lf 999903582692556848) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3440987) (lf 8560226107782356140102) (lf 1630343)) (node (lf 11745452171) (lf 123151745450062) (lf 11745452171) (lf 11745452171)) (node (lf 43435743043599) (lf 972881979761164350) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 82467399073814) (lf 1941613) (lf 1941613))) (node (node (lf 3288473615) (lf 11543830572) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 131956831289446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118211661586583) (lf 1153011673955860492) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 747685503100567584) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 15033475168) (lf 5972959257) (lf 5972959257)) (node (lf 1405189058262794264) (lf 1022425976996937748) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139652943790294) (lf 747675607227482126) (lf 139652943790294) (lf 139652943790294)) (node (lf 9445881521099197104318) (lf 936838887815741476) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8338730055520019054755) (lf 1144009971320078382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1022424878559035428) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 8117306064141126238228) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408175) (lf 990896377800671288) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187975) (lf 3359079) (lf 1153042465382170712) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 14630469716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174948553) (lf 140752723689542) (lf 16174948553) (lf 16174948553)) (node (lf 7449927759) (lf 999907978994302998) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027071633) (lf 12080021511) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 1022413881831981068) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 7969876222341210996748) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007157) (lf 140748226232352) (lf 2007157) (lf 2007157))) (node (node (lf 14698111115) (lf 1080990363332509798) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 1022431474689376278) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025179297) (lf 1044913185855340558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178761) (lf 792724797640802342) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 131953073193006) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1022438072832983078) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 882786895388966932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277113) (lf 891817184522125372) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 140752253059132) (lf 1597573)) (node (lf 2751782949) (lf 8855464075059188760628) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 124809065988152) (lf 6107521091) (lf 6107521091)) (node (lf 1080992019110232232) (lf 693636809745448982) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9597722763) (lf 3391859) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 123159664394326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972369477) (lf 127558584352872) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419363537) (lf 1153011674895384602) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 123154228576340) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1022405085873045518) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584816600607743361050) (lf 675618013189423118) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023639) (lf 1153030366995988512) (lf 2023639) (lf 2023639))) (node (node (lf 4228128795) (lf 17046757502) (lf 4228128795) (lf 4228128795)) (node (lf 17248542897) (lf 140754333941786) (lf 17248542897) (lf 17248542897)) (node (lf 811075) (lf 1153035863346249742) (lf 811075) (lf 811075)) (node (lf 3211543) (lf 1153049059096592422) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3359063) (lf 999920076306743358) (lf 1155205)) (node (lf 1400875) (lf 963872582892437562) (lf 1400875) (lf 1400875)) (node (lf 15906513037) (lf 124809334456380) (lf 15906513037) (lf 15906513037)) (node (lf 1941707) (lf 738672806019235862) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 125359358771296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12617969311018801217558) (lf 6125039685380314759180) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9445818463007429755056) (lf 999917874867535898) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14429659287) (lf 14362402902) (lf 14429659287) (lf 14429659287)) (node (lf 16577454231) (lf 1044959917650018318) (lf 16577454231) (lf 16577454231)) (node (lf 15101305051) (lf 720654009463209998) (lf 15101305051) (lf 15101305051)) (node (lf 1720444884832141422) (lf 792723698129174564) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1319065) (lf 1035922480349102124) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 1022438072430329888) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 720657308266528788) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309861) (lf 1153030368069730352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335879) (lf 3195229) (lf 999920076843614278) (lf 335879)) (node (lf 1417261) (lf 14362001486) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758518798) (lf 1022425980218163268) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177957) (lf 855766396733718550) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 95665565057031) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 16107110512) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 7969786150348663422988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007219) (lf 792721499374354464) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 1035953267547095140) (lf 14563877015) (lf 14563877015)) (node (lf 33539064487979) (lf 138003608666132) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555735073) (lf 999895883829346318) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249067233) (lf 140748494700580) (lf 17249067233) (lf 17249067233))) (node (node (lf 88253503491431971867082756) (lf 963865985822670894) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1022438072698765348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 792714902036152340) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522863) (lf 972885277557686328) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187973) (lf 3506535) (lf 140753059430504) (lf 1187973)) (node (lf 130304007577765) (lf 15033172052) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353737) (lf 124809469624400) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 1153035863883120662) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 1080966174076698682) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 1022421578413490188) (lf 3959840787) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 999917873928011788) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 990879885126238240) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805797005) (lf 15435874309) (lf 10805797005) (lf 10805797005)) (node (lf 173726931255340) (lf 1044959918186889238) (lf 173726931255340) (lf 173726931255340)) (node (lf 123709890961617) (lf 7969849201842958352398) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 990883183661088806) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 102266661453876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 96763667513392) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 140747420958740) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391803) (lf 1044939574134423612) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p34007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e602181f88403010c10041fd808607f20ffc04303fd0f4e02283d286e31cec1b845c78b46171a2e5c5a30b95474602891d0a2971ce48a5508b80aa422a8f3c26b04ce335a3b2c765002d479606480a523c7029c32a4ea39d463b6c0ce8d58a3c336bc0ce8ec8a3bf13c474251dd87d2169c1dc86f4a3b7193412d82590dea476624984950069475e78290130ac2406a8eac64d0c9602b488c51d38cea174a8e8c0ed2399473e1db83e6a39b029c06542a5854a0a8c1a251cb8e661cd452251c98e661cc455e51c780ae137a8e2c5a90c9a07f414351c38b3616745654aa58e1e1c4455251c18812103c1de51bf9da2372418f8ef2a37b360c818845520513c1e7838d4308aa3c228ddc8bb10d946e60a890f08fdf1fbc3e8c8970fa146de7af8dff063e3f528dac03f008a11e422851b384060b2414c482d912e20b28d8c01b003214a40bd51af808200fc00d8019033206448d6c52502f546ae8d388f4a3530bb414651a78082010c19551a58c921aea8d1c7db100546861ff918ca15f42bc36a519f843e2fe28c6d18d00e9467603a918d0169466e1c58344a3331a043a9519788f21ad28cac67f0bc1214e42988bd10ca158a8c9c68305ce1ada8c8c30b068921ce44b8872a31f19d42e8477b914e1dec03a5171a2e201d28bac07522ea077a154c2a904351e7645a879c913f22e444f86d48efb1df403a50c190961e4e45b87928f071e0c86082dca31b45f43bc484d909a229c8c5c7b3037946263fa87e289031204049518780a601541a651858e02228645788a10da9460e453884c8f1b22d43c648458e2612f442285d0a303193c226517f906245f645b8782a2f7059407a8092a2f303dc0495177973e066c5c151758f721de23bec77d024e22343cb50ed80ea43b44275171a2e21dea8b9c84d22e3229c41947bb914e1eea8b7c203069145b617882ef012545ae17091698d060b0a8b3c14b02b213028b2c36722b614828b1c49107720f928b0d14b0a62195424c849704a2457e1268034a2bb0c4c188911ca2b7201c408885ca2b31cdc38a86850ea5429e8538852908722bc421482f90d620ba8abc0f9012545564088806a2a70b7c161487d912e21f28a8c69505920afa8a7c73502da14721b9c17906e5441e2ce9106a29b1c3c33a873ea297192c3778530a2930f6c2e8511f81d6032a843c4d906994216208809286eb1cec8428375210e0c44189911ea28f43b403a50858e76194c12c825b210945163d987f5914e1fd28a1c0c51b591fe643187f8a283122c260513f8bb6187289ec66f0e7d44ee34186ba9113222431b51398d060afa89bc7170ea144d62539038a267150c05e81c503290dce39d8255071a0dca898c2550ca944be88e8654a12719a4849512d849e424a895c8bd10a51d163988744a25319e43a2486987161cec18583708ee31dc443450ef80ea43bc1ac51278e760dca287c4eb0981142e16483a489cb142c047850e89bf139437284de8e831cc438786750e8117562ce85d4a24b08dc11985c4a11716942d4821a910b422c39f47758eea221431b485b8ee2216a891c73b06e9446e39d911aa24322e442a511f885610a401a511d884e108c01a476f8ede2152880c6692201446e0b8837490f721ec46051198b4e16a401a51178e760e2c1b951158e221cfa889c8bb111d1f5632d910b0d2a1f5445e888ea22319bc887c7310e811f7e12a82c28ee71dcc3ef51038616440a43dc8af10f544361238298a21709041668298a213192431c828486df1924322836e910f221c31b510787b61752422c87d112e21123a3c74721ee0a62882c63710b2225c44451038c9219141c5836ea20302f414542918c4e18d434b829108b943fe24384bc8e7f1cc439f50fd8c9218e484950fb8922139a3edc8970fb543e63988247070a0a843a390f78fb6225c46150f5819e03340148087028543ce0858134a1e30d5c03a90ef8fee43b6446877ca1d70c3c37a8117068d43a61d983e6855b01542ec82ad04350cd60218233039a07f2195c32b0dbe0cd2087c111021e1bd2873c06d00ce026405850e5860a0dba871c71f028543861818346a1071c7484150df898e133437a50dd8236149c24d50dba1b63cb42008f20a1b7100c1ff8f24a1b316942ee8654a1af07340fd81f921ab1c1419750d3839a07ea867c057219d434611a82330509433e1db83e485670acc1b681d304b9420684083eb219b10142038446a19708b41a950c9830636fa000c00d000208a40ef50c78a521952862c24b0cd2430e2128654a18322dc3f050bf880e120a85ec0570816024a85dcf3b0d223c9a85cc18906651ee645b87b8903f22d440f50b788ea024a3ffc7ff11721ea285ac689072a1d4a859c383018a06c2858c415012542be45088af100142b6043850c8ffb22f43fe50ab841e0b8c16250a9a142158a853c8bd10c91dbe3b788bea12f166c380865d212d170e2d185c2a14b1c7c37a50958e724252851c16d06d5428645d8864a13f0f3c01a509d837e07c4049509b917e426645c87fea12f07742da5095884a14c2849c0bd05114246185908f8e760dba846c16d048e146c369836aa11718dc45f88879172221a844c73302da0d9a45dc8bd1175421e29886f306e942162988497093200d2841c5a50d0e08642f35081876e0fb230cc7190eb1185e30b80910c31) (ReplayFast.packedGroup 6 0xb0a95ac7050de94ace16492b1836e0e92957c16d06d14ab60e1823505e6086c0e69100a55707ac10d5285872e0c2c38c9284a553122428d4773883a19f423046378ee618da90cc70524314a9e38285c2a54b18c428c436f871e1d543ab86e706dd4a8e04f8034a4ef1a2493b5293871a4a4a950c2df07554a7e27784c0a53b0c14891529b83ee171294cc30506e143d633e90f4a52f05b41b58635229d4a561649290a52709548725291818a19f414e528f817a19a412582df05114a360cd819f1cd54a2e048808d0a29143e243850ea513194c1445287883a031433e845ca50b0dbc3a952838c521cfa940c259211d49fe1a99189a3120b7293ec38f06e149ee1cf87588b23162c2c892799d0206846d145918b22162c7955277872a1d6291cc487247149d63c98776a4e7021c28a5271884a4962937c17924d149b612182f706d149ae127908ea4d310942a08530a4cf0c1437a5265907621c445084b106321caa931c401046245c68b88470a4c3216c4628742a4bf0294067525d849e439292dc38d2425496633480bd0899495e84d8742a4ab067c2b2525391761464316873ea4a317a41ea85dea49f216c28d524d82f2448a0e8c1d103f1492e0bc8374a4930ecc1f24781908e1e02923c6850e2a179c2ef9245846e1882921c19b1ce149067938f1f08aa353291fc11321c548f62548e16a4770f1440e8074a47313bc25e5237915a48d6393883f907e22a2919c5e90e4d48c67978f1f097638f2917c66507a2170a916c731070e0bdc887922b913e22fa914c0a30191489e37c85ed0e514896127912290ff1074245887910fe448441788470a4211840d384c4a4471f9c3bc5221870e201c1b2521f8146033a90ecf3b1e5e1c9477b521b8ef21f9c16d521983ee0cb290bd0dd20fd48562a18598a427095484752118a82111a907c13d0f3a1daa906c53d2417109429552098146447a903c0a30195481617282e30125480e1ca86890ead480617b836aa3ff429c2b251fd81da03328fdc82d10b147e6278907aa3ef13d429b8562a3eb132c28951f39a9a068c69651f1847208028f7c23d0c35479624491d3883a14628e2c2eb05d2024a8d4c83b10ad467632e85b0a3371bec27a8726a31f1de43f382dca2cb13c43935161848e0daa8a4c82b2217210c25e50f981d6033287ac241110543767fa872520f5435e42d8518a1931d943b550a389de1c9a846c0372339420639c9160917b1cd48b242918cfa0a423a3c7310e8d22e61c1908c916f01448f248b58b464712422c59d10891f5616687d4915f010c86b48ad8e264522453c67b21f1229602b908091471cd4851489d8b3a474a44bc59d231d225633191a885530154154488d8616466a445c6732215222602990f490ef05fc864486f898e43721b3c73506cd16be2cd85ae824b00e409245d18b3a17420f0c03b03c1078e01d81e283bf00ec0ef43cb807a0f2a1e3c03d078d0f1601e83c4879300f41e440b1806e02c2059c037016502d601b80b4827b012c09e4129807204a2063c049018d082e026820a841b01341064209809a0822095c0390255079601d81e4824f00e409343dd809e0f721efc04f07bd1d0e39887428ba716742e9486b917221ba3bfc8bd0efd20fe45e8876906b22f441f47a7917a1e9a00bc88d002d206644688188f8f22343e347bd911a1ef23c3c88d0f0d1f9644687e49047223441a4769914e1da240bc8a7102d1e8645387a08f2b229c3ca4811914e208a3e9c8110fa51eb640887ac908f21ac423483d90d620f23d5c86b0f55220e44b88889103225c44a4871915e22b23f6c8af0fd920ee457883a90c322bc438480f901e218240ec80f1039218e407888290a3203c4284837901e20da413c80f104d217e4318880901b218c40647e790c61f9a3e4c8630f911efe43187be8ecf22dc3b34815916e217a3f4c8b710290c0645a83008ecb22d43b247c3916a1f0a36ac8a50da91e0645186d48eff227436a4637911618da180c7e9060101d63c080748ef31dfc03a47778ef201d23b5c77700e9005e3b580168edb1db400b47698ed2005a3b3c767002d47b60ec85b4900f201c40888c7221d0d961c3816d06ca1b4c39883670c6a1b34317910f23d722fc42ac8b910aa1482894c73122510d8e39a836286d71cd41b543658e6a0d921b4c73506d142ae1c890aa8a3b1ccc28e45218e66148228cc7330a31146e399851a8a3f1ccc28f45b18b3616c22d9c59b0b6516d62cd85b4a39f015c8e751cd80a247328e0c5a72381466639b9198a23f014488f51958b4a4652896c669225946d633091b4a2c7015c8b1516b849645aa89bc737226d438e02990e2855b08d415651258b464492879c04121e543a602b90e8a3d319e488a50e58e764392869c23321a50ace05482b2a16b1cdc85a421b80aa086a1f4c05707d10fb602b83ec87cf015c1f343e580ae0f921f5c05707d51d5639b87548ea71cdc3a947578e6e1d5a3a8c7370ea11d6639b87588c331cdc30c41fb808607ea297c7390a5d14b639c852c86ef1cec1bb45338e7214ca295c7390a5514c639c853083af16a40eb43bd8b4e0ef2067c051019d179e2d285e68287014c0a140cd80a20332064c0510191032e02880ca826b010409a45c58b4617122e4c5a30b9117962d285e48bc716942f145e18b4a17822efc5a50bbd)) (q (ReplayFast.packedGroup 6 0x1ff43f554158b5a2ecaa09c0e1231d504637186ef0b4a169c1f384e2a81f12ac506540d994a32443928c26a7f7502c5df93fb1775502ea0585610abe321aa05cc7d0aba31eaa04c5a30b5208ec0fe540798d212a46485405976612a45dd54038916146aa00c5a30b4e0f4a45ac07f011203cc07c88b490bf217c3bc53ff8b4a169c26583e885b30a4c16c53fd992232142b08bc8a7f7156c5db53eb80824faa9fcc413215a120a9fbc40d07a54fd601f864b008a113a911d22305ad4fce19a82bea7e32ea45d0831f16914fbe17086b6a7db08d410d53eb821a028488c53e9883a14729f3c0f909054d260bb817300694a6e3378709221d44fe382929a91bf012c46f8d2ca1db43b427f49258ef21fe486548f18c72190416148df809e365446f8d6b11e21c149a48da5227e102c2028daf124a363289fc705009a35640278d9527ca363489f8daf124b1c944b689251aaa12a41948d1491e3013c6ca88f126923692478d3dd1a2a35ac46f804f1b2a4f9c2548d8d080a23c29f3c04d1ab223ac18f8d55066a16f46d78725124923c69ee8d1511be013c6ca83b327ca16ec4788daea27f08dc89f496d8e4a16b44b653e587660f4a9f1c819109d23c646f8d6b0e4a249447884a9063e36346aa85c107a5237e0278d9511be4d260af84d10812144226dc4d709b61bd246fc04d1ab2013c6ca8b431682237c26b84db2691265e3c9812491bf36940268d59009e36549f185db1b5e0cec10c8d8722b235ac39288df0712265a9f1c04d1ab2013c6ca8b4316820d0419c86f527c30ee41f653dfa1c64d229eec15b21e54f6e0e681f8a62b122c98a53d986161c741a3528186224a029ebc5cb0476170a9eac665079e172a9d0c66905153d7637c93a099df33bc7ae82691f614f4e1d486b307490dd60bc854106e94e5627a8709272a15929e8c0e924514f3e35586a30ca94f3617686b6a58b1af40ec92c4a79722a439546bfa2da1af635f86390d79465e3309196915b16744564d41835a35028e9c15d0285214e42991d2a14f429c8fb53c98a961d629e3d3b70d2548de338859d0be648da9e2c2170691462e3bd918aa78717e4393523da0a648f483d52dd8e764b729e0c8c110e21c9a9dfc21b06894ef62a2920ca777037416b80b122fa1f829cfd39f0e4d1746393883f0ba14ee6887862f06c54ede4388892a76b182c33f86b4a7674c1488753b1847608029d7c3db10894eb618186f4a757090c1b153a98bd20b2434a53a78e3a1bd29c5c66f0e1217e49c5910ea74b230c43985b103b20cb2373c6e706594e669cc88c2a74721ac448531ba63623029d0c5f90b5d4e7e43588aaa5b321cc96c539d8fa6226a9cdc30902620cba9ccc8810d294e5e09b90e0a72b428439f539387aa0ef29c8d1130e7d47b61df91eca71f05e49c6c49124d14a6e333929aa717444c3495389937226cc29b89b6a70f0c7c0ef5385822e045437a538384a608549c0c687057d4d2e9bb876a88a3057c9a544498c72191c225444588a218fc2244433888a10cc32a537f824a4df61a9937b8ff21e629bcc3f10762049c9b083c48417173c10553778f86082414780c8a6eb1904329844ca6e70ec41e25371809e012c73b47e78d0a1d6216cc7790fce0b629b7c56120f54db61e2936b903a1e2a9b4c0f309054d9e2a09270a6cb102c1f553638c72191c2265361903a1e6a9afc1650a254d76348907ea1930244044848284930fdc3bd424588021a4414c829f048a092406c90c8a6b71c7434382190bc14d66217843f0ca90d2e02a815b041e024a1a1c34b0dce0d0a9abc15301fe12ec09e535582321bd29a9c0ff024d15fe2bf850ca6a308ec017810f06524d3e2de81fc8f7f16fc310478980e201bc03981df0f7e1e643c4934d824a002c058534380e201bc006801126854d2e2688142a6930ce437a53478f764d163c280b0a68702c49a0d2f3024d4cfe2df83d2a67b073c0fd533b8202049a99cc4d907c94cde3df8798a66b071c1065333a5e602ca998c7170ea54cbe04b80c6a65b45f4059532b813e039c06553298de21b8c1a453278d921b44992d10f21360d8a991c23903f94c860e381e3041a16ac2e6861ca10b0114842531f8442083298ec54324b14c6e4388728a633211c45953178916121c53b53158e1a13c425e53138efe22a2770c0d701aa3b82988c0e301b234f2987c3ff19052fd66368bf50b9e3232986c4a7024d4c2e387874110f6225a984c543088d4c1e123829ca60b21c44605303838e077a980c27d03f54bfe5b0832117c54bf639d830b21494bee07480cca5f304943c9879ea5ef19ec88752f5834e350a971c30b068d4b86185839725c24b8a93ec30b24f94bce3c38796a5df451c97752f18e121d0a977c84f0a014bb627884eb1521423e8ed908ea5d70c2c92d434d84320d32974c11302854b9e365862d0a314b961209290a5c71c641cb8752a5c319241bb52df848e422296ec30b0de94b3642e885b22aa231496647478cf61d1a96dc30b0716423a96cc1d90b614b5e0ee87010b614b5631a836aa5a705b495452d1a132228a967c3890e854b361c3874525971d0c31786cd06d54b261c492c8a1ab0c0c86a52c98cf61d12963c38b07514b162f485b0a5871c6485a52c18e16228295fc30d04354af61c1824711454aee181832ca573092c14452b78496) (ReplayFast.packedGroup 6 0xfd49f1554182b25502a99c4032a654e9e84593a6898713bc26153278c524c9a1a5c04106951f5633987d4915f08cc457554d8e2e5532a9dc23d2a7554be021952eaa57100ca95517980a645e2a41c15129054ad62d192b48bb308dc2ec546181d651829fac63b27e9557e0a7812684170894105538784524e1a913c70b244d54d611d9534a69f08ec9a7555d82b65282a3dc23b28f54c0e10f9302916b18ec45a4f5d8cb23d72a26c63b289922b633b88aca76b197c9da5339880e4ce2997c0d3265d4c0611c93009dc30364770531181ca4c4244ec70f1139225e3878896855308d4154486f876a21baa31c0eb28c5237e02488dea7cb10149f2555b881e50023f3c7150fcd43a620290e8a1a7010c869551ba6aa02ac0bd4d69834235a28afc39721210c26184951aa23744748ae911aa183054c8605081817a168c2129081089e19540b98177079e457a95cc2e1257107de38281f722024f54128824d006a0c240988332aab310942a0852eaaaf1c643a9555585da44b290cc3032431554e38e85e6aaa3031433e8389221e230c3ed882d054218d4230554f882e1452aa6c6850fce13642f35087a1060864843554b847207e29f1c14d076212ec1e493e30a015526a7083d2aa8f0ffc072876aaa8b104c2885543880e0faaaa0c72506ad54fe025814d0ef54a9e0fc92a703f554f6048808b0d0e19fc179553b8d4a09fc179536ba6d60f1aa9cc00f018d478e12b82bb23c554de0769206aa6b16fc0fe530d8202054c9865533846254c60ac877aaa5f434c9ed8705245d54b633186b8aa5705643928504aa5300f440b877b00120f12a93c0eb24514d0e9a18788aa4b45f4a715523a48e185aa90c0ed019142c611e90b0aa3f02ac0548654aa3b03e411e86b105e5546e1838034aa33198432a517982ba45e2a60d4c10789545e38b9198a4cf1cec933551582ea05c488c551381d622da162c40707cd0af6162864905795446339829caa1f231c3a2550d8a5e14c424885549bab368c25d8d909ba337542528dd0aa170c2c1c5926aaa070574a818143093214aaa84d4fd0361541e89e90a10ad154160749206aa070574a80d46f25d214c2a7fc4910a9614aaa7ec7ab118953ee3728346a9f30e1c51e54f78dbe0d1aa7ac3a30d7148de38984ef246d44d689a8e00a9e7368c831845520b153c633f85de908b0f6c2f58844a9df0f6c2f68844a6a7051c9a954eda1c651bc37a54eb89b2050aa74c75d2331539e8be94b0a9cb197c2e24a738b5a29ca9aac11b26a9538e04b80d30165538633285c4a9bf071c10454dd807a0fe48a354db8812024aa6cc04f2315535e4138074a9ab1d342a954d3813252caa68c40902ca132c2bb850ca99f0924a66c7850165532e04c80df29934634a5954c781da032a2c1c583051b059428a42838506190414654c580624cfaa61c71d0c3952260b29488a74f00bc10d830f274d17662ec821b0d06187aa60d3e309fd52fe2ed840b07cd52f620883d2a977101c1f254b988160f92a5bc4a926f14ad618192b4a96b103c28654b381be02caa58c099016552be06683950aa952b607480caa95701142078092a9534e140a154a7866e0cfc37a54a588120f92a51c7b1037952860858142a93f08ec85e549d8e321d52124c04f0491526e00d80230125526600c802101254d368be934ca92f054418e90cb26f74dec0955495a70a51daa49c04f076248eaa48c4cf2915523e267850ca67f104499f53db84664f6a3bec0390ef9523604b80b0a917057c9745489807e03bc04944c38e1a121c37d872b115220d42615487854e0ac432a5485820212ac9bc548382020c7c0925481811a023c2ed861ea8ff088c1a9547d8816176c8e7547b88221efaa3cc5bd066951de0af84cf028551d63bc87f906a551ce02683f70b9e1de4a38c7c90419430609390c109fd51be26a8117028551b61148352a15b022c856546b838a0e4c2aa5469843e071c0f1546789065196330844ea8c7029415380c8a493101492450b181f242c2a30c2ab28bf086c01580c8a8bb00f41fd914690f312ec5bf486b90d621e2a2dd0d105520d1aa2ccb050ac22c1a62ccc590ac23152a2bc0a3223151565cb856117295136326944ca8a7014c02a932890a712244295451983a305e2b08c1e96a72d4c5e88c1706422d3aa27c0d51669467e21e919ea89b0a2c9918288a8971a445db54499692054c5dd4a838be62a0aa23c0df0169511618e8151024950ae44088589443168c2d28a1d144217cc50f519fa856319c1fc8c82979b2f348cf8be2a8871abc30b544182ae053c5ad543f8f2e049aa11c0e7284550f6021803f051550c632686f10b4616a436d8289050a4faca18543ba28e1c943fb8358a873036ca1bc09901614c8e2d185a9264550d60b18514a867039406b8b34a8630cbc0fe542f81ae451a516ca2d145150b61908a0c96a750b45a9831b169550b618e831f17a930de61b856118752f361158225179950ae20083fd18c145d60e39174a853036c0718b04a84f1dec3bb8785269b1e4c9a65425990615846465423813e032216cc69105b15086a108c1104422fe2a10c22f044a2f9a9ffc40927fd507e5e18c7f98fe1584644541d96b615845ac541b96ae12ec5a254199106200c1b4538b85262cfa546c65927152a1e54385eb151928b62f58a2ca82f))) (q (q (ReplayFast.packedGroup 6 0x279c1c185f90fa959fe1218383059a4a42892c7370e0a0cb4a7681ef0fce4492b3dc39306061c641a295ed026204cc87096790e6e49dca7584d5256a434c19686db2cfe195cb3d567f8e6e1c641c990e124ee135495a8303068a0864b3c91cb156226e45238ac314ca470c1218671083a59f688295faacf71c641c98345042601048c3911d0d121cdc32a8257054a00d41d283bd031606240e183cd09061132b3cc719072653a296fc38325bd59de2a595caabd30c34af45675a03640943928fd4a87b194c214842b287a00d29fac5a70b52452c9fa9348ace712442a58532ace3194c298566f80860104199566d8d124f2638b93c8acd75574af6566982da4b3428d52a59142448495246338e6218ca1b1c73521320d8ab33c8bb2535599638e9194a7733cbc742819b1d854c9e119821aa18b17e47ae84a50e4d1b5639c8683218918ce31986d51142455446093b88c6718cc993566382da4b34afd5661883a43d2b2fd01b200e12a46ff55678d06559ab2ec40f0a29596e05e8194acb305e494c5657884a59562a094feaca71c5c2a58754aca33cbcb27cda503423a12b26c13722dd0d8e1b1889eac97182c35c5647908613bcb235649884a1504afbd2692296125c24c95f70ca9591e9cb84c0a2b7456c954439987aa0f6c8418ac0860b0c141cc56459b0239b40d08f0cac870b841259092ac83080cb0551ff8a6e47fcb1d563f8a6e47fc95450a788ce429cb1d563d90b258ea909d5d1089d0e661cc9212ac7714dc8f25639860604cc19756378d0a177ab1ac70d2626428ab19c0450086172a781c7251e0558c6243929eac5f092c95b959326560734143562d88f21984b15c53d2c5310942265627884a4c72b12c727094a16ba24ac141092a0472b11c60b26b54b062ce92c0a3b71c7c8ed55c9889a5724227562182665282aecc4872bb10d8e31986d106c5587e3489044a7534ea42b7857d1dfd4ea678085892039085610a93a8ac3b1994225561b8b5a0f1ab0cc4010ef50a7e0268049053d585e33e8882893f1c9c24f8f5cac2b015402b85e6ab6719b4ad956138122086ab08c1670a3545fe8bf846eac1f07341a4560d839a086ab05c66d0be61c2c2e9560982ce06d2b03c3010f6d58160808124ac0700e401e84b4ac0320cc40b83c6abff19942e355fd872e562aafdc16d2b6957e61a683e688eb15e423a922507a557662ce95d883af0c340eb55f784ae094c01a542ba8561a52afac11f096157ce2548f28abe319742d755ef817a4dd484955ed915e0caaaf5c4910de957a61878034a1471bec85155e78e3a1792ad1c6fb2b4557961e98444abc71c7410c8348a1471c3485155e1811e023431055df9eba4e8e9d18692abbb18c445055db89de2a9aaecc7131141574e2a180bd0382574aaebc6850e2a1782aeac10d02693f8639a885710ba22848aa863306d53f7e38985eb10ff0f6c43f88ac8383070409995b69bd73f7c6f58fe0aba719a43249363274250f40f8847aaba318fc329828aaa374cac0ca5355aa364d5432a825702f5573e021803f050557360bd810d0331572e344839b0c314a7e386929eab9311d41e955c7806205eaae2d35502f5430e33090c2ab871c6c8ca55c189de2aaaadfd2912b6a44843eb55bd83d60a2a7efcfe1094e12ac7ef55bb9cca06846ba4d699ad23bcaadcc1f1065537ae6f584a51bdd35a66b48e5aab6f150c05e8198ab6b122420e8520ab6717cc34a509f8e0a427aad8cadf2b5f2b3c2f68ad6ab5b17e456c55ab8cb217e47ae93a30d2956a63238446ab4f19cc34a509f8cca170c84f85c4ab4b01d441b846eab471c34277872aab430664acfc1630269567602b83e30069566e9d192d6ab33057c0a1559784324e021a6c71d06992b362f98acc9fd302ac050844c9fc33fa46f884a91fc10eee1dd849aab2b4c643935593857e447c1635591805a032aac7c61f0b8956369eb809108225632892d125043556360fc85c4ab1742443248618ab13111422680452239561e3998489113d48de37d9236a13f07bc84f53d78b964f5c0fc47758eea223a96cc5f90df219649cc929b0592230c96c8284ab0b0bb433186baa36719fc35c91b32329560e7b2827119e91b9e36b86e6ab0321cc44085b104ce1a52abfc219068955f610c957b8e3a0d129d4c687057e4ea42f05579a43e033c052912283af094c10981d6a2c74d6c841840b22c6433c29855778a7e14be91293490a5a14bc24c9575885600d2ab9c21703ad489624b84290a5547b621280bd0cd2113a880c305244942de23c80bd26ea11148f6910088f711ec85b556f885210ac9a480350262064a167d39925360b3c16888c32ade1f6c0268049054155c684c836aaadf4a6c46188731eba230443893990bf21c24ab6872702b251743fb90ca8c6f107431b9290aadb17e4ab5d31b2535506639a9418a73319bc32c929b0bf24e628a8c68726b608642f49150aad3093c84855678496198c32a556582da1d143a1862f0c5a1b2c45e5563a10652e49ad55618a7e492aa84c67b018a542488753bd89224ef2240c6390dae1d4a23fc47f09014eae17b837927552a0e2fc8a82a643087c990508f8e76423aa8dc64f2a3553061fd94c0a9270fc4a495473844a51caa18c63b28614dfe0a8937e8b2315e42c851db8e76476a8eec05723b922e639a88b8a7c7) (ReplayFast.packedGroup 6 0xdac0b3938d09ca2a7c24384ef253e48b40cd8c8f07422ee2319c2e705790be617c82e5158e0e1c1c48a4725d6279a17cc2e5158e1c240638a1b25662304438968f118a1eac45f91210c66291c185873112b2255437d8fb515624bac1b8848913ce059c2908631083e108445082f905f61da43b387b30f3e1ebc25c84ef09ca154481c47af827a2afc06081b48c671ebc0638a1b05ee0b9456387090e621bec2728a9f090e13bc3198c5706f222844dc88c1221e1d0433d959515811ebe0638a1b05ee0b9456387090df61b9c24892b3117e42649d589b9251e279c123927d06d51b9e3988ab1091205b496687430a425774460413ba2162302063c2e5158e1c240638a4707163ed494990e52532279c11f8167259e19ec1c488c3118a1f6c3d586e6818f0c541728ac70e121bec06383810722279c33d910f118220ec42188710f5e145c5328a9f090e13bcad190a3253e459c118813b06a64dfc3f984b1102a14ea532c0c707020e444f387af05ca2b1c384867b221e23143d583030e3e4e340b396a314c91ebe1728ac70e1219ec88788c50f5622fc84c9121118221c4181831512b22554558848902da4af429082ff05fa107c210876d0eca1d9c3fc87af0f3e457c95a8a9f2b46428c1188352a56b12e438f8abf01825a7a8afc6fb09f21cac0aa814b035d2afe09e81bd035d031e18a82e5158e1c2437d8387018e2afc4f3867b048e443c46188c10fb620ec421887122be2a7c24384ef2b46428c94f9621046204ec29a937f0961457e181871f068a080c15080c514c92afe18182e5158e1c248af92b31186230443e957d15822afc54f84872c8e588436b818b065d2afe39c830309221c7c95a83452d1a2afa959c743158d031e1728ac7070e0c54384895912aa2ac4244816d0e864b3446188bf118a57ec29087d10fb642643d586350c4a18b420f842106ca228c17f82fd0ed21e3c405837f018e279c373c6e70e3e139454f855109de40e2373c30321c20d1409b8203035e4acc14c40c7851e457c0db81af036204dc063932f21c2035c37381d904e95a963248288ad470314b4f56a18a82482ab4fc8a72d3b59340da569bac1249a2b4cc65f0b855a5e3318286ad2b084c1a256938de657a42148532ac43121cb2383030dae1b9c197966f2c420d0c02a81cd2d25457e1d4915f07495a4e2aa852ead2356741e783bcad1f1bec27c83510e5555d691295750a555a36101958ead1705dc2158532ad13084cac956558cf21cfaac7c5ed1139562e9e9844ca727198c14452b785be0a2499592b6a4fb059c934515f85ce1d8a892c5ed25ad175633a85d48a1705f4285508f85be0e923ead28f27110b961728fb515620b941cb958b0a9e49f4a8583970e3253a456192eb13ce19ccac5830b230e457c12d895702e24a0401a81670ca61934320908f23b21f545328707083a56d40628859105a0f3c9c98460a1ab4bac940821a9f6b05e443447d58e3243841a2813f09b257b4892817d074a08d410d82f30116491a1ccc22d12490b961c982e50e321bec3ea90d509ca53a41cc958d13ce291c50d8ac3153e29941c180c50e6a0bdc24384ef0e1a315c6bf877f21f247f44548fb5205a1a4485152518e1a13bc243884310e212f492890a2ab1b092c34482df05860afc995820f04260a24141866703f90e6638c82e50faa1bec86a94e909ca26e45238a1b153e5634532873505ee121c277870d0732279c1c18c57215e4eaa1ccc70d09de121c9ad83990bd2563c25e50d5a792191cb2a4aad8be6142c34a47d585ca1c643ea90e129d204dcb1090d5153e121c55656878a8247b2955d1fd15330e0c0628d7e8fab0c0c38c854b2cee4f243f386390c92191c1a294ff2ce60614af6832b21a24aaa172c3930faa0b9454c8ab1148e286c53282f72bf621748aa92bd2b2b279c557c24b05be565a54cc7d523961bec5588a4714362994560848905ee57ec96088568fab0b9438c87d52cf24864870813715321224556c6fb15862a7c55f84ef0e1a4a7c2fc959495332abc54c8aad090e13bc38685f90982563e98c90a28fab0c0c17291cb0e3259e4ac787e7210e48645588a47158629944f38abf048e1074afd867d0b361f52ac7c2e52cf2472c9478ab1148e2b0c53289e715824864123841d2bf619f42ce8abf0fab216432c888285cb1f541c982e52b1e13948e586fb1562291c50d89e7153e122417b8383257a13bc3868c57215d5a16080937eab1f0e4c172854f2b9556365618a65153e48dc56054a18ffa4abaa30c193033202840bd541983f25634ac742e585ca1f54b3c91cb156226e45238a1b158629944f3824306f2196c1c1867d059a30ac31b51af846a518220cd58d2c66024a172c7d5283259e496195cb0d121c6439b834506861b7c378830d00a64f74aa6813f09b2133ca5083a305c60b948d7809308321904ac982c701464d56995819088334d540c98191087a563422186170831528615f82bd074a095ca565419acf2086455889b9148e286c5618a651582090c1bc82f70cb619c40b6841d0b3a50623eac7d529415a0e07a9681846a0bcaa50c3030e320e4c1a295ed02665284870567b8db6168c869832c8fab0c0c38c8393068a57b4098813321c21cdcb3d87d50b461c1489294ed0c7218623eac3030e320e4c1a282032cf226e45238ac3157e)) (q (ReplayFast.packedGroup 6 0x6cc23180bf11e21ae2647c13706912a2e3828ad115121bdc36b8a8b15aa589c53392c313de4a145258c8f07261d52647c247070619f4062896f12e615242a38aa11566121c3868733083a05b4afd95bf117a216442b885d1fc21f6c41688430f5a1b44150928708c258c485982f904420fcc09c826d0d1e504a545ca8b07221c145458c8f0716292a647c70515a21c246478ab313de4b3c45f9121151257ec5334c8f8e0a2b44544897112ea55845258a8b07021c244b78973062a1b7c36b8743118623043ed884310e20e444f7867b048e4ef4550848709de58c425e95a3214604dc0a583f704620d241a982030fee0a64a1788a695171c145458c8f156614fcb2c931b149615141c3903e991f1c145448ad115165b243b08acf091259a489e8a4b117e4a64890961095175b243828a890e0a2a2c3b08ace95171c1436b92cd151650ac3378c8f14ca080cb8e82c9070e4a6c46187db10fa582c5658219221a27ba647c475191d50ae3af92cd151614d438296270cb217e4b8e9721157a0b245388671285657ea23ac8c3118221cc438847495175c8c3af92cd0e0a1b7c36e9627133e266c52986590bf2496c92e90e5253205c4940817513f6271c32980350ce60b3454595ab0e161c341df8add155656741de57238dbe1c14966913d1186230443987db10e211d4525925b24ba27bc4dd838925ca299a966c75f0e0a1b7c571972315764b34b928a50ae53091c12189f9251e2712966c16d259a5c9eada8a6eae4b2b4432c859b0cde1cc492d925d21ca27e44e2823f07120b3431b8a6eae4714d4b90c6dd241a151498dc1c50dbe1b5c53290e12e3a55740cc832b04fa57b2548c709263644f24ebc6710ce6275a545c6952b56224c252887127852a165428a910bda2a2a543ca83150d5c7e5498a950bf22a22b8ec1c50749589e3af8ad4a18b17cc2f58ad090bf08fcb8c460990be182218bc317227911d638490c483ef14f4b13968703ee11d2b8dc71f09c55c661769092ab8b547cae257178052050ab8ac1132e27028c0bd57118eba154ab87c4551cfd5c36118918aae174cac6bc570987265272b83cdad03423a32b82c7090e7d45d610f91748253054c0808128ae07059c94e56ef8cc25bbab80c0ff0ef955961c39564ac2f108cb0b51258cba4492959c5a3256559ee378967aac370ff4b0d56ffacee558a861c739218555061189540ac97197cb2556fd8e225b2a557c391155d175638785d4aae70c34ab952d78cba4b5a122c67304894d2e026934aa74b1be49d252658dfa4992b7dc5e90bda177c56e56f98cc21adab7bc14f0ef95bd6372852aade7191c29556378e2a58dab78c479089a11149b18423297a465ab77c4790d755bb62078510add70de44e356e98a8e5a82b73c239075d5b960ce9306943f17cc2f68a1ea13b0bb4849864921394206ae787390a824202b5ec7652d7949ce0459272adc719649dbc5f927864edcb7053c78cda17cc9e356e18ce2119c34953c7a78e466a989c59b26264f0a96ad09922424b52b6fc4f114e94fbe331868327dd5b762338696adb719bc34956d984d64eeab6bc553207d592e33f964aadab4a6c4608871151a156c9e156d3883a296a96cc66925b15ae63b096b8a5ab4b5429053c38df24f0aad4c66108f2105c20795a9232d5b4612189a2aacb0d9484d9564ad9f4554463880510b6122c887862d0a415ae623c96b8825349d409456cd8be622b2b65c679221d5afe33d96bea26b44d481f56c9838a0ea2b63c1c507555b162ca95450b2d5b0e13c827f0ca95b060be95b901255afe33c89d4ad7b1a5434995470e4d5aee0e283aead73198485756b7821a567ab5ac6110e3619fc1f085dead67150cb58c4790b2d49c629f857924e15a468ec911d2d2200d2972c2cd25c95abe05c842708995ab6332911d2d5a00d2556c66d15595ab61e78446ad571244b5056a9818a1dca13ac241059a09d2b1ad21f1b5214946d650c58df64312aefc4250a8254328f6c0232c69427633082ed213a47b23cfc67f0f3d427633182ed0d6e561420a80bd08fa225484e83aea1fb17e4aef5081a1fa4202b53c5f92b0147b635b82ed0a8202f484991ed112a5a8e1269534acb71504b2d569f8cfe4942b46d59d0bcd591e31c9646a2a71a248a95647a6c6113c2068482ac6b01e409a5621810e0bcab0bc477079a111a95bc24b256d1ebe3d7929aabbb127c94d559b82be553a10ac25304295656995953708991e7e32f879ea82f035c8c7539f82ce4e32992c5f9273e3d7289ec70922794a96399873f11824a9445f52b58df6121cb1a52b38b4a185c652529f85ee090c0ee8369282e0c9289dc387275542be173913a86c70e1c1b193ab0c5242ba1b1c38706c622fc88751a9870a19ec1239324862f17e432c87090df6230c460849f10e621c42d883170e51459e45088570a31457e25891a90a31127e2fc859b0e121cc437d88c3118221cc438849f1141442e32982c2991f0e1c94d4c57859a19cc2fc959b0d292ee61b48abf8ffa21b2532c303068925660b68735257a3f8440095dd0a4125569e4864729fd1ebe45f909927551e7e30586b68dcf1a0c39c86612c910eb60df83ac85f31074b0b42e58e32153c3aa40c78df60b945638709018e286c17c838107160e4452389e705ee19ec12392b30dce230445f88432132) (q (ReplayFast.packedGroup 6 0xb86081846b13f20b8411f909288d7091c528910102ce2a542358abb091218d4290885b118a4b22235c46b14a21b7c11f924c88d7040c36d8247048627e436a89c488a71ef43fb437587225b22122c2df0505040e54a8991132a0914081837514a10f662758aa88207040c12287dd0e7a1d8c56f84531322265433785412d8227141c387452086230c1c887db07b1114e4c889950cde0a6432c86f70dba14d484a81672e525b044e283870e8a230c45f87db21320d9cac085eb15b256ac1ecc9f905234b945374245ae4a2aea081d72515761f7456f8a6f0cde0a6432c83150dee1b744c7899308a614d425a8ad9277a2aa438891e9090e230c46088730fb620b44218425241a425408184c5097a04e427684a50b5e16d42f4935b13f255441c480c525ca45d4235845e8207059c8f488c30fb614d41ea8103077e129484189f9243e0e2406292e5138a19a422385790ae63692081c3d907aa47a446287ab1182210c41d88c3110220b43ed88730dee0a642cd87110e62121c4508993131e19bc32c86d70b5e17a42fe85df0bca5c843438203096613044fc8103028e0e24062824505220a8225ac5eb229a230c43e88ad277a2aa2229c7dd15be29bc14c93bd155247a4461887d08a6596456c44538fba2b7c5378299277a2aa48f488c50f56230442188c3110221cc24387110dba14f484a8167241a109433786590e62166c37b86d7096a0efc8b783d52bc61304b9085e90d2616c434a846308a6111c441866904c22712af1c3d50976420c4fc921f018a58d42ba8da0a2df1f748f488c110861c4436f84c5026e578c3ee86df0dae27e48b79550896b1f748f488c11076230c439848705322b7c32c86f7096a16d408f972d83b20caab90c7110bbe1794343820313f255441c480c5097606d2963c6df0dae4b1c1c5886902fa5c82b92d72515295cae0c1844cae4b1f7414c859b0dbe2b7c53786592cc6294494989f9083a19c439883892e4a56d40b391012246271411f82cd0c6d5c963988859110608fc96d57238cde1d12a88c241059a5442b3ec6df0db61b6436b8a65074a0cacb6195ec9b0b22246c2566b872653fe3af96c8865310942a094ff0dba49a436f86d70726438453283292cd559662f588ac9fbf1b5cb0848458a82153a3eecae305321b7454a8adf1fbe2aecb748ac5072629bc33887dd2cda2aa424384eb2b56211456c47dd8dba27e43ee926f14a11f7636b8a6f018a1b741c1824721c2299409b820305421f743d5969a9fbf0a6432c8a950b361b5c3998a6f0ce21074b9189f91fbe0e3c52882472cf93f7e33886590b365964562875f0eaa45642a48ad91fbe2aa243fc71310fd59663389658ae4719c4b088395158a59662339658ae4350bc53256c18dba0ca493456598e661074b1d8859105a220c22e823f017e43945288247048627e48a989c4ac83522caf683488653150405e93672d0e1034b208199065204cc8e28282ac8306fc0e196c0ac4f1a0c86156118ebe42d2adfc39529d156ae1c8942aaa0f1d84ac2542b8dbe1b5cabf46a58d4a19523b9c859105a1dca9cbc04f009a175298dc039007a12da966c6dd24dd4ac61c98752a46b15942b1815501c651d2568c38f21ca19243ac4aa1acb21d3436f86dd02f2448c32985329517150c05e86692de125ce29e90948fb31a0c17386b88a1f133c27242998e0a1bdc36b8a8915a22a2c06384f50a1e2b541c994e9159e0a644f78a6504060864565870b0be648d4b0542998e0a4b34565850f15aa1b5c5448ad1072653a4567867312e62a2c06384f50dbe50ac55092510fb2219c9cb931b214617a42f0820321c25574a178a4b048e0e0c14c82c90d224ac42b4542faa1657b2a15d3c914ce2acc233963b23f64a1a98dc8b1115220b441a963115424f245338ab308ce4a1a966c70515a22a2454580c70a1e2b5436b839329d22b3c27a86f70e1617cc39388b114ca21f4b20497392e61c142878ad50dae2b441c994e9159e19243a586850d124394565861713de292c2f98383208925ce3828ad10a1e2b5436b839329d22b3c85a91590ea627bc56586170c9217cc87290490706292a4b7c41327cd143e38292cd13de2b443848a891516031c27a86f7259e2304438919b0a1e2b3c301896f2a0e119c533496f9512031c38492cf118221c48cd84f50e5608c44b78973062a44360dc81bb28e9143e3828ad115122a2c0638709259a27bc96788c110e2466c37b84f50e5608c446287ab0ee20e2433d896f12e60c5436e86d70a1e0e2c525910d285615a498d840101ca052ca3a542b8e124b3c4608871233608c42f4896f12e606e40dd83530fee451c2fa83f715964654101955114cd44363828ad115122a2c0638709259a27bc96788c110e2466c37b84f50e5608c42f488c50f56230c3ed83890cf625bc4b983150dbe1b7436b910d260e080c0608349232a04dc565931b0bea06e4a3a450f8e0a2b445448a8b018e1c2496689ef259e2304438919b0dee13d43958231118a1eac42183890cf625d44b7897112e60c5436f86dd0dae0d1c09b850f154204fc98d81b903764ac41a9916d0fee0fbc8a3531ba72a06bc29b816724d22aca966c70515a21c245448a8b018e13d436b92eb14960e1c3a188c1118a21c43b887ab233617a49ad8acb0be62b3c34182e70722438409b92b10ad2) (ReplayFast.packedGroup 6 0x93c10280c7070e4e6449288c110861c2436f86d72b560d7c4fb8aa7048e1d1cb269630922f0a64081824f040a031c1c384ef122e4e6455393bd1572598c536492582061c2488792cf0cea27dcad58ad6922f040c12784ef0dee0c5414c8205018e0e1c1678aa70e121d0c1afc8bf224229b4afd93bd15710b3e384913d0cb219bcaee956d151a230c1af822d21960394b5382cf0fee1f9416b450b838a1d8438286df0dba1b5c3308973277a5bc417081832c810dd6123874685a71d84b5d424f849e081453f8a3d122e1bdc18a8299020624b4494838713660b4c54982430e121d0c46187db0ec207141ba89dd0a160eba169c709258a4e64ab68a8d02b20ffc16a82d328e9245e1278a3d070e040c494892d0e120a6418a86f71f5e2a4c96293992ada2a340ac83ff045a0394492424f922e0a64081824f24ba0e0496c8a931f5f08147d78a7e922f040c14c87051366197448b8a932e3e44f433788c311021a54166929313b9245e102899314fd142e94a8a5a85f30e242854205922e42ac08182990e12489c4ee83892daa2a4c96488c3040a24bc49585350e62166c9258a772aaa26cc32e824105f2296a913d293040942ae1029293040a245c4ee92c9117e44848558167244e05e49f48a76a44f245c52d50ab840a245c4ee92c911860a64398859b0dbe1b748809123136608fc32e8a5b05f249bc53b450b82061c2436f86d72a160e2c4348a6525b6080caf6823f0a161d1a48bd0ab040a489c94981030e1213d414c83150dee4b343a188c1118a20ec43887712636466c39585ff0c0248d4027804d11ca554448b52cd8702439494c86490ca606140c0967ca58b1c2489e93052785489e10292cd21561cf49139293020613d42ac86df071621a40b395790aa658fc81f81a51b4d489e10292932156156439e89e507160e24b6b50ab840a156439e86df0dae14d4963950b071621a453292db0ec657b4320865302fa060cac5491387aa55421a5d59d0aa908161a59175118a1eac46088711186220441682990e0a28f44898205151e42ac33f8a932e3e296c32c96e0a157040c38486d7215617a42f085df04060f54aa88a5aa157091c33d8387125224b40818709062a1bdc394872702b213ec85582030e8e229c11680c1124942ae36f86d70bce0d241ea813714b6031422f8561036508168ba88c3118221c446287ab069628f44898387125224b443e81030e120a6418a86f70dbe1b5c2f6958f244e4c2c3938203040a05641fa8349026e0d4c3fb9147037603040d9491390fa040c14c86df0dae27744898a8f2b1e080c1c88344922756ac4ee434ba2ea23143b888bf2242230443881030e120a6436b84f523364f0c2f485ed249a244c855834b0a6e4b4a855c6e713ea1a0c56b46e78cfe1a1c4fb434b82060a644388709233618042f685ff0bd21bdc27a872b278620ec18a86dd0dae0d2cb0a92510bc2177c373931b246a56ac47246e78a6a4d6c10b88e313c227941f192c48697040c27a8705062a1b7c36d86d713ea2b5c4c18985130225fc55b92350a6a1b9c3309643218610940bb817304a60a94aca80350d7242acb0b839108fa07ec870834506960caa489c6d7020645d44608299117e1c2443884f52786466c2f485ed249a0e1c37b872b0c0217fc46287ab0ee24484461882d0fb6156439e83150dbe19ec12389132c760314150804d04064be42f0897f156e48d41a4842529d14be62ac873d062a1b7c36b864725f225fc55b9235069253a629a81372c12543297cc3150dbe1b5c33f85e5130e0f541a4923508be04dc2af81b292270a640819175118221c4384919b0bda13d49e1891314d619fc536491382060a648ba88c110e21c248cd85ed14d61b5c081917511820a64384887109ea4f0c8cd85e90bda493430085ff0dee1cac4628771062a1b74b0a92510bc2177c10188a70092085c52f83e3122a244c91a85350a6e298c962d349212949363848a4d149e19fc2f085df26b6080c1ea89cf2aa228da8bac1030e1245343a192c9070e2934ad589cea2df0f8c9a49268a16f19ec85b5109830e111a85bc3850e893f862ab84cf0a121d8436f86d706925aec02a916c9f5f1c143b08a8a9f0b3ebc6b982931f09131617692c50989323e12382f8915b150c85b47dd9fc214823d6c6d708d70e3ca7442e188f24852081c2e115c659e408142e188d627e41c4846b13f20b843988a950532166c4568abb14de1eb44e2865d191e0be4b1e8ac48f5b11ac4fc8a6f018a2a5417088ad15761f74528867b0dbe1b5c88081672b6a216442e87db0f5a5a741504c8f8fba294408189938ec24b1a463c7610d7922b63ee92cd14a11f7623589f9152a1f7455d816d115a4b3c36692bd100a216cb9348ad952a22fc89097268fbb0b8423589f90dbe1b7436b927d14de03143ee92cf114e231410187ab191e06d23eec6cd06d6455446392c88dab55c43d444ed91864b22262c66322121aea260c0ff028e4be2235ca6f152a040c2358479158a130445f84c5224258ec55d44c5820611ac23e84770d0626444ca86db2186095c06582e721560e4404981bf0749130653792eb14a212f61c39128896b4554463912888d74bac5288103152a19845379663157610944c889950dce1504226818302fe040c34183912cf90b8617089c50486090452892eb13f1))))) (q (q (q (ReplayFast.packedGroup 6 0x142e55e95fb2b6a5c0c529412f90e6027437b829902060d2c36d86d905f213e43b0899b133e11e433087270e162b7433f8655232e1aec308850b0b6207641959573223a04bc8b6450b8cba541c4e344f9862a031c09c899d133229c455e84892c7614dc42c8857225621cc41d887110ca12b43979719078648d44e3822923390be636d809d0206430c335867f0d060be40638a7115ba13e44fd42f9813a040c14c93bd14e22b7417c8aaa89f30314081870b06961b7c36e86d7233622c4454887d0f4e174c1018349068a04dc1c0969a898b198423c849f884a14f4223449d8cc2484223ac66327990d7e386923886970a6408185ed0bf217a404e87050dba1b6c36b8ae113362a5c56e84750cfe46549f2835f018e127429a8537157a19848618425212a113cb5080b902e6074c1a5449d8206027454b835f0272031c36b829908ea0f542fc8ae10bda2b744cc899d0c0217fc18a849d15561c34b4f923910ce20d445492352b45127636e809d0532040c2f68add0dae11d454b835f018e17a42fc8ae10272127455e91950db619fc86181d31336267c8b7449d813a2a5c53884890dae465433f86f70dbe58ec42b912b1076219433084b10ac6047c23186b905da57b21afc103053202742fc8ae10bda2b7433f85e906bd11d62f685f915c22b7433f96fa86eb1d7c1c9915886cf17b444b43658bda1742180c27701ba09ca167c2cf0b16163479c42cfa0de163c791424f877e4c22102d12b24a5072e3b7965483930e141ba413989ea031a084c65d21e9027608483010139042616781cb0272093c8ba88bf2242479451b409d849e0b3c24481cb0272040c38482990dee08144828901149e44f432c866f0bf24b1424f8a911186230445f84f910e6220443891211eba16c49548519078208a40e4809d02125af2102c1030e1211d412782cf0912072c08182050e121cc414c859b062a1bdc46188c1117e21cc440883b11424484b0192a90a32479404e81090c4a18b420f929314da17e49628a910d261a542d884f701ca11bc11681c910661eec3b481df059a2392167c1390206081412780c705320d941b3849d25260b3a24ec2990206093c10280c702720d941b3870908eb44f43a18389252627da1b3ca4f148a4b1427793bd14810d9609c8301098a2912180c24f020608144c980c685f313bc24394ee859f0a64081824f040a031c167867b1186220409c84750cb217e434a82c907165c72167c8c110e227dc4f285f921464ef44f041cb8532040c1278367039604e452792eb05f227da0e5c1030e12142c0e5873f25d65afa0e5c50b25d61b7429a82cf03960be44f241cb8dee0c5414c8103040a093c09c88c1118621cc43e88bf2242072c2858871018e1c2439883010cba58942f483648603093c24486f7062a0a64081820502722304461887310fa22fc89081cb0a164bac3ed80c70e121b7c36b83010bd212742d9852102ce44041b8929d1382268c1c0823f0c8211e433d91b28b670a6437b841d115a26c224ec6df0dae189c32b86230c4a14840b3910106e227044d1838108f246ca180c8bf0b36561c2449121118221c446188730e4e1ca4b1284a50c4a16cc29082290392077c0849606839721c438487310b3617b4ac787272c4a127425286250cba22842d981cb26061edc3e08301101e0424290853a8a17040c102824f018e11e48ba81390532040c1278367040a031c38486f70dae142c2f485ed2499142e4608871118621cc3939625094a19742d989af03b202f4ae8931c898b04e40818205049e031c38482990dae4ef451b8a410cf25954277848729de2304b4f8a4c88eb293c4c4898d2ac22ae21b2c87308f20a642cd86f725261d841b284c514d627d4b3089c086cf11d489e43658cfe0d7e3b0919685a719fcae185df0406244a167c1792ce24a7209cc2cf0206081412780c7053204e42f485f90bda0b4c4fb89f50ec21b9c8cb4139870e0b3c09c8103040a093c063870905320c5437b835f118622fc439909906ca0d9c32c93992ada2a3423a85b10592089c07296bb0e8e4ea21b3c70506ce0e44ad596b90c2e3ffa1b3c8e711c627dc4f285432d82142a1afc103040a093c0638709227a443c49296b92d7d0b4e08182990bf21c14ad596b92b5d0b3e1678385048e04e408187090cf6443c45f909906ce230442188c30fb6081412780c705320c5437b82d3033a066c45393072c62088407087472ada0d7c553474782aa06f48a2835285a704e40818709070a19ec88788bf2132081412780c7038a091c1b388c50f561b7c36b82d3114e59340d942d39df2069c718833b1dae0a4c76f839f1e090b3e0818205049e031c0e283850272091c384867b221e22fc84c836711861f6c3b096bb05924c1c0ce8f04827304e416782ed0206081412780c70ec21cf40e282e10a865acc8da95a90a163f82167c103040a093c06382d302730a64081824f059e13e49628103049e0b3c10280c7070e2494460835f10862a9c09c9630859f0a64081824f040a031c1c38709062a1bdc36f86d7122e1d1c16789251182210c4b995ab06be27dc5539631026e0d24855c2031f5f229c0628a6c92e72494460887102061c2438286f72b5e1c9a3a3c29902060e1c36b9399124a230c3ed887d0e8e2b5cac7820314ca0e444fb8247252229b23a3c2990206) (ReplayFast.packedGroup 6 0xca22e9c137013a1b5c2e8c39321c1142e53183058a160c122d9cdfb0956400a2d7cd47035a38da182c6f70532040c097826109de0c1404e86dd0b5e031cb748375156d16be14c8103025e0984277870d013a5b8c55c8989131a0ca229ec67729dd12b63ca876900ba049224fc5e90bf258dcad743c19ad639740d08ef68537001c0ef4261813a0e4c130427b8e6a127a130c103025e0984063809d0ebe0274081812f04c2031c36b87550a8e1524961827b0532166c4f08a9d154e297c3998659093e4b1c520427b8eb64662130c09d2cf2098414d83c1025e040c14c83150dee24f449c8aa704f6297a1e0c103025e13d404e8299095a14f4b3b9679078114f6256809d020604bc27a82990e0a0c5437b86d70a16185c1e0854b14ca2b44101853d14d629b4385960b107e4f0a29ec4f50a7a260c4bf827b15ad14f638585ed2dc641144fb8383149d0f065318ab707822ae2256c09d020604bc14c83150dee1a149e4894b128e298c13d967915710f0638596e284f713d42fc827a85370e4c04e4261813a0e4c097810309ea16bc8ff963b225621948fb80e308ce21643ed84890dee14dc2d9883b0962053c14c84ad07820f0c29e870b2c0621c443083150ba219f413080c5009e0f7c412881f0ff21dac300872f0452432ca3f85b10c4e0a6a2e8c09d2cf22b5ca1589f68b5f040c09784f509121bdc29b85b3107612c408f853d0e161b3404e86df0dae297c2d78a6b25521f9c42e908722aa2754532942f257a28da2d9c12f0a6e215cb1d92a90b5f059c0b69299146d14f609785370912145c08184f5013a0a6418a86f70dbe1b5c41d8871095a580c8cd872b078617a42f68601068e16bcb1d912b10ca156429e96370fce13642a745af8dbe1b5c081812f10e20d1c14c919b0bda17a404e8a5f14d604fc0a0963729d61f9a29ec9832469142eb3c809c89f3118cae8844a898b19a490944b3891605b4290449f82da1074647880310b20d2e25992bc825f04bc04e87050dae28f41a5849f13ba0e0c1ba875f072659e48708617293a296cb8f8549018a361224fc34b1fbe02721a5ca5b069604bc51e809d05321b7436b849f24ee277224fca7f125224b40dc96a114ed0d2e53f809d02060a641a58a770a96296c53a870d09e25b8cb3c8a92869729fc0978a3d125224b414c849f13ba296c0dcc38302da10741b281b9100621641a544b38da614820dcc1b9018a19f420e8383048e1cd42cd87db105a323c084929105424a1c32c822108ca504a24fca7f025e28f439a809d0532166c38286d7216a1d74549971f0cb2296c20e86712dc2224444382432242107428b87d5229d0d960b6841d21661ea48909099069714843699160860b1c341ed867706c904be097809d154205e4970412f813a0c1414c859b0e0a04bc53b873315265c7c4ee86590ce60e3c872925d047e26cc166869511225b4c443412f8f5a027604e812f152d0be6386916484c303143b991e48213166c084424f8cc64ae2097c2f9013a093c55e91c9053204bc570834b0dee29c4338841d0a86098442c95fb2b6a294c0b3886884c319642cd88731102220c2d886950d260b2413084632bde271a17cc09d133226740978ae10696040c14c83150dee0be2127c299025e02745708999133a0d2c08183150dee093c17cc0c7027229c413dc6592dc2119c449889910c221c43b885af0b621cbc2b483c304524432127c299025e027457086590696040c37b93bd155629c4277870d246e428c338932515ba22c445483bf110220d434a86932472118c1ea849f210619a44fd82cd138d04be1a5809d02060a6437b86dd025e08fc329824f04f60efc26282f908ee11f427c8535212a519c0b380bd030649bc4e38a530cba12ccb9685b089f3027408180c708c6266c4cf813906961bdc36e856310ce20ec438919b0d961c2c2588add023e3ed4b6095ab24d205dc195849d839e097217cc24f04f60efc0978653093909ee081827b0272031c1a586f705f2118c27c856310ce20ec43884ad0d96466a27cc09d020609ec17c899b133e093c097823f06960a6437b86dd0a6a42540b3926f14a612ccaf896c1138d12ce2318139018e21b443a88730ffa1dc44588569233606dc366836b07024f4a17cc10304f604e4063824f025e194c32486610696027414c87050dee1b7c36b9367138e57c443a8873107a22c48cd86cb0e1612b42598add0a6a047c22393e52bda179a13dc24f025e194c32486610696027408182990dee11e49de853d089a1d8455596ef214609ec45889c710e657c2127c09d157a0be4244812f0ca619841a5809d02060a6438283150dee26744cc824f018e04e4b1d853710ae44ac41d887110ca12c4256872f23ee047c1df83c3246a118c225832b043a02f499e424f813a0a643828761049e197454589c6849f198423c8649013a1d8435d82c92392194c11f82990b36093c42c95fb2b6a294c0b38255253227ec1c0867d0c6d093e23c866106960a6437b824e85f30274538424f90e6093c2d7412f8dee0a64081809d06960be427c86610e0a29c43b0850b10b2215c438812f09d216cc2a182e102fe5bc22d9c09d05f229c4285885910ae21c40978abd0dee0a64081834b09f21d8438286df2246294c0b685b30a863b122d9c4e90ec211e43308535094e5bc42cc81891b71)) (q (ReplayFast.packedGroup 6 0x30643fa815106a549460a88229063e0d4a926c1a5248f54dc598523984e230ba91ac2af2451489e995819d1661484e1908124991f318406f80e31602323c5d940158416173c00a83dea42303fc0a3813ca41713641f651ff874631a28fbc00d016143d687a8c5ea3271bc436d832f2645323e325863b191d08261118208a0ef41dc6124adb81aa038459240f38c8618ec079919315b61ada8c9c63b232642bc8f0c237125146d62f685eb15bd46ce8d9819b033a2c6a62ccc59176146ce5b481a7163d2a8602085a90b4e028c086803482071bc42d185a90db6040c196832f26022a828d1ca532dd628ca8cad19518d545d68ba8bb4a33b4674201840118f546769878c8ca32f09a484651959906173c5f951759746173c5e3516f8b4a169c1f3516598be16b45ec514f84d609c45e7514596022c1c2548ae8a25750145a451079b0a2f1a685cd0b1815429632686f121492afe96b8abf2755440620b90d1847a19aa844c5a30b522a4282fcba504ce2eb2802d4010a862a02801d40716c536c629a811f0331358e5778ba504d22e825b3c28903f52b4e5b38b1d03422e12545c237043526b620b866a92e708d484544fd845208b45e740f38b4a16a417782e7043502de05b8a8b0de21b6c19684fd20da0bb40799005135903ce54584fd05da193496d80b701e61b6c05b86f1065a28ca27ec64d25b61b6c05b86f1065a18ec14289c7146603ce2d18a532006417a05bd45321122a2c34686e30c861bc42d1863b0b52169c02180f3264607f40ff83352812087412f83450692309435b8c11074251346248bc7220205543f187f506a60c7405b8ad316c103ce54585a30b52434437886db065e010ca29908915161a34321864d0c76358c61286b70d72304462487611b6208b40ad810b223226644ce8ac715c625cc12f828901e6441c04f83ef191a2cfc27e941692e7422437186f10b46434c4e3834504d60e4458989fb013e25ca887c6b1075d441e20986f10db60cbc0b180f2a20308b407082dc81e7010c326863b051207c40798092a1eb16942d384d107d143962928552a1a308e417681faa1871c948784db18b464ca46d88334a14b545489150898b462b542d28add0bda2b8a836c6e30de216942d4834705524ca26c2d41517412b3661b8bac95172b845668d85184a2a2c18a86e30de2168c8368345066a41de5f1831b189141b61c58a53133636146128a8b062a514c37186f10b4616a42d38c49063a0c6c1bc8b6117c6271c19a944d069202dc5694d859b0a2a2a82fc37917a9361618a94091b0a40169ee8b529517168c2d286171515358ea2986f1020619342d1863b0b521b6c196939b0c22446405b82889517514c37186f10b4a16a436d899b14660cbc196900503e2417c16f8a8b05d6086c0ad8093068a0e7caae8ae31ac6141ca06505f8c9a4b6c529899b1892514c37186f10c7616942d48c11051250c45ce835d18ba0e4410d89fb069225cc085809f2231401636d86f1065a2b8437185a30b52271cb3d81fb068a08e41c88c11059a27ea801cad503ba271a7f0d09303fd3f7e18f937e9eb71bc436d832e8d97192c31d86ca9dbf0c7c5ee4ed781c21d1a6d8c6e30c9a1bc431d85a50b520d1c99483912cf6434410d4d858dc61bc41a3932907222b6a6b1c7632565342e5a684a91809323e0c68446984f2f94613831f16c52b6e11b908a95a7042c01a4acd8b4a2b342fc85eb15b52b362d185a5159a2b4a545c6e30c9a1bc431d85a50b522a2a568c6e30de20abc15583449543042c8ea4a91847207ea546cbc728962e92545d45b26512a06325863b14bf103422649f58016557a4f0d3ed0689264e5ec8c750b5a317a4c1c11328ad25ce9c58bf8927b0c7418f8f5a927349cc496c4130905247e48f8ac49253105433549258a921d5248fc0c7150117568a6887b0ba9245e0638ac492273cd483b856120d92396019821707cd22c6063891e915b157c2ae906691331c2429b86fb027208149e5489782721caa449d5e92149220e8348da708aa417a43ad06f20c211546d648618922482a286c07900fa143241fc71709221eda407c6792e09201e03c807d0a291ff603c807d0a211f5634287152c291f068f08f3a8f77010ca4f47b780a6015c27347ad870e4b3c84d91608f530e24a8447a780ae536a3c7d6730c8e4f223b9d0051bfa12a480a476fa30614121eec0750ef6209c3c7953907b91d6e04e81eb25751c160ce8d828c5f122cb6792d506d622fc317910e8def1d0443d889c8dcf101c1f4449f8e26127a296d14b0e7214b4298842908561554af487190de91b36123929123464222365c0b9089d1a0636785208cd716942d1861c849f0bb4127839103120e9231bd1590435184611d81fa86230c4412c83768c0336c40d08d0a8ba735b477c81a11cbd147673381a11af1142e6b181a11cad130e1e7844e893f19dc8834329ac6e491c2dd83bc860b028401a4299a4c21472130c7392bd504be36986cb070a201c8b04103acde02761828103025e0984277870d0dee027439388a9106a174c8a0409d8bd20c1428b82610972027436b82990d021d748cb854f0ea10a66130830502060a6430085ff0bf204bc277809d0e0a1b5c18a95af093e261c4c583930d0a49441ea90e106ea219c09b80c7098614dc91a4305860a142c04e8919122a) (q (ReplayFast.packedGroup 6 0x168c41980e5174a422c5d181c728460a3c9f881250f221f0c1058a02909f2e848458ba3038e03f404f80e716924ddc5d68791242520ce5e389cb174208ac01d8bb7080228148a3884f0ef620cc221955b177e2d2420085a30b4a2eec2ad84a708e62a0c2824a058b46013c501d3e517692746aad8bba916b2ea45e387251169272e5e38ba904622b445db84010b4616a4aad8bbb02b21c9445a930121122bbc12f93e501be2ed4027908c916b190c31d8a8d0d722b7a14ac0bf17922d0465081c5052919ce2d28a2d14410a5607480cd240e1b8c14a90b50aa50a562a0914a817f0b5c14a88b5038a0b5ca00840d0b4a43a42d385a3297a274404880bf0ce631dc22a8c848ce70f74321863b29ea190c32685a30b4a16a41d183a11eb60b0c0fe8b53144246d45138a291396286423386730cb243f2500c22104d60a4c9dd49d19906115463a48b58b4a43a45da845516e50a5616b85a5052a22d48748bb4916b0b5c56882d716aa0f744e8864b0dde168c2d287e318ea2d5c598818d02fe14c45338a6b0072100406c80490bd617c48b8814702a62dd46368c710aee22d24e8c5a50a7743a4635429585ae14ec5b98ad1052a0f760c4818b16010a565aa8ad1183231545ac803919060fdc32180bf009219342d18c1d046205445008c09058650cc14a83dd243617ac4e84a01983a2d6464186f10b46169436d919317b60cc418f8a03140217b45024c2f894e31f422194e3160930661d08c849767051cb804bb183560e7457f46b18b4616943584b9387ea54c25b9cbb715a31034a0046b18d6247ba29dc2d70a762b445df8b552ab62f1c5dd80d90092110c5778037012e02cc3c2953317512d562d185a729792b4629d8ad105ad2d1e64384bb16f12b462318ad116632c040c5940101222cc437886db065e5132598c5a30b5207ec36d86f106662d4c5034ad18c961bc436d818d031230fc5ae9259065e168c2d481ff16aa2f7a29dc64b07aa118c1f980d900920b5c31d85350a762b44580817f03122d1cb579259166250025aac321140d2cc602285a30b52169c03e80910822103c01a81fb173a2e5c07e8b8702a6129c115877c95a32e14568853508c62c06325863b08992b4602285a90b4e0c145b48919269206b45e18bb117922a8637186ef0e9a154c2ab857509c514ee29a86ef0c96059c2988a630a7614dc52d48b5899e153a29dc16707e6036432686f108de20c440a91230a7605b451b47e38b4a43a23c5c15d25d10c16029811306090b5e6328c1917260b5c598878b0fc615dca488bb303422dca16bcad116e6014416b8b55154222d2568c2d716aa1e2c6028c64916b2e4c568819b17651e2e3c587e318ca15e4634478b98c62b445d988b50fc6156416b8b550b4a169c630859307fe038c60c8b9317ae060c5988b0129c61e2c41b846f08aa314c62f920b16e530665688bb3244e059c56888b503292b460e287e2916b1f8c45a8c648fc70b5c5aa8c6524ba12e48ff8c632472136462f804f07ea49840c2818b031e2e4c6178bb31602055c01b80db15a250e43c291830ef60b642b08c610fc63062930c2d716aa48e4085925d23fe4a549305239a4ba47fc371864b0dde18ec5b984e324724334a0852958dc61bbc949c05300ae138a8ffd25d18ca133c5b9923905ae2d548ff92538c9618ec929526180821b2c88c4ac195822a3c29b8ab6a4bb0b5c5aa955d16e648e492e914b02fa47fa92ec54f18c9494e0c4844ea4730b5c5aa818b23ff314c5d9516f80a24a8a87ac4132869323e0b18c678826144a629c2d716aa066c0d08b9317ae2cc23e3c10b223108260a5820906ae1f1c3fb4c05821651da5f7c6ad0c2d2f5e0288aa08dcf16942d386e695a3097c138826b17ae422460242d989fe04e428142d785b20b5a45ac56f18d10b6660c811f045a08a4602919317ad0b5e16b8c1902a20b645b980ff18a6049464780ff0096318460c8151007216942d387910f2e1e748a383ef07e6317c1f484b902790b6616b8c611832054401c805321ea45bc3cb91ff116a2cc402487770f720b645eb831f290604945c980fd0022077c182923916010c162d485a7007e0c1216cc2d718c247fc87a88b51662047c37886db065e047c8c98c05009230640a880390b4616a419a940903fe2fbc633825f05b122d68b7879700a630640a88ad117ae010c4c18b93020222d40924ad1a2de1e5c5688c0505ae31848ff90f500a630640a88039063e520c0928b93000a00444c18777007e1ee4580826903bd2b4660c811f23262f5ca418b9315a2549a8ffc0e501c630148ff8bb2a2df0b5c647916ea11708d4155908aa2df0b5c63090f51832054401c86430c76451c027804d0092317c5f78b3122de0244204840b2116318c63382ab0e4a301435c869115bd45be01c82d718c243d460c8151228e013c8b78c5ea1eb0fbc1ff83f321ea318a16bc2d71726040460c8c530fc64dfa926c09901ba02c2629c8b518310b5e16b8bb30c9618ec62992478302113a629c2d702fe2eca16bc2d701aa491a16bcc190fc60b5c45ac31d185d1f8e2d185a5043a08c41168c67180a1ac420a861a85af4934629925310161f8c16b88b5073e31a245acbd7180a30bc133837e85af047c2d185a92326301492e81ff066a097c45a8bef05ae0a3c14992291661497608f8f5aa4a7) (ReplayFast.packedGroup 6 0x2bca57ac0bf09560f2440e879b26a528661828aef01ae2bdc0c08bb115d9282e1828aef0316260e05f83bf0ce7192c31d844e860b036c06a830528522b9c3398aeb2a6e2862339c0db060a19cca1486b116260354573908b15ea2b6c58185cf163a01444c18a0a963b02fc2d185a50086257c2d68af295932b245764a0b81b60c14576830501b619cc06a8ae72852282c564c19f15fd282e15791fc860b19cc07180d1060a282c04f8ac9172a28a40cf8c54959302fc1df864b0c764422182c5a90ce603542d2932b15920aa45978b23060a067c58e4b23965e068c58d4ac981aa4cac59d8adb166602fc33986b1167e16a42d19301164216b459185cf166e2cfc2d185a5164e1c945644b3b8ce641b420980bf01aa4cac56d8b33076219cc3588b3f0b52168c9808b21007e0344029815f012608d459185cf166a206cb0d4b35838e01b4a384adb8b4a169c1624a29855e0322358c4150d6119ce514932b15b508ae10e822f045619ca598c5a30b4a2fba4fad17d0f2627d40594b0181c206f2568cb3327fe2cea551d2f329612a361f9914695070fdc8a34a27855e508a16bc12b0f26528a05fc2d72ab60b5c5aa80be8fc7168c2d4942126022f32339c64d0b4618ec2d48b67179d14ee0759234850f138c2a74103a9ce1dda05fc2d70ce6040c14380bf08862c4a05fc2d70ce6040c14380bf086a110c5838b0515f21c942b08a8282071b8c32686f10b4618ec2d285a9043a14ec1178231045608945fe8bd117d207f40fd919300aa422c081945a8a7708742d185a9184a08b4111822918222fe45f18055211607f48c9906d020706140814287850e02fc51382d70ce610d48ce853b017e036c01b82d70b464f94a6c8c748a770b5c33984350a760a1c05f80db006e289c8ce87e329b2306a29dc287017e036c01b8a2705ae19cc2d1853b15462d6c9f28c6d04921e145464aa38e4a2a0e2a18ac48a770a1c05f80af144e0b5c3398435233a1f8c29d8725200a2b1229dc53b18d90a1e05f8a2705ae19cc21a919d0b465094541941d050e307c29d93e518d914ee11880bf01b600dc16b804f04921e1401b87770f26168c2d49401012202cc846800b04be04940fd8ede850f02fc16b8673086a5094541941d18fe156406d80370dc6289c8ce80450dde16942b08c1d0e4a08c429d852515a231ac027824900ea1e144288b0109d630bca008b3500fa02444c1828709c646545514b018a0212e42a74ad18fc60b5a29dc0bf05ae19cc21a80db0b4a515429d8099006e533a541c0bf01b600dc51382d70ce610d42d193e5030a515404c80b30f0a2a0c1248c6d0ac231aa541ca830462305a546c0b329c6026459b8bd7172d2a0e1188c1c9503168c2d285f90be6258a3e3c0530f8d297e1ff846f22e613fa339c2d70b46169ca5e8672945b0fd48c5467385ae2b443394a2981c2036c57b4a1983362bb2502c4bb21d9272e027804d17e1265e5a38c6e8ce70b5c5028997139619ca502c0912801265e32585a30b5249640fd4673817e282c513919d28160b5c3398b3f164e2c84118803b2316013c3f18b328ce7265c05f8a0b144e46745028673145228645c3831b171d28668ce80bf144e282c4cb940b140a28a43398049030641dc50c970c945301246128b8b17a208ac0c1803b0eee549457c4a2782ae28860aa8c1e8ce7265c05f8a0b233a192c31d8a052e5619ca50cc03b006e2bca502c19d017d19ce0248b9d171619cc5c38231007643ba4cbc0bf28160b5c32585a30b52510492c940127ca01f404881fb16a61bc436d83310c760b5cb578045223203f405f8a0b2946265c5024a0b81c6513a502cb1916ae2d6422a8a0693970b5ca00932b150121e653d85ed14f10a5656280c714150a1e37186f10b4a16a410d82b9068d082e646887918e902fe16b82950416272c05f8287140a062431d864b14be5002502c051008a190c32586f10b4618ec2d486db2802024420692592d5e07ec88c833301fa0e8c35c8b5307ba30946088b61140708b49bf49d1813e028c0cb4673972e2e743928b8a850f082c14a82d7086a272c32185a30c7616a40c6818b280202441d18f5b0d7207f45a983dd18222c4c6128c4917c609ac1438b6087bb16945108673236a17e451340bf84160a5405f82d707ba2c6432685a30b520e8c7ad8b2b164a424c59381ff063a2c8413389aa87bb2b441ee49cb96aa0b5a45ac6ad0905082e05f82d70b46169c58f94bd04150a1e32686f10c761b6c0ec831f06620a1c4d5420b95a2556c5dd820b116920ce18a93dc8417082c5db8051008a16a42d3883301be2bbc04f8035021641b2419c9cb1742422c5d181c701d6082caad8bbb17ae2f1c5db8401045600ec02880450b52169c4198aef013e00d40858b69029a4d2a419cba3009a2e145e38bb708022e84115803b013220cc99687769067556c5dd81591751082e5e38bb708022d241058aef01be20cc4e88151175127464e58ba121162e8c0e3804d178e08ac01d877722fa2744a588b8493a3422c5d180eb01464d2a419cbb704162bbc06f8b49178e10044e58ba1045600ec02880450c86193431d8a8d0d72358c14388cf1066260c5b48147211920ce4678aef16922e14a1b878510661dea105cb49041620ce0a989d0841701442d385a9008a027c01a80fd16922edc5e389cb1742)))) (q (q (ReplayFast.packedGroup 6 0x225446949818036238a4b3c043008a57fa4afc7090e5525266e48e0d0ac2383a49dc66f0d2909160258bb28037006c01f8043048a234a00dc99100364bac481401ba34e23d400d893b117e426489d493b901e245247fc9710bf22622472c04b241d233e2f9895e9163166c8c248ab84d63d1a310c1a71c75146676583211dd5128e74b92f51c65106e78b95f31b8d007e0aa8dee8037266c975801f003600640bd807f007e011404295cb0a8e46c429294670889007e961801f13210d861ed90fe803f1d74975892b010201fc01f80450106021400f88ff2b960e6c38c875f0a2a22c409c8361119e19948419633217e1b7c2259087219d0d8639a86fb0082011404180850c42259c9ad859b12ee1c2c2f6919b1c224144760903b1156128c1b0889e803f24ac00f875f018d007e495807f007e007c0228083010a156447288571276187c31090832dfe42fc4a484890a6e146420d961c927724ac4728867010202142ac851509ea0104022893b0bf238448288ec109560e6c92a903a92774d6c0418085119e25c2472c92b10e2239438585f32335239637d88e50bd24d6c4c048e58736572c17c8981210608641a184d91275233e02180450cca187c2e348cb8e3e027418182608c37015402886530c8e0b1a256c71f21f50ad6a71845522fd0a06026804926e2392c69582b5095a186c65b88e50cc2199486985dd1c863a2c4768e5304d2233c46582810b5a39f421b8e7291db03acb4048e58cd20ad230dc4ad0092508c69545dd846e102c2ed861a895b39940268e4b009234ac1558e53095a0ad40268e4b04be099c721866521a512b60248d2b009a392c1558e53051e000c02f93bb265632da15ac0491a560134725937116fa2dec256808b0bba0ad415d865528fa4d6c8e745dd809234ac256808901160134725937116fa1774024925f1a551776472821b21b2029c06744ad809234ac0268e4b26e22df42ee88ec80b301640048007000a000c02d8321095a4d12140c2810d22394a476c0c9005a00ac05280a721b2584c1f345dd809234ac0268e4b16fa2dec8f180ca8503013472580491a562dec5be93710bba1a340268e4b009234ac155823501d60bcc72d8281196e0124695825f0006016c02f9347009a392c9b8800716fa2dec2ee825f04fe3994721831b03bd177615591af0bba544a427d387266e520a374c6910802486a373c235073a0d0a36dc22d1dad161e1c9892480d70c1405f86ef0de2168c2d486db0b0e01ac5b4818d031205fc5bc8b45023a2dc42558aeb1636035c3738b6d16fe4c045b590b90b5a50b2373c06b01b2035c5bb86b116d90cce60680d7167101ae2c380bf077e192c31d806b031e111c182858700d60624199818315da16a42d19301017e0efc0c486b1220e16948458adb22ea2b2a199c58700d6060c18281890c9a1bbc325818f0a622efc05f85a30b522e9406b80e5163e2edc5758131066612945dd8fe10c762efc32682851742417c9c4858b17910cce326863b06660a145d0905f13650cce37186f10b460cd41a4406b8b0e0c1405f806b02fe061c5a48bbf09560ccc5d280d726562c7a199c305175a2d242c380bf077e1bc42d185a90db64c044278ba10666283458f406b8b0e0c1437786f1023a2bac57686ef0de20474373858700d6035c83681a7171101ae0c680bf15d601ac58c8b3901fe12ac9bc8ad08dcf161c01f80bf0dde1bc42d185a90b4e1b6c3749301109e286408e8af521721b9c59b8b1916562c84254832111da02e401a46e78de2161c374884f14322bd40c686db0b52168c98090b9017e03644c186b10dce32345ad8bdd1876321c2d68321281d260e0d38b948dcf16a42c385a3260202fc50586e70d62260c5ae8b4b28362d842528a72930702fc1df85a30952260c63a8c3317b24594a16498381fe260a57ac30515db46cc5c24a198b52168c98080bf077e1b6c18286f102fe2eec5a48ba1163e2eb419984a9141b0c8406c8a0d176e1ac4883484f8b52161c2d19301060a01ac03686ef0de22bac08e817f109d1ba618286e9174a2eec5a480e501fe2edc56d898317691ba62c386ef0de205fc08e8aeb0dd22bb459b84bb14312bb625c80d901ae302460586e70976301a374caed1432036406b8c0914161ba250ccb2516662864a194aed8dde1b8c1ea84e30dd2035c58c80ff13062cda575c03f0b52169c8b7498380d652dc05f46e9817e0efc6858a748b0f0c1403580bf077e1ba406e858715d6282c373906d180e2e945b6898303162d3468580ff26f1282e37186ef1416138a575c6e901ba037c1828bb718120e8c64245878dd2037c2c38c8501be0c145db80dd074630222c3c58708260a3420985870dd2037418280d1174a120c3598bc88b0f0c1457480bf077e192c31d844f0b0e16145e44ae9817e0efc573c64b0c76112a50cc6e71417101ca0846e98dd22c0c575830515de02fc1df864b0c76282c9238aec941703440d481a715fe2b9c56d8b05019a03941578af68dd3282c57586e9160a039457b8ae901fe01b48c98af916a64dfa374cb0f060a2bbc50c8ae700a2282c03580d10dc6190c374863b0af654dc06580cd00322bd420984832b7e59242a94af595d62ba407f80bf077e45149bc4a1994162ba405f83b115d601bc06c80d7160a2bdc3588b1314322c2c57a85ad2326) (ReplayFast.packedGroup 6 0x18a48b34d63a6da52ca6a9c055039a14ba689d24f13a51d164e987430e8a216c9734d078072053c070876a8dd308bc3744cf982c652d267bc38525ed28d611c832c93a7231467b92f122521d144e9816d146933de67b88c525e244a43a28a3513a719ec97589d299ef231440292cb118a1d122c3c75f0b0d33960ac9474996308ccb064c83859a569a63fc0bd2ba2496263ec4390172314a638c037007a33e4672872519ed09d632d827498d73dd47b485cf1e7903c607882f2810b00f401c8139010916d601d803d0e0216d23f7c3250fde09da13ac037007609d2634c0dd044246349264c65863a4dfa3e3c71307b619dc20e848b2292116a00cc0190f8d318e00c90a48f4f00643d348938032224a296c0190a591afe00c86be83ef00640fb4c618032427262fc0192d21315600c968c98a70064b564c33803257a2617c0192ae9307e00c9692983b0064afb4c1b8032476a60cc0192aed305e00c959c9817006484f447b803211ea297c0190a5d302600c9560980f0064ab7447f803211fa5f8c01922f12fbe00c911a861300641844bd98032492a5ebc01926912f3600c90b0976b00648ec4bb3803248125d8c01923a92e5e00c91c4972700648bd4b8f803245b25c5c01922392e2600c9118970f006485e4035803200d2049c019012528160a68a0490ff253449f891910fe261243dccf104d23d7a24fc49f10f65bf25bdc49709220fb25bbc6890d0a086a31bd2c30c6d2dd600c841322ad2dce8f981ad034a38f244cc55911312a360278a8c93eb036c4fa4b71809e2e4a104c223041118be388862e8d9b0e0c366436587060d92097c67b025d21fe33b887e964b0de45924b19828e2c625b6c101288928a60758a2891db0aac476405984e201625b5c21f29bd249638b89248ba31c642e849d78cde275a58ec39516391256187849496d30274b1c4b67813a499a5acc09d25752d5e04e939a865f02741974707813a1c1a140c04b050120fe2a5883e96ab02749a74b4d87220b8c10782bc968f02749d24959870625625a2c3952b192cee015962e96731c2c9e34b378cca4202597c6612de12cae3239646964f027485c4b258e024a7a591c63f28792c86384956a963f00f4a494b1d8496454a58dc019082e08f48bd4b1981fe049201fd5290f0a02cc001800f007d2c2e57f8b058bb64772581d46f27bd2bfe04e9478951b038c5464af59e72411c0d28dac95db3a246d481a11e692b4689e91bb1eb928fe4a68537125d266e0d281ad1c69262625580ff028e4de2491c6d70dba138a441c9951232248c441805700a6262424888072e35262603c805700a201f42aa893f0a2613c4a794923922e248a4a1c15702aa1caa498c70927825952441c05100a6154c4c489311106250c485899b12ba28fc89488bf22422b44695819b2b6a248a568c05700a60684539ce7708aa39f251fc05100a628660d281a31a55266e02b805500a20e8c1d091bd057a0e2446e488380aa014c44189189323015402983910685220e441899112ba0e841a1499180a2014c2af8d9b034239f24aec05700a23c8c6a584551e39253e2ad8f229263154c4ae894f1236220c29b89309313154c02b805110ea2462441c05700a2220a4c0c3370de9213e0e3884e86630274198497b813a4f724bbc01921d644ba4b8c26b249925ae8e880cd0196120c05286832a31259e6748d070e4a34024abc3b107e20f22495c03701a61daa48ac03711eb1dec471c78529c5234e1728550912b0f6c98a46c58116022430f44b786864afc1a344af807200dc65844818cb21c3427893b684e7196c12082cd04e5109e00c86ed22ba44c2196c09d06590aa609c891709d628fa042c4b70d8a12ba041c2830512073c0fe40819a7e3b541498edc808b0d1c154834880874a1c8fd95b4808300b421396af27ee113a01fc03d07f248ea00cd1a70031007631c86490515006e03f8dae803300fc00d80811256021400e80410032238a00ec043008a172424085c68033021400e80830036020401f892b22b2086c03f8018810b020401f892b22b2234c04180850c3d01fe82482971f3d0106040803f1256456448a88d3112a25ec2f5896a8033006c00c807f019223d402080431aa6344c1908d7692570e4c01f491591a626222c3c7170b0d02064698989132200fc3af891500fe021446984830102010c4ab846712ce24ac28a81391ed5259e47a804112ce37e418d8dec92cf23d4190831f1f9d240e329844a91ff1c641cb919091a759e401fc03f1335233e38c92b0912b233c2fc85ed12ed1a5620e91052c7513e67a5896719c500fe46988951312006c03f8083132200fc1798695111e22ec89e403f9322234c44a8989130219ec01f8043008a23fc481929b12e2230c33388810b8e17a427c869894170c7479f48d3912a26244c082c911a5259e1388fb292074e6447fc3852a16240a469c2cd11a51a5650588951312260433d869512ce23fa505c8951312196c469d5cf11a5259e34a85e912cd225650c8a0b112a020401f8085132229cc1348cf10ec224ac28a813919d929ce4c08a19234e23d44c887091306240c021838b07123d5250cca0b112a2604133826b235600fc021837912060e2c1c48cd0941b0c6c18e8dd89417260444a8389048219ec3a288c30fb64a4448a498385ee46a244ac03f0086)) (q (ReplayFast.packedGroup 6 0x34d602a80929a2f348c69a81a50346345a663c1c3090533060e181c5125932aea718d608d331a6469e80d31981329e6558ca7198d34366868d44994f037c06c8ca6998f331c0698d449957036c07180d5195500561fb80149abb3a746a681a71c7934364cd8f089a1306846af4d039b3e068473f4ca980a2039c0494b5f81aa367a59ecb3d1b951a6e77093111ab919165af86451a111a6606d80d51951188e34d86230d3133266b08ee90342395260bcc170779320675e8c811e4d330e0a8937b06b132f606b8d44996f187c3ea8092996b0fcc82d4c9780ae10140494c81833639fa634cc690abe158483a4c69a0d6157483240b584d202d2622c2691dbd308e06b80dd194d28160258a04981f3a3c0d08dae977b06847454b9b834236d25bec1a1196d2d7e0d081a51b652cf66db81a11a292c462d4863b0de24a9c1984a83809e2a0a16bc14f05ad1bb6201943a8dc31a34241464583463432289d17d000602c2095c15126fa04aa257c513095e19142ac8c8116be158464584092869144e61184af0c8a1564640856119161b842898b7c8dc3311418e814f1b5a068c0d0819b0f32316c59e8b9b0ff214ec8658c0e895f12bc5e24513881213440af85128c8b191437685590dd61b8427284e702be1452586c03923711916376864519461cdc31e8559082e31a4376840f095e328c39b85590ec60e7c173864f0c7a2f1462d844b034a508c59e46ed895e2f146408561191512be2578c810ab21bb42708c8b0ab6325c0c0818b031a2e6c5af8b11188a040406f809901661e143ca944518451bb6376864f0c7a111a376c64f0c7a063422544e182ca52d2257cc45095e2c340c0863d0e721cec0898fe902f512be39b855919461d8c37684af1946156437084e107462ef41d086450c7a1ae465a80ef19c20d1265acb11181e308c5cd8b5f18b609ac18e815106f512be6518b0d190206dc2ac84af0746138437586e10f6e2ef437686e1068a042c09a81c3065a08cc0494bbd8e6e191431e8bbd18d31ae43b14bc18c9e18f42254bbd8dd61b8420b840b09b92c3665183a116131bb4370834689c31bac370815d02ca1382578c3f92995134e1fc83b11ac512be57884af09a62f0c19f89812ab92bc62698bc4895f134c578818f095e134c1cf8f38895f12bc2698af1030a0cec7958ccb1db23b9474d8ef307fe01340ac8c6904d63c02578d0771e61134e26983a1031641ec2ad907c89a7042c0ad90e30312474c0c583a109a632844c044d388c618f48c044af807200f401b84af09a62bc45848189180a0e846824981a7ba02744c04b0980720e8470b84cf28d52bc657883a11c252bc60ae80bf02160cdc0c48b091f4e33fa269c4af006e00f42ac8b0d177a330c2698cc9031e3ca2269c10b007a02fc01d8cf909a61324acf809d15e2063c5e08cb51d9d2bc604e803d017e00dc01d8af1196a32f2661cf17031e330a5decb0d021612bc01e8bbd1a063c64a3b8f14977b2f14a3b8bbc9a072c34085815b007a02fc2ac8ed11a0641da768c10b007a02fc01d8cf909a61324267959f1da2371e04e8cb5864e1bd2586c4af007a00e42ac8dc31b8a057c207948f1b9112be01c855b1f022c3465a8dc7095e00f401c8f7a996b00f405f803702b632d45788ccb1a0725ec19b94ec996b056c05f8337031e3cc45e08fa6961b32d40c4815d066e00f405f80370316340c5868fa792f653b265ac037007232d27c0c0370072042c7c08cb59f4e0e8465a4fa78742063470a4f81821600f401c84af1b8e3dee2218dc29eef3dec7bb822f04423e027bbcf7b1eee08947d34f7b844608c41168f7a9f073e0c1108fa89e9b0c741908f4ca1df195429495c4a17b4d844ab50b982be1e9a406c2312c310deeb02835d0f3220341bd4c1b8616306a44cc48911313a5e7858d7f1cd706847354a7d922e29f2689c4891a25388e38d84e29a6b388c74b81a11a69348e69181ab033e06a468c4d23894606740cd8d22930313244c04621a16218840cd8d2aa1633a6c3108d4aa14b05443be4f4b845208b47a5487b9d1212ac73a403f87f200fa27cc4f923ce21ea84fcd151b72069c6db4cef8a6e33ba84ec62d254919de33b93aea10f02742d2871d2759420612586678b46199c32a44278de2109a83bc55b1e5541b60e781f8a0a3054c0ab81591b790b0e01480c88153028c05482c2a09300e4a1340158f86207c00a48b5882a22d281dc3f92c0211ba748c1cd055a01542df90d317165b0a70ed38523a518860ce86209a630234b1049c99a623a440d08e1c934f269c16689c8a00b0f6c44f884121fd3f862b08ebc9fbf03ac0494fdb9dee3fbc2b08fe69ed716fc9d84f6980a601541a14f5d90ca1592677c16d22b64aba670c055046e024a66ac4c906912896121836a8dff1bfc3818a24915733bc455826704e23382455c8ab19a93d1e9b7906e9e7f09c476fc5ad13753b5e045809105e533b61348cec9d97389c0d08d389c07380c18f8fda856f0adc8e886549beb3d547e6831f1be93b0618381fa9cfb15243af91369cef08b48c54e738e2a584272dc1811dd117ae2f592d6912f1bec44b4e4b827258fa62bc65d18ad25f6b0a897c9c870bdc4584e358c165a62719c4111c1b0ed41e94def82023f7a6d6c0ff2889366e01b80dd228d35de071872b0e4e250c931462d8c5a) (q (ReplayFast.packedGroup 6 0xd2831d0690ac241ca456c8ad1e5e156c793494fa0c6253c79551b1884a198c39c852f017a09348ca50638aba157c83151ab883a47acb6551a99e72157483d4c859dfa156c77d4b819e02157480b4b419792326c5c0855f03423214a9b8b409cd3157c6be81a11cd1469e6a581ad1c751a9e34f86a6a33b157c81f44b594a228c44e28a6f070e12d49d55195889a1a7c32a509d817e0efc05e86729d270e1c7364e1f8a6e387a736d3ab21364bc270fc489213925ae076896a9b17362c1fe83f11b25360621786a78d4e1952699ce1f1a6606847494d299a52068c0d08d809a5339b40d28d28a323087425b518d82c659728c2c41708261af28c0c0bf07fa0fc463a4917922e29fa8bfc6fd0df628428bdd1552a1d45e66d98ecaa2bf12248af51738e621c3c915914c90a714dc429516f840a21928b6c12f2459459e1c38a4ea2cb14dc55c515da39a521a211c42308990ac615890f88847108caf2515ba0fa41bc2af8f38a2af3cc474381a11b4d38a68ab8e29035206ac6964e299a7606b471451579b0e39c40d38eb89c570ec41f883de9a3334641498e2aa2a705b46895149903e0f7a858c68d21913b2e3108ecb2161307eb458c1ea28b5c1c79c49398d1a24e289bc491212944c68218e89035a36a2897cc33068d00fe06f803e808302e402051238de60d1215ac3f305693dc6add8f00803f053c00f40b581ba02d2689c5371a2518860b386209907196c641492b809224aa6dfc21f266936ee2008dba96ef1c646df497784662dda48ac0d312291c6e7b4897685a71c6c1694129807204a237cc6f926250ad606f82b48dd303943744c558e3631525f7c65317dd3b167f88e151d8a37bc7b8511d9db639340d08d58a227444c4ee511b8826331a88ccbcb170606845a1511393ce14dc4f24ee19eee4f6c7704d8b9b160fdc6c45111882e1442551c0df1545442e837935d1f9130768858c1c8b634e8c2d85109a222444c49d5105a062587c7db50ff8c72190415f50fda7b607441a250219e6e3b943488f229dbb3b747774dfd9f62408434890109be308e41004dd79bfa37c418d8dd6a1f74e4434b505b8cb2196c4dd42019d820802746ce8d1e713e8607692289d1b3b1c0cd8e8c9ef7060c68e4ea580620f4a664c4f9286d2ef67d08cc92e1122de5de8f36856f0adc45b4e5381ba037c7e04d098452088c79e4a6b94d6107455b4c239a123b9234ccc230d3138b617582e91b6534266848e529bc3053c0aa8df29bbf3a947724cc99bbe33240c18ddf199206140b185112a8a43ea28ec51d1e09332687e932b0d1a3e8466484171c5a43f47ab8f811ef6416c8ac4a0b94163782664cfa10d1a43fc7ab8f8119924b0c1794cc99bbe13942b985772922332287fc0bd21f933267d08cc8a0b702f482d83aea1fb43fc34690fd0ae64fe287fc54309c943f66ef81991c5a060487dc40f088938e6961821a981f303c79d4cc99c72303c66486911a0543162b58198a1770ae490f507781aa036c6574d039a063c9a6efc4e50aee15ac6ef951b1f42557468e449b876a126a83ad55d0945377e272856b0aee064a6e6c14702a23972505ca0b1bbe0c6c6e64ad3a3662b4a611c0e1184541ae3348288997b05240aa8e5c8d371a6c65e505b872a0bca825cd9f1d7a069c73f4959891625627f4c2af21f139269618e489fbf3f7c75c81a31c513f7e0cf92429c5b15dc9af4d5d833a361a69ecfc71bce12ac7dd4d1d9aba347469d81a11c5134760ce819b1a5927264e48d3d033a066c68e4d3d9a7a069c7164e39a1763ba2690c1a3034a34826d5ce39035a35225decbbd1b55240e320890295cf3f3c0c78ae69f9f18ec32584469d830cbc760832a9c371bc43778e1a9f4f0c241974fa18ebe1392505cde10642282a7abc0911ead3e0604580870a213dee20b861f1eaf02342884f4fa44a2f3a5bbc1cd16ed3a96729819b1d493d2611e8d62851718ec326828a9e8318fc9444e038c725a92397c40907d51cb6334844c8d831cb4360872e9bf3073c0ff4dbd9b7a58da6d9d49b1b6537b67308d6f035a3fe26f0cf411f420c7c6f04dbf872e4b8a6dec4cb0fcd287e7018f62943b1a3450f85f9143936ee1fe83f72095146628c8dbb1b7a0c6c6df4dd39ba637b46fc831f1ead374e6f6831d0636374a74ad0c52b5a2b2a6f6cf4f1bda0c847e74cb3834606846be49bf8bf226fa600c039007600dc6594bcf805a571a57bc0bf05062bdc6008c111e7e2f3a68bc40923e9128e68b84a29c931c6425b4e1b823a2e2243bc18310ed34960d48e949a37012c68d499b9a4a266c7344d2f81c610048c54d238096392234dc0e10d35128e2518d231a5e06b470d4cbd997a1a6a43bc51910ed3ca60cd81a31d6932f60728cbc9e2f012478b400f807a1dec3c280b3001e48ea78bc097006e1dec3c68785059a02c2770c22904623d2276ecedd0d223bd276fc22d19870c746614ecd87360d0a3c6c92b0f1a4cba724c04f009a392268dc04d0092346a72bc7b903c5390602a8235012538fe7208e3f0642395a28cc519063a0c7c766487790ee36f418d8dba9c830c7418f8e409da3358475381a71ca92dce5b98d871e2606847384ecf82a2054c7f746ed84621bb200fd051003d389671281a31d653a2e015802f02f536d6111947496bf038c5af4db3a93205ea6b1c0511fbd) (ReplayFast.packedGroup 6 0x3b0a285c50b1dd53bc680f901b0ab6404a710c1a3033e388271ccef91cbe066c7554dab8e9a0e92636c3f107f631b265acdab20792a963309628916b10041ff8cb48d8f2a9445a86c71de10b1e71c82c6a0a31c7c1a44f4da662153a6fdc2832d460a226c9d0cd07cd36260a1802f022a4efa6b2cf1927b51cae38493b30e55309e9598c2707b9354683b8cc5199d325e33d829c8fb319048d2460f8bb62a2a25bc71f096d10160ac81511bf50f4e3ec901683d3015c20283b3192e43a41e98c530c1e07a4a70496d809e01246b28d8f1aa236244b68d929e4b31c44c74a598d2211ca362ca590bb61b12773cf210e4a3c92771cee30e4a3b9a00fc01f20a23d32552c15715493ffe7fd8fcd0e4a3ffa7a6cef102a205546e24e079f8608bc83c4de9807200f47034dcf9e9a373c18d8de8a0e703949115063849a2ed282ac5d70d1527a62f985f913d1359602780491ac9140e1ff8502a09f103466340838cd2020a808c1dd0cba09da1b0c71306c13d761028f5c947313ac51c47d9a022158478047278ac61c9c23185e90fb122161208884a05f0fcc8b84fe1a4ca23022d8c6590b610fa601983e89eb31c749e24f478b3a45ca74ace952b61228616495b2891b167c24688a09e8b17e496b461b885610a430d80348c5f0bdc3174d1782c6345a79bc0d92b49325684d83848f1b01243c6463f8c7e191c35a454d8a9a32547874a5d812e0a4c76f4a5594aa13d452e4f339ed244ba31bc71907260e9c1a282350c6d280604b8a009d3300e493a8b6c9c6f088c1168f7c998b41dc0698d4c81af08b406b90a494b3102ca408ce09477459454943d9947613d41ec4a3badbe2a5251cca5909e22952509c08f1989283e51d84f11471282650484f509d6284a504ca0909e2283a6dac31d1b6932266448e991e1606a471b4f299fc23a7278cd08104964fca76fc22d277539be7a38f389cb308ec100497181ba08b44b84e278c2a184c0494bc397863c2c5e18e990356351a712cf2b033e40e24b8c26b0f0625c2501c101140537de04f9423042600d26c8c04f009236422a6cc950a99374681c8e8103523afa6d5d0350ab6410a6d0c41119c13666181832e93bf074c151825c8b5f277c2d74d81a98e00b4a5d4a03863a280a69cc021004a02f412e93588e0b34e40cf87049a733ad40d28d38992b32547948e269a6f380ca964d118c82192435c49db806e276c4bf4cad9d3a35340d58f12992b067c0cd8e6e99134a347124bc397863acc0ce8d7e9787067c0d28d3697372e6c688436d995a0db45e180bf0aa232546448d49894a29fa5e1c36d195a154464a8bc30aba3222656d3f506d92df66658b7d19591dce6c18e6f03423c3a1b6c36d122d16ce2d98772968f17e45a34a1b9a5236acb2249b99372286a676c31d063637424dcc9b906f2291a2d9c5b3094a129c6fb4cd3a9fa06ba666cebf1e56066c7404cc5810e120a65fc27d1be10dee138837a954b05345524b8184620922552c1591c5d22d60aa81491cb112d66628f5919da3eb21b6c4b506da55740c9449d893a368225ac36d032a4cac25a454d9d3606a471d44b586da1534765449d9b3215846a4436d893a153480a894f06da22d4aae8f33096922d64a7953722ad0db61b6854d129e2e0480a8cbf093a33349c4826b116a1acc3b148b59f861574772436d8a9a253c80a836d096b4f4c3b1436d8a9a253c21c80bb03062e0480a8cbf093a0e7c79988b5154a101c1f593690cfe334c6c0836d0969334e645855d17892a966698aa51b923bcc7728f191e6e1c942558ede896b253c80a80bb116a060c21c8b81240e51845e78d69116e2d5c8d18763096a11dc39283e515493cce089838b28c1334e2ae8aa4999b332c2ae8cfe997f127405e928f03323ccc2a69015073e549caae906319a6469a4edccbf13b63332799c0bd033204348968f332125153624e854c870b0e148b04f3384a205ea798c40d089d3cb61c389ae9e1308641a14effa2da40bc2ad855d1e11349e1fb905499bf02749d64c6998d23c94799855b1e59334e694855d13bd33166628cdf04e23d12662c26b04ce334a24ec49d0aaa1d8c80a4aa59c1e41cc740904f131241624efc1a3034a349a4edc5cf19891bb60ac86ec93b31b941a446c7829638da353c6a709ea13ac4ef46a793b613c44ec449d97b2127234fc40d080e0ef224ed1bd093a1a7a0f3c1e706591a7e212950c893b11dc212873902ce05dc2aa9225202a2e0429796a107ca1a7c35691b10d4e403c0ea81d30dba1b942f3849d2a925394a3281830662468cb5f91c3096a3cc45528eff0d8d45b6817902d0abe3c2a77fd17f0bda3bfa887c6ad221d1b1e8d486c722d946f62aa894ea05f40dc81785611e1946a61c391a8a3770fcca3a51a98712273a8b6c74325e240763888aa88d8f230445f8871213245b4363901d13fe1bf4528516da2da46a452082f914a146a617b901ca2db285417c8a30a03b45841b5d6d106d53cc652689c114563a4c56c4eff949627bc8b68a229793326c648855d1791253e4a78f309c871cd47214c85990a3bfa5c0cb812039418e78790390aba40fa489c1a11b2d22b64568912a02b46a483e500f84a6589a77fd0151dfe15848074f31a0c63cc28dcc47d08ee024a806c1cf04724a9a642cc850aba157c80651b39cc606846b85069849a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19342d1863b044e0a2408e88eb15ee2c3c57e411d844e2b4c08e4227831a016611380b700b208ac8c9828b18850a168c98be484571ac45744227887a150c05b80590b4616a4980818716a61bc419882950172507c5c4849509c9049693d876280b302fc01e864d0b4618ec092828505122e94475866b15ee2bf484589bb00b20ff411584fd0b5a1a345798b4b05ba053c3f085132825016684580bf17c62d8458992ff044e01640a7904907864d0a142c64d08e60494321863b030e0a1c5a9864d0c760a14378832f017e0efc8cf83dd182231245f188cd04ce2322239d09311d50a1e21e86b8824b04745988ae90c9a168c2d4812521261842092c6f1066204745988b53016e150c14a8c4d2b36507a08ec0b7194103ce2d185a5221e185a05bc0b701e604740c5818d0746464c14586b11629047605b80f30d622b6c8c08b330a86049487a818f030a2884239839f050e422412f82df12e604745fc806b211a1aec57742878a8603cc09286f1065a43d456d86e30dde15049ee828688e71ac45f2932321122d5c16f91fd1761049605b80f30d622b6c8c08b331eb6464c09286b3073e2d4c1ee8bc718ba2334a9b81a5167d049605b91931eb603cc358843d02490476325864d169103ce05b86430de218ec08e818b23260cbc5a983a3073a03cc35a83dd194903ce37886e30b46169430b80f30689047605f83bf0a8602dc6318ae708e604746368190823b464c7ad87bd073e061c37b850f0dde1bc408e48cd98922f1c6128be316c22e741828b4f04523a6237bd19316a602fc1df85a3119a1bdc5668c5906ba417c88389fc88e7190c37885a30b4a4404a21861721a24ff4346958501e6102c8448b33065a26e423948cd8de2464c1978b53052911ce5d6830508e51ef6321863b17311bdea2a8b84824b513458a40b7824a062c05b44fd8b4616944dd91b5137e26f20ffc417286904a63de8be7045a2fa205bc1250a8602fc1df80b721ea2b9a05bc125031e2e94326863b0512318c2a180bf007a168c2d485a7016e0a6c56d8c3b14420ebc094868d09fa07fc0fd90d3062a04c410e89cb006a1ddc04a917d01662c1c58986ed15f113f6326863b051202fc01e83bf0b462bdc27e8afd211626ec8c7804f13251aee8468ac8816f168c2d28617221e193431d818f051216a42d186110b4a185c2f481850c861bc435d8a21065a13f4575804d074a1d741c080b70dee23dc52688cd157e2582575cc7b174a02fc01e877717a245f45668aeb229e2e525a4c01923fa02b2335c64d0c760a1405f83bf0b462e82092c1250a8619ac0c6816510ca2ba2475c6f10b4616a419781fe8cd7150c5a4863b0c8619ac35c83af087a23ac0c84b498a8604a41d7486588261452335c1250a86159e20b928b0cd504962a18ba9024a0634326863b051206dc29a86f10b4616942d4832f03fe2d4c14a8ad315d2118c2b3886511762d243ae8c91016d2d2605f83dd191a2d842548a1095a718ec05f83bf0c962cc422541259752150c094812511d71494b8841258c76190c0928543175204a484d86b8825336ac3b14125a19a2ea42a180bf077e1bc45988c7b15a631b4197940916a613f40948295024a30dc5ed8b4928aa099c0808d0b11d61df25d4c6430c762ea42a185a30b4a185c2a096790aa52ede2d285a30c2e190c31d910f0d752d26a0e8b4897531adc5db447398f62ea42394bb7817e0efc8018ba3950a4aca5ccc6b5184d04a6378833127e204a2542c5a30b4a2a1c542447397322e8c0de87b5104611cc5f94b99817e00f403a918b106e11cc5db4a858b461694542484f987e30346108bf717be2d745cc8267109d310e5878c42992345345154be1894a3242502c4a514092c3e05f85a3193e2c3c79f8be096b72d6c05f4bf997f208c41128be897f330941118bf8989b02e40c38e1a97cb0a2c58ac0bf0b4631346528b151e7e2f92845c26704d62bca5a7c14f02aa2d3a5fec0bf077e3f3a599cb332116272a3dec22304422ff214dc0bf077e2b9a092cc7b017e00f4182941d28aa2f6c08081250f2e1e4c3de829b0452514214dc29b0eed04a65dd8b49170a431c4758128a0bf067ca2a4ba19742441c82f89ba988b2efc5cc819b16f12f6e5ee856117b52f5664c855d19192bf605f85a315fa2f546228c48a13710f40c84ba5860a2e9406e8aee96b712942558b5a98db02fc1df864b0c76061c2254b95a86e511c5ca4aeba8b22bba569c305176e03945d2411d823a2bac5694c3b98da02fa5e8c0bf007a1ddc8c5917d176e2e14a698aee97472e8410f8ba297532eb40ab8c3a89fb426c27e822717a128865d48a2117752cce0278049166531ee05f83f907f631ea866d4412891431e05f83bf2255429611d832c975305640ab8ba8a13713f45fe5081a6562b4a5f9cbf3043e2f6a43ccac5018e21e283cc4e506d941068708b5906861c7499349338b9e24ca4a9c4032a7d254656289510bda254a81bc07d00f619aa817c71f19be13548704fd788aa40ba352c69d0d493e0e17791b894ab052c0aa8e3c858f0b8c1634a399472295271bc739218d38be71b8f82995b32b40d2819f1a7534fe2a991370aa934ce07a82f29a3f34cc68f8d3f034e38ba68fc19d0336347a794c0f7217d38e61a193d90435388682090370e4a3f5a692ce391c4234947184ef99e52) (ReplayFast.packedGroup 6 0x1f6c41687ab091e0a84b549287036a08841f9814911c9093e1278d9892c3090c17b837919dd254638492f1126b4c148cd484790b61dc442394030aca066c8a047d988ce214a09dc711222a122c09d45098a1246d44f885f913e514264f689e913d510de1289068885b10dc21685668a0f141c2848b8e85831f641604933aaba0642494c3a90a760eba466c8cd1d19248636f8344922b40e481384a91c0123ae33991d122d5223eb33888e919b48a48a248cb845a46241ab48c993ea212a00cc0191c6d224e00c902e8d4b00643524879803234e243bc019294d213e00c8dc68fc7006480747e18032589a3efc01919bd1ef600c91948f6f0064a5442b780320ada38dc01913011c1600c90ee8def006470e46f580323a42378c01916051bbe00c871a8dc70064b6146cb803225aa35dc01911951ade00c889284c3006413046b18032547a339c0192acd19ae00c95128cab00645b3464d8032521a325c0192929190e00c94ec8c7700649e744db8032136a316c019270918ae00c92dc8867006421945ad80324d422d4c01925f9169e00c9358821f006408745a5803243aa2d1c01921bd159e00c86548a27006437a450f848e48020e5c1cb23c914364a1918a89fb0f6cb5442c7871e45643448255058e1f7a273c019247e52a2229c45324a1125600c88cb140d11ce91f8342887b2e6c6e443e7a1f20f7600c80eb22b90f0e93c8f2a86674d6c5264331abb62b7a182c7090e510b7616e87051d3606ac6a542dd8e0a3c3a14dcae32b822a5a145c38119590a1e2008a58850b01446fb422b8de6307a113c0af1989082e1168ee083b71b94891412980922452092c8f1183902fe05f92a481e700e457840c7888631f205fc62b0c5902de2ac8e4a813f102c585406ba2b2392202cc17f10ed01161148dee8033514c00c805902ca0114432809f00d60064321863b29ea1ad204fc28500320164022911a80d701142b38059816e027c0358b5b00b24fd40228019017e0efc32585a30c7616942d38ac10ce605fc6c980c702522a52063c0bf191a2d845ce8c7502a6521205bc059003202fc1df9252813f01ac5ad8059003202fc1df86f10b4616a484e86730c222c9c5a98a1080d7011403580590032059405f83bf03b61452035c01900b202fc1df8fcf0ce606240bf806b00b21ac449491e10476213a035c059193202fc1df86731f9e321c00c864b0c7616942d38b5d044e12a40a98d9318de049435980c70666027ca564045838a006602c80bf077e168c2d285a9003201ec02a8057206e01148ba8bc712c6361484e81fa808b006481b807900f601f40228059017e0efc2d1863b0b4a16a405b895100d6157484e92a70a2a40dc02b8055017e168c2d28bdd17ea16b44b1406b80320114079806b0972143205bc019206e014c0288b7f03422cfa035d03700ae4604029806b00aa011c02c80bf007a2de45fb8c6f1932052411283b10b9e45243b54019808a016405f83bf00323f3c209943500b202fc1df86cb213a4fd400c8fcf082602dc02286e30c961bbc2d1863b0b4a16a42d3820b09ca4a2c43c85150bd24a9c0af8b111c362d4c1ee8d9327a6139c5508b40841702fc9458515135a057c5b08b7f1312327c9ff8c74816f01645df83050032011405f83bf09ca49cc94584b9016e024c0edc4131f9d02de05f8059135a32641fe803d028a058c0af8b5d18422de407f823111c900660228059017e0efc2d185a5016e21e4339801903b614dc5ad93eb2296168c2d28abb158217b455941db803201142d280590b4602dc54a93f5158204a62f68a88803302fc1df80590ce601142d285a3016e21e49fd8bc9177e321c182815715b631bc06384a916ba4fac36580191889031e02c80bf150a2c7c359822f181902de05b8059008a02fc01e85a30c76169464c8bc7191a0c145ea83fb094a055c53c892127ea42749c480c721da2c7c25c88a518e9031e2d185a9043a076c0fd8be2816f016402280bf077e168c2d285a70c2e3f3c23b8b310d6247841f38bc9144204a456280c714f6295c63b83b1163e0f6c18294c11775011637186ef008a0a1405b85730f6e1ff205bc55908f203cc02c903700ae015402980bf077e1b8c32180b70ce61f8c1058a85150212945fa897c8417460403580bf007a32345bf8a0518e903ce94a903700ae015402980590b4a32645fb8c6f132e24ca022c0f3050a082c11582870b1618ec32186b708262e3c37186f10b4a16a40af8044850f0164325863b0b4a169c6c9858b0ae61b8c02c80bf077e1bbc5d184ab16c6058caa284e70d960062079c0f3050908ae10582850b160492105c20b0ec20a1c02c80bf077e192c2d1863b0b4e57243658183003208aa143c5a50b46185c105822716b62a141428579193d0a1602c8bfc841701642cc8479041508ae02c90810329089e2d285a30c2e016405f8c8719322d742548a84841702fc0928be11745049602c8c9a823b01dc03e848280b3514c02c40b7a52a40dc02b80530b46169449a896912f246d41054059816e1b8c08e85430c8601640928ca080b30a6c02c41258d66049208ec0590316047402c80b70a861b8c377864d0b4618ec1448ae921ea089c11590d315b61374aae93288457193431d82891885089e08e8ae916622eda08ec18f00b308ac02c8227023a0e8c142422b816e)) (q (ReplayFast.packedGroup 6 0x89a47dc30b230d18ce2ad85ae8a9301540288632895b008c01091ac852f15242568995052e24d447d89278aa64e3c2aa48fb8eba0a5e4ad807900ee0154028807b00fa26343b187d50e9a32dc4c289270be636747ca9033052e23ea49ac9070eba256c4cf8ac113222614473914d117e448484c8ac3129a28fc45c4775a27a1c2449a445788ae1dd2493c467123115262a487611319152625689270a9215d44ca914d118621f402a805312325b3449f905110ff1c7c37992928a9312b44938761133e17342a38549132a26342f9887e924f24644c284ad132a1f542ba899f00aa015caf385e90e3a014c4938e230de60d22493c80f118221c449f90a3125d23ee4c888e6895b12b43af84ad124e25744f595fd11f527ae029805113d60e4c3b949eb8706572c46c495d87423da2256c4ad1232015c0288053133e27ac4978489124e2b34028805700a627ac20e896b0b1e26544ae880f033647aa493c92712b52b3649f841d00ae014402991e9091622fc89085210c42069c2c78dd4895b12b44a64ac987b62612256c919095a24fc497807900ae014403e89950a2213bca7944ad80ae014c2564ac38a82220a49bc6652c51249e02b805300f201f428a84df00a253cc48ec937124e13c448e4937827213ac49b4ac180ae015433f9552957f19c4b6e4ab3832a5adc0cc4a0f8e124f0494d42a98552283a184c09d0612144a550c669049a159a544c6690ace0944831410f813a094421b810f1f4d29e65278a2f06f2270a52cc7032bb1117633c80c508b9295e83a819294432bfc28949f5a6ce5a1c20680bd21924f9c59b808293e71a241ca92b68e370cfc38d955c933705540708e76909f3434659899a8ffb1c7c94986b687c73c4c6ae8eb8869b18b42649598842b1c7c8a8821921061a1c10a825707c63154619814106991e962df8e33109d1e6685e8126898306146d442279ad6014c69687fd13e6089c2608d14844f014c69682270312060c4fa8d4c844f32bc01b87fd00ae365401387a5044e28841fb83f11b5e363499f94bd1aaa16ac3cc4a2193e601540298d59044634b40a588df28e91e964f987fd00a634b40a5817d1a76041409e87a50ff2432c51049f394ae27cc68a4a57862a47b2510c1a902520e746c349f5833634ea4f9c31d1af11ff60298d2d00ae365425d8da509721ff23ccc0551ab2087c0298d2d02961e6468a91ed062a51a43dc88198fe60d4a3ccc31f09831304908477984462392307c3ff02b21de2122c97b032104a652b89f51dd21e6472a81291d4e3b440d480e91f723f248e68245031627c440c87850f42183a4f8d1fd072a54342a9481982523a9c4fa8ee9048a062467180991441183e0948ea714ae27d477487991da203a472a81a91f723ea40a58fc9020a04f425c94ae848b27d4774879902523b4472a8ea703523ee47d481051bce091467194231f660ae418e8e2f26fd09166f389f51dd21e640948e551d4e3ea40828fb3063a06fc9bf8de713ea3ba43cc81291da2395475381a91f723ea47d98dad0f2e1e1c0748051043a38bc7a5823121ce024c15c8fcb04be517c3068e5882533f244fa8ee902fe338c7d987991caa05f46f381292a6e358404b80d31f524ccc6d6412993ea3ba40df8a591f8a27cc0be82451a7a103c0e1817f19c61e6472a8de7028e183c7df8fc107e654146b08129043a34d4717424594b23f144fa8ee9038606fc0bf8ce30f3239540be8de7028e27c43078fbf024e1e5c3c3881914f23f0472983f329c64dcc1228d611f76087402894aa94f327d477487991caa05f46f3814713e2049c3cb878702fe338ca9b8caa94b327d477487991caa05f46f3814713e63f1c4f8860f1f7e129c09387910f3a4d5a4f8c9f513e23ba2307c9f51dd227cc4f8860e93e727d472d460f93ea3ba452c8fc713ea3ba4a828d6102fa379c4f984a71f8a132c30749f393ea3ba43cc8e55028e29ca307c9f51dd2295c2708d3c8bb7058caae810b27ba438c26487de8baf175c9b243e98816183c2ed83e893e31e6472a810501fe29e4753479993e2379c7d48fb315123a9c5b687990ff227ca544c17f19c627c46f395051ac23ecca7187850fea3ea44f9c151063a0e9c4f98352950b0a0c7018f411e3127c67d48c13021605741d391d321c6062438d833b19c63f147be8e2f009a0e440e189f1019a35824f8c15901a62a0c7e08a8513e23f22542c159006e20cca3a4a8381a600dc8d094e295031054670476f8f660d3c3b74a7b84622a0a52bc1c514ad29e60be8de694e74d04a714a5982fe338a52bc9f51dd1288672980b2940b4cfc019953493fb132c92449f5836e0eba4f9c33b1c5d15b62b6840d0d9527c61fd83f51f763efc1d9933893db485c56249eb94e634aa4f4c55b20f5272e2b08fea937f06dc68185612c9d244e4898e7a8ea71a243a949bd894e13fa4d6c68721d1265e3ef830319a9264e9768ac2931309f40c849819af23c144bec19d1d612156948841d10aa1f5a1a5c16d083a0d2a4bcced51aae06847234977948a26dc1bc8a1692e7027460d92da92d7014c8e344edaaf235b222ec45d105a13b24b4d55d1b31258e4bb8b588fff091c1c190b30ffe480245ec4eb0a6e211a366cb47253519f62a18592891f12247ae4149883a19f406292df048e0e0c0b686cd06ca200c40288bd01c2) (ReplayFast.packedGroup 6 0x16d496b8301064a26742fd85fd024602ca13bcae1251e166c32c89fb04f629c20b7c41f08421d9200bc017287d02ce121837905ee077432e84890e021dec3c2816f016609dc3e787ed1c860c8c3908b0c81670da4059416f84860de417b81dd0cba1c0459287ef02de02ca1b4c37901321084244824305ee2c941b48803100a21cc42d90970956147a028c0511b2e157c6a3498d8686261691f834492eb096c0ba912692e744ec1c3917a92d717b42f98a4888d311a490d495d992a42da389c4870b3a1c4c802495b894e37024a6c6d729ed24fe12695bc926b2874518492f88c657ba491d5cd0329247686b89d291b31a3446c491ba0624674787491984660d0a023c0471de524460f88b58921f1c7c3ef42a98ab20aa2486c0912192108a15bc0ed056d242e53283430e3e5572483d6690da60e1c94b48fb8822102c22290830172185c0f7874e91f319a44f948e9a5d6139e04e873b25b621a41c588d716d2096427390408ba325a42e848e78e322992470c3ff0806415a2c4c4d90aa916160af88308b030de44c1456f8ade16142c485810cf90c26272894e8043008418448dd80422a22087c021021d236601089f4842b008410a48d7804225ca21bc021086d141e0108506910700847c1487f804241e243cc0211c4d0db6010836c90bf00848dc422b804208aa092c021024920fe0109588818f008406344278042109a418c02116e9201e01094888ffb008458d46b780421ada296c0210a591afe01086be83ef00840fb47d5804231823dfc021166d1de60108c5e8e9f008462944198042106239fc021186518760108b228a930084617452f8042306a26fc021183112b60108c0a88f7008423d44838042574a23fc0210a5d0e3e0108c08871b0084603436f804211fa160c02117dd0a5e0108bd8823b00845eb409380422f3203fc021210901f60108bb480f700845d9407980422e5a03bc0211725015e0108b8e80ab00845c54035804200d2029c021012501462ae855b1a89011e4e58fe4804b40e42b090308043264401040238cde43ea010c02100460714012804708c6246447396bf07125bf446187db105a01444c6805325ca4a1c46b894d02f2596a029c051131a01f40238021123200941c496fd118620b43ed846300ae015403d8907048e4b9494380c52522235c4a6845f059202f4b4382c10506380c3df85e280a3011c23c80228043008449f4027a2de158a011c023004a1cf401085548047008448b891d00f2011c633805100a60f0c83d8e811b460e840d690388043008c02b80530042201c26f402380a600840238051038a0dbc8a24021823a008c0e280250e7a01dc2a98021004e1ce424887fc80ef008c0e2895b00ee06dc012804708c601fa08ec023038a256c03b81b7004a011c231805700a6248c03fc4e9023a01fc473411d8ad2428496440778046071408e4023808e01dc03e80230906008c1c68167004a1cf42a981791232241c25e8387117e42644ca86bb11f239b4900885f11ad008e1c68167008e118c01180210ae6151443f817b24b60a5a1c6c04700a2014c1c6836f1a390e36012873d271a154a1b7c58b0af225aa163d0a90e7d0b065648918843f15e45764025933e009410f875d0239087e3af8025843e267c0238479038a01dc0118021004a0144029807b06de0e4c16082f3058e480c2a3817b09450b062a181c5017a065403c807d05825c242a38e2c86df011c2a181c500f20e342ca836f107e55121b7c1c500ee01ec1b7807900a2014c03e9178871b150c0e285470e6e011c03c807700f601f41d5874f071e0e546d9887903290a5e4978919129a010c473421f852e087a1b3c3932a2d0a5e023807700fa59e4241411d823a011a113c14b0ef1087e023807700fa120c48d8051044e0314474807f87221522023c047131a01fc14b805100a6087c4418367228a439468e4367852e01fc10f836711060144113805500a606040c5818d1c52412c1ce8e2f213e04a46e6838d00a2089c06c80551216236423682931e2e336a1c6c0c508ce23721b3c88300a2014c1b38181072238a21b3c05100a645145b98d1d071a12b210fc297038a187448c407f808e0a5c10f890f00a2089c3ea890d00aa01ec03e92c30726236430f89110be601fa10fc297043e015c028822707260d9a160c719072e23ea10fc3811ed1011e14b82c111c2011c10f84718e32466210fc91b0712152446c404791c20b04346829700ae014402982271ce240d481583f3008e24d47024047808e0c541608297206a015c81583f300a2089c06c80531ce223843468b190f2e208c238404785820a5c81a805720560fcc028822701b201547c680531ce223843468047004a01ec4ae8e050072051c2388fd71062088410f917d02523d94a7181f904fa33d24aec2c1052e40d402b902b07e6014411380531ce22384346893581b211c4418917d034e538c75c818319e92386160829700ae0144029822706ce06b4b878e7886cf40d422a902a85830d9c14b8393123601441138055018a1874474839d0d060b0230ec05100ae490411380531a06068422a8e7886cf0a5c0288227070201ec03e89192252230c43e893511c225d4560861d130a17b41b3845520e1238633088e0926b0a5c02882270cbe42bc06288e691c30a5c49a90af11c124d614b8051018a))) (q (q (ReplayFast.packedGroup 6 0x30c43e287bb0f7230541cc8bd289df124c20f8c348927167c2cd83c907f20f1a23cc19b171907861e4859f0b36078462383fd078d07861e4859f0b360f1c0b185a10b3601cc1fc83f1186a30c40498bff083e2eac1e580f70f8a1eec3dc8bd303c209a4213441f80da2dbc0cd81a1171a54dc59443c9807a01b45b7881b10261f241e48bab08f20fbc03983fb07f20ff461c8c35188e124c5a8841f01da12a60d08b28892701b45b7804b0b42167c07f876503420254a638b28883f16842ce816319c2107a23cc3c91756207401e843b80da2dbc0258145033606840d18b8d165230ac29d8bff01c211e403a43c9902600f41e4843b187212a41dd8b508877206c3e483cb103a00f40368b6f0096051421d80d101ea01d45ff8479845a305221dc43b186a059440d87c90796204c40f803d0b3a11e46188e2b188212e42bb84e488f3207440d806d16de012c0a2859d08121e9c10e807501ca2ffc720823917d62cd45e9443b82ca104c2c68514879716741fd83f907fa0fc461c8c35188e30c40b280f715021eec5f58dbf17a50f2640e879b00da2dbc1e4935316a10f26409803d077701b45b7804b0b42167c0c4817d15f62e3404c81050ec90a962be8c4a850b062c61e4121909a26f204fd249186101b60368beb024230e42d0859d182a088c10687c50fd20a945a88285185a0fec04f4285982a01b45f582230b42167410687c50f720a945a8839917a636640908c390f96218c1428a05188d0e662d0859b063e078a152c121187230542d0859d00da2fac111820d0f96218c1428c4715ca0a94616835527b901fe11e807e86ab10445ac87a5047616fca6142a58b4216740368beb041a1f143f487c3009a048461c81450b3e166c01e83fb0ed60f242528c3d0316063c5d580db15f50a162ce859b0e4a08c4201860680db30540908c39028a16742cd806d188e1c9411884030c0e218c3fd8356813f167c2cd84a9079101b660a834106722b942d0859b00da10ec1a0833915ca1b7415283bb050a2ffc0368237182a048461c8145009e0fd41aa8c3501ca027c61683b5267e2d645e993dd00762d4418f839886ab048461c83f5009e051420a8bf11756038404f8c2d076a4cfc21c8bd3232e2bea152c28517fe01b411b8c15024230e40a2859f0b3a12e426b8c31009e0fd41ef8825103e1fe4865831527ba2d4401c8d072a8e2eac61a841517e10a161aa8141027e024c61a83cb09ae124c61882a501b2037c594828515f50f2e1aa806d182a0d0419c8ae50b42166c48783cb0a250d560368c1506820ce457285a10b360d5421dc5130fbe0f2e57f93dd17a62d4418f845303c50d561a0833915ca1b7408b8355054a0eee618840b16090d561a08ae506aa30d407186f717550d5611b841517e22eac06d80d515f62ca41559422854b048461c83f5009e01b460a814515ca16842cd809f185a1bd45ac8bd327ba00ec5a88777063e395a04fc12118720fd402781450b3e16742cd803d28ba01d43fb8827103a0f7c1e484ef09520d544198b5080db08dc60a834106760ce40908c3915ca01b42998229045a1b7408b8bd317fe073437a82ad185a10ec04f83bb186222bc0fd815b0b720f2c045861305e60a94377443b89aa31021ddc6e30c3a0eea1e5c59f0b36024c7a48053186a2ca407a84551756158481d412182be048460a8533046213248888c46824316d41e585a10b3a04845f5820d0f861f14026843b16a200e42cf948b171a04043b3809915f6522c5d58b510072057c0a28193088630b423c8c3501c60fe43b54479882615fa1e5c5b50b4216740908beb041a1f143c9804d08762d4401c815f0b3e1e2c5c681010ece026457d818d187a147c25596ed185904862fd8bab024213942bb8c40824317ec5d58c1506820ce421d8b510072051457285a10b3e167425c84c909a2144c618804f08f230b41f883df104220943f487f9079612ac61e8181031a0d4c5c68afb024202643b3447982be103c23c8c47046e16ecaa792450b06201c2c78b2e8bfb08d403b44798072057c23c85fd104a03443fc805324a208cc5e945fd89a230c4027814508f20fdca6b45fb82be0cec61585b5033e4ba45c645b5899e3102299cae5044608c41148beb188e2f4c19c83411441147e0a2933a88f3167c2ce84b909a230c41fb83de839f103c3fe95351ed608ec0e7880720d50f2e2cf859b079510ee57285da828b05145d58155182905160a28c3902b230520a2c14516de052c60a442783122bea210c17d171905160a2810b16a2054460a441f841a2faa0a2c14515ca474c87184c90fbe30549ee815116a10f768fe843b07b90da6053853286b709cc9ce8c82864732e465781a1199d09ee11d807e83730e0c20e816d04f61b3c36186c90da21f72091c0f90b31043e32c8b468213194408740b3821202cc28b81c50ec20ebc2a1876108f207142cc96b10a0e155a084ca71152e02cc09191e51332042442c41238a6e247a084c6610e662b1c538841d0246542c4e3810913f61a0c213925a824726740918a53251e06e44fd41239466048c529430188f2231a13bc7330d2902ce13b8a3301662b84529950b15c627ec62b89c684ef02cc9758a52816728cc570827706b616ac54b86ff2346271c17b8243294202ca091c961138d02ce12181dd0cb20bdc43687cd0fd6) (ReplayFast.packedGroup 6 0x1364a75955d006237fc99c9013028a098e924965e813f003c7588099006e3f5480d809f16e253320f0c2632ab9027e0078eb101323f5400a815d045a08c40f081211f66409401f80932025003e7ea801502ba1e2ca48817d0972136480d84051bfe402c01c804f07ea05fc6789505030235e480f80d3094e027c07b826f161a33940079675236e09ec803426f843a08c402984152049027e80d90131de20c9c52f403fa00e597c26940159e0a00fc04f901b0aba407c2ac801504de149446983cb87261542137c0152aba3c14758819d26aa35e204fd491013e30149aa409fa922260201fc26f20160054782841f1faa05541e5901b01c210849248d8126565574803965f202633c404f805f007d1086137900b0796406c0708f05002a107c46f955d013d0f2e137900b002a057ca528031028509be7828c51009e09bc0af94911d620f2c6ff80391faa06740cf947728de35e4800802f0052045419f8513145204a44cd86db07ee46dc5aa902487970054aae426f802a557480d83f51e0a013c20f809f9bfe00e4782901b02ae027cb2f918b02433f5411483ca813f3c1401c815723163f547828157037a1dbc16b40159e0a107c25c84cf09b2406c8058157009e0fd41378dff00723f542108cf1002a266c0908fb3013e407a1e5c3cb1ebd027e6ff901b07ea314404f965f086a11042189013056a35e432690f8813f055c46484fe802b406c1fa804f1e0a31448eb855d203e00541ee8d79086a538c803965f0f0a205c04f40159e0a406c2ae901f23ae3f546ff815718a204a400a822d1b3615b4a9b87972cbe4cec758442184de133c80d84d920163c1420f84210aba4cac80f8d79030e25f2210cdff20360fd478281570972048480f84210886597a210d0c10202061c758441f81b60354b858cf084df13546288263921e4f720f0c15b02163144111823104523e248128f5f15fe1bc2070c3ff03c2005e99c9012802b35e446f8f051faa04a46278c51002e02bc0d29001033a14748118eb1022651dc80d841f1f12297412f84f9067e005480594eb09b20234070808f07c9038601983b90fbe07e200aca5d04de098c1498037045a055407083f5013624ac90d878d21e213c400a96e108b2115a20fcf05034a0cec8004319829a12ec803902507ee00dc02583191f6610844ab93e31026207440f8e2b0b9a173c2fb8f89083e01d2210c04b204a401c25d814d09d20fdc210881f109259d4280442186323ecc1fb80371c5617342e785ed0be23e24977841fa35e034c6bc431987ee00dc06e822f0eee1dac97787e9103e255c2f68e2a84130154b0e400d823e46dc7ea83191cce012c01c8f0502aa313c00b81a30a3a4004811853b2a6e04a480980e1045a484425c90bb1f12107c14786e9204a4ad420b823b06ae082465487f3001a4cb4678441f8146508c06490c521590f2e7ea8c51044608b41188f891f664094a6286f48793492480541058296012c114803b03b215dc0be81891d6233c408283c5044e1ddc7c4917d0bfa33221e2cc5101be034c80983bb8d9635e21ccc1811d610c9e22a82a5aa0a35e2143c27f0b7218420f0c3f507f6402c1d99006828b2a8c99d40b5adce0cb204fc3b107e20f1204dc04f07ea266a03bc23900ed01b6209858d26bd005e04f828716a20a9461c841f1756078461e84a7002e2bec0bf809b1719005e1528c39050e2d440f08c3d094e027c20f8bab01ee01b45b780ff016a012c0a285a10b3e005c04a809701962ca20f0c09f03c210d461642a5854a2ca40f08c2d013e1034572841f0d9616345d542a580da2dbc05a828716a203fc1528afb0096167c2d080970ed2238a152c09f03c210e46164287813e0e6421081e1185a027c206806d16de2b940cd8bab034e310459482858af61b2a05ac09f007200dc5a88afb03120e6204fcc4b00da2dbc1428bab18820a9405a8c3d0a4a027c61c856b0346535461540b587760a941428bab00da2dbc0d18c2b0a762ffc04f8c3918820f2457d8c35028a157c1e58b51021a567c580809d013e30e40b18c35050a2eac0718ae50f621ed48be8823016a0a1c5e98c47064e168c88843cb850a36c21e4d32b07770a145d5806d09522dba152c285175601b423c8b6e813701b45b7804b028a168408280390b3e005c04d8b29012a52b2142c1e1185a027c61c8165081e31042bb8514813f01b45b783c91756027c07f810508422d4204fc3c91756109c61a83ff00da2dbc02585a10b3e027c1428b51054a2e342308b2918820eec1e588490eca025c21d43bb8ab60eea230c3c917560a94a828b8c8777060461e42a580da2dbc0d48c2b0742312a142c285084e0ffc0a2855b18820eec42482a505b1109e01c8037084e2d4221dc17f15f50f2e0a282d9137a15c461e43c9986a0ffc2b083c916a200e40a2843b10a2027c4de8c3d028a21442a182d8879330d40368b6f03362e340c18afb0792027e0f08c2d00da027c5b743c980da2dbc0d18c2b03362e340d08b290a762ffc2b080e307fe012c0a286c90c5218c43618037087639dc41b882710a211bc14383c90a061184394887110550f262cf859d09760f7a04fc4b90976027a0f0c59f0b360f240f08c3907f60f1a1ccc41f175507861e4859f0b360f1c2498c35082613bc5d5816501ee014c10e81e116a20ff41f883cb188e)) (q (ReplayFast.packedGroup 6 0x475a036c0150ab23144074932b2a0a52b48e68cf125f63ac4052806d080e1b2a036c015001a31448098ef100da26b4220856680db00340078e6700ea37fc0a3965f0289005600a8075001a01b480d8dff094e407c2a1891680db003c73380751bfe03fc0a381270f221e749084015801a406c0078e6700ea37fc07f8147009612e425d900b002a049c3cb806d28ba09ea036c00f1cce01d46ff80ff028e0054093879b10a2003480d84bb201612e462880730a0a3f54b3a822d0446102c7d98f89219e0fa436282a30d490056006901b001e399c25d900b097201d4131400d801a0054782841f0ab2003c73380751bfe051c01c804b0a3a066c0d18eb1200214ec094806d23160054782800f1cce066c758809f2026408c1f983f9201627f4803406d845a3f5200bc17f19e100560e2800d801a003c73380751bfe03fc0a38015002e01b49e8817f1af229cc678406d802e00540078098802f003c7338eb1002e066c78240179d6200540078e67034e4bec6bc4015801a0054809800f1cce01d46ff80ff028e012c00b80771d62069c0d48d7920020e7415c81291faa38bc072877d024e04ac1f7806d0f2d01de00b817f19e2003c73380751bfe03fc0a3800d14e60a9200bc00d002a404c007851d001e399c03a8dff1e0a038c14780ff028e012c09387970f26068c3f287b1200206f415782b902523e2411096f708da0b6a006c015001e399c00b8f050a3a066c0d18eb12046400403b90ad0996402c006800f1cce3c140cd8eb10133487c28e400d810e3c14809800f1cce01d46ff81470072026454687970f46003458c4077801e399c782851d0336481c758401782ca005480980751bfe005c80f84ab200e103c811807701be039406c8cf11f6635e403d942280ef01d46ff8017203e12ac803840f26be12e400a9013001e399c07f81470072534480583f30242239200bc0152026003c73380751bfe051c01c804b030206347588cf10352037c811900129a20e7480581291faa0fcc1169147002e1e8c25c921080db0c540078e6700ea37fc0a3803900963f548db807702520394116914729ba100480381cf2049005620980151d62003c7338c510775005604f817f19e201b420980f702ca014c10e800f1cce01d46ff8147007254146bc902301a6538c265878520161e541248b19002a4092036c06d013f54dc137407581e6109c0798075202603dc0078e6702ce069c0d490231af240042bd818b239a27c203ac09f08c601d4079818b204615dc0c48cf90889027e079818b0792406c1ff8cf101be407c2318ef108623ac4a5887852306003c733901b029a03cc0e28a7f05b2129408a900681333fa415c809f025101d6079817d20463ac403a90070132406c1fd800f1cce053425c80f301c215642b8901f094a13fc1e4884b19e245f421040e19d62026403a80f303160a14070409980ea401c082840920160ec420b90250826404c1f780f302fa3ac425c800f1cce0624678809929661e140d38811102e35e41ef83c7236a4bec1739184820b03cc0be8eb100ea401c01e84b9001e399c025818919e2408c2bb8327078a3f5408294b102963d7c3c2877b00ee08b4094407581e601d421d8577204510ee8c6807580ea408a218c17d01e5109e0be8eb0850b03cc0078e6702ce069c0d48d792002062c07491cd13e23bc203ac00f1cce03cc628817d1d6201d42ac8285081a0eee0d383ba850b03cc0c58ef080eb03cc0be8eb1079233c401b800f1cce406c0a684b90096069c0d48d7920020a1403a857b0842404c97d8fe90f0a037c15c8129013e1dea03ac0f3050a03a40c591cd006e003c733814d00960b641ce885113e2394c0908074850b31441f783ff050a404a210c0990af652cc809440582fe3ac21e4c18901e50c9e1fd83f12036132c80540efaa6e03ba13dd249200d09be007851c81e7003c7338f0501e603ba08ad01b001e399c25c84bb079103ce079901b001e399c782804b030a407c2ae818319e200dc0d1851d200254dc29d901302520ffc13740f39e0a003c73380ef022a401c207902301e615ac0b1818310de2acc2889023021a003c26685450caa5c4c28e41159e0a003c7338115204603cc2b990130ad60fe401e8f050ab2003c733804b032a068c28e90010a7604a4137c99b1fa903ce48b81631e0a03cc80f855f10ca404a08ac18301dd03ce782800f1cce0614077c19b1d61038680f901b1a92401a06bc41f1e09003e0079022813f08847c44015847646da007c015001e15dc2679477005e045431b8554802f03cc2709006801f003c00a815d28de314404f801719e2034c06f80dd1af2404c7d991d1056215ec1ee839d0a623d342a94017813e005c06b900a802f00540ae932b29d635e401880d9002d035e06b9007002a3f54007818d03123ac46ff901b203e0564a4240d7802a3f54007809f031a06247588dff0202406c80f84a701ae3ecc986879b10a2057421c90131de20364a958d79204a10447a440d79bfe016c03780d71af22744a56409fa036005404f8cf1031200540c6901f1bfe129c0078eb11bfe04047ea815901c2402c02783f50efa08b411481211f663d7c8038cbf0b561e62070c00f1d62040400a80ef1faa05640ae932b01c2237c3be821d04622e1c812409f9faa406c0ac800f1d6200540ae809f2016) (q (ReplayFast.packedGroup 6 0xbdc17f937e85471a345094289861a5a52142c9fb018a29c213dd32b057909be12582890c7a2a12131c93d1ea20c847e8424d9bca376c1498d0e84931bb41e142218e461c942d841d79cd63c2a0e7ce891e6a2bb40d1853b208506a67818efc82cb19842254021835205940b1805705de0b9c010839f0d521394b5a81cf0c9e176c25b41cf881e058c41884468043058c1778831035205942728057082e003c31f836709ca245c8ad8163099a131c2a991c10e7254340bb80212ba906a60b1818f02ca015c20b840f05de20c4007866108921ad43ae8661030a112c5e084250aa6176c7654165801e141caae8165030a15ac765416582c6015c3b095a8804b0094787414d99da16ca0a3c76300190146028849c824f436c07488b5122504963a288bf2132274c42d8906824355749748190822f179ca5c85e0822b125c1de411181fe3192082c38100fd015605e805482030d546cc40f58e3e265a079c6eb11b903be26594a481d30fd447040e58726239a070c57b1e51037e1878113068d01fe03f83a681b301346da40d78e66387a059c739024902b60ae8642813f1554765407f801e0ea2035cad501662af2011cab9149e0d94536401b85ce0392007c3a300461cdc0df87192e12035c03587b728de243c1d180232cf2233c0e280f5001e06240c58b2a801f03d40df80230746233c323970900d651bc39b839d0e32035c2d294eb0c86192400d818105620634056873f077a01fc32586f12cf24a148ac800f038a245c1e683cf086a01e48f880df013e03645188adf138a119c1bc8a368037008c1d192c32cf2233c0e280f500362cac05e8d3280370e8c0e2800f004659e4467839d258618e406b8737037e1c6403587b72ca6245cb8485a50de20ac49429159043a0ba411c823d12ee1714486817f1d8a444c51d8537150e006a035c023073a0e8c373806a81af0e8c1ce8023258659e4467864922b24ab404a409f9ba63af47f380e11461008e06b80230dce03d40df8053073a01ec1a1894d0746003c0e280ef02fe060404f82e705be0aac10993db234626e489880e912ee4e2429b94f92b0503a60b9811d0c36125c8e0869f196a03cc796409f8746008c1ce86e701ea06fc02980d7013e03bc0bf83ef00f60d0c00793d102024f6c07491a282030e8c1ce80230dce03d40df805301ae03bc0c0894d068600fc19a8cb10c1a48ba077c34301ea38a415580cc813f035c0df839d00461b9c1a18b09129a0e8c0be81350222027c9d340d7873a008c1a183a31b3243845ac817d0e3a027c658407ba5024bac71c402382ba03d41ce807b00462d5c5ac8d9923a608e4485805301ae0bcc072d6b51961035e0ae80f500462d6411c8053073a3664485807b2a5e008c6cc82e716b2057407a823900a62d5c0c5809311f5008e03d8023038a0e8c00780e5073a468c06f91a9070e0b8c173916701de00bc085954b01ae045c0a092690aa103be0ae80f50592438c87e81d7026a035ca759083149a4534461887d110203bc2f98a5081df227449d82030cae416c04a841881bf4f7475c8fdd1c0a037c080831d26fe4f6c1118f8c80f7057403c807b16ae2d646cc875b04fa062c02a407b85be008c1d1800f01ca0e74082807b0a6a03949ee80ee80f7294c519807b1fba0c749ee8e04820b097c082811500f6294a08ad1a9020b3f748218eb9031606347028cf516da0c74b4287970f0e439a077c2df073a0e8c0cb827d2352037a011c15d073a008c03c815d247e044c0bf80ef0302015412681cd274103be0c08345061a015633480551e62496203dc38313f5008e0ae817d1b3205fca82923f0f16059c1d1800f01ca04dc1ce91a3004602541a2830d2a9601ec8d480e91c0a02647c68f6519ea560c0e3878880f70e8c00781c513720e740db82e700f603cc077953d07c2179a079d58322ce0e1c4ff8a51147a0c5c3ba8a4b0bd248ba011c3a3001e039407a81c502ba05f46cc89b9234605fca828167026e0e740db82c91c824f6c1f780e905ce0864079958322ce0e1c32d8a4d0e1e008c2338a3681e7468c077c0ef1e5a0262077c9a9134a45341c38cd281d3300446f91a91c0a3f7404c8f652b06361c0a8822913420304a3a40e582ba03d41ce928110d24bacab4830b0f1648fc1a282351c825a0cb5a821a81c30d74526896b1c3201147ba40df9c0a3f747b280451d7103664b380d91be63d4c7548ecf06420dea06cc0d91d921c9476140d986ba29344b58c6b008a386206bcec71c2e3fd40228f72813f0aac71440999b9e37d204ac6d7124101de9ad89c080eb399475781a91ff901b61c98618807f02f41418c7f098a103403c4017855643e200ac1632dd9003600680d7001f00340078e67002a35e406981a7080a33c200ad5052656003403a8c5119e2065c06f80dd20260f747d9400d801a005400b8ef123ae00fc6bc800f1cce069c1cc4017807e003c28e806d007e35e40078e6700ea37fc07f8147024e069c3cb8eb10f0e538c00b406d801a406c03a8dff2cbe129c21a901e807f00542ac800d2036314401f83ef07fe1b2c809403f802a0034036900b00ee404c8eb800d2036003c73380751bfe52b4995809519e200fc09080392a7e533203bc00d2036003c733855900ea314499586cb19e2103420a965f063101b600a800d001e399c0368f0501de) (ReplayFast.packedGroup 6 0x58dc421889b07aa2afc51c84be85570aac34682b783ce2942155c71907260924518824f94ca32c45ac424987064eac40187db2cfe29ba11ac71908d6079a10dcb570739037e3af8471049e037c3af9159124a0aac2a182351536278c55a83db018a555c15b92fb0492086a15bc2b70e5e0f8a15bcd951e3e222490f8fde8557093c06f8a610a8608d2127c2490ebe24948ac80df049d098e1c1816d1b0e487c75c424f94da2a9c4fb8ad7149e107427e91fb0965086e31c88a514862a6c4f18a6107922ad206fc75f124a2ef410d8543046a1c640e2828b16e6037caae824928c108d63af85470eaa1d5c37296f28437150c22041e7a5d6086a074c8b503ce03a4832421b872e0c2c935873725b621a4881806d2502194c12d8171006a093c6988ed716ee23fc321946f29d608d4194821a849f21a41cb824f03020e9212ac25b0a5e1de4383424fa5b6096c4348171072e092494080350ca6440c036830b0e321cdc5bb88ff074a05740e180ad28de53ac1de8da10bbe4354864837a84931d7c94241f58aa604220a0c6651b322da45ac813103de07d423d96af0e9d00c61d0800c805300c401481411e6501ce039831d198613ec16b422584aa497a10ec163106107ae0248f3683d313ac3ec41e78802100c6934161990a14941e941279112033c2488368824743cc0c84109874a042416e932b0a9a447c15580290322056c485813482130b7487c83a481f74cac1588e02813f366404f86832cf219242aa80fb05da5574701942303063b2a07dc189001e4e4a04fc1eb03e225a46cc824f2082027c0b083a12b0a03dc23a409f85da027c9c98f410ca203ec688810102c903ee176809f272619441d781eb12d2093c8208d992cf2198c12f86ad056e323c34c836d030a03ec19e8cb102121f7c1dc85de81f7323c36383150d1a3ddc4e4927f1a3d027e1278d9912d259e40c19423013d02d6186960e8103025c0698783016101a61318dd680cf1654418859680c7018c1c881c52656487c032c5430329018e3ef833d013a21dc843890f16d23664b35808100c601942ab92692cd6155c093853f1a360e445ac8b691b32071418183150ab214a40c180fb07de048cb5d86990ec215d430b86c71eee110a032c1c51d9622dc0c286170ec25b12031c09d10ee36640e283150ab200dc033806300ca3b2c6b481830e8e332a032c081121e59ac2ab84252cd6243c2ab81270a7e421c4c7806300ca01a403387df067a027443b8d1b07222d645ab8b691b32071418183150ab214c40c1817701f6022c09196bb0ec215e42ba861718e207a422340818fbe0cf404e8877210e243c1c888e916b22da46cc81c52cd60c0c18a85e903ce155c29f808108921d8405a96bb0c7e048c35f4081838a027443b87df067a0204118822512f10206b35890f062a36645b488e90722421c04e88770fbe0cf40f385570a7e4254b358557024e14fc68d839116b22da46cc81c506060c542ac8529030603ec1f781232d761a643b085750a121b1c04041e79a3607142ac8ecb1ee235a40c281831e9e08c4b6283ed0ec20e7c284844918461a6436d81e7199634642c5801504d6052c6dd908c83cf09246b44123873e048c05a80210b31048e34586e31dad03ee5b480530a2203ec1cf812281f703ec2bc96ba824f1aec0f38d992aba0c0c16c809106921c741f58d2316b207d47ab86e51232137c51a8b6905c6087404483150a7e15640e296bb07221b1c1c685790ec20334298869b024e060c2238509089202068c59475010111264c7897f0bda17cc4b24447888600dc4ed874719cd110e8c594751de911068fe92fb0b31099e220844319ba099c668444384e209ac7a144419eaa3eac1348cea8877062c0be8530886b41f44f4906e886318b4acc442f8e16225a1dbc3b700690dde0b395de8623194c323842b08525a2439f861b0932144a16dc31105b60dda213c84f1dfe18cc50d442189161c342ce878111290cce2f485ed0665107e39888bb25061dfa20dc04100690c5e18b95ca88231044a9144199fde3fc42538df2882b19bc4478692835306a477544138bd217cc19989ce881f421c10c81da87770eec20d8f15094e370a204cddf243e308a203c703245910161c383fb82da18ba1f4d65910d617aa0e0c53f0e72109424181c12d761b8c01f42bd95020af21f1d54324290f1e38683c687c30c0c38e83912afd0f3613e80f087930e0c1ed80c51af50f1e37e82f712b10f16379830d023215221ddc41b094a12ac6e243b1806a01f460b43a98b16451207bc41501ee014a130c71f04c10e9e7738eee87473f4c3a68fcc873b24440e08669017a11ec49f883e8737546c52b4399882e105433e437b806600c41b7c74f0e0d0d9e7db8d5f034a3b921aecb5709590d660b1807886ab1fcc1ac432784fa08e421780f10c761aac21c900c86431324487400b80164d12102c5370df61c2406b848905ea081419788392be902fe37e87090e621224b8280bf1fc10c661c8807e817f1b3c36880be860f0bdc7a2824306f22ee20f3c30703cd07ee0e6823319621e7c0fd43178e2a1cdc1cd908304324d6c76680952bc21694a7542e3812202248528052816b0dbc3b080b485b7096c01a42d984660cb2145c28b07c50abe0d08d54854b122429b8205115220e437d81391132466c06b84b10462))))) (q (q (q (ReplayFast.packedGroup 6 0x56c32140d380ca0e7c006810b0a76289c069410b82aa0d4c3f98793001e34741918183030e2cf40e78dad0256157c43d84391a0500063dc917d063609c400080b081e70e7c085839f001a2d6400780f300ca0cec6848f3d009a077c6aa853b144e048c0c841df833a3dcc74f94911ede067c9ee8dd8833f05540afc039063a04aca3a84f30e8d055e1398a30824f0c74253812a8247056c09140f381aa03cc5138d54821739140d0819b1aaa14ec74f40f39da6036c66b40d39972066c65d400782aa00ec18d83530fe61ee40ef9303000e51d406a80db014b35645138cda803b097c032839f001a003c052853b0216007471e8ed3029600ec18d822906a61fcc3c987b903ca4c0c2d58edb01a636b459e40d38a760e7c0078d4d11be03cc0698183199d03ce1768065073e003ca3a83ef00f2058c79783d907ea177478f401d8216029429d82ed05d6097c032839f001a0e4c0078155024e04345ac81832b3e574400e9077030a03cc0de87b10f6645f43fa8157063651b20abcd55291a335a079c559115a0db485f871f01e6138a093c10b014a14ec12f8065073e00340078155024e0c6c11483530fe61ee40ef801126fe2cf2093c2af1c89042e1cf80a50a76237c12f8065001a003c5ac833b27ba34240938155021635546ec80d500720c7409594750e8e0fbc279807902be3dba085c31b06a61fcc3c987b90215049e7698edb1b9614642299302814b2d6417582df04be01941cf800d001e049c68e9423019202949d04127a7ba0cec0228155141a34241a987f30f261ee40858dd916da3a7a085c1df26060044a228ddc808b372c74e80451da501961cf806519d2003c77b81571fea289c6b5819d1d5252441cf8fef001e3bdc093815700ca33a429d80a1022635ac0c380d51fe215740de87b1102a0e2c0bd81830a2e106429c4065873e30a40078ef7072602bc032855902ae3fd40858fdb1fde15747f883dd1ad606748728ea8821752440c883371852056c0858ff512f6190a0abce5d1dee0f040cd853b1d5101961cf800f1dee036c09381bd0f6245f448b839f001e02bc032853b29c635aa093cc2902ae378465e871b1fdd029e11c83cc80c30d6c6a6405f93ee293c5368ab9018a098a02ec43720d5016e3468762809f1c64218402582aa05647954009a43e0422002ce651ffa068c78040038502049c00b800325f60cec1d24003824e000c15c94ad002e0e92001c12705720a041a0800300520024ae58219067200b405182db08820e1c4ce4003824e0864107828106820ae4147801726560014001805f009e5574012802d01460fb47de8e0b19f63f8c76f937f0886097c18a90fc804b0a0400481270432013c06594ad0116021c1f592e91d76067c78e4009824e086415c804f205200241f583ed01165642004c1270432013c15c902921d2316c14083390576016c2748017265612e426b890f09b6002401680a7297e0b146b282688013409c02d84e90502002402e94ad298e0094a60897b1229016e0938281057e0cec19c834106424f7402d84d10e5e55f4444405b8502013c6398e0b1fc6016c1a6851280b7013c9958cfb024e0024002800300b6018402f937f063e3d9c9ed833504be16ac2e080b126d64132190c281057e4f7409382811fd64cac67f80171f860cec15f80050006017c707937f063e3db49ed825f27760a3c90f92fb1c4a3afa15fc09d024e0a04027833b06720d0419082bf111208649f0872f19161f7a190c09d18e641642d283212b310afe2688c8b09b5049e15f92fb009a3b6415f804f1f1e0a0490f91fd1112497c75081271f2613447cc867d0ac2445c4a0816d11f90a463468290857f013c0268f8f26560e4422394ad005a0294053800f21fe0afc9c089ad058a112a223c04d1db20e447c58447009a4cac66c828f0006017c9048f79277609ac7c34447833e3a82221cebb1fc6382c0228f6684d3016c02e8fb71fb240e46798f61208a4414134872511951106026804f149a175448443e3ae464bc456f428b96e6524414543d99dee3cbc3768f3a85270714272424d9f0a093418e8d671efe0a4c7d243cb948226d41bc8a14879305fca118e28877b14bc84843b987b2245a1cec1bf0386014a1cbc16722650b3e16785750ae615dc793424987261cdc072889304910c3e3af970884af4e0cabe959704320c3c12b8c54871b3c2c4ad8f0c86f7047493443698f1e06044aa4041a43219a405e80411245053e49488ad1cde14941b48d011e5e419c2ac88df1b4a26fc0d2903d1fb6053c82e84d90795053e797814f01c60fcc1bd833b1f350dee01c822311e90da645681871e5e3be40ce932b1b490d6e6d285611b3d0d264a18d2e8653088c3a342e384e6271216ed7170195018e5ac8b570a860e740a090d31b320c0c39c93bd12d2242c1a486e500c50b5e4b48348813f027c5ac42b7801a397c3a68e6485570a3c54c8889243e4bec64440df81be2712148c56f0ec509ce1bc8a5081bf037c4fc8ae307124b2446187db0521037e06f89f88493258c03640df8e320e4c39b868d01be092487087df14ca2d646cc8cb102b651bc3f3424994620de415b40df8726037c155827314621a3412482b684e71f9c562873711262aa438c90e1026e1f9c39b8893210e09cc0ec8b5884e71214166865b06b609cc2f487cf0fa6) (ReplayFast.packedGroup 6 0xfc46d7947b1b19002e1cf800104fa32bc01b800f1aa2097c0328d4d02aa2d0c46f80070e36056c19d8da51ab20fd4111806f231636bc0498060800f000411c8065073e00340078a55000e097c16f82eb04fa09fc13c801d0096004c0d0804507ce002c6a88d1d0646303c01b823100f207346588111167a043404e8d9507ee43c4a3a8725062a567c6d2409da1b202ac1db4079846200dc0258a55223a044459e806f1b2a01e46d28403218501e60b187a680df00dc5c094730f0a47da022cb430a7645da005c01d002606841cf800f000e0bac16f88cd000209e413f827d05da097c0328a55001a0e4c1f38d511a3a0c8c022911d0446044459e806f013a36946ca8223006e012c1fa84bb044e1dec0054045839a0cf457f82ad07161c12009c39f001e001c17582df119a0074000827f04fa0bb412f806514aa08e400683931796333c1f380371aa234746a6809701621e1440887950f4236b46e580451e7601bc7978079027a004c04e8f1f07ea2dc41ef82230b9a32c476d409da0aa043413c827f0d620064a85817a80f32f2c25c92310816175c86786e280df105c1ac4045809608c440689531e4e0874797401d873e003c71e8001000e09f465c80db006e2e0c13f825f00ca295400683e711be34b404b80b10f0a45f43fa87b1037a00740e68e4d0446011200ec39f00ca003c000800704fe2e0c17582df119a0f9c68e827d1972097c71e80db1a5a025c0588a5522fa1ec40de855904f20e4c00e80190aa50076007839f00ca295471e8001000e09f465c80db04be09fc5c183e71a5a025c058917d0f6206f43c287f511be00dc006801d008b1dec1f7807906a60d5c18e84fb1b6e058c742401d8462088c74782ad1c99001e1c890f900ca0e7c00e80451c9a088c026800f1c7a001c65c80db006e2954696806f11e901c6392860880df00741c88001073e01c473f951d1d1e01bc2018e8480df01c473f8239043a01bc6cc906c80e32e0c20083f91d1e39d40808f6a80df2e0c11c80f92a3a0bcc74786a3085a0ff473a404580020e7c1c88cb127b60c541c5800f1b320cf400e8e3d000e32e406d803700ca2954022823106a61d1c3fb855914f639e400b88df228a1bb468b8e84808b434c74780710c1623b200ec391000201941cf800f003a0114118806f1962434c19e838b033601c429d88ed0c163b22038d3db013a073460791451a3a446414382ad05661c12037c065008a088c1cf800f223a0e7c032804504460e441188f9f17f6000411c80eb05e654ec34e866a808b003c1cf806514aa000403791f1062a0d4c3fc8a91005637c400e804b0722001c11c81a100e20bcc0648021008a35441918da50d5600dc3078d0280e3003c06880eb01f21d1c68e80a71a0501be00e804b0722001c007839f00ca29540008239001a01bc6988ed705e6358c06880f9022206841918d1d1a062cf401b8071037a029e2af84c080e329543d987b5101a537460785bf1b1901be32f8045803a012c1c88007001e0e7c0328a55001a04440228d5100de1d1c0d08323167a00dc01094751b4a0184201951d181d01be1788391000208e41cf8393001e0c54aa5906d27b607441c59051119a347459e85551d1600840c285990d460062022c2f1019900761c88007001e0e7c0328a5521f2003c1cf8ccf006e2f2c00080651aa20074022823104463cec76d81cd27b6434c19e81011b3216b41044045801e0e7c66780371aa200747938d4d012e012c00080451e7601bc1f983f91e3e3c6c1d9933e80df00dca644045801e0e7c7938ccf1a9a354401b8065101a238a00ec04b000208e4032839f001a003c07c951d05e63cec11881111b960084797921d080643c2003c39128460004053800700ca0e7c006801d008a061c0c1806f2a3a00ec21c86d92d3101be0078b5f276a32c40e78b3d1a0644742af831d065101160078d1c80775474193401d873e003c8f88df100420b840c78133122e220c4564007801e0e7c71e839128463dec00080a700ca0e7c006800f1b9632fc07f8c650462088c79d8edb0c1632c2000c065073e003400780071da60c6c060832b1b96007401d806f00e2000466783ef04520e2c1a9804502564dfc3f9818701fa004407f87b91e6a51840f18e3d094e12ac2d581df1e5e3c6c4dc94771c1a4832060c00f000e0e7c032803b00de01c40008ccf16b2060c51393dd1a3900067698229001a0c6c000881880772d6401d40a58d1a03c201dc065001e0e7c0038ed30452003418d803b003a0e440528271199e289c46f8d4d01a651d406089cc81a7054452a93dd1b9502960068ed3063626aa003c06501e608a41cf800d0636055400e8393001e0e441c58b5906a6468c3f9879301a601bc07180db01aa001c0528d1d064634b40c18b191679029629d91fd1901001e0aa822906360d4c3f887c307020b2419d800704ca02940e38b6b041a325c87b914c81a701940aa8229073e003418d83530fe61ee43f887c30fee0e4401d8381001e1d1c00080d30676042c46f914707de048c0ef8ea3038e51a410685ef0f8208f499041df8716044c050818702f610940ef94912916132429541df8ab20e4c1cf800f06da22b409f805726d1048e6578d0519b606740e3946919760834a4885ef26160fd4680410b866e03ac29d8a27058609140c88d05162e)) (q (ReplayFast.packedGroup 6 0x2a9c53689930e6e01a44fb82ab018a0e0c14990ad125a013c06684a30ee6350c2928e691a51011e38c8733068a0bd453694ff14fa2a9c37e842115ae1a14aeb80572aa5007600e8aa70e2201a44fb807109ce293c5498cf706622304421804680e30074553806913ee28bc03d8071149d01ee03d801d0b9a0e2ca85886925b6223432082590dae5064046847280f728bc00e85cd00d227dc5538acf00e2293c1c5950b25b6270c74a86171bf20e240ee8f6280e31c443988cf705ee230452c8a92803b2b5c38e801d06060b5a00eca2f003a000403489f707122a9c56b871d111a293c1fd8ab90e22260c53c82f7259e23043988a93090e22c43df8ace803b2b5c38e888d149e2a9c388806913ee0bdc3d6816b02d20e2496788c10cf61cc44c3898b1526121c3818407091a16845f6876d0f924c7c00e8c03001e2eba034caa7072201a4517807115c21c4403d8a4f070e02740508ad7155e270c92b913a81430e1c5178741117e426489d89c305be09ec137409d80e22b8403d8a4f070e2a9c101821915ae127c536409382fe0e9203dc373154e01c45708069145e2ae420292eb149d01ce51d884680e301a4517839129fe079c52782f70e6a2b7c37e8689168a01c456b90830432558c18b957d0067492401680330dbe4f5c320959280e329b455389930e262a4a034c0690ba22b82034ca6d07c22a9c56b88e9149e0e1c1818391093e080c485832e80af0f542f4931526320be2023c36114d9008623387170eb21a244fb80c51b060e0c0f38a4e803f1c5c3ac86890212487c00dcf011aea06947fe401985ce0bc4066801b0032007c0c28001001e128a00dc01f000255749ee815b16b2242c00d8056803f00642a0806f0ec201a4000800f03ea01bc6cc80190a821d8448b86af0d421acc03482ed05ce0bbc000800f030e549c6538071003e01e40399281058205d403d80212a96059401a85531802126c1e783b307a6011c4a4870701d20c7406c862b14120d047cc40798226046c5848343129a4e9a039c66102f61ac42a984ae80e300642a0806f0ec2245c35086b30cc20004272871f005200840bd86b1095e5244584402180021c7c01482e725024b6c297825527da025200cc06f0ec2245c35980690cc20b9c1788001001e21fcb5780c9003221844a7802103261c7c014817b25024b6c1b7852e803301bc03487610aa6198403786b32d5e01a4007876110fe1a8417682e700024e3414b801913be09740ea809504c101be000807e80d300043ae807e80cf0d747604065948a27944bb8983142d0116384901c80771c0c54a40399ba6157c0344037870a0daa00ed2cf11861f6c33d82f72dca1eb2009d1b31df900460ab89c4800f001c7b8400b8a32142c300831f1c7e06846a740079ad20c7421e40019fd20004003833b047201941cf800d001e237c00580130022161419b871b065e0074089949108a221d4032839f0072003200ec007000208e42c28065073e003401b954b003a00bca3b88750073281c18e8e16806f0004007898880230194007839f0022001c19d800d11be002c0098f39000e0194007833b073e3b6c111800d00723a7401b831d2d0900e6003833f066e0e2c032800f00020cec1cf8edb04463cbc46f8393007200ec2928187008a35440c28f3b243a372c2018b0c80773cbc0068f3506da049c26a81e11b9500e60038065001e0cec1cf8edb04463cbc00685431e6a049c01bc0371b950046007839f001a019400380010676237c00580130726055406a819d007600e408f831d0022057c37682231d463e747cf811307160cdc19f806728c2150c02240678a4a149c0cc88770b7a32fa022ce8b0aa22d5426a851280230e7c06a8ec300ca0004003833b073e3e6c111907b001a0c7408f803902aa08e41c9800f1b324dfca3a874706a600441f78559029e1fc42c480f90f864174029820d027e0f5c50a403b80160194007839f001a001c19d88df0026011401d8e13006e41ea030c4d503c10116007839f00ca001c19d800b0462088c7518ddd1f3a3e7caae815b09b2024c0c181851f223e5c66d88ad056900ee005819d01aa0e7c46f803b1b72385c032815500020e4c1cf8d99008a06f42ac855d21ca3852022c7b30f6a1fd4a2e95411c1238647b582ed28f500ee005819d00ca0554007839f001a001c000833b11be004c11c815b00763b1c0c181851a0a40540338a8313da024c837403b800e00de0ad946f03c1004e39d873917962fec0aa80d5033a088c5cf8ca3022605eca4880a119262c5c0af803716ca55740c284d9193a31e42ae8a2c80170e44007839f000235345a1800b008a0194003833b1ab2088c0aa88df04720034009871b0b0a007468a8d9f1b2a00e418e91ba8027003c6a68b43008a088c0aa88df047236940cf8d1502b600ec657803700c203e4a8e82f300a6004c6d7868d07de36542e7807080c336946a688df1b3e01841ff918a8077003c5a1803b031e01442cc8916808b354401d8b5e803b13442288969005e552a005c065073e003c6a6815511be001c0008239001a097c175827d1aa232bc19d8d590446002c6ca90b91b4a004c68a831d209201cc9a684f706a9004e5a1955d09ae0782005c065073e0004003833b1ab2088c13e8caf001e3544176825f1a9a0554006800b1a2a0c7446f904907ee) (q (ReplayFast.packedGroup 6 0x79c52889c5072a1cdc2078a3112c22a520d3d66b15762b640d38a95158a079c528866d0b3a23e44e2865b048609dc53741a7958a2aec0f38a5114de010e4fc816d08ce010c54a4153a7723a1476192fb034e36920a2c153028909162d78e96843b08743b941ed83da1d3a11ec4bb1551087650c91a682ab1bf44ff41518ba6348410e402582aa052c0128151178a38ec38d8dc8847340fc6d381ad1d0d08a67fe8e65035a35d210ecd411c610836141866703f907463a6800c8293097c0bf81f91155039600c839104961ce40a4810b03a203fc10680e526562cec1888b550439089e20a86250cb626c422e89a281b325d494080d906261d3a06cc6652d5e4a041b881710e9d005e06c801683cf1a340f340d58d1a035200ec68d0039029e34680a68033006400b409f813e005a0fdc1fb002d051e3468146844758b400b421dad2e005a055c0ab002d083e89c8016813b027400b420d91d6005a104c68d0a11038634680e0840b2a9400b41ff8d1a57820fbc68d198d07d6393801683cb53c400b41e390f2005a0f0cd37002d077e688801683bb1f8c00b41d78fc2005a0ead465002d07468b48016839f217c00b407180e2005a0e6d185002d07263468cc0838f1a3469841c18d1a3b5a0dece35002d0686b328016833f5ad400b419dad32005a0cdd6f9002d063e9f78016830f0b4c00b416bae32005a0b4d64b002d05963ea801682c71a34595415fa15e005a0add679002d055e3cf8016829f588c00b41498ce6005a09ec68d217d04ae346861e824b182c00b41238c2a005a08ac6ad002d042e3418016820319fc00b40ff8cc6005a07ec661002d03ce32f801681e31a3434540ef88fa005a075c761002d03a623b801681cb1ae400b40e38d7a005a06dc3ab2a4e2bd206cc0190ec25b1a05fc4f5017d03562db841081a73e8c72781ad1ab502de1c980b681a313d410240c1870e0492039c25300e502dea7f82e480531c7c01440b1878a08aa055c0190601028621481148007000c6c8409d80320eba03dc537091d01ce015968880e319843de406f8a8e0c3a02fc1c50045013e0e28040808f07dc0e04033955e558c84182192afa1a1c019402380de0eba010c71105ee0d8a00ec6690e5a413c2274017808e2ae40388a4f02da013c53e8a9314764aa400b8381008e2ae442d89d307262b8200bcadf00e2293c00b838313ee29b40238ab9083a01c4527804f14fa2a4c51d81390df6457c947811f138636644b08a2e802f01c40278a7d008e00744c3898b00be005c03d87171ffa01cc0108a6d1982133c26581b7001e0adc1d180231fee3fe47d5822d02960fcc234407b80e2293c0238ab92aca2b82010c05f002e00840238ab900e2293c0b6804f1d5649cc9034073803a29b40388a4f008e2ae425c89870ea605244fb4021803a3ff426785d2802f017c0278a7d003a01cc0508017014e29b44b7807b004240c203dc01d009e29f40538a6d00f6027400e84cf0946132c02780a714da1c5c53e807b1e0e0614322831d21c228ba053c76305162bd200bc0a101d601cc02f8047157201c4527816d15be013c00e911f24124cac1589463002e47340168eb5172206442b380ef099a07fc33285e72b5e3ada050c0730749027600e8a6d09d2011c55c8071149e05b456f804f0a6a4fa442b88710d8217a46de8ad7085e2a4a03dc91b099e132c4278a1b0abe3c1a039c04f036e011c55c8071149e05b456f807314f9017e0238ab900e2293c0b68adf009e29f402f81b700e702dc549405f809e2b7c53e805f00e63fea02fc04f15be29f402f807389ea2a4a02fc04f00be1d8c0238ab900e2293c0b68eb3179e01cc0238ab900e2293c0b68eb3003a1c5c03d9713240e5c5408d81190116024eafc84e280f740e439b8071003a35fc58e81d714f21354487407394da01c452789f7243e2a6202fc071008e00740398ae10e2e1d4c02f4073808e013c39e8553208d01c60f38ae1009e29f40238ab900e221a40b38d131525013e536804f0ebe2b8456f8709008e2ae4b2a88bf224201cc52795fb152501ce027875f15c22b7c384804715721ccc03983e311861f6c185838b2a164b6c97589c3047e27dc33d8a6d2af210740629291165a221413684ec80e7013c3af8ae100e30e2497589f6809f007402788d715be011c55c801d149e161c5708709070e05b418c89f7025e01ca027c04f00d30e2c03f404f95be00742c38ae10e1228bc52782f7008e2ae40b687ad13ee0e440e292a114f2488433c8a6c808f007435d806900e2151402389f702f2013a023c01d0d7628bc038804715c229b433c8179149e01ec4b989c280f70e4416f809304dd01c600e80690a8a011caef4069ad560072027ca2f149e0bdc0238ae106ee2572023d657003b01a44fb804715c22a9c388801d0406013c1c58070809f2a9c0238ae100d227dc388801d0406013c43480719f5e293a027c06913ee011c5708aa70e220e240278a7d003a080c0b38071149e3ed455c848b00e746ac53640718392015e164971c809f011c570806913ee2a9c388804f15723ed452790ab0039013e55392ed154e145c0238ae100d227dc33d871115be5c1403988c4808f01a44fb839314da53fc553899303ce293c27282aa803b0074570839315be03945178719008e2ae41a2830b149e1b7c1c994ff14fa) (ReplayFast.packedGroup 6 0x308c7b88ecb0306001c21e86db045a044471d40a3a656028c148819481474cac05180170522248a02fc0f10526153402f821c81e303641498bbd291655741488192816b02d40fc40db89ca026c2ba80d98526008a06aca51152a29bcafd8aba81a7285c50895b5140d032e2448537123902b61ea83db21062a3a053c3d507b6420c56e4033872200ca052c2312219026610c8a3680b342c407b40398072016203ed14d149a0e1c25e92f114d101a607e815e806b595c48b8069093200d429185270dca1bcc36e873900fa1d341cd874d015a0d1a03ec15b08ce01a424c80350a46149c37286f30dba2ef42318739115a02b485a8a3902a501a601a815b08c610942a0926900d205fc9b1844d088a003c48b8467249254140be878b177a233c3a4874d11e20354b1b9191147201f434880d31f5a39440888de280fb40647f68e8302223842034c02324d205dc0b9854108c64d9c01a815b177a079c39c87490e9a01a43ef92e901e20a243a781ff122e119c0b08c6914ce17e400840798e9a017a034c0350e9a49a42a0815b177a118c48b842700bf48241d24035ad42118c37295590a82245c184817f26c61d641d08750802f21a402f838b002e071496d830b24b63ed411a8035029a155a01ad25f0439005e0b88fb50716005c11a806900b6006403c817d037e060401a82930aa23ff489a8e011f6e525c7ec4079846a017c1c592db1f6a154c112821c80bf044c02f815d0f1600d60be817f001e0e2c0e28fb512ea070c96d8181250200d403e865307164a04185925b11d2542c00b93750d3e014c28a898d04224f6c545826701324e247108a3080bf044c1c5830b2a164bac94092db01e21c7c12a80d8802f0e0403c8017046a029402f89270439017e96d825b0ca621a41c092810616542c03c92eb022603c438f805f0762036202fc38125024b6c12d8869022600d41d992db014a017c1c0928104b621a408980352a1601e400b92eb046a0ed406586d701b6029c26e8126819721a4a85807925d60e0406580f1824e036e00c83a4814b21a4975921e80f3005c02f8869030206fc7da88e92a164bac9e8830b07024a040078079014a4e2411c40a5870204141858869037e263411a801700b6017c94092db04b605c401a8181038605fc007923f25d201f40528053033e4352052c653012208dc0ef946707664a2c26e407982fa05fc0a488ab115e261448c405f9f6a03c400bc1c5002e01e402f92eb07020424052867d1f420874a859281024e0c2c38f80d8814b0e0402f810925d6029406d838100be0874975800881b7162c2b7838100be0424089948b099216a4383928102ea1d3a052c38101b5005e1c0801680f307141c08079061655ea03cc38100fe03aca8592eb074a07040e3856f00be08447208869014a01e407c88e92b42164a06cc9e10749017e1c0805f0286032c2b7857901b21c1a0a6c71f068d050e02f856f052e08d42ab4127a5d2071c1d240f1846a154a076c3872d9646ac45f86d325a1032e1c583bc816303ac00c96ba813707149de809b01d6008a04dc09b0196137c01580ed2a4208741c08ecb02f214fc8ab846301e216541e1875f13ae000405884091ee235a41168127087a060c5be826b028605341418f412dea02d20a6c0df23461c941134143865a1d6c0ec81ef01be08844dd40f18196137c01580ed2a42026c1d440ed8a7e164c2cb80cb09be00bc015809b0ab2033c10e800101d602c420480ed116e0e647ab8f59025503b66b486911e461b6c18a959f000d032e29f80f109be00ac06580ed1f02164a078c09b0722087204dc5592aba03c41c0853f09be4894015802f02865664047808d010e0cfc19d85930b2a0f9406584630ebe074c1c780eb000236640cc96a12b6e10e421f86dd013617a42f285c3041209841008a87126a0534126409b8136468c1138010813737a404d41d3872203c204dcfb11e02405c7e9809b201103c6aae84df005e050cacc84df0056021c065853f244a023c1f285950b260234a7f87390ab203ac6cc96a1084a1b7437281db0512354c0e9821701e204ac550842d0b4e3c942e481c704c225b41b380df04c61b6c4cd86031b16069450f4263877646fc4d342619bd62a1c7f9425daa4e087212ccac515622a7c4f383c70529092e53780c513f108ae058818104550866b358259034e010c48b83b904960864853846714ea1f1c547424b8d0a069c125425994c6010c53b81a7153a48dc55b837514c6010c53b81a7153a48dc55b86850497153c03641a7acd6069c02189170432119c853824b13ba4a1c414912121320d2a125c9170086079c8e5841d214e19c40b68395251e26cc32d8243049622448908681110d092e32d90a70ce25b842f98215151d086648b816d14b61bec24485370272146c42b885d10764554258811f1b32281c4b082f713624af494789d4834f29dc0218a630b0e04e455884670726069c10c8ab71672196c94789b684330864aa68f08834f298c558846713ca0e0c06281a7255640b20d3d273127203346be40438496069c3428abb03ce294453782591cfa2b14947804284b32aec537841d03ce29440b68aa9091612cc42c882d04b21d7ca7f8381258627e412381b910aa1a3c943425994de069c38a8abb03ce2944562854f24ee010a125cabb034e037c7398ac501be)))) (q (q (ReplayFast.packedGroup 6 0x3b1c0be923c80cf0a8c02c90b100b6063405e8189017241f407c806701b101f606e810280bb03ec2a0805300b6072402e8861077241ea02ec54100a603c40fb842502fe103422786650e0e070c09e80a102ee1ce400f85270d6d014e48b805308ce03ec02e854101e205fc49b844514de299c1df8ad100d9017607d80530146016c007910b037e245c2338a6f00ba553c21a405d831a06040c5954f1a0a3b1c70b907b02720512029c05b00a603c401193670a82016c0df81c3001e54140bf812901f2367c49b844519fa025c500826b1f2e26ec6d09071045e17e4b6c828f01bd014e051906e807f1ce40e2809b0a7e02f4334801d2b6e58ac04493dd043d00be0e280170a8602f4adb8195021a4f74aea808f010e008c08492290af2029a00ec0550a6a02f4a858113005e024404682e9007e424c7a081f304a2014c09a8199032e05ec02e83a1003a059202ec0bd0a6a00bc046809100aa542c174803f03e608cc02981350332065c8498167036e380c11d86691e82113c9f285e3047e4a3c48c898d026e0bd402e807500fa0e0c049407d8daa06ba02ed1a919a601f2029c669017a3d04752844e805f02f429a805d005e020c0298199021a0652029c669017a070c00780531e820f442274083837e0462017c05d005e02f402a8535010607f4007803f023304b40cc405d817a14d402e800f033200640898055026a023c15181098cd202f40844113a51e19a405e80550a6a0714adb819527ba0434aea808f011a008c02e800104ba15e4084c42318fe5abc0f6405d8cd202f402a85351e8201742618082814f02f45e7821d0002017202ac535043614d405e8669127e029c0998131007e015441f81f100a6073c0e180fb80b6008a053c669017a56e40cc81bf0386003c02995ef1e823cc2002c005014d03e6002814680b7001402d40f7800a0a12035c00500d503c600295de81cf001414d40e1800a21fa06dc0051a7d033600291a2816f00148e440b3800a2b52054c0050aa1028e00285528133001454b4095800a2b8a049c00513f5022e0028aaa80eb0014529406f800a2b72036c00514e1018600289c680bf001455e4051800a28ca021c7390dba1b9424887b6806b006407e810b07220c0c6cc8b69121601cc1d282d9031204c40c581cf107d00c60a78a4c805b11fc00fc0050aa9006e1358080802b04940de924903c90016002815a8013023c046812a800b002400683930ebe245c00d874b000a1d7c00f80150012017c9e48151005a150452b402d82c20a8c974401b800a0054004801a800b00b400280e7240d0016016875f003e079c90f92072a6e022c04380312e2a2f3cb89811b0232001438b8092800b1d7c00a80090a9e0012018c015001200d4b368ff91df604840d18e60805b00540048109005a152c99589331a4900b600a81090ebe002439b932b0a9e34940308190803f2ef400a8009005a0e4c00f402d80da1d7c9398bbd002a0024267874d1a4a481c0a84015801200c40e880090062070c0df81c503ce01b43a58749005a01445de854f006a010c37080e100b2103421285410142540448b8015055201bc72f8ff71ffe08f2037c1c5122e003c1c186a7016602a479940439ade3fe46f681ab25d23ab2016c031005a152c0e28042805b52b4015802d038600c40368749037e071416e854f06f61bcc1a3406d80120032018c009006200243f3800f037e071439b806f0e32572c03680510f6e474c6c48095005e024485885d91bf901461b4805080df0024114950500e9002600485d104920022028d4ff0087010c48b4009801201bc0284089819a033c87c925f01f60224015842b041901be03788d880a30024028805f03ce59ac523928f04b1017e0f38051043228f40f38a41148a07a404c405180a2010e0f380990086069c51e90a7148901462c389168013079c00480510b0e26e2028c00903ce017c02840798486091c4d1405f8012079c008851703ce026485381a703ce28f2028d65712ed002606d81e70796017c00884f1001204dc386955d00a225dc05b9141014621040b381132242518429a940280a355742ac8bbd0a8200d40c9819907264ba499582a300a23bfc0d28f208013079c5de800913721d7c0e294ff242a0e548fe96508013079c008839303ce0f2c5de800923be40f40d681a31b4a3cbc96192fa80132ef406d8c89048a01e4ae5800881b7079c1e581c5137203dc00884f10e1a036c4ff89af02aa0e8400781b7177a1cdc38c80f1239625dc24580f9026e557437b91410dbe02544218835115e219c4548a0b0ad21a4417c40f9935e25341a383430b4a0bd418693db0df212d45258665018e172a07bc1c3038a0e4c05b92c3119e10942a095030792058a06dc1e7079607144dc801109e20e840078bbd0e32036c4d5821901e310942a09503068e0d0c37993db212a05fc25a40db8e32079c00883a1038a26e41e58379043210942a09503129a0d1c1a186f3061a4f6c2a0852d023a26c49ea8481137503664dc89770a6e4e2451e83791421028e3af8bbd0e6e0e4c084874b0736028c1dc8c892aba0644a118433054e0e92051c3b91785017e0f3966b137100567fd8e63035a35c2003cbbd01b6036400385750aa1001e14980d900be036c5de80f1000213a4051805b052216440038199002a1112003c5591ad2) (ReplayFast.packedGroup 6 0x1c9de85410016109493786bb012a04e438f80fd2b2a05cc39c800103aa0664559802327ba138c0388013076610dc066400b8002003c0089269000e4ef400c926f00ea1aec02882f7084a150407e95950e6a059c04a86fb015e02f405d818302fe0184066824324da200c40087d10fda4044059800b002a07649ed8325034201bc1d292c10722128407b8d72802b00040c1891701fa171c21c80388017000438f81e3024604fc05a800a800f000400780112d4249a400f8007044605fc04e40118002003c24880e70116125c24c86e5090a1b7404a854100da00440378b7b07b619dc29e85e90166067400a802b03ba033c07b8d8f0156139200ac0010a8211fc0638223003d004600080fd0202045c10b80150835003e000805f091202dc00c801700ea025437d8009122e04e429b806d2c761074429885722be118c08f8d9900a201ac17b8169258201ba004c0010161001e00080ea800b28dc503913b1361000e28b9317091229d2000c003000202540038017251e0e44004800f00ea014417b80cd00c2090c0368011277a017c04c8005255d0046036808b006601bc91b8098801f014400b928f00c2150c03a80b3007a0c1c9de816700da022c8b183e900dd00262a18d9900122d62002c80510b6200442195fb00be4ef4045800506bd001e00181c5000e003ca858543008200ba007c001000e017c0498061002e196c0008075037201b2003c0010126000c29f80f7052e01d41c1800700c254443eb90992756018c02840078052026a000c003002e00045288387000e5c8c00788bf13f2448484c80111576026c1258029a2664d9c00e85792c6900460b688b90a1e0154518400fa51e001e00b800114a2017400180df000e2aecab280111b322d641c880099216050486940078002271400b8a510cde000c4b980631461000602e8003038a1564384800700120e1c94d88c3118222fc3ed88712132015c2f486050c0617cc00793bd005200fc46a88d1135601dc4d886fd05ee01e44d180372522059c168819503261434a11955d000100fe9478029000600fc007c0570bf2001c02e80030096003c023404b80ae17cc0048387253623143d588bf21324484003800300fa55940b6804b009e26ac479837f1456202455789cd257a04bc17e82ff02de1482027c387253605b445f90990e12071417b92010106013a025c04b009206d203ec0570be600241c3929b117e42640038003136e285c55b8aaf13ca0e5c287400182ce17a40e28d1d094618842ba80010af2272434883a680af00241c3929b117e42644618881000e000c014805700fa45fc5908a0f02b2021c50b8a77128e252c1a784f7072e48042878627127641ccb6d40878052000c004838700ae01f494d88bf21324484384816d01a605b41c39201010718d400e829880fb026c0e292710045015e0148009070e4a6c4608871000e000c0e289ab05ee013c4db93bd136a428c4d9404f870e4a6c45f90991186220433792bd1146268c11f86270722454455689c0805300241c3929b000e017400180290606043c023c141137500a60018047001f005c02e804f00050026003801700ba000c0e289af227a23044388009147a003c8518a41277a0102007c5e90bf244fc52540098006005c003805d02aa07144d78009227a230443888c311021f6c48289010e1219bc2ac802900020e444e780570bd2181403e8129001e189c34b84630692408476e85751dc501f630186050bd226bc0148391139e05544ff913d118a1eac4608871120a240438481c50ab20b44348850d059e06a41be880b0ef601f41a8895e80fb2404a9f81b300cf031451b4057935e071400480290722273c000815513fe44f446188810fb6240438485591642283c1a7835100ae019c49796da80cf1894347845d146d015e33791090c46189c02b402982aa27fc89e88c311021f6c48087090cde1564b8e82c905be273c01491091642283c3118627069e0d4402bc3ff053a4a440f54029859244f44608871118622043ed890512021c2433781c50ab2181400786270d2e0d247878f130aea3c2c3928eec801f4a4451b40098702423c8d44007802e000c32d800707020e1c1c48413227a230c44080571275001e32d8709002e017433780032536230c46088bf110221c484c800f0df6001c03391092db60c145078c83214608b416a83ff09d200a49d58008805323dc4798ce4801307142ac8901120a273c520899b07223c441c682150052002409a4067800e005c2f985e900ce104c3d789cd26b628aa033d29b11861f6c9728a370f5e281a003c00f0df64a6c4608871118622043ed87d10cb61c243378003038a15640338275059a320c4458697053e17a4302820308c60d246cc890b00023b745d38ee301ea001a033c05d0006196c18186cd00ce05044f740678cb60c0c366929b118622040e2839107c22ab40a08aca801f4a6c46188810cb6097c00b8003038a019c00789dd07c20e441d288a1151d019e94d88c30fb64b9452d405d8a86000a02dcabb142e3a4c4db4059818227942878a1680a736640c58022807b0144059806100be05b4183400f952a026451e8a110f5e26ca001c05300ba028c07d801700b607dc2069053007a003c09482a300b241fc11781c3027a418400181c920f60fbc7fa815900ce341406e807d163e)) (q (ReplayFast.packedGroup 6 0x1140078017122e00645228a41120224140018537117a01ec0e58027116635da00cc015001a00440058007008a003c48b82f7054a2a742438f47083e2adc454923326b500461c88011001615040164015801a4a3c00580070e62005c54a8a5115520b8c4e28487004100368bf803b1461001600080ff04be003c002800b09ca006400680bd02d64a3c08a80ef0152094470380c91f8633fc0408da28027002c1dc8001002a002c00980a9000a0e842728019202e3fac7e18e811ba208b4088817d1c1d0056000800b002602a40df84e5003225a497493dd001e3afc80b8feb1f86280c70740138016007c00283a1037e08acb50804329f5004600080190426094c107400f8772002e000871f002e003c00d8007003a002c51e8a5b070e39b440789b3117e039484c89dd273e143a005c001003a006c0038709122e004c8bf871f002e002c0078491003213d40088a371202203c49888c1117e231407e85e910e21eac934801512be5a3c0b3820b004a46a401189ce804b00042a09269084a56542f4801702160e440398b4d066643f41bd8a4b079e171a011c0010e6212e43d480c5030e06ec0da8a4d11ca167408382fb113d004648b801b09ea00740038709001e12441c392f1117e426400a800105ee001c1c3801124d10076000801b000e1c2448b801322fe005c005800f092212e400c89ff140e23cc50888f7070e12f433c84f512a222fc462872b24d200542f490990f56082c0b389ab221a28940d781b105fe052c06188e4803700040098a310e3e005c0078491000e29445378387097a19e445f89732132271407289f924fa143a009c6bb001d002e003800f1f6a245c00584fb00261bf4384800f092249a40b38015003619e44078465126222fc46285ff0bea0fdc84c87710ad220bc000845b08be18d40d280c52402292c01889ce803726c47498a36802b245c9b3801d251e118cb5f82c680170004009800f092229441c3800b117e426489d89c524d205ac0b3823f2401004e000800f0d7628c4384891709f645fc24a96550cf224c423288c30bfe17d41fb882d08be03145118a2b029e2732007c9170026001c384800f0036008c1c38743118a1dc400a84fb0ac610044a88a76802b005400980070046006c00780250e120e1c3a188c1107600a4462877110e2230c43e802b14ee245c27a919b112e02942b2402b91b623bc9cb83e112890096009800f0036001c3848023070e1d0c460883b005200940268049114d00a60428a76804b001c33d801500261c2448b8023070e1d0c46088710036003c53b919b112e02949ca40158002004c0038709122e008c1c38743118a1dc445f9099118221c446187db0036003c00b83150dfa3a4c00a8947129603fc53b84f523365a3c44b85650ac607d411881bb0802279402c918f0cf65b92011c01b002e291200dc00f000e004c060801b002e245c4ff80d11479006e0078007122e030400980170036273c33d80228037003c00389170182005c009801b149a19d4011c0bf1479006e00083910216006412b400f8026001c384800f122e007429b8017271228f4121816d01da296a007c01d0002006c00980070e12245c38f8017000a285c4a3894b148a26dc1c3824314ee002c4a888c3118217a43ed8871112e028c53180350462279494881870596003c12785f507420094a3a401b800e005c18a801d002b016c5224013922e005c0038abb14a20e1c00a400d800200640b580bd03c237ec4814005802e04140028013000e245c4e98015107a45fc006801b147a284474980c1003a26ca00dc0070e12245c244853709ea0a9444c84b1063a27fa002c0010026001400c8007122e291455d8a77070e016c4a885e901c6063c05191fd14c6450c4f24013800200640028007122e23a40118013039a366418c817d031246a400d8abb14ee279437d84f50cf604a4006872b1d8625c4680401b800e23a448b83192352008c0db801501a2277451e836514b500560038a5122a62a52009c005000e245c0df839d0a2a01fc1c08013157629dc4a880a321b9004e03f8381000e274c42d8d990606014c0be90a511d2001406d921701a9003e0038ab714d6032c547400580260014212800e800b004c48b800509ca2854518801f23f1004e9c6802302ee52b40bf8001002600640028007122e1aec5188a11002a254427a8129001a3404117801b1b49004e0008019039a0a34011400f800200645ac8d99013e0c0c4b48023063210ec0fd89d8800b000400c800f04be3ed400a8013072204a400588c3118222fc43987db105a21c484c93ab14a2273c12082cb005229348928a4b000203cc003867b0e12240448b8315000a03141508541084a03c410395951b52059c51e87a92d1e25442af947308bd00a600093ab0202055c52592d70bd2066a009c013002a3ed48238029003e487c9c64029800e5afc4b98d8700ce273a009c00100320eb4009401580023ed4003801907020eb48d480138002042c00c80f100d2066ca9b80ef0579003e00780071f6a3cb400588bf213200047da89af05ee001c79680f10023059c01b9201047e075a007c00102c9002e00392f1225229ba003c0990002003c07e8541084a0044937926900ea059c0369595000e1aec028800b040a03a400981b7073a1ffc5a6809280270004007801124d2) (q (ReplayFast.packedGroup 2 0x140328003002a035c00882f714a100560038a3d13ba16044d940118016011400b8917054a14dc4e7867b017d000e0058007008a005c00189168003002c0038045002e245c0088001142e000e51889ff054a2842000c011000e003c005800114ee29d452d8679015a04ea000c001002a0034008800b000e) (ReplayFast.packedGroup 1 0x900161394009800f00023664070955d030a211466640018002002c009854101c10006000800d0016001c0228017122e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34007 : (runProg 6 (evenMask 217) (s34007,get4 s34007 0) p34007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h91 h92 h94 h96 h102 h103 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34007 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R (R Z7740 u64 64) u94 94),(R u1 Z4 1)⟩,⟨Z916,(R Z5367 u103 103),Z916,Z916⟩,⟨(R u4 Z1837 4),(R Z6454 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,(R Z7142 u47 47),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z165 68),Z3799,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R Z5773 u106 106),Z1118,Z1118⟩,⟨Z2076,(R Z6664 u47 47),Z2076,Z2076⟩,⟨(R u117 Z2834 117),(R Z7284 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4413 u62 62) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1256 u27 27),Z5998,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2266,(R Z6877 u64 64),Z2266,Z2266⟩,⟨(R u57 Z2955 57),(R (R Z7450 u47 47) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4702 u62 62) u126 126),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1553,(R Z6230 u64 64),Z1553,Z1553⟩,⟨Z2492,Z7005,Z2492,Z2492⟩,⟨Z3359,(R Z7586 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3644,(R (R Z7766 u47 47) u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5405 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),(R Z6518 u92 92),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2718 u124 124),(R Z7178 u94 94),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3837,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,(R (R Z5805 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2143,(R (R Z6706 u47 47) u64 64),Z2143,Z2143⟩,⟨Z2894,(R Z7329 u47 47),Z2894,Z2894⟩⟩,⟨⟨Z450,(R Z4563 u106 106),Z450,Z450⟩,⟨Z1305,Z6046,Z1305,Z1305⟩,⟨(R Z2321 u47 47),(R Z6907 u94 94),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3061,Z7474,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z710 15),Z5057,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1642 96),Z6294,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7027,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3425,(R (R Z7633 u92 92) u94 94),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3718,Z7792,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5557 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1967 102),(R (R Z6557 u47 47) u94 94),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 Z2741 117),(R Z7205 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3883,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1178,(R (R Z5845 u62 62) u126 126),Z1178,Z1178⟩,⟨(R Z2212 u47 47),Z6781,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2914 57),Z7390,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4623,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1387 91),(R Z6098 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z6936 u94 94),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R Z3233 u64 64),(R Z7502 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5185 u62 62) u126 126),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1720,Z6336,Z1720,Z1720⟩,⟨Z2606,Z7073,Z2606,Z2606⟩,⟨Z3496,(R Z7677 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3749,(R (R Z7831 u47 47) u64 64),(R u4 Z147 4)⟩,⟨Z1077,(R Z5728 u103 103),Z1077,Z1077⟩,⟨(R Z2003 u47 47),Z6606,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7251 u94 94),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4244 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,(R (R Z5871 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2238,(R Z6826 u47 47),Z2238,Z2238⟩,⟨(R u121 Z2935 121),Z7428,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4675,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1459,Z6162,Z1459,Z1459⟩,⟨Z2472,(R Z6981 u64 64),Z2472,Z2472⟩,⟨(R u96 Z3310 96),(R Z7536 u47 47),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z887,(R (R Z5283 u62 62) u126 126),Z887,Z887⟩,⟨Z1799,(R Z6390 u47 47),Z1799,Z1799⟩,⟨Z2661,(R Z7108 u94 94),Z2661,Z2661⟩,⟨Z3546,(R Z7708 u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3598,(R (R Z7751 u47 47) u94 94),(R u1 Z11 1)⟩,⟨(R Z938 u27 27),(R Z5373 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),Z6470,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2691,(R Z7151 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z169 68),Z3806,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1126 u94 94),(R (R (R Z5777 u62 62) u106 106) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6678 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2847 117),(R Z7289 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4419,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),Z6012,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2275,Z6884,Z2275,Z2275⟩,⟨(R u57 Z3000 57),Z7455,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4714 u62 62) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u15 Z1573 15),Z6246,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2496,Z7009,Z2496,Z2496⟩,⟨Z3378,(R (R Z7596 u64 64) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7779 u47 47),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z5409 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R (R Z6532 u64 64) u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),(R Z7187 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3858,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1160,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1160,Z1160⟩,⟨Z2151,Z6719,Z2151,Z2151⟩,⟨Z2900,(R (R Z7352 u64 64) u92 92),Z2900,Z2900⟩⟩,⟨⟨Z464,(R (R (R Z4581 u62 62) u106 106) u126 126),Z464,Z464⟩,⟨Z1334,(R Z6061 u94 94),Z1334,Z1334⟩,⟨Z2336,Z6913,Z2336,Z2336⟩,⟨(R Z3074 u64 64),Z7479,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z5083,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z6306 u92 92),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7033 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,(R (R Z7642 u64 64) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3725,(R Z7796 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1039 53),Z5573,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u102 Z1972 102),(R Z6562 u94 94),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u117 Z2745 117),Z7220,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4127,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1182,(R Z5854 u124 124),Z1182,Z1182⟩,⟨Z2219,Z6788,Z2219,Z2219⟩,⟨(R u57 Z2920 57),(R Z7397 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4642 u62 62) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u91 Z1391 91) u92 92),Z6110,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2433,Z6942,Z2433,Z2433⟩,⟨Z3243,Z7510,Z3243,Z3243⟩⟩,⟨⟨(R u1 Z819 1),(R Z5198 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1736,(R Z6346 u64 64),Z1736,Z1736⟩,⟨Z2610,(R Z7079 u47 47),Z2610,Z2610⟩,⟨Z3505,(R (R Z7686 u47 47) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3762,(R Z7837 u47 47),(R u4 Z151 4)⟩,⟨Z1088,(R (R Z5744 u103 103) u124 124),Z1088,Z1088⟩,⟨Z2039,(R Z6626 u64 64),Z2039,Z2039⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7259,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4252,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1219 96),Z5958,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2242,(R (R Z6838 u64 64) u92 92),Z2242,Z2242⟩,⟨(R u121 Z2939 121),(R Z7433 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4680,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1472,Z6174,Z1472,Z1472⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6989 u47 47) u92 92),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3321,(R Z7551 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z894,Z5298,Z894,Z894⟩,⟨Z1815,(R Z6406 u92 92),Z1815,Z1815⟩,⟨Z2666,(R Z7119 u92 92),Z2666,Z2666⟩,⟨Z3553,(R Z7723 u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R (R Z7756 u47 47) u94 94),(R u1 Z15 1)⟩,⟨(R u91 Z952 91),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),Z6486,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z7165,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z173 68),Z3827,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,(R (R Z5783 u106 106) u124 124),Z1132,Z1132⟩,⟨(R u121 Z2121 121),(R Z6686 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z7295,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4544 u103 103) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z6020 u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6898 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3011 57),Z7459,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z4722 u62 62) u124 124) u126 126),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6260,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2500,(R Z7019 u47 47),Z2500,Z2500⟩,⟨Z3412,(R Z7617 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R Z7784 u47 47),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1955 102),(R Z6541 u94 94),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u53 Z2731 53),(R Z7192 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3862,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1165,(R (R Z5821 u62 62) u126 126),Z1165,Z1165⟩,⟨Z2159,Z6733,Z2159,Z2159⟩,⟨Z2904,(R (R Z7361 u64 64) u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z472 78),(R Z4588 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1338 u92 92),Z6070,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2346,Z6920,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7483 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R (R Z5146 u62 62) u103 103) u126 126),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u1 Z1663 1),Z6314,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z7043 u94 94),Z2582,Z2582⟩,⟨Z3470,(R (R Z7649 u47 47) u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3732,Z7810,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1976 102),(R (R Z6568 u64 64) u94 94),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u117 Z2750 117),Z7233,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z334,(R (R Z4181 u62 62) u126 126),Z334,Z334⟩,⟨Z1192,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1192,Z1192⟩,⟨Z2224,Z6797,Z2224,Z2224⟩,⟨(R u57 Z2927 57),(R Z7408 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4652,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1410,(R Z6129 u94 94),Z1410,Z1410⟩,⟨(R Z2450 u79 79),Z6952,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3258,(R Z7518 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z845 65),(R Z5262 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),(R Z6358 u92 92),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2634,Z7087,Z2634,Z2634⟩,⟨Z3531,(R (R Z7693 u92 92) u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,(R Z7842 u64 64),(R u4 Z156 4)⟩,⟨Z1093,(R (R (R Z5752 u62 62) u103 103) u126 126),Z1093,Z1093⟩,⟨(R Z2053 u38 38),(R Z6642 u47 47),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2809 53),(R Z7264 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4303 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),Z5972,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2248,(R (R Z6847 u64 64) u94 94),Z2248,Z2248⟩,⟨(R u121 Z2943 121),(R Z7439 u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4686 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1496 u94 94),(R Z6194 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2484,(R Z6996 u94 94),Z2484,Z2484⟩,⟨Z3337,(R Z7563 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z901,Z5303,Z901,Z901⟩,⟨(R u4 Z1822 4),Z6422,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2670,(R Z7124 u92 92),Z2670,Z2670⟩,⟨Z3581,(R (R Z7729 u64 64) u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z7761 u94 94),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),Z5398,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1865,(R Z6502 u92 92),Z1865,Z1865⟩,⟨(R Z2714 u124 124),(R Z7172 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3831,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,Z5789,Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z6694,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2884 u64 64),Z7302,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1291,Z6030,Z1291,Z1291⟩,⟨(R Z2316 u47 47),Z6902,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7465 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4729 u62 62) u126 126),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1594,Z6278,Z1594,Z1594⟩,⟨Z2506,Z7023,Z2506,Z2506⟩,⟨Z3418,(R Z7624 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3707,(R Z7788 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5542 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1963 102),(R Z6549 u94 94),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2737 117),Z7198,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3875,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1172,(R (R Z5833 u62 62) u126 126),Z1172,Z1172⟩,⟨Z2189,(R Z6763 u64 64),Z2189,Z2189⟩,⟨Z2908,(R Z7369 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4613 u62 62) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1381 91),Z6086,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2370 u14 14) u38 38),(R Z6929 u47 47),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7487 u47 47) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5176 u62 62) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1700 65),Z6329,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,(R Z7067 u64 64),Z2599,Z2599⟩,⟨Z3489,(R Z7659 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3738,(R Z7824 u47 47),(R u4 Z143 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1996,Z6582,Z1996,Z1996⟩,⟨(R u53 Z2754 53),(R Z7243 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4212 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1205,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1205,Z1205⟩,⟨Z2233,(R Z6815 u47 47),Z2233,Z2233⟩,⟨(R u121 Z2931 121),(R Z7420 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4667 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),Z6146,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R Z6970 u64 64),Z2454,Z2454⟩,⟨Z3263,(R Z7526 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z864,(R Z5268 u106 106),Z864,Z864⟩,⟨Z1776,Z6374,Z1776,Z1776⟩,⟨Z2646,(R Z7094 u64 64),Z2646,Z2646⟩,⟨Z3539,(R (R Z7702 u47 47) u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,(R Z7846 u47 47),(R u68 Z161 68)⟩,⟨Z1103,(R Z5768 u106 106),Z1103,Z1103⟩,⟨(R u102 Z2070 102),(R Z6652 u64 64),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2820 53),(R Z7277 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4308 u62 62) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),(R Z5986 u92 92),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,Z6861,Z2258,Z2258⟩,⟨(R u57 Z2948 57),(R Z7444 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4696,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1505,Z6218,Z1505,Z1505⟩,⟨Z2488,(R (R Z7000 u64 64) u94 94),Z2488,Z2488⟩,⟨Z3352,(R Z7575 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z911,(R (R (R Z5310 u62 62) u124 124) u126 126),Z911,Z911⟩,⟨(R u4 Z1831 4),Z6442,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2677,(R Z7131 u94 94),Z2677,Z2677⟩,⟨Z3586,(R Z7735 u94 94),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,(R Z7743 u94 94),(R u1 Z8 1)⟩,⟨Z917,(R Z5368 u103 103),Z917,Z917⟩,⟨(R u4 Z1838 4),Z6457,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,Z7143,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z166 68),Z3800,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1123 u94 94),(R Z5774 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2081 u103 103),Z6666,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2836 117),Z7285,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4414 u62 62) u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6002,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2267,(R Z6878 u47 47),Z2267,Z2267⟩,⟨(R u57 Z2956 57),(R Z7451 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4703 u62 62) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u15 Z1567 15),(R Z6232 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2493,(R Z7006 u47 47),Z2493,Z2493⟩,⟨Z3373,(R (R Z7587 u64 64) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,(R (R (R Z7767 u47 47) u64 64) u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R Z5406 u62 62) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z6524 u47 47) u92 92),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2721 53),Z7179,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1156,(R Z5808 u124 124),Z1156,Z1156⟩,⟨Z2145,(R (R Z6708 u47 47) u64 64),Z2145,Z2145⟩,⟨Z2895,(R Z7331 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z456,(R Z4564 u106 106),Z456,Z456⟩,⟨Z1310,Z6050,Z1310,Z1310⟩,⟨Z2322,Z6908,Z2322,Z2322⟩,⟨Z3068,(R Z7476 u47 47),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5071 u62 62) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1652 96),Z6298,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7028 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R Z7634 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,(R Z7793 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z5562,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1968 102),(R (R Z6558 u47 47) u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2742 117),(R Z7212 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3884,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1179,(R (R Z5848 u62 62) u126 126),Z1179,Z1179⟩,⟨Z2213,Z6785,Z2213,Z2213⟩,⟨(R u57 Z2916 57),(R Z7391 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4624,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z6100 u64 64),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6937,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7503,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5188 u62 62) u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1726,(R Z6338 u47 47),Z1726,Z1726⟩,⟨Z2607,Z7074,Z2607,Z2607⟩,⟨Z3498,(R Z7679 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3756,(R Z7834 u47 47),(R u4 Z148 4)⟩,⟨Z1079,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1079,Z1079⟩,⟨Z2030,Z6610,Z2030,Z2030⟩,⟨(R u117 Z2783 117),(R Z7252 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4246 u62 62) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2239,(R Z6828 u64 64),Z2239,Z2239⟩,⟨(R u121 Z2936 121),Z7429,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4676,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,(R Z6166 u64 64),Z1469,Z1469⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6982 u92 92) u94 94),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7537,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z888,Z5288,Z888,Z888⟩,⟨Z1805,Z6394,Z1805,Z1805⟩,⟨Z2662,Z7113,Z2662,Z2662⟩,⟨Z3547,(R (R Z7715 u47 47) u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R (R Z7753 u64 64) u94 94),(R u1 Z12 1)⟩,⟨Z940,(R Z5375 u106 106),Z940,Z940⟩,⟨(R u68 Z1854 68),Z6474,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,(R Z7155 u47 47),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z170 68),Z3809,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1127 u94 94),(R Z5779 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),(R Z6680 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2857 u103 103),(R Z7290 u47 47),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4528 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6014,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6891 u94 94),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),Z7456,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4715 u62 62) u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6250 u92 92),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2497,Z7014,Z2497,Z2497⟩,⟨Z3380,(R Z7602 u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R Z7781 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R (R Z5410 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z6533 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2727 53),Z7189,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3859,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1161,(R (R Z5816 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2154,Z6725,Z2154,Z2154⟩,⟨Z2901,(R Z7353 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4582 u62 62) u106 106) u126 126),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z6062 u94 94),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2342,(R Z6914 u47 47),Z2342,Z2342⟩,⟨(R Z3075 u64 64),(R Z7480 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5086 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6309 u94 94),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2560,(R Z7034 u47 47),Z2560,Z2560⟩,⟨Z3465,(R Z7643 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3726,Z7797,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5575 u62 62) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1973 102),(R (R Z6565 u64 64) u94 94),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2747 117),(R Z7224 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4167,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1185,(R (R Z5855 u62 62) u126 126),Z1185,Z1185⟩,⟨Z2220,(R Z6790 u47 47),Z2220,Z2220⟩,⟨(R u57 Z2921 57),(R Z7400 u92 92),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4643 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u91 Z1392 91) u92 92),Z6114,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2439,(R Z6943 u47 47),Z2439,Z2439⟩,⟨Z3245,(R Z7511 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u1 Z825 1),Z5203,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1737 u38 38),(R Z6348 u64 64),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2611,(R Z7081 u64 64),Z2611,Z2611⟩,⟨Z3506,(R Z7687 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,Z7838,(R u4 Z152 4)⟩,⟨Z1090,(R (R (R Z5745 u62 62) u103 103) u126 126),Z1090,Z1090⟩,⟨Z2040,Z6630,Z2040,Z2040⟩,⟨Z2806,Z7260,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),(R Z4275 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),Z5962,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2243,(R Z6839 u94 94),Z2243,Z2243⟩,⟨(R u121 Z2940 121),(R (R Z7434 u92 92) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4682 u124 124),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1473,Z6178,Z1473,Z1473⟩,⟨Z2481,(R (R Z6991 u64 64) u92 92),Z2481,Z2481⟩,⟨Z3323,Z7552,Z3323,Z3323⟩⟩,⟨⟨Z895,Z5299,Z895,Z895⟩,⟨(R Z1816 u103 103),(R Z6409 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2667,(R Z7120 u92 92),Z2667,Z2667⟩,⟨Z3563,(R (R Z7724 u47 47) u92 92),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R (R Z7758 u64 64) u94 94),(R u1 Z16 1)⟩,⟨(R u91 Z954 91),(R Z5387 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),(R Z6492 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2704,(R Z7166 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z174 68),Z3828,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1135,Z1135⟩,⟨(R u121 Z2123 121),(R Z6688 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),(R Z7296 u92 92),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4545 u62 62) u103 103) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z6022,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2293 u124 124),Z6899,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3013 57),(R Z7460 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z4723 u62 62) u124 124) u126 126),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6262,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2502,Z7020,Z2502,Z2502⟩,⟨Z3413,(R Z7620 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,Z7785,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R (R Z5417 u62 62) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1959 102),(R Z6542 u94 94),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2732 53),Z7193,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3863,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1166,(R (R Z5826 u62 62) u126 126),Z1166,Z1166⟩,⟨Z2160,Z6734,Z2160,Z2160⟩,⟨Z2905,Z7365,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z478 78),Z4604,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1339 u94 94),Z6074,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2347,(R Z6921 u92 92),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7484,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R (R Z5155 u62 62) u106 106) u126 126),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u65 Z1689 65),Z6318,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2584,Z7044,Z2584,Z2584⟩,⟨Z3471,(R (R Z7651 u64 64) u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,(R (R Z7816 u47 47) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5586 u62 62) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1978,Z6570,Z1978,Z1978⟩,⟨(R u117 Z2751 117),(R Z7235 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4182 u62 62) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1195,(R Z5861 u124 124),Z1195,Z1195⟩,⟨Z2225,Z6801,Z2225,Z2225⟩,⟨(R u57 Z2928 57),(R Z7410 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4656,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6130 u94 94),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6957,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3259,(R (R Z7521 u64 64) u92 92),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5265 u103 103) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),(R Z6361 u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,Z7089,Z2635,Z2635⟩,⟨Z3534,(R (R (R Z7694 u47 47) u92 92) u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,(R Z7843 u47 47),(R u4 Z157 4)⟩,⟨Z1098,(R Z5755 u106 106),Z1098,Z1098⟩,⟨(R Z2056 u38 38),(R Z6644 u47 47),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2810 53),(R Z7269 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4305 u62 62) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1231,Z5974,Z1231,Z1231⟩,⟨Z2253,(R Z6853 u47 47),Z2253,Z2253⟩,⟨(R u121 Z2944 121),(R (R Z7441 u47 47) u92 92),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4687 u62 62) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1497 u94 94),Z6202,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2485,(R Z6997 u94 94),Z2485,Z2485⟩,⟨Z3339,(R (R Z7565 u47 47) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z903,(R Z5304 u124 124),Z903,Z903⟩,⟨(R u4 Z1825 4),Z6426,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,(R (R Z7127 u64 64) u92 92),Z2671,Z2671⟩,⟨Z3582,(R (R Z7730 u47 47) u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R Z7762 u64 64) u94 94),(R u65 Z21 65)⟩,⟨Z966,(R (R Z5401 u62 62) u126 126),Z966,Z966⟩,⟨Z1871,(R Z6506 u92 92),Z1871,Z1871⟩,⟨Z2715,Z7173,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z186 1),Z3832,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1152,Z5792,Z1152,Z1152⟩,⟨(R Z2131 u106 106),(R Z6698 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2885 u64 64),(R Z7304 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4552 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,Z6034,Z1299,Z1299⟩,⟨(R Z2318 u47 47),Z6904,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 Z3039 121),(R Z7467 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4730 u62 62) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u91 Z1597 91),(R Z6284 u47 47),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7024 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R Z7626 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3710,Z7789,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5548 u106 106) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1964 102),(R Z6550 u94 94),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u117 Z2738 117),(R Z7199 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3880,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1174,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1174,Z1174⟩,⟨Z2198,(R Z6778 u64 64),Z2198,Z2198⟩,⟨Z2909,(R Z7380 u47 47),Z2909,Z2909⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4614 u62 62) u126 126),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1384 91),(R Z6090 u47 47),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2372 u14 14) u38 38) u62 62),(R Z6931 u64 64),(R (R (R Z2372 u14 14) u38 38) u62 62),(R (R (R Z2372 u14 14) u38 38) u62 62)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7488 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5181 u62 62) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1703 65),Z6330,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,Z7068,Z2600,Z2600⟩,⟨Z3491,(R Z7666 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3739,Z7825,(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1998 u47 47),(R Z6592 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2757 53),(R (R Z7245 u47 47) u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4223,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),(R Z5867 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,(R Z6817 u64 64),Z2235,Z2235⟩,⟨(R u121 Z2932 121),(R Z7422 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4668 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,Z6150,Z1447,Z1447⟩,⟨Z2465,(R Z6971 u92 92),Z2465,Z2465⟩,⟨Z3298,(R Z7527 u94 94),Z3298,Z3298⟩⟩,⟨⟨Z877,(R (R Z5274 u106 106) u124 124),Z877,Z877⟩,⟨Z1782,Z6378,Z1782,Z1782⟩,⟨Z2649,Z7103,Z2649,Z2649⟩,⟨Z3540,(R Z7703 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,(R (R Z7847 u47 47) u64 64),(R u68 Z162 68)⟩,⟨Z1105,(R Z5769 u106 106),Z1105,Z1105⟩,⟨(R u102 Z2071 102),Z6654,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2821 53),Z7278,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z384,(R Z4380 u103 103),Z384,Z384⟩,⟨(R u57 Z1245 57),(R Z5989 u94 94),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z6866 u47 47),Z2259,Z2259⟩,⟨(R u57 Z2949 57),(R Z7447 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4698 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6222 u47 47),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2489,Z7002,Z2489,Z2489⟩,⟨Z3353,Z7576,Z3353,Z3353⟩⟩,⟨⟨Z913,(R (R Z5312 u62 62) u126 126),Z913,Z913⟩,⟨(R u4 Z1833 4),(R Z6448 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,(R Z7132 u94 94),Z2678,Z2678⟩,⟨Z3587,(R Z7736 u94 94),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R Z7744 u94 94),(R u1 Z9 1)⟩,⟨Z924,(R (R Z5370 u103 103) u124 124),Z924,Z924⟩,⟨(R u68 Z1848 68),Z6462,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,(R Z7144 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z167 68),Z3801,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1124 u94 94),(R Z5775 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,(R Z6670 u64 64),Z2083,Z2083⟩,⟨(R u117 Z2843 117),(R Z7286 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4415 u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z6006,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2268,(R (R Z6882 u47 47) u64 64),Z2268,Z2268⟩,⟨(R u121 Z2981 121),(R (R Z7452 u64 64) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4704 u62 62) u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1568,Z6234,Z1568,Z1568⟩,⟨Z2494,Z7007,Z2494,Z2494⟩,⟨Z3375,(R Z7593 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R (R Z7768 u64 64) u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z5407,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6526 u92 92),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2724 53),Z7183,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3841,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1157,(R (R Z5809 u62 62) u126 126),Z1157,Z1157⟩,⟨Z2147,(R Z6710 u64 64),Z2147,Z2147⟩,⟨Z2898,(R Z7340 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4579 u106 106) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1313,Z6054,Z1313,Z1313⟩,⟨Z2325,Z6911,Z2325,Z2325⟩,⟨Z3072,Z7477,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z713 15),Z5074,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6302,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7030 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R Z7639 u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3721,(R Z7794 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z5564 u62 62) u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1970 102),(R (R Z6560 u47 47) u94 94),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2743 117),(R Z7214 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3885,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1180,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1180,Z1180⟩,⟨(R Z2215 u47 47),Z6786,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2917 57),(R Z7394 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,Z4631,Z546,Z546⟩,⟨(R (R u91 Z1389 91) u92 92),Z6102,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2428,Z6940,Z2428,Z2428⟩,⟨(R (R Z3235 u47 47) u64 64),Z7507,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R (R Z5190 u62 62) u124 124) u126 126),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1734 u38 38),(R Z6340 u47 47),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2608,Z7077,Z2608,Z2608⟩,⟨Z3500,(R Z7681 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3758,Z7835,(R u4 Z149 4)⟩,⟨Z1081,(R (R (R Z5736 u62 62) u103 103) u126 126),Z1081,Z1081⟩,⟨Z2035,(R Z6618 u47 47),Z2035,Z2035⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7254 u47 47) u94 94),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4247 u62 62) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),(R Z5914 u94 94),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2240,(R Z6831 u92 92),Z2240,Z2240⟩,⟨(R u121 Z2937 121),(R Z7431 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4677,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1470,(R Z6168 u64 64),Z1470,Z1470⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6985 u92 92),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3317,(R Z7538 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z890,(R (R Z5290 u62 62) u126 126),Z890,Z890⟩,⟨(R Z1813 u103 103),(R Z6398 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2663,Z7114,Z2663,Z2663⟩,⟨Z3548,(R (R Z7720 u47 47) u92 92),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3603,(R Z7754 u94 94),(R u1 Z13 1)⟩,⟨(R Z941 u27 27),(R Z5376 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),Z6478,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2695,(R Z7160 u47 47),Z2695,Z2695⟩⟩,⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1128 u94 94),(R (R Z5780 u106 106) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2097 57),Z6682,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2859,(R (R Z7291 u47 47) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z418 65),(R Z4536 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6016,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2290 u106 106),Z6892,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3002 57),Z7457,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4716 u62 62) u126 126),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1581 96),(R Z6253 u94 94),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2498,(R Z7015 u64 64),Z2498,Z2498⟩,⟨Z3382,(R Z7604 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7782,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z5412 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1951 102),(R Z6537 u94 94),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u53 Z2728 53),Z7190,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z225,Z3860,Z225,Z225⟩,⟨Z1162,Z5817,Z1162,Z1162⟩,⟨Z2157,(R Z6728 u47 47),Z2157,Z2157⟩,⟨Z2902,(R Z7356 u94 94),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6065,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2344,(R Z6916 u64 64),Z2344,Z2344⟩,⟨(R Z3077 u64 64),Z7481,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z5087,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R Z1657 u92 92) 96),(R Z6310 u94 94),(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨Z2576,(R (R Z7035 u47 47) u64 64),Z2576,Z2576⟩,⟨Z3467,(R Z7647 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3727,(R Z7800 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5579 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1974 102),(R (R Z6566 u64 64) u94 94),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u117 Z2748 117),(R Z7226 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4171,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1186,Z5856,Z1186,Z1186⟩,⟨Z2221,Z6791,Z2221,Z2221⟩,⟨(R u57 Z2922 57),(R Z7401 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4644 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1393 91),Z6122,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2448 u103 103),(R Z6945 u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3247,(R Z7513 u92 92),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5206 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1739 102),Z6350,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2613,Z7083,Z2613,Z2613⟩,⟨Z3527,(R (R Z7688 u92 92) u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,(R Z7839 u64 64),(R u4 Z153 4)⟩,⟨Z1091,(R (R (R Z5748 u62 62) u103 103) u126 126),Z1091,Z1091⟩,⟨Z2047,Z6634,Z2047,Z2047⟩,⟨(R u53 Z2807 53),Z7261,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4276 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),Z5966,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2244,(R Z6843 u94 94),Z2244,Z2244⟩,⟨(R u121 Z2941 121),(R Z7435 u92 92),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4683 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1487,Z6186,Z1487,Z1487⟩,⟨Z2482,(R Z6992 u94 94),Z2482,Z2482⟩,⟨Z3325,(R Z7558 u47 47),Z3325,Z3325⟩⟩,⟨⟨Z897,(R Z5300 u124 124),Z897,Z897⟩,⟨(R Z1817 u103 103),Z6413,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2668,(R Z7122 u92 92),Z2668,Z2668⟩,⟨Z3566,(R Z7725 u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R Z7759 u94 94),(R u1 Z17 1)⟩,⟨Z956,(R (R Z5388 u62 62) u126 126),Z956,Z956⟩,⟨(R u68 Z1863 68),(R (R Z6493 u92 92) u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2705,(R Z7169 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z175,Z3829,Z175,Z175⟩,⟨Z1137,(R (R (R (R Z5786 u62 62) u106 106) u124 124) u126 126),Z1137,Z1137⟩,⟨(R u121 Z2125 121),(R Z6690 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),(R Z7297 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z6026 u64 64),Z1288,Z1288⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6900 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),Z7463,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z4724 u62 62) u124 124) u126 126),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1588 96),Z6270,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2503,(R Z7021 u64 64),Z2503,Z2503⟩,⟨Z3415,Z7621,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R Z7786 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R (R Z5539 u103 103) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1961 102),(R Z6545 u94 94),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2735 53),Z7196,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3866,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1167,Z5828,Z1167,Z1167⟩,⟨Z2161,(R Z6747 u64 64),Z2161,Z2161⟩,⟨Z2906,(R Z7367 u47 47),Z2906,Z2906⟩⟩,⟨⟨(R Z490 u106 106),Z4608,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6078,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2348,Z6923,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7485 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5163 u62 62) u126 126),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u65 Z1694 65),Z6322,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z7050 u47 47),Z2585,Z2585⟩,⟨Z3472,Z7655,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,Z7818,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5708 u103 103) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z6578,Z1984,Z1984⟩,⟨(R u117 Z2752 117),(R Z7237 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4183 u62 62) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1198,(R (R Z5862 u62 62) u126 126),Z1198,Z1198⟩,⟨Z2228,(R Z6803 u47 47),Z2228,Z2228⟩,⟨(R u57 Z2929 57),(R Z7412 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4665 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1418 u27 27),Z6138,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6958 u64 64),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3260,(R Z7522 u94 94),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5266 u62 62) u103 103) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z6362 u94 94),Z1765,Z1765⟩,⟨Z2639,Z7090,Z2639,Z2639⟩,⟨Z3536,(R (R (R Z7696 u64 64) u92 92) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3782,Z7844,(R u4 Z158 4)⟩,⟨Z1099,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1099,Z1099⟩,⟨(R u102 Z2067 102),Z6646,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2817 53),(R Z7271 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4306 u62 62) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,Z5978,Z1235,Z1235⟩,⟨Z2254,(R Z6855 u64 64),Z2254,Z2254⟩,⟨(R u121 Z2945 121),(R Z7442 u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4688 u62 62) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1498 u94 94),Z6206,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2486,(R (R Z6998 u47 47) u94 94),Z2486,Z2486⟩,⟨Z3341,(R Z7566 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z905,(R (R Z5305 u62 62) u126 126),Z905,Z905⟩,⟨(R u4 Z1827 4),Z6430,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,(R Z7128 u94 94),Z2674,Z2674⟩,⟨Z3583,(R (R (R Z7731 u47 47) u64 64) u92 92),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R Z7763 u47 47) u94 94),(R u65 Z22 65)⟩,⟨Z970,Z5403,Z970,Z970⟩,⟨(R u53 Z1885 53),(R Z6510 u92 92),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2716 u124 124),Z7176,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z193 1),Z3833,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1153,(R (R Z5794 u62 62) u126 126),Z1153,Z1153⟩,⟨Z2137,(R Z6700 u64 64),Z2137,Z2137⟩,⟨Z2892,(R Z7306 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z436,(R Z4556 u106 106),Z436,Z436⟩,⟨Z1300,Z6038,Z1300,Z1300⟩,⟨(R Z2319 u47 47),Z6905,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7471 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4731 u62 62) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1640 96),Z6286,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7025,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R (R Z7631 u47 47) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3713,(R Z7790 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1965 102),(R Z6553 u94 94),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u117 Z2739 117),(R Z7201 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3881,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1176,(R (R Z5837 u62 62) u126 126),Z1176,Z1176⟩,⟨(R Z2210 u47 47),Z6779,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2910,(R Z7387 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4615 u62 62) u126 126),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1385 91),(R Z6092 u47 47),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u102 Z2376 102),Z6934,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3211,(R Z7500 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5183,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1706,Z6332,Z1706,Z1706⟩,⟨Z2601,(R Z7071 u92 92),Z2601,Z2601⟩,⟨Z3493,(R Z7670 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3741,(R Z7826 u64 64),(R u4 Z145 4)⟩,⟨Z1070,(R (R Z5722 u103 103) u124 124),Z1070,Z1070⟩,⟨(R Z2001 u47 47),Z6594,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2760 53),(R (R Z7247 u64 64) u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4228,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1208 u32 32),(R (R Z5868 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2236,Z6820,Z2236,Z2236⟩,⟨(R u121 Z2933 121),(R Z7423 u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4672,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1450,Z6154,Z1450,Z1450⟩,⟨Z2467,Z6976,Z2467,Z2467⟩,⟨(R u96 Z3299 96),(R (R Z7528 u47 47) u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z882,(R (R (R Z5275 u62 62) u106 106) u126 126),Z882,Z882⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,⟨Z2658,(R Z7106 u64 64),Z2658,Z2658⟩,⟨Z3542,(R (R Z7704 u64 64) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R (R Z7850 u47 47) u64 64),(R u68 Z163 68)⟩,⟨Z1114,(R Z5770 u106 106),Z1114,Z1114⟩,⟨(R u102 Z2072 102),Z6658,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2822 53),(R Z7280 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,Z4395,Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z5990 u94 94),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2261,(R Z6873 u64 64),Z2261,Z2261⟩,⟨(R u57 Z2950 57),(R Z7448 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4700 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R Z6224 u47 47),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2490,Z7003,Z2490,Z2490⟩,⟨Z3355,(R Z7577 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z914,Z5334,Z914,Z914⟩,⟨(R u4 Z1834 4),(R Z6450 u92 92),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,(R Z7133 u94 94),Z2679,Z2679⟩,⟨Z3589,(R (R Z7738 u47 47) u94 94),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3596,(R (R Z7747 u64 64) u94 94),(R u1 Z10 1)⟩,⟨Z930,(R (R (R Z5371 u62 62) u103 103) u126 126),Z930,Z930⟩,⟨(R u68 Z1851 68),Z6466,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,(R Z7149 u47 47),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z168 68),Z3803,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,(R (R Z5776 u106 106) u124 124),Z1125,Z1125⟩,⟨(R u57 Z2086 57),Z6674,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2845 117),(R Z7287 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4416 u62 62) u126 126),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),Z6010,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2273,(R Z6883 u64 64),Z2273,Z2273⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7454,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4713 u62 62) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u15 Z1569 15),Z6238,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2495,(R Z7008 u64 64),Z2495,Z2495⟩,⟨Z3376,(R (R Z7594 u47 47) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7773 u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z5408,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z6530 u64 64) u92 92),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2725 53),(R Z7185 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1158,(R (R Z5812 u62 62) u126 126),Z1158,Z1158⟩,⟨Z2149,Z6716,Z2149,Z2149⟩,⟨Z2899,(R Z7342 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4580 u106 106) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1322,(R Z6058 u92 92),Z1322,Z1322⟩,⟨Z2334,Z6912,Z2334,Z2334⟩,⟨(R Z3073 u64 64),(R Z7478 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5078 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6304,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7031 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3460,(R Z7641 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R (R Z7795 u47 47) u64 64),Z88⟩,⟨(R u53 Z1038 53),(R (R Z5570 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1971 102),(R Z6561 u94 94),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u117 Z2744 117),(R Z7216 u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z304,Z3886,Z304,Z304⟩,⟨Z1181,(R (R Z5852 u62 62) u126 126),Z1181,Z1181⟩,⟨Z2216,Z6787,Z2216,Z2216⟩,⟨(R u57 Z2918 57),(R (R Z7396 u47 47) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4641 u62 62) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1390 91) u92 92),Z6106,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2430,Z6941,Z2430,Z2430⟩,⟨(R Z3237 u47 47),(R Z7509 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5192 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u38 38),Z6342,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2609,Z7078,Z2609,Z2609⟩,⟨Z3503,(R Z7684 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3760,(R Z7836 u64 64),(R u4 Z150 4)⟩,⟨Z1087,(R (R (R Z5741 u62 62) u103 103) u126 126),Z1087,Z1087⟩,⟨Z2038,Z6622,Z2038,Z2038⟩,⟨(R u117 Z2786 117),(R (R Z7256 u64 64) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4248 u62 62) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),Z5954,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2241,(R Z6837 u92 92),Z2241,Z2241⟩,⟨(R u121 Z2938 121),Z7432,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4678,Z599,Z599⟩,⟨Z1471,Z6170,Z1471,Z1471⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6988 u92 92),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3319,(R Z7549 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z892,(R (R Z5296 u62 62) u126 126),Z892,Z892⟩,⟨(R Z1814 u103 103),Z6402,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2665,(R Z7117 u64 64),Z2665,Z2665⟩,⟨Z3550,(R (R Z7722 u64 64) u92 92),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7755 u94 94),(R u1 Z14 1)⟩,⟨(R u91 Z948 91),(R (R Z5379 u106 106) u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1859 68),(R Z6484 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2696,(R Z7164 u47 47),Z2696,Z2696⟩⟩,⟨⟨(R u68 Z172 68),Z3826,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1129,Z1129⟩,⟨(R u57 Z2102 57),(R Z6685 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2875,(R Z7292 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z421 65),(R Z4540 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6018 u47 47),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6897,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3010 57),(R Z7458 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1583 96),(R Z6254 u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2499,Z7017,Z2499,Z2499⟩,⟨Z3385,(R Z7615 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7783,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R (R Z5413 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1954 102),(R Z6538 u94 94),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2729 53),(R Z7191 u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨Z1163,Z5819,Z1163,Z1163⟩,⟨Z2158,(R Z6730 u64 64),Z2158,Z2158⟩,⟨Z2903,(R (R Z7359 u47 47) u94 94),Z2903,Z2903⟩⟩,⟨⟨Z469,(R (R (R Z4584 u62 62) u106 106) u126 126),Z469,Z469⟩,⟨(R (R Z1337 u92 92) u94 94),Z6066,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2345,Z6917,Z2345,Z2345⟩,⟨(R Z3078 u64 64),(R Z7482 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z5113 u62 62) u126 126),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6313,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2581,(R Z7036 u64 64),Z2581,Z2581⟩,⟨Z3469,(R Z7648 u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3729,(R Z7809 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5582 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1975 102),(R (R Z6567 u64 64) u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2749 117),(R Z7227 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4175,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1189,(R (R Z5858 u62 62) u126 126),Z1189,Z1189⟩,⟨Z2222,(R Z6792 u64 64),Z2222,Z2222⟩,⟨(R u57 Z2926 57),Z7407,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4648,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1409,(R Z6126 u92 92),Z1409,Z1409⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6949 u94 94),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3257,(R Z7516 u92 92),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5233 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1744 102),Z6354,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2623,Z7086,Z2623,Z2623⟩,⟨Z3530,(R (R Z7691 u92 92) u94 94),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,(R (R Z7841 u47 47) u64 64),(R u4 Z154 4)⟩,⟨Z1092,(R (R (R (R Z5750 u62 62) u103 103) u124 124) u126 126),Z1092,Z1092⟩,⟨(R Z2052 u38 38),Z6638,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2808 53),(R Z7262 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4283,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),Z5970,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2245,(R (R Z6845 u47 47) u94 94),Z2245,Z2245⟩,⟨(R u121 Z2942 121),(R Z7438 u92 92),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,(R (R Z4685 u62 62) u126 126),Z619,Z619⟩,⟨(R Z1495 u94 94),(R Z6193 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2483,(R Z6995 u94 94),Z2483,Z2483⟩,⟨Z3331,(R Z7560 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z899,(R (R Z5301 u62 62) u126 126),Z899,Z899⟩,⟨Z1818,Z6418,Z1818,Z1818⟩,⟨Z2669,(R Z7123 u92 92),Z2669,Z2669⟩,⟨Z3568,(R (R Z7726 u64 64) u92 92),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R (R Z7760 u47 47) u94 94),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R (R Z5395 u62 62) u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),(R (R Z6494 u92 92) u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2713 u124 124),(R (R Z7171 u47 47) u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3830,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1146,Z1146⟩,⟨(R u121 Z2126 121),(R Z6692 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2883 u64 64),Z7298,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4547 u62 62) u103 103) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1290,(R Z6028 u64 64),Z1290,Z1290⟩,⟨Z2295,Z6901,Z2295,Z2295⟩,⟨(R u121 Z3037 121),Z7464,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4727 u124 124),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u91 Z1592 91),Z6274,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2504,Z7022,Z2504,Z2504⟩,⟨Z3417,(R Z7622 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3696,Z7787,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5540 u62 62) u103 103) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1962 102),(R Z6546 u94 94),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2736 53),Z7197,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3868,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1169,(R (R Z5830 u62 62) u126 126),Z1169,Z1169⟩,⟨Z2162,(R Z6761 u47 47),Z2162,Z2162⟩,⟨Z2907,Z7368,Z2907,Z2907⟩⟩,⟨⟨Z493,(R Z4612 u124 124),Z493,Z493⟩,⟨(R u91 Z1379 91),Z6082,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2349,Z6927,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7486 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,(R (R Z5170 u62 62) u126 126),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6326,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,(R Z7052 u64 64),Z2598,Z2598⟩,⟨Z3488,(R Z7657 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3737,Z7821,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5710 u103 103) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1990,Z6581,Z1990,Z1990⟩,⟨Z2753,(R (R Z7238 u92 92) u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4184 u62 62) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R (R Z5864 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2230,(R Z6805 u64 64),Z2230,Z2230⟩,⟨(R u121 Z2930 121),(R Z7413 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4666 u62 62) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6142,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6960 u92 92),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3261,(R Z7525 u94 94),Z3261,Z3261⟩⟩,⟨⟨Z859,(R Z5267 u103 103),Z859,Z859⟩,⟨Z1773,Z6370,Z1773,Z1773⟩,⟨Z2645,Z7091,Z2645,Z2645⟩,⟨Z3538,(R Z7701 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,(R Z7845 u64 64),(R u68 Z160 68)⟩,⟨Z1101,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1101,Z1101⟩,⟨(R u102 Z2068 102),(R Z6650 u64 64),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2818 53),(R Z7275 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4307 u62 62) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z5982,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6858,Z2256,Z2256⟩,⟨Z2946,(R (R Z7443 u64 64) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z634 78),Z4694,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1499,Z6210,Z1499,Z1499⟩,⟨Z2487,(R Z6999 u94 94),Z2487,Z2487⟩,⟨Z3351,(R Z7567 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z908,(R (R Z5308 u62 62) u126 126),Z908,Z908⟩,⟨(R u4 Z1828 4),Z6434,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2675,(R Z7129 u94 94),Z2675,Z2675⟩,⟨Z3585,(R Z7734 u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7765 u64 64) u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z5404,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),(R Z6514 u92 92),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2717 u124 124),(R Z7177 u92 92),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3835,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1154,(R (R Z5800 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2138,(R Z6702 u47 47),Z2138,Z2138⟩,⟨Z2893,(R Z7319 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z440,(R Z4562 u106 106),Z440,Z440⟩,⟨Z1302,Z6042,Z1302,Z1302⟩,⟨Z2320,(R Z6906 u92 92),Z2320,Z2320⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7473 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4732 u62 62) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1641 96),(R Z6292 u64 64),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3424,(R Z7632 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3716,(R Z7791 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z5556 u124 124),Z1023,Z1023⟩,⟨(R u102 Z1966 102),(R Z6554 u94 94),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2740 117),(R Z7204 u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1177,(R (R Z5841 u62 62) u126 126),Z1177,Z1177⟩,⟨(R Z2211 u47 47),Z6780,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2911,(R Z7389 u47 47),Z2911,Z2911⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4616 u62 62) u126 126),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1386 91),Z6094,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u78 Z2378 78),(R Z6935 u92 92),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7501 u92 92),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5184 u124 124),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1712,Z6334,Z1712,Z1712⟩,⟨Z2602,(R Z7072 u94 94),Z2602,Z2602⟩,⟨Z3495,(R Z7672 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3743,(R Z7827 u47 47),(R u4 Z146 4)⟩,⟨Z1076,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1076,Z1076⟩,⟨(R Z2002 u47 47),Z6602,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2780 117),(R Z7248 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4243 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1210 96),(R (R (R Z5869 u62 62) u124 124) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2237,Z6824,Z2237,Z2237⟩,⟨(R u121 Z2934 121),(R Z7424 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4674,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1452,(R Z6160 u47 47),Z1452,Z1452⟩,⟨Z2469,(R Z6979 u47 47),Z2469,Z2469⟩,⟨(R u96 Z3300 96),(R (R Z7530 u64 64) u94 94),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z885,(R Z5282 u124 124),Z885,Z885⟩,⟨Z1789,Z6386,Z1789,Z1789⟩,⟨Z2660,(R Z7107 u92 92),Z2660,Z2660⟩,⟨Z3543,(R Z7707 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3791,(R (R Z7852 u47 47) u64 64),(R u68 Z164 68)⟩,⟨Z1115,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1115,Z1115⟩,⟨Z2073,(R Z6662 u47 47),Z2073,Z2073⟩,⟨(R u117 Z2833 117),(R Z7282 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4406,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),Z5994,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2264,(R Z6875 u47 47),Z2264,Z2264⟩,⟨(R u57 Z2954 57),(R Z7449 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4701 u62 62) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6226,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2491,Z7004,Z2491,Z2491⟩,⟨Z3357,(R Z7584 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z915,(R (R Z5338 u62 62) u126 126),Z915,Z915⟩,⟨(R u4 Z1836 4),(R Z6453 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,(R (R Z7136 u64 64) u94 94),Z2680,Z2680⟩,⟨Z3591,(R Z7739 u94 94),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34007 ok34007)
