import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s29875 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 7046766629) (lf 123157382692916) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 1022435872735952918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 1153012774809681952) (lf 811059) (lf 811059))) (node (node (lf 1812062219) (lf 1008918475643289676) (lf 1812062219) (lf 1812062219)) (node (lf 130853293572238) (lf 125358016593996) (lf 130853293572238) (lf 130853293572238)) (node (lf 12544308436063486623764) (lf 140752723509296) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104127525053) (lf 140749300285488) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10403111059) (lf 139647037456496) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 1144039658134208596) (lf 101716906541208) (lf 101716906541208)) (node (lf 141302345441441) (lf 1153006176397639692) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522845) (lf 1153049062452035672) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635340) (lf 126451354222620) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027736542807803314182) (lf 1144040757645934694) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 892971) (lf 990888684977258516) (lf 892971) (lf 892971)) (lf 3457359))) (node (node (node (lf 1335443) (lf 98965106622492) (lf 1335443) (lf 1335443)) (node (lf 3959775267) (lf 1035926878395613236) (lf 3959775267) (lf 3959775267)) (node (lf 131405666967751) (lf 1044959918455324698) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224480056518695862450) (lf 7674737335355692335136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017453136398098436) (lf 688135) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170899) (lf 9371972922318135263308) (lf 12148170899) (lf 12148170899)) (node (lf 123159866572952) (lf 127555966140515) (lf 123159866572952) (lf 123159866572952)) (node (lf 140204511772910) (lf 17181409342) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 810731505810817156) (lf 918836583665713180) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399665325) (lf 126458870415456) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 120955674804236) (lf 1876069) (lf 1876069)) (lf 3162411)) (node (node (lf 10625756950164750401552) (lf 8265060173910305767468) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973352521) (lf 1022424876948422668) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 1153029266679037972) (lf 1859787) (lf 1859787)) (lf 3490139))) (node (node (node (lf 1171591) (lf 94566926385196) (lf 1171591) (lf 1171591)) (node (lf 59926403915789) (lf 119859250413626) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434513) (lf 140754333990944) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523817079) (lf 990893084097576996) (lf 8523817079) (lf 8523817079))) (node (node (lf 13892706443) (lf 15033475168) (lf 13892706443) (lf 13892706443)) (node (lf 134702859493557) (lf 126457662455886) (lf 134702859493557) (lf 134702859493557)) (node (lf 139103322218715) (lf 1022431477910601798) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 17181409374) (lf 3178761) (lf 3178761))) (node (node (lf 2214797333) (lf 1026933971449659420) (lf 2214797333) (lf 2214797333)) (node (lf 175925618933792) (lf 17046683760) (lf 175925618933792) (lf 175925618933792)) (node (lf 108203214782563847118798918) (lf 1153003977508569102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309881)) (node (node (lf 88253503491431971867082756) (lf 138550008840236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 1022418280012775438) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 1044938477710147606) (lf 15906676941) (lf 15906676941)) (lf 3506533))) (node (node (node (lf 1187973) (lf 98964972896308) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 1026922977675739194) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 1022435873809694758) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089211) (lf 972880885416919088) (lf 2089211) (lf 2089211))) (node (node (lf 11879456911) (lf 1026940570734198874) (lf 11879456911) (lf 11879456911)) (node (lf 16577257623) (lf 1144027563506401358) (lf 16577257623) (lf 16577257623)) (node (lf 1843297) (lf 127558584336488) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 990906280519008326) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 15435874332) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1144034160576233562) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 140752253468686) (lf 62129454243881) (lf 62129454243881)) (lf 3178821)) (node (node (lf 1368103) (lf 1144008871808794668) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 124807187431444) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2089199) (lf 120958896783386) (lf 2089199) (lf 2089199)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 12080578612) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1022405086678351898) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 990893083829141536) (lf 2056437) (lf 2056437))) (node (node (lf 13624254603) (lf 112159112495180) (lf 13624254603) (lf 13624254603)) (node (lf 7583703057) (lf 138552156323916) (lf 7583703057) (lf 7583703057)) (node (lf 66526426865737) (lf 1022425979412856888) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445872513899808129212) (lf 140750106329144) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161240211) (lf 1008900880973791260) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 8053981268) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214430691488) (lf 1153009474932572172) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277089)) (node (node (lf 10805797007) (lf 139646433361948) (lf 10805797007) (lf 10805797007)) (node (lf 8486430125394151096454) (lf 1144052852273938552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 1153022669609173012) (lf 811083) (lf 811083)) (lf 3342673))) (node (node (node (lf 106501) (lf 119855693643804) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 1144013269855305780) (lf 11611234467) (lf 11611234467)) (node (lf 131405532684431) (lf 1022413883174158368) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131093) (lf 1153035864554209312) (lf 8121131093) (lf 8121131093))) (node (node (lf 918813498284261508) (lf 8926396500) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 112158240014412) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 124807723647038) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304291885280) (lf 140750643232836) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1252013892092182534) (lf 981886979388424220) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916332548268) (lf 139653010145376) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076771388835266596) (lf 1153029266142167052) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457325)) (node (node (lf 2617548835) (lf 8412643133699505373228) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 124809334849548) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 1153040261795479572) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 139271) (lf 1144008872278605868) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 12483166266) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 124807187562532) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023655) (lf 140748494979108) (lf 2023655) (lf 2023655))) (node (node (lf 1140973581) (lf 15436128358) (lf 1140973581) (lf 1140973581)) (node (lf 103915996881045) (lf 139651802185806) (lf 103915996881045) (lf 103915996881045)) (node (lf 123160135155916) (lf 1044959921408114758) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293449) (lf 120960775290942) (lf 3293449) (lf 3293449))) (node (node (lf 5972959257) (lf 1135020364117164060) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 8412724223781565628506) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 846773496498749454) (lf 131407277777063) (lf 131407277777063)) (lf 3440955)) (node (node (lf 125905424130211) (lf 8486484153190006341676) (lf 125905424130211) (lf 125905424130211)) (node (lf 13893214411) (lf 1022431474152505358) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 1044956069896192022) (lf 15906480301) (lf 15906480301)) (lf 3424615))) (node (node (node (lf 1253521) (lf 1144013269854748677) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 927853679062138956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 103365904982064) (lf 6107603027) (lf 6107603027)) (node (lf 1711436586065756268) (lf 140750106263600) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14026940557) (lf 1026943869269082208) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675349635222) (lf 15033172052) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332287299617) (lf 127558583386206) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326229) (lf 140750776680518) (lf 3326229) (lf 3326229))) (node (node (lf 10404368996933625331722) (lf 17046683676) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 125907571876035) (lf 9371972933313251541088) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454227497) (lf 990876590349172756) (lf 62129454227497) (lf 62129454227497)) (lf 3293509)) (node (node (lf 1384615) (lf 8265060178308352278580) (lf 1384615) (lf 1384615)) (node (lf 12249124497688531337228) (lf 1022435872601735188) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129454063665) (lf 990899680496353306) (lf 62129454063665) (lf 62129454063665)) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 9371927873127721943092) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 1022418280818081818) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 972880884343177248) (lf 2023651) (lf 2023651))) (node (node (lf 7453250302387237781643) (lf 13825515598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318323159184) (lf 981896876469731404) (lf 97318323159184) (lf 97318323159184)) (node (lf 12691792317210304249880) (lf 1044959920468590648) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529118) (lf 1153029269094957112) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29139004497941) (lf 98961684070428) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104749883086422042) (lf 123159932829786) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 827491) (lf 1153018271025725452) (lf 827491) (lf 827491)) (lf 3227941)) (node (node (lf 10738679958) (lf 7527082324569524437036) (lf 10738679958) (lf 10738679958)) (node (lf 1646665) (lf 1022401787203895308) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 103364025892884) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211609))) (node (node (node (lf 1155205) (lf 810742499852582956) (lf 1155205) (lf 1155205)) (node (lf 1532075) (lf 918836586081779770) (lf 1532075) (lf 1532075)) (node (lf 1071971074416656526) (lf 1022425977802244128) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566517) (lf 1044956070567280672) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 9060679764) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 1026933971449708622) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439131) (lf 17181728830) (lf 121510733439131) (lf 121510733439131)) (node (lf 3187075) (lf 1044949475376562256) (lf 3187075) (lf 3187075))) (node (node (lf 10268893331) (lf 13690830876) (lf 10268893331) (lf 10268893331)) (node (lf 8523341883) (lf 138553766936676) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 972854491634925580) (lf 134705543946405) (lf 134705543946405)) (lf 3375413)) (node (node (lf 11208532131) (lf 11543412780) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 140752723214348) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 140747421237268) (lf 7584194605) (lf 7584194605)) (lf 3440993))) (node (node (node (lf 598033) (lf 918833288956182580) (lf 598033) (lf 598033)) (node (lf 103915460059277) (lf 8412697184591615311930) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901350691461164236816) (lf 124809335046180) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13872496543863466164280) (lf 140750106181670) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214731789) (lf 1089656) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759956) (lf 9371927887421373104206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138553499295948) (lf 124808529166416) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260685) (lf 17181671486) (lf 3260685) (lf 3260685))) (node (node (lf 12416393367) (lf 126450682986524) (lf 12416393367) (lf 12416393367)) (node (lf 14161633475) (lf 1026940569861783642) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 140747018321934) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3350935)) (node (node (lf 99517413531813) (lf 9298167914032467279916) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893198019) (lf 140752723230734) (lf 13893198019) (lf 13893198019)) (node (lf 8523751535) (lf 1153009475872096282) (lf 8523751535) (lf 8523751535)) (lf 3441003))) (node (node (node (lf 1646745) (lf 12483338298) (lf 1646745) (lf 1646745)) (node (lf 16040468647) (lf 927853680941187148) (lf 16040468647) (lf 16040468647)) (node (lf 14698569875) (lf 1022424879364341808) (lf 14698569875) (lf 14698569875)) (node (lf 1711436586065756268) (lf 1153029268558086192) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1204243) (lf 125351842578439) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 983124) (lf 3825639449) (lf 3825639449)) (node (lf 123709890961617) (lf 846758103201513484) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 1044956073788506192) (lf 3277079) (lf 3277079))) (node (node (lf 14698111115) (lf 1035951066443415580) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 1144037459111051360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 1153009475469443092) (lf 128108541542600) (lf 128108541542600)) (lf 3227975)) (node (node (lf 1892519) (lf 8412643138097551884340) (lf 1892519) (lf 1892519)) (node (lf 121510062301381) (lf 140752723279892) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488242360368) (lf 990910675612794906) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 1026919678603984948) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 1022431474957811738) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056403) (lf 140750106132512) (lf 2056403) (lf 2056403))) (node (node (lf 42334217805837) (lf 1026933973798649934) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840787) (lf 9371954907919625748556) (lf 3959840787) (lf 3959840787)) (node (lf 15034163400) (lf 124807858847814) (lf 15034163400) (lf 15034163400)) (node (lf 115457101795695841518534718) (lf 1044956072177893432) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 83418980732527781374738436) (lf 1035926877187244060) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486450842) (lf 14630715482) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876195) (lf 120958896668684) (lf 1876195) (lf 1876195)) (lf 3162407)) (node (node (lf 1318945) (lf 8412526040109193527340) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 1022413881831981068) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 7969876226739257507860) (lf 1941675) (lf 1941675)) (lf 3359067))) (node (node (node (lf 122887) (lf 11543814188) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 8412643141396086767674) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 138003474546720) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549861) (lf 846773497975144484) (lf 16980549861) (lf 16980549861))) (node (node (lf 1216014781350232070) (lf 14630821978) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11363716796102272647188) (lf 1144027563506171982) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126020867820175514) (lf 124809335308356) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3416479) (lf 1044953873423073368) (lf 3416479) (lf 3416479))) (node (node (lf 1677910037) (lf 1144026463994478620) (lf 1677910037) (lf 1677910037)) (node (lf 3825606689) (lf 138553901154406) (lf 3825606689) (lf 3825606689)) (node (lf 9003056068993060733092) (lf 140752253452300) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506485)) (node (node (lf 55528357404707) (lf 123156845821996) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638143177) (lf 1022405085873045518) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 1153009475603660822) (lf 8389501005) (lf 8389501005)) (lf 3375461))) (node (node (node (lf 1187975) (lf 12080701492) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 8486511182484352008250) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556937) (lf 1022413883576811558) (lf 123709085556937) (lf 123709085556937)) (node (lf 1040507) (lf 1153022671488221232) (lf 1040507) (lf 1040507))) (node (node (lf 5436088337) (lf 17046683653) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 9371972923417646891086) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451407) (lf 124809066037336) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 1153040265016705092) (lf 3244303) (lf 3244303))) (node (node (lf 14563877013) (lf 139646433132572) (lf 14563877013) (lf 14563877013)) (node (lf 46734412161093) (lf 9371981937213971415130) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 990906276760911886) (lf 66527500755045) (lf 66527500755045)) (lf 3506497)) (node (node (lf 8412490009117514285188) (lf 1035922479812231212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 1022407285298987028) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 990888685379911706) (lf 17114718439) (lf 17114718439)) (lf 3375473))) (node (node (node (lf 1006739467) (lf 102263507845178) (lf 1006739467) (lf 1006739467)) (node (lf 130853696258214) (lf 112158239785036) (lf 130853696258214) (lf 130853696258214)) (node (lf 46734814781461) (lf 124809335144496) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224653533) (lf 1153040263674527792) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659219) (lf 126452763590758) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 119854821228628) (lf 8120639513) (lf 8120639513)) (node (lf 123709890896033) (lf 1153002877862707212) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 120960775340120) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 1035953265466703900) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 1035953266674679908) (lf 1630279) (lf 1630279)) (node (lf 128108541313192) (lf 990882087907393556) (lf 128108541313192) (lf 128108541313192)) (lf 3375437)) (node (node (lf 3825541159) (lf 1026919677798547508) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 124807187447830) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 140752253567002) (lf 958515) (lf 958515)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 125356405981236) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 124809334931478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 846773497706709024) (lf 679987) (lf 679987))) (node (node (lf 9597722763) (lf 1026932874152804428) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 140754334122032) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445872513900345131228) (lf 1153049059767681072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013723795) (lf 138547391594616) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 126451354222676) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 846764700271378444) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178785) (lf 17181671518) (lf 3178785) (lf 3178785))) (node (node (lf 1279038238836817932) (lf 126451891093532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027736546106405347334) (lf 1135033558257041510) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 909411) (lf 1153018271562596372) (lf 909411) (lf 909411)) (lf 3178833))) (node (node (node (lf 1597587) (lf 102263507337244) (lf 1597587) (lf 1597587)) (node (lf 3959775243) (lf 9371981916323250487348) (lf 3959775243) (lf 3959775243)) (node (lf 114912858267791) (lf 140752723329050) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 891800693458386976) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787531) (lf 123154228576340) (lf 112709673787531) (lf 112709673787531)) (node (lf 1532083) (lf 1035940071998275660) (lf 1532083) (lf 1532083)) (node (lf 123159866572952) (lf 127558584074344) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304359002337) (lf 972885284268736580) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 98966046916740) (lf 927843783054671900) (lf 98966046916740) (lf 98966046916740)) (node (lf 139100906021045) (lf 15033303136) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 140746884104204) (lf 57731139018789) (lf 57731139018789)) (lf 3375405)) (node (node (lf 15100813465) (lf 9371864818334892130348) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 1022425976460066828) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 990906277163565076) (lf 1859755) (lf 1859755)) (lf 3539291))) (node (node (node (lf 1237127) (lf 94566926450732) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 123157785346106) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843418185) (lf 1022408385884373028) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 1153022670682914852) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706443) (lf 15033491552) (lf 13892706443) (lf 13892706443)) (node (lf 101716973625493) (lf 13825343566) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053766861) (lf 1022435875957178438) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211529) (lf 140753059151976) (lf 3211529) (lf 3211529))) (node (node (lf 3825410069) (lf 1035941170838618140) (lf 3825410069) (lf 3825410069)) (node (lf 4765294659) (lf 16912449656) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 720654012013346830) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326265)) (node (node (lf 88255274378863047984037892) (lf 139649520484396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 124807187382286) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 140750106050582) (lf 15906676909) (lf 15906676909)) (lf 3539301))) (node (node (node (lf 1253509) (lf 98964972961844) (lf 1253509) (lf 1253509)) (node (lf 130304812884109) (lf 1035930176930496570) (lf 130304812884109) (lf 130304812884109)) (node (lf 1008921229322190992) (lf 1044959919260631078) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 120958896963632) (lf 2056411) (lf 2056411))) (node (node (lf 14026940559) (lf 1026940570868416602) (lf 14026940559) (lf 14026940559)) (node (lf 101167016493206) (lf 1135020364117508174) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332690018385) (lf 17181671523) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 1153035867104346182) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397643) (lf 917532) (lf 32437539397643) (lf 32437539397643)) (node (lf 97926681079912863791333380) (lf 8486529217773582450784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 140747018584078) (lf 66527500754985) (lf 66527500754985)) (lf 3195205)) (node (node (lf 1324080283297005574) (lf 102266661453876) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100344827885064449117683724) (lf 1022424877485293588) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958095) (lf 1044938477978583066) (lf 1958095) (lf 1958095)) (lf 3506545)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 138550545711156) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139655) (lf 1022407285701640218) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007267) (lf 1153022670414479392) (lf 2007267) (lf 2007267))) (node (node (lf 10403045515) (lf 1135019265209892940) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 139651667968076) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526426865689) (lf 1022431476971077688) (lf 66526426865689) (lf 66526426865689)) (node (lf 9335178535360133824700) (lf 120958627594296) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7748434236364146507923) (lf 94565516541980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 139646433362004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214430625952) (lf 7231862344203410636812) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3359011)) (node (node (lf 10805764239) (lf 138546787581980) (lf 10805764239) (lf 10805764239)) (node (lf 1035937878814244998) (lf 1022395190134030348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811051) (lf 882808890990297108) (lf 811051) (lf 811051)) (lf 3424597))) (node (node (node (lf 172037) (lf 125353251864604) (lf 172037) (lf 172037)) (node (lf 12550774955) (lf 7600977394952135344186) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416656582) (lf 1022418281220735008) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121131061) (lf 990910676015448096) (lf 8121131061) (lf 8121131061))) (node (node (lf 7527046280383705464964) (lf 9060614228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 1144026463994773580) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844702937114) (lf 124808529051710) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249059040) (lf 140750777450566) (lf 17249059040) (lf 17249059040))) (node (node (lf 1252013892092182534) (lf 1008908577555300380) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 138551150198964) (lf 126459138850916) (lf 138551150198964) (lf 138551150198964)) (node (lf 134705812644037) (lf 990906276626694156) (lf 134705812644037) (lf 134705812644037)) (lf 3506477)) (node (node (lf 2885984291) (lf 8486430109994477797420) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 138003474382860) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 120956211937300) (lf 7584194661) (lf 7584194661)) (lf 3342687))) (node (node (node (lf 335877) (lf 1144008871808172039) (lf 335877) (lf 335877)) (node (lf 103915728511147) (lf 12483231802) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 1022424878559035428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 66528440164409) (lf 846773498109362214) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2214731791) (lf 15436144742) (lf 2214731791) (lf 2214731791)) (node (lf 134702322458773) (lf 8412697195586731589710) (lf 134702322458773) (lf 134702322458773)) (node (lf 138553499295962) (lf 140752723689542) (lf 138553499295962) (lf 138553499295962)) (node (lf 3326217) (lf 140751984590910) (lf 3326217) (lf 3326217))) (node (node (lf 5973155865) (lf 1144027563506122780) (lf 5973155865) (lf 5973155865)) (node (lf 14161584323) (lf 1008926170815397978) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 1153018271159943182) (lf 135805324288199) (lf 135805324288199)) (lf 3473723)) (node (node (lf 99517413499043) (lf 9298140892434703007788) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980291) (lf 1022435872199081998) (lf 13758980291) (lf 13758980291)) (node (lf 1135037413527748780) (lf 140747555454998) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3457383))) (node (node (node (lf 1384593) (lf 1144013269854748679) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 113263388508236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 124807187660848) (lf 6107586627) (lf 6107586627)) (node (lf 1711436586065756268) (lf 120958090723376) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11879587985) (lf 1035953267547095140) (lf 11879587985) (lf 11879587985)) (node (lf 135252279607446) (lf 15301640276) (lf 135252279607446) (lf 135252279607446)) (node (lf 1585320401457315872) (lf 17181728862) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162391) (lf 990910679236673616) (lf 3162391) (lf 3162391))) (node (node (lf 12550627475) (lf 1008926169741606940) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311491) (lf 1035951067114553440) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 1153006176934510612) (lf 66527500738601) (lf 66527500738601)) (lf 3342661)) (node (node (lf 1368227) (lf 9371864822732938641460) (lf 1368227) (lf 1368227)) (node (lf 114912724082885) (lf 124809334915092) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992464) (lf 1153029267081691162) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 9298167918430513791028) (lf 12416524453) (lf 12416524453)) (node (lf 52232238784527) (lf 124807187480602) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023635) (lf 120958896832544) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 13825064967) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 9371927886321861476428) (lf 1466419) (lf 1466419)) (node (lf 12691900403601361141784) (lf 140749837197368) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14093884496544902529086) (lf 1153035866164822072) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 46731190542357) (lf 12080021532) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124557991190806554) (lf 125358956118106) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 990893082486964236) (lf 843875) (lf 843875)) (lf 3260709)) (node (node (lf 10738679950) (lf 7600869300864496861228) (lf 10738679950) (lf 10738679950)) (node (lf 4899528773) (lf 1022405085738827788) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1044938477575929876) (lf 1958125) (lf 1958125)) (lf 3227993))) (node (node (node (lf 1220741) (lf 837764097616855084) (lf 1220741) (lf 1220741)) (node (lf 1400971) (lf 927843783457488954) (lf 1400971) (lf 1400971)) (node (lf 1071971074416623758) (lf 1022431475360464928) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852564565) (lf 140752253616160) (lf 7852564565) (lf 7852564565))) (node (node (lf 1215980696489771014) (lf 138547391594580) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 31339638464533) (lf 1035941170838667342) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 1022425980218163268) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 140751448539216) (lf 3195139) (lf 3195139))) (node (node (lf 1253527) (lf 1008918473160097820) (lf 1253527) (lf 1253527)) (node (lf 4228325425) (lf 139653278580836) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229124) (lf 1153040261258608652) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391797)) (node (node (lf 12013838499) (lf 94566053740588) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 1022398488803180558) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 1153049057888632852) (lf 8389501029) (lf 8389501029)) (lf 3473761))) (node (node (node (lf 335897) (lf 927840488345157684) (lf 335897) (lf 335897)) (node (lf 103915728511141) (lf 981886980865081402) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573325) (lf 124805576376356) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872496543863466033208) (lf 140752253665318) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3288473613) (lf 1106040) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 9371954909019137376334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034767) (lf 1044959922079203408) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326221) (lf 17180639294) (lf 3326221) (lf 3326221))) (node (node (lf 14563877015) (lf 7516880924) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 9371972930014716657754) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1153029266276384782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375425)) (node (node (lf 125906229469349) (lf 9371954890327439704108) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698537163) (lf 140754333843470) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 990882088310046746) (lf 7584211023) (lf 7584211023)) (lf 3457387))) (node (node (node (lf 1646761) (lf 12483354682) (lf 1646761) (lf 1646761)) (node (lf 16040468623) (lf 9298086866831360507980) (lf 16040468623) (lf 16040468623)) (node (lf 119860928987282) (lf 1022425978875985968) (lf 119860928987282) (lf 119860928987282)) (node (lf 208915598835820) (lf 1153030368069730352) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1543675923) (lf 125353252028516) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 16912449620) (lf 8120639541) (lf 8120639541)) (node (lf 141302345474265) (lf 7969660049559096819724) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293463) (lf 140752254009424) (lf 3293463) (lf 3293463))) (node (node (lf 14698373275) (lf 123152819290140) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 1144037459111116896) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542568) (lf 6789140490831622602772) (lf 128108541542568) (lf 128108541542568)) (lf 3260743)) (node (node (lf 1384489) (lf 927840486801653812) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1022405086409916438) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312604388730732592) (lf 1153040262198132762) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 1026919679140855860) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465358) (lf 1022435873004388378) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859795) (lf 120957016981536) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 113258758275150) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482931) (lf 8486529206778466173004) (lf 1482931) (lf 1482931)) (node (lf 123159866572952) (lf 124808529936464) (lf 123159866572952) (lf 123159866572952)) (node (lf 1153061709118619886) (lf 140752253812792) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 83418980840614172431630340) (lf 98963563118620) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126003273486385306) (lf 138553095848026) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892579) (lf 103363489021964) (lf 1892579) (lf 1892579)) (lf 3211559)) (node (node (lf 2214830105) (lf 9371756731943835041836) (lf 2214830105) (lf 2214830105)) (node (lf 5436416069) (lf 1022418279878557708) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 990899680093700116) (lf 1958115) (lf 1958115)) (lf 3391835))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 927843785336537146) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434573) (lf 124805307940896) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980549813) (lf 990888686051000356) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187983) (lf 14630469639) (lf 1187983) (lf 1187983)) (node (lf 101716973740197) (lf 119860592590926) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224362949183415074970) (lf 124807723860036) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 140751985410136) (lf 3514795) (lf 3514795))) (node (node (lf 2214797335) (lf 13825064988) (lf 2214797335) (lf 2214797335)) (node (lf 175926021652528) (lf 139653412798566) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074083391570215076) (lf 140746884366348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522869)) (node (node (lf 55528357437477) (lf 125355869110316) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560262142083443769540) (lf 1022407284896333838) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389500973) (lf 846773497035620374) (lf 8389500973) (lf 8389500973)) (lf 3391845))) (node (node (node (lf 1253511) (lf 981883683739484212) (lf 1253511) (lf 1253511)) (node (lf 130304812916909) (lf 1008908578629353530) (lf 130304812916909) (lf 130304812916909)) (node (lf 123709085556881) (lf 124807187578918) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 882808892869345328) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 17046741118) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 1035941171509903438) (lf 16577405095) (lf 16577405095)) (node (lf 1576312652513886286) (lf 1044959922616074328) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3260687) (lf 120959433162820) (lf 3260687) (lf 3260687))) (node (node (lf 12416458905) (lf 14630469660) (lf 12416458905) (lf 12416458905)) (node (lf 55530505183301) (lf 119854821408858) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498665) (lf 1153035863346249742) (lf 57731273498665) (lf 57731273498665)) (lf 3522881)) (node (node (lf 8412526037914533249156) (lf 1035922480349102124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 1022408384810631188) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1153018271965249562) (lf 16040911055) (lf 16040911055)) (lf 3408241))) (node (node (node (lf 1812045835) (lf 1135009369605242938) (lf 1812045835) (lf 1812045835)) (node (lf 1071953479747289230) (lf 1144026463994544204) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 48933972254741) (lf 138003474677808) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224653501) (lf 120958090985520) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10403094675) (lf 126452763656294) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 123152819290196) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 141302345474209) (lf 990874390789013516) (lf 141302345474209) (lf 141302345474209)) (node (lf 3277083) (lf 1044956074325377112) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 125351842578460) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151028807) (lf 9371981942711529554020) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108407095464) (lf 1153011674492731412) (lf 128108407095464) (lf 128108407095464)) (lf 3391821)) (node (node (lf 7046766631) (lf 98964100251700) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 1022424877619511318) (lf 130306960629901) (lf 130306960629901)) (node (lf 974947) (lf 140747823890458) (lf 974947) (lf 974947)) (lf 3473785))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 126455917625396) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 1044959918186889238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 990888685782564896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403029131) (lf 1035940073407561804) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 13691125836) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 124807187726392) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 120958897029176) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161207443) (lf 94563637493788) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115755) (lf 126451891093588) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214430691536) (lf 7674566187574735667212) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211553) (lf 140753058463838) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305586188) (lf 1144040757645852700) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 127007486173379) (lf 1144040757646000230) (lf 127007486173379) (lf 127007486173379)) (node (lf 909387) (lf 990893083023835156) (lf 909387) (lf 909387)) (lf 3244369))) (node (node (node (lf 1597603) (lf 5637373959) (lf 1597603) (lf 1597603)) (node (lf 10994520700901422022666) (lf 98964100481076) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405666967695) (lf 1022407286104293408) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 990906277968871456) (lf 8389599349) (lf 8389599349))) (node (node (lf 112711552835723) (lf 125353251864660) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466531) (lf 1035940072535146572) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 17181728956) (lf 1794139) (lf 1794139)) (node (lf 17249059068) (lf 120959433932868) (lf 17249059068) (lf 17249059068))) (node (node (lf 98966248267908) (lf 102260219002908) (lf 98966248267908) (lf 98966248267908)) (node (lf 139100906021037) (lf 15033368672) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280644) (lf 990899679556829196) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391789)) (node (node (lf 15100813457) (lf 927836086876094508) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 1022431474018287628) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 1153035863748902932) (lf 1663147) (lf 1663147)) (lf 3162463))) (node (node (node (lf 1368199) (lf 1135001673023848492) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292748) (lf 125356808634426) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62128917192781) (lf 1022413883442593828) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 140750106165284) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695887) (lf 15301910628) (lf 1695887) (lf 1695887)) (node (lf 134702591025317) (lf 13825409102) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103322218701) (lf 124809335324742) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 120960238354494) (lf 3227913) (lf 3227913))) (node (node (lf 5972893717) (lf 113257214492700) (lf 5972893717) (lf 5972893717)) (node (lf 97322144410151951708749891) (lf 17046683768) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108202919607636519910162470) (lf 1153011674090078222) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3359035)) (node (node (lf 88255274414891845003001860) (lf 8265123224305089069100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521091) (lf 1022424877082640398) (lf 6107521091) (lf 6107521091)) (node (lf 16980484301) (lf 120956345892886) (lf 16980484301) (lf 16980484301)) (lf 3359079))) (node (node (node (lf 1384581) (lf 98964099989511) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 102262635364410) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 140752723427366) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056379) (lf 103365904941104) (lf 2056379) (lf 2056379))) (node (node (lf 10805715085) (lf 119855693824090) (lf 10805715085) (lf 10805715085)) (node (lf 135252279705766) (lf 1144027563506466894) (lf 135252279705766) (lf 135252279705766)) (node (lf 53332690018337) (lf 17181728988) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277077) (lf 120959567380550) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 983068) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115941660810297348) (lf 1026943867859796064) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 1153049057485979662) (lf 66528037642341) (lf 66528037642341)) (lf 3227973)) (node (node (lf 10847144904496058220550) (lf 7600977391653600460852) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386380) (lf 1022425976996937748) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913489) (lf 140750106083354) (lf 62129856913489) (lf 62129856913489)) (lf 3539313)))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (node (lf 12416524455) (lf 139650057355316) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784587) (lf 1022408385213284378) (lf 52232238784587) (lf 52232238784587)) (node (lf 2007251) (lf 882808891795603488) (lf 2007251) (lf 2007251))) (node (node (lf 11476885643) (lf 1144026464598868044) (lf 11476885643) (lf 11476885643)) (node (lf 11879686313) (lf 8265123241897275113548) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769417) (lf 1022435875017654328) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 140749836894264) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 1144008871808172060) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 138546787582036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214162190496) (lf 846773496364531724) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3178789)) (node (node (lf 10403111055) (lf 139646433427484) (lf 10403111055) (lf 10403111055)) (node (lf 1035941177416278150) (lf 1022398488668962828) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1007659) (lf 936852086518841364) (lf 1007659) (lf 1007659)) (lf 3490133))) (node (node (node (lf 303109) (lf 8926461980) (lf 303109) (lf 303109)) (node (lf 11611234443) (lf 112162668904506) (lf 11611234443) (lf 11611234443)) (node (lf 936862535504150670) (lf 124807187529760) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566565) (lf 1153040262600785952) (lf 8389566565) (lf 8389566565))) (node (node (lf 918828891447050372) (lf 8926462036) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 1144026463994839116) (lf 1482805) (lf 1482805)) (node (lf 12765696388194831515674) (lf 15235514430) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249042656) (lf 972891881338503248) (lf 17249042656) (lf 17249042656))) (node (node (lf 152833727062022) (lf 927853678659469340) (lf 152833727062022) (lf 152833727062022)) (node (lf 138551150198956) (lf 15301738596) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705812644005) (lf 1153035863212032012) (lf 134705812644005) (lf 134705812644005)) (lf 3522861)) (node (node (lf 3422871587) (lf 927836088755142700) (lf 3422871587) (lf 3422871587)) (node (lf 15638012103) (lf 124803965763596) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 1044956069761974292) (lf 8389533805) (lf 8389533805)) (lf 3375457))) (node (node (node (lf 204817) (lf 1144008872412823596) (lf 204817) (lf 204817)) (node (lf 103915460059301) (lf 138550948364346) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901283135817486237712) (lf 1022431475628900388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66527500640313) (lf 990888686185218086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288473615) (lf 1089648) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 981897975981359182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1135030266232520908) (lf 1022435876628267088) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195149) (lf 14764720190) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 688156) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 9371954915616207143002) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 1153022669206519822) (lf 135805324288167) (lf 135805324288167)) (lf 3506491)) (node (node (lf 125905692565667) (lf 9371927868729675431980) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698520779) (lf 124809334865934) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 846764701210902554) (lf 1957999) (lf 1957999)) (lf 3359083))) (node (node (node (lf 1646737) (lf 918836587491065914) (lf 1646737) (lf 1646737)) (node (lf 11879669903) (lf 8043708269816829296716) (lf 11879669903) (lf 11879669903)) (node (lf 6107586579) (lf 103365905178672) (lf 6107586579) (lf 6107586579)) (node (lf 208915598884980) (lf 140749300023344) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14027071633) (lf 1035953267681312868) (lf 14027071633) (lf 14027071633)) (node (lf 135251876954262) (lf 15435874388) (lf 135251876954262) (lf 135251876954262)) (node (lf 1585320401457250336) (lf 140753059471464) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211543) (lf 1153040265822011472) (lf 3211543) (lf 3211543))) (node (node (lf 14698111123) (lf 1026940568519524380) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 1035951067651424352) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642281) (lf 846764700808249364) (lf 66528037642281) (lf 66528037642281)) (lf 3162439)) (node (node (lf 15503515811) (lf 927840484922605620) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 124804502634516) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 990906277566218266) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 9371954894725486215220) (lf 15637749925) (lf 15637749925)) (node (lf 52232104534087) (lf 1022424877887946778) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023603) (lf 103364831199264) (lf 2023603) (lf 2023603))) (node (node (lf 24740957921293) (lf 13825531982) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959857203) (lf 8412724216084984234060) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987383320) (lf 140752723574840) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902398014) (lf 1153040264211398712) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46732801187861) (lf 1008905279020367900) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648923) (lf 126458467762266) (lf 103916399648923) (lf 103916399648923)) (node (lf 811075) (lf 1153022669072302092) (lf 811075) (lf 811075)) (lf 3309861)) (node (node (lf 10738647182) (lf 810742496564248620) (lf 10738647182) (lf 10738647182)) (node (lf 5436416071) (lf 1022407284762116108) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 140750106034196) (lf 1941731) (lf 1941731)) (lf 3277145))) (node (node (node (lf 1351813) (lf 94566926155820) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 113262180548666) (lf 12550758563) (lf 12550758563)) (node (lf 1071970524325265550) (lf 1022435873407041568) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852564533) (lf 140748226543648) (lf 7852564533) (lf 7852564533))) (node (node (lf 9961593089371192508422) (lf 139647037456468) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363716797751741530148) (lf 113257214541902) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1126020867820241098) (lf 1022431477776384068) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293443) (lf 120960776110168) (lf 3293443) (lf 3293443))) (node (node (lf 1237139) (lf 112157702848540) (lf 1237139) (lf 1237139)) (node (lf 4228325409) (lf 15435956326) (lf 4228325409) (lf 4228325409)) (node (lf 9003074085041039229092) (lf 120955675066380) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424565)) (node (node (lf 8338730055520019054755) (lf 1144008871808499756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 1022399588314824718) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 990876590483390486) (lf 7315693645) (lf 7315693645)) (lf 3490145))) (node (node (node (lf 598057) (lf 98964972666932) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 9298140900131284402234) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 1044959919126413348) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496542763149099064) (lf 846777896827027504) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5435957261) (lf 16912523388) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 1026933972255146062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825498701915) (lf 140752723771472) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 140753058463806) (lf 3162383) (lf 3162383))) (node (node (lf 10805780629) (lf 8053751836) (lf 10805780629) (lf 10805780629)) (node (lf 46734412128323) (lf 1035947769116541018) (lf 46734412128323) (lf 46734412128323)) (node (lf 1908841) (lf 990900779202691086) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 125906229502117) (lf 1026915280557473836) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 1022401787740766228) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 990883187821690906) (lf 8523735143) (lf 8523735143)) (lf 3539307))) (node (node (node (lf 7379454317793767374980) (lf 1026922978548154426) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040386703) (lf 9371873843126332932172) (lf 16040386703) (lf 16040386703)) (node (lf 48933972369477) (lf 1022431476434206768) (lf 48933972369477) (lf 48933972369477)) (node (lf 141304224719069) (lf 1153035865627951152) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1812111379) (lf 125352379449351) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119913) (lf 17046683732) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890961569) (lf 990873291277369356) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326231) (lf 140751447769168) (lf 3326231) (lf 3326231))) (node (node (lf 981886983751221386) (lf 1135030259721961500) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878448541828) (lf 9372081019704308629600) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1049465172316979368) (lf 846766899831537684) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293511)) (node (node (lf 2751782949) (lf 9371873829932193398836) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 1022407285433204758) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 120956614590490) (lf 974965) (lf 974965)) (lf 3408249)))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9371972909123995729972) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 124809334964250) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859763) (lf 140748226281504) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 113258624122958) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550840499) (lf 1026932872743518284) (lf 12550840499) (lf 12550840499)) (node (lf 15034163352) (lf 124809066807384) (lf 15034163352) (lf 15034163352)) (node (lf 1153061709118619886) (lf 140749837156408) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 810731505810817156) (lf 98964099989532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 139652607492186) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859779) (lf 1044938477039058956) (lf 1859779) (lf 1859779)) (lf 3227943)) (node (node (lf 2214830097) (lf 102266124582956) (lf 2214830097) (lf 2214830097)) (node (lf 5973286981) (lf 124807187365900) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 882786897133862932) (lf 1958091) (lf 1958091)) (lf 3440987))) (node (node (node (lf 319495) (lf 1026915281966759980) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 12482936890) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523155985) (lf 1044959918857977888) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443547829) (lf 1153018272636338212) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892722831) (lf 14630838362) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447589) (lf 123159127523406) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126020317460381850) (lf 1044959921273897028) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 127558114312296) (lf 3547567) (lf 3547567))) (node (node (lf 3825410071) (lf 981897974504865820) (lf 3825410071) (lf 3825410071)) (node (lf 175926021652512) (lf 983152) (lf 175926021652512) (lf 175926021652512)) (node (lf 1892455) (lf 1153049057351761932) (lf 1892455) (lf 1892455)) (lf 3178809)) (node (node (lf 55528894308389) (lf 11543642156) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1022408384407977998) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 990888685111476246) (lf 7315497005) (lf 7315497005)) (lf 3424613))) (node (node (node (lf 1384583) (lf 1026919680013271092) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 9371954898024021098554) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322191048) (lf 1022424878693253158) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007675) (lf 891816092124102704) (lf 1007675) (lf 1007675))) (node (node (lf 9731956877) (lf 17046683655) (lf 9731956877) (lf 9731956877)) (node (lf 16577405079) (lf 1035941172046774350) (lf 16577405079) (lf 16577405079)) (node (lf 1576329145255452762) (lf 140752723837016) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3326223) (lf 1044956072983199812) (lf 3326223) (lf 3326223))) (node (node (lf 14563942553) (lf 15033171996) (lf 14563942553) (lf 14563942553)) (node (lf 55531042054213) (lf 1135026961187209306) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642343) (lf 1153040261392826382) (lf 66528037642343) (lf 66528037642343)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 9371981911925203976236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 1022413882368851988) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958119) (lf 990893083426488346) (lf 1958119) (lf 1958119)) (lf 3441009))) (node (node (node (lf 2885787659) (lf 13691297868) (lf 2885787659) (lf 2885787659)) (node (lf 130853696258190) (lf 119860458373196) (lf 130853696258190) (lf 130853696258190)) (node (lf 64327403610133) (lf 124806381682736) (lf 64327403610133) (lf 64327403610133)) (node (lf 141304224522429) (lf 1044956071641022512) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013707411) (lf 1144040757645852679) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 1035953265466703956) (lf 12416622761) (lf 12416622761)) (node (lf 141302345441489) (lf 846761401736445964) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375389) (lf 140752254074968) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 125352379449372) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027628456416746422278) (lf 1144039658134306916) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 909421) (lf 6789194534027151147028) (lf 909421) (lf 909421)) (lf 3457357)) (node (node (lf 3288670245) (lf 1144013269855010868) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 1022425977131155478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 1153049058291286042) (lf 974931) (lf 974931)) (lf 3539321))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 12080513076) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 140752723296278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 1153018272367902752) (lf 2023669) (lf 2023669))) (node (node (lf 11476770955) (lf 112159112429644) (lf 11476770955) (lf 11476770955)) (node (lf 7583703081) (lf 13691191372) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769429) (lf 1022424879901212728) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445872513900345000124) (lf 1044938479991849016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013756563) (lf 11543085084) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1144040757645852756) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013430876934635680) (lf 990879888347234316) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244321)) (node (node (lf 10805797015) (lf 8053981212) (lf 10805797015) (lf 10805797015)) (node (lf 927851487757353094) (lf 139646433427568) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 909355) (lf 8560117993903508357140) (lf 909355) (lf 909355)) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 1105948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417387) (lf 1144013269855240244) (lf 1417387) (lf 1417387)) (node (lf 113813078204559) (lf 1022408385615937568) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131109) (lf 936836689732173856) (lf 8121131109) (lf 8121131109))) (node (node (lf 774698310208405636) (lf 126452763508820) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466515) (lf 9371981929517390020684) (lf 1466515) (lf 1466515)) (node (lf 12765696389844703002698) (lf 17181925564) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304291885280) (lf 1044942878306795588) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1237015) (lf 12482723868) (lf 1237015) (lf 1237015)) (node (lf 139100905971885) (lf 138553498501216) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280612) (lf 882782499087351820) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440941)) (node (node (lf 123156108083344) (lf 113261241024556) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490512069) (lf 1022435872064864268) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 990910675210141716) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3277151))) (node (node (node (lf 1630343) (lf 1144008871808172037) (lf 1630343) (lf 1630343)) (node (lf 11068532857727317475340) (lf 126456320278586) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62127843418129) (lf 1022418281489170468) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089207) (lf 1044956070835716132) (lf 2089207) (lf 2089207))) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 138552290541646) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232520908) (lf 124807858077766) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260681) (lf 140751447654462) (lf 3260681) (lf 3260681))) (node (node (lf 3825475609) (lf 113257751363612) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 139654889193596) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 1153012773601722382) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 88255274414894044227608580) (lf 8412697176895033917484) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107521035) (lf 1022425976594284558) (lf 6107521035) (lf 6107521035)) (node (lf 16980484269) (lf 1153040261929697302) (lf 16980484269) (lf 16980484269)) (lf 3408231))) (node (node (node (lf 1646725) (lf 1135006071070359604) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 1144016568390189114) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229187940496) (lf 1022418282294476848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2072701) (lf 1044938479454978096) (lf 2072701) (lf 2072701))) (node (node (lf 11879456909) (lf 119855693889626) (lf 11879456909) (lf 11879456909)) (node (lf 135252279705750) (lf 14630469716) (lf 135252279705750) (lf 135252279705750)) (node (lf 53332689952801) (lf 17181925596) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293461) (lf 1044956073117417542) (lf 3293461) (lf 3293461))) (node (node (lf 10404224881745549475850) (lf 16912449564) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 97926681115943860034904068) (lf 1026943868396666976) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454227529) (lf 846761402273316884) (lf 62129454227529) (lf 62129454227529)) (lf 3260741)) (node (node (lf 1324114368224616454) (lf 112162266251316) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 12249124496039062568972) (lf 1022431474555158548) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856716849) (lf 120956614328346) (lf 62129856716849) (lf 62129856716849)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 8265123228703135580212) (lf 15637749927) (lf 15637749927)) (node (lf 52232238784583) (lf 1022413882771505178) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 936852087324147744) (lf 2007219) (lf 2007219))) (node (node (lf 13624369291) (lf 13825064965) (lf 13624369291) (lf 13624369291)) (node (lf 11879686289) (lf 8412697194487219961932) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769369) (lf 124809335210040) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 990899682509619256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46731190509587) (lf 918833285130780700) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957843482) (lf 139646433427540) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859683) (lf 990888684440387596) (lf 1859683) (lf 1859683)) (lf 3195173)) (node (node (lf 87971266216078) (lf 1144052852273938460) (lf 87971266216078) (lf 87971266216078)) (node (lf 1035941177349128326) (lf 1022399588180606988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 614443) (lf 120958896734228) (lf 614443) (lf 614443)) (lf 3178841))) (node (node (node (lf 565253) (lf 138547391594524) (lf 565253) (lf 565253)) (node (lf 1400995) (lf 8265060181606887161914) (lf 1400995) (lf 1400995)) (node (lf 8781587041621250719886) (lf 1022424878290599968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566549) (lf 120957017243680) (lf 8389566549) (lf 8389566549))) (node (node (lf 918828891648401540) (lf 8053751815) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579237) (lf 13825114190) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825607806998102042) (lf 16846127166) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 114361826525264) (lf 3162371) (lf 3162371))) (node (node (lf 152833659912198) (lf 112155823800348) (lf 152833659912198) (lf 152833659912198)) (node (lf 138551150149804) (lf 15301804132) (lf 138551150149804) (lf 138551150149804)) (node (lf 128108474179749) (lf 990910674673270796) (lf 128108474179749) (lf 128108474179749)) (lf 3309873)) (node (node (lf 87650737709102135901454371) (lf 9371873825534146887724) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14027399365) (lf 1044959917515800588) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 140752253517844) (lf 7584194637) (lf 7584194637)) (lf 3408225))) (node (node (node (lf 335889) (lf 837768495663366196) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 139650460008506) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 1022435873675477028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13872496543863466164312) (lf 1153018272770555942) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957263) (lf 983045) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 981897976518230094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138553297944780) (lf 124809335406672) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244301) (lf 127558113624126) (lf 3244301) (lf 3244301))) (node (node (lf 10805780631) (lf 125351037141020) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 1026940569324912730) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 140750105985038) (lf 128108608413863) (lf 128108608413863)) (lf 3522875)) (node (node (lf 125906229436579) (lf 1008900882047959084) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980235) (lf 1044959917650018318) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 990879889286758426) (lf 7584211047) (lf 7584211047)) (lf 3391851))) (node (node (node (lf 1384601) (lf 102263507550266) (lf 1384601) (lf 1384601)) (node (lf 11879637135) (lf 8486430127586663841868) (lf 11879637135) (lf 11879637135)) (node (lf 14698569923) (lf 138001327194160) (lf 14698569923) (lf 14698569923)) (node (lf 208915598884972) (lf 990899681972748336) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14027202705) (lf 125353251962980) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 917588) (lf 1515577) (lf 1515577)) (node (lf 1585320401054597152) (lf 6789068428839538032652) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227927) (lf 120960238469200) (lf 3227927) (lf 3227927))) (node (node (lf 12550627467) (lf 1144034160575987740) (lf 12550627467) (lf 12550627467)) (node (lf 918844288368394372) (lf 123153356292192) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659625) (lf 990879888884105236) (lf 128108608659625) (lf 128108608659625)) (lf 3211591)) (node (node (lf 15503515811) (lf 113261777895476) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849485) (lf 1044959918052671508) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510795824) (lf 1153035864151556122) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506547)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 8486529193584326639668) (lf 12416589993) (lf 12416589993)) (node (lf 52232104501263) (lf 1022425977399590938) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056419) (lf 1044938478381236256) (lf 2056419) (lf 2056419))) (node (node (lf 42333143965709) (lf 1026933973664432206) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959840803) (lf 1008918474234003532) (lf 3959840803) (lf 3959840803)) (node (lf 103972048137830297449857048) (lf 124807724630084) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14093884496544365527102) (lf 120958627856440) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 83417800140907063963435012) (lf 1026919677798285340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126003273486450858) (lf 14630649946) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 811043) (lf 972880883000999948) (lf 811043) (lf 811043)) (lf 3326245)) (node (node (lf 10335993998) (lf 98967589650476) (lf 10335993998) (lf 10335993998)) (node (lf 5973286983) (lf 1022408384273760268) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 120956211675156) (lf 1941707) (lf 1941707)) (lf 3342681))) (node (node (node (lf 1613957) (lf 94563637493767) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 8265069188806141919290) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 124809335013408) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 1153049058693939232) (lf 7852433461) (lf 7852433461))) (node (node (lf 1216014781417381894) (lf 14630469637) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11363716797751741530132) (lf 113257751412814) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1126020867820241050) (lf 1022435875822960708) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326211) (lf 118759873036376) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 112158239719452) (lf 1253401) (lf 1253401)) (node (lf 4228259873) (lf 15436021862) (lf 4228259873) (lf 4228259873)) (node (lf 8707908163813707907236) (lf 1044956069225103372) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473717)) (node (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1022401787338113038) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 990879889018322966) (lf 7315693613) (lf 7315693613)) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 98961684070407) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 8412724206189379584058) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573265) (lf 140752723410980) (lf 123709085573265) (lf 123709085573265)) (node (lf 1024123) (lf 990893084902883376) (lf 1024123) (lf 1024123))) (node (node (lf 3288604689) (lf 16912539772) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 1026933972792016974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701903) (lf 124809335472216) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 8560226106682844512324) (lf 3211535) (lf 3211535))) (node (node (lf 12416393365) (lf 138546787287068) (lf 12416393365) (lf 12416393365)) (node (lf 55531042021443) (lf 9298194960918998990938) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243941) (lf 1153030365788028942) (lf 62129454243941) (lf 62129454243941)) (lf 3473729)) (node (node (lf 6641602578041397330052) (lf 9371972904725949218860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504387) (lf 1022405086275698708) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 846773497304055834) (lf 8523735119) (lf 8523735119)) (lf 3285391))) (node (node (node (lf 1138699) (lf 102263507779642) (lf 1138699) (lf 1138699)) (node (lf 96768433111182) (lf 13690896460) (lf 96768433111182) (lf 96768433111182)) (node (lf 48933972369429) (lf 1022435874480783408) (lf 48933972369429) (lf 48933972369429)) (node (lf 141304224719037) (lf 990910677089189936) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1812127763) (lf 1135032459349426276) (lf 1812127763) (lf 1812127763)) (node (lf 8120639529) (lf 119854284357716) (lf 8120639529) (lf 8120639529)) (node (lf 141302345474257) (lf 666609716973174796) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195163) (lf 1153049061915164752) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 1144037459110920220) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878649892996) (lf 1035953266137808996) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1049465172316979368) (lf 7231862348601457147924) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342663)) (node (node (lf 3288670247) (lf 12080283700) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 1022413882503069718) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 1044956070164627482) (lf 958547) (lf 958547)) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 98964972404764) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 1035926877858742324) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 124804905287706) (lf 114912858300559) (lf 114912858300559)) (node (lf 1728691) (lf 1153029267484344352) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 1089620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 1026932873280389196) (lf 12148170915) (lf 12148170915)) (node (lf 14564262040) (lf 15235514556) (lf 14564262040) (lf 14564262040)) (node (lf 140754603163886) (lf 14765490238) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 83572884127876) (lf 1144013269854748700) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126002723126591642) (lf 125359358771296) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859747) (lf 140750105968652) (lf 1859747) (lf 1859747)) (lf 3309863)) (node (node (lf 6509830173) (lf 112161729380396) (lf 6509830173) (lf 6509830173)) (node (lf 7047028805) (lf 124803965501452) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 8560172037099036901396) (lf 1958059) (lf 1958059)) (lf 3473755))) (node (node (node (lf 581639) (lf 1035922481221517356) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 102262635135034) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 140752723378208) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 846777896021721124) (lf 2023543) (lf 2023543))) (node (node (lf 1171595) (lf 15033171973) (lf 1171595) (lf 1171595)) (node (lf 103916265447573) (lf 125358150811726) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709890977997) (lf 140752723673156) (lf 123709890977997) (lf 123709890977997)) (node (lf 3383707) (lf 17181671612) (lf 3383707) (lf 3383707))) (node (node (lf 5972893719) (lf 1008919572671741980) (lf 5972893719) (lf 5972893719)) (node (lf 175926021586976) (lf 16912449648) (lf 175926021586976) (lf 175926021586976)) (node (lf 57731273252903) (lf 1153002877996924942) (lf 57731273252903) (lf 57731273252903)) (lf 3277113)) (node (node (lf 55528894341157) (lf 11543707692) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302231115) (lf 1022413881966198798) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 1153018271696814102) (lf 16980484325) (lf 16980484325)) (lf 3457381))) (node (node (node (lf 1646727) (lf 1035926879268028468) (lf 1646727) (lf 1646727)) (node (lf 130304812884133) (lf 1026922977138868282) (lf 130304812884133) (lf 130304812884133)) (node (lf 8265082710607389065360) (lf 1022425978204897318) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2072827) (lf 936852088397889584) (lf 2072827) (lf 2072827))) (node (node (lf 10805715087) (lf 17046757502) (lf 10805715087) (lf 10805715087)) (node (lf 12013854871) (lf 9371981930616901648462) (lf 12013854871) (lf 12013854871)) (node (lf 1576329145255452750) (lf 15235514462) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3178773) (lf 140750642462788) (lf 3178773) (lf 3178773))) (node (node (lf 14564139161) (lf 15301640220) (lf 14564139161) (lf 14564139161)) (node (lf 55531042086981) (lf 1135026961187274842) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 120955809284110) (lf 62129454243913) (lf 62129454243913)) (lf 3424579)) (node (node (lf 8412526040113757855876) (lf 1144008871808729132) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 1022418280415428628) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 1153022670011826202) (lf 17114718415) (lf 17114718415)) (lf 3457393))) (node (node (node (lf 5033271307) (lf 13691314252) (lf 5033271307) (lf 5033271307)) (node (lf 130853696225422) (lf 123158993305676) (lf 130853696225422) (lf 130853696225422)) (node (lf 12544308436063486623812) (lf 1044959919931719728) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139104664395965) (lf 140752253747248) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161191059) (lf 138547391594608) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 125352379449428) (lf 12416622745) (lf 12416622745)) (node (lf 123709622460577) (lf 990876589812301836) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 140751984640088) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635348) (lf 1144039658134208540) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 98531217785703672605851654) (lf 1144039658134372452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 846773496901402644) (lf 893003) (lf 893003)) (lf 3490125)) (node (node (lf 3825541157) (lf 119858847760436) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 1022431474689376278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 1153011675298037792) (lf 974899) (lf 974899)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p29875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412e70c8e89067239a2824c5d50a85411e020804504f5411628f85a303b6099a821c645167141066ed81791a21407e00f83d5203d40fe6908d9702fa386a81ec15d034d40ee0bb817d19fd40e66d5817d1a6937a61af8d9b9b3637a40bd8d248ce3195c33848119e261ee23a2c65710211afe35f8744a06f18b42d9866b8cae19aa394c7e10e5140d67228d9505663a22819c3c31e293e160bd8c088cdb195c336424b8496169a6e6cd711a1205ec6e848118cd63e1440847818fc21e02681ccfd1a0605ec6e64cfd82ee05f467e46718ce21d12818c29505691efe15a87bf0fc21cda7a3cf470c09318e0fa8c62a047015c81180a0a05f08c4140502d8fc21efa358c0390d6140ae2ea85408d8b1fc43628056a053113c801d00300ad402602b90090381409e3de87f9101140963c786eb8ffe1baa809c15b20251fa640387e90c0940660d090190ddd1e463c886e190021b82811d0170d8504ae079812aa043408426984d51591408659484d915793de626b8aba8d9b3de4366501f871610d280ec043008a0bb23f5c7f90fd61812399c8070e651e4e3f88792a0371c0c36ac7ff0da940663f887069ff73fec58d501790021b3280ac15d202703ac03a501180860114174500f86a611fa471c8e311c201d2806c4d9157d402e02b81c32013000c361500789f2069a363c0570d8e1e52801d0030d8940163c990038fe21e12800c04105011c463f887109fff038c03a4ffd82be01d27fdc4d9158d3fe610f830e9e9f3c543178f4e9fef0c3c3a784ae9feb0d3c1c34ff38b7619ba34ec6610bc21a723a7c74f0eba1e8a34bc65b09aa1a5a7a6c65d02ca3d327f8c75d0e9d1f2e3f087ca8d2f0cc434b481190221d14349c6590d2617fc1854fef9e7e200a7f6c5ed050609e27f5c0ef08ce3fa603982909fcf1994342860f062d3e5e2d88f969f5b19142ea86908f6b1ed47d64fe58ae63f8e10b83009fc30f241fe4fdf876601d27eec6c700ad3c3633285a5046a08dc78647418f521d027edc54f0aed1afe35f87229fb3174434847d38fa616427ebc4c10d0e183425a4fb98cca187c15482ab1f7212f2402c46f004d1ae635c88049f1b10ec2f7479b8cb6204440a86bf0d72200c3cd8f8d0afe19ba7eac2311f810c7e33282310bc21a8430a831e9fa70314218479990261e627d6c65b095612a42c28fac9fa3196434b4fcf8f5e13b27a8c5d70d2d1ed632b8811102a1afc35c88030f363d4235dc6bb0f693c663328f18893b1994151831889331264038849c9f9b19947834fcb87aa0f4401346698cb219a47c88fc98cb219142ea86928a8f144c2a34fc78b7219ce31786729f8b083c10485348f9b1afc3e685909f871dfc3db872a8f431aec3d04fc1854605847dfc665063d3ef626c86590bee19a440186bf0f32204479745f789b20f0c2eb86590bea17dc3488463094d3eee403879a9f730f5c0134fb784563c8a1e5c3cf0796009a7dac69108c7118c3cd4fb38c420d4604783510212009a7d8c2850bd93ebe3e488169f5b17f43484fab8a3a147c0134fa98cca0a8c18f4fa790161df63f0877c9f4b13142e286889f4716c421d83bf01320f927d0c5ed1f3f201440387da8d631ac436a80b49f3b3c4c3ec4f9b8ba23e6632c86929f2f0a142f74f958a3218e42df85349f270314118827c9f233e1440847c98ff21f223e7c7cf0b213e3e21b85ee9f1b196c25385f70cd93e2e2cd85931f151a4632c86909f1718e429a4f8982be0c027c3c7991f0b204c4014f8381f20482363c7d70d8d3e061538621020a0b9a7bfc34707110b5e01a82090362076a166c2cd0c1e0b5a7bec0eb034d029e0188259014d3dee3708f7990021c127bbc0ff01fa1882025c04f009601ec04d4f75853a0c5a7b9c0890466169a7b8c29b05cd3c263248f089c430e5c1d08e209edf06c40ec4f6d808e0d341e483869ed7146428e83709ed3082c10482649ecf30c41ca8c329ecb0e9c1d483fc9ec7199411585a69ebb089c7ae4261806209841fb80aa9ec301141068074823b03ec0ab811c9ebf089c2e483cd0b4d3d762ee827a9eb7011c1d680749c6f38dc2f48e289eb309641484f578e1e02a47aac5c904c91c3e01880a68007200438740018012000c000805706fa1b043b6c7ff0ed93d4e22c80748ce31afc40186709ea312a425585f71e9f15fc3384f4d8622180c2564f4b8cbe16fc31c86849e930edc03a4f478fd61fe43a44f4581f2048a793c6631e4d3d0e2f184349e8305b40b880269e7f204c3a24f3d831a0bb2231c6b91029117622e806d08c53c2e78584bc9e7710e42764f358cc605cc79a4f338cca3cca79cc227018a09f2123c5bd048d3cde3328f3585463cce118831e8a6714642994f318dde1fc436c4f2f8cb2175c1e186910bfa129a796c65f0b8a0f34345860d09751d6e40e833f0d7b1af43ad4f2b9e261eb2794c66f0b020c2a793c3d309693c9631885bb0cd53c8e33282a3062d3c8640a8747900e1d1a123c099048d3c661518f189e3f0ecc2bc457d8cb21e643cd86bf0d72200c40a86690afa1a4278ec6d50ffe1e0a78dc6651e3308c418b47cf900e1f3a78bc62b05e6194a78ac65b08d2129a789c81310213c4604c8d029e1f02640c04f0d89763c2e2378471004d3c2628d85dd03e2154a783c6470d4115ce034806f052115c62b880730ae5) (ReplayFast.packedGroup 6 0x43e62ff830aa1ef03dc09450f582ae0afc18050f3810202d2878c6ef025135de015802f005a35da877c6490aa543b61d08cd2a1d706a40f24c619986318429f8cdaa1d31c5436150e780d601a418050e5a1ca28a431b8b0ea1cb18a431589fc9e2b0e9c78a50e38452169a870c7a5102d437e0d481c0a1bb09540ec50db86e60ff286ccfd11e5613b286bc15902494356115831aa1a7039405750d18dc21bb2867c735056d433631d8323053a1a142cc831ca197045415b50c988722a12863c96315de045450350c584023f72861c6250cd914a62da8528a1830a5418650bf87820f9a37ec7990df942f63208694a1772bbc2438b3ca173171c1928684a16f07c417650b58bfa16142534a31947610e451850b38b8e1a12858c069023d42be0df86350a4d42b6317866ca15718ec34250a98c861faa853c22704f9429631e8620a147089c2d350a18b6616ec4ea509f88d212a284ec5e10d4114a61af8528a137075416a50998a420d8a82ac63d20a9425e31e8532a12b020c01350938c6219aa848c1d50a69423e14e8318a11b18c4336508b8d96200a844c6c50db1421e0728400a10b01b41b8508380d2119a12fc25f0b4d42060ea85c30a7541fe191868aa0fb0a54188507b8bc6169a801cf2b09d51136801844c8afb1904312857ca0f31ae4335507784563dd283ac4690fd93d5e1e68f568a1712fc285457d8afa129c2bf858520e719ac7c886908fdb18bc3f6857d094e2054839475d8eba1e12839c5850d2141c67c8866a9fdf19ac7f7830ca0df1314815506d88f636c2835c3610ed6015a834c5bf0c721a0a833c64f0f0f1e1c3f950458b7e4112832c6b90fe9418e10d8574a0c3189c2ac8650a0bf086c2bc505d8d861c7c0f1505b82ae048282ccff30955415e2ac8f2f8b6a3cba82ac1d5059d414e2dd866a8fdb3eec35c87eca09304a437586b6a08b18e4299502b8b8a1a0a811c5970d05407e2f0869e8f1b1e343e050138b7219aa7fcc5c509861a0a7fbcf870cd93fce7c3866a9faf0f4c26084b49eb317143424f57897e12d20efc21103bd3d3e1e184a69e9b18a4243864e9e5f0d7c2924f29843215e2216c59d08593c561a3838a9e171abc35b481387823c52403c03f20a5200601490228fff19747fb47f98cae3ca23fbc51920891fc600b901e8fdf0f047a647ed8cae3d3a3f3c6631e151f860188f568fbf198c7eb47d789b23cba3eac513209104ae01d812a8fa7144c81547d1842e404a3e2c65d1ff11ef632b8ff28f77039c7ac45458a261512187c65d061d14962888524822f00ac08b45418a2615020e1c02d0385071601681c4838300b40e04363805e0d8a1b0c02f06c10d960178364813f00a404f409b8052026a04ec0290139028601480a0825f00ec097412d807604b2094c03b0251046e015811a816700e405940b5807202d205cc039017102de01c80b683cb00f40f241e3807a078a1b3c02f06cd071e01681c683cf00f40f34119805604621bfc03f06fd0e0601f838086fb00fc1be4383807e0e0a34ac6590d29150e28985428e4b201c392477b900e1dea3dbc8070f751b2e40986ca835f204c0d7478790261f123b3c7d70ecd1c4e3eb87128da31f5c36846db8fae1b6a3b9c7d70f0d1dc63eb87728ecb1fc43b2471d8fe21c72377c7f10ddd1b8e3f886e28ebb1fc43b8473b8eba1cea396c75d0e591c063ae87008f1b1edc3c6477f8f6e1dfa37fc7b70dfd1eae3f087d28f531f843ef43458ff20d123d2c7f90fed1cd63fc87348f171fe43c547978ff21ef23a8c7510f551dae3a8876a8f131d443cb47778ea21e223b1c7510eed1cbe3d4872e8e3f1ea438f47158f521c52359c8010d651d7e40087628def200437b42258ffe0892357c7ff0d5d1c863ff87a48e331ffc38c46058fde1812385c7ed0c091b2e3f386048b231f542c846c98fa216421a2c75f068908963908224835f1c2c0d740578d96015a361c6c900ad1b0636180568d6f1b0402b400f8d6e003a35ac6b5001d1ace359800e9ea319647a8430b8cba0c2a189c65d06250c3632e830c86231974188466f8cae19ba34cc6590d3112ae32d84aa895f196c25744a78cb6129a254c65b095112b632d84ac8a4f144429345298a2214a27fac0471fe9029e07380a69f8b14647e24f8380663e0a7bfc0471efd3e4e2f18f929f4b197c7d24f758cca3dd27b7c2091edd0476019811c84c303a4130438b808e0e2a1c7c047071d0e260238388870f011c1c3438d808e0e3234fc6610d3d1a6e330869a8d4319843504f078cc23c1a0ecc03503b112e633184b8896f198c25b44bd8cc612f225ac663096912ee33184ba9e5b130c79646878cbe1a1a056c031015902a601880a8836b147c0da41238066048a08fc033023d154e28d85529e8b00cc7a240ab806202aa057c031015d04860198120824b00cc09245358a3214d229cc5190a71154628d855083af00d40eb41df806a077a0edc03503b5077601a81dc86e300dc1b8436f806e0dba1bac03706e90dce01b837286ef00dc1bb43178cca0c5a18cc66506310c6e332831a863b199418e4f258cae3c9229bc5190a6d14ee28c853a8d17197c34546898cbe1a22342c65f0d091a0e32f86829ed700dc7b546af8d5e003a829c0db072a40a2828ce831cf2193472c504f871614741a78620a09b168c2d080911f55)) (q (ReplayFast.packedGroup 6 0x2bfa8fecc5517de0acc648498780c2018c0d34983a3fa25f40cf8c3692fb146428d897d130e155c4c151fd8a3614642b88ce0a3f7055c09251f98a32146c4a989510aae253a48dc5190a36246c48c8557122d47de1d780e907e6119a8fac8150e8e0c328f9cc37175205f40bc8beb023a30728f8cba902fa2faa8f7cc91067231fa8f4c25923d147b628c851d07620dca8f5cc470a46321a8f4cc37191e0ce463c4d538aae338252ccd5302b601840d34a578a32146c52c8a570aae296a8b2c0e922c9479e0af8075042e084c133509182e205b47d54fdb8426076a7c0c8171f91359634690211621357661f8c95067232026a9c7f722c5354607d80851f551fde03580eb01ca1fda6a6c06b034d2dbe3d18ff106192db61e184aa96cf2dbc28c8b670a362db4308859b0aae15c46a6869b0cfa33826a6c51b0a3215c45b68b670aae1aac6764d478bc23c1a6a2c0ef08c9350631c868a9a7f17443208f9891eb18f484848af89aa290a432c3ad1aa10b2e01d82cb1a811b1e36384908ebb0e84271840f06fa1d7422548578b26166413e42df8b8614ca165c03d1a8e00fc6ab82df05b2353442b863d17a2357443283ad074e35941658d5290cb18f401e8d47007e355c5e98d531aa23594165c64d11ea22bc6a2847b059634fa42bc03f1aae215c5e88d5c90af3d1469f803d1a8e0b646a682df007e355c42b847b1aa60e9c4324857807a351c42b82b31a8a0b5c2968d650c9a22ba432cf451a7e0b7c01f8d57068e2f4c29588651ac935461078fda91eb193429188f497a70d1c1b9486585be00f46a382d91a9a1934457886508f60acc6a98d450a620dca5e8c15308e70eac24f42df807a351c01f8d5700862f4c5e882e105be0b646a88f810c4235341a784730666352c8f3904f071e0ea41e982710861479e01e81f11a8d479638286e1022d478e0d881d6a3c3039c387431785460aa632482e6846b0aa411a8316a3bf055409051dd8a760854299436b8b820dac29d51db8b9209aa8cbc627232d421e07690869e57039420144eb9e5613aa8eac0430082065a7dcc1731f7247528ecc17323af0f3425f84b8a3ab05cc8ea8fbe9f73187c7dc51d58b4a08d411b87e6a3a703ac81e51d182b60c023f6c46909b21fb237dc6db0df5473e19190aa9e9f3eec7a74f878cd63e1c7a751cd8cfa38aa8e5d0531f3e3ec28e4c66b20ca193a8b3c20122cd177e2ef8f06a38f202c3d485ea9f7312f41ec8fb8a0e341c47cc51958aca193a836c43f0786106276fcedf20da3bfa83ccff1103a3e623e3d0790f8d16de2db82f3037e46528e2c5570b9e3ec28e1c1730939470632787870a8146fe1508f7705a946f67cc8587061546ee39a87a50fd60adc23b8652a37319448dbc7a50fb946d61428242a0630bcc81851b3821211ca7d8c5b11f610c262c583090fd146c6326847e8e171eac38551af85e60a543f487f50ca146b6816879ea3571f041f351a98a4a0f843e0c77f0f81469e1d98376a34b1744198910c8cdf3d3c3d0880d0cdd468e330864722691f8e3bf87e2a34317442d784450bd5467e10f830a8bb31764783518d8ba219042b2918d1f313f862298fe0a33b0d4c202519ba32620623dbc7b70fb53ade75b8816a33315948cac527232a19428cbc5650a4946563db87f4a3271ea42f651918b5a19ba795cf2b0d21463e7ce8690a123170c848518d9f3a17aa89dd13b06dd462e7bb917aa31304140818620a30f0f242f1915aa30b0df48c1c7630db946062ee8278a2ff11ec203c0f302350ffe203859707fd45f61fd83ef0b4d45661c98343023245641b0517b82aa047a8bcc53f03c945de01480d50d6d45d62a5838aa2e7056c06f8fdea2e305f408c516f81ea05dc08c516d837a0d928b5c63d0a751cbe3b186f4886711ec1a18360885b10b4219428b8d861cbc145516989d23bfa8b3c03d005a06a42af81e50e321c3435b856703851b4e3b586d2a2cb0fd4233516382b6069a8b0c06d034d457e2c9859d080545764df84871361456e2e490a2a2b31dac374515782ba12828aac557166d402e3a9833c9e0b17a4782455f805a157c2ab900aa2a71c640f1515180e601ac23246b181021ac28a7c0f9023d4536072903ca29716b47d0514987321b12849c5ad21251a7632386a30d39451e32485dd03e215428a2c3410bda1ea43ab51438b8e18ec34543f787da0fdc2d342eb83fe00b401d813d1fb90b8e175861505c545060a2812aa27f0134027864d05f544f617d8559038944ee24d8453070d44e60838620a26f03cc08c5135853618820d9c1b303b544ce278849aa26308540108f77059644be29681daa25b14bc2bd512b81f6047a894c52f06e5449e1f8836e8f4f1b6c3d35125810a02a2891c11922431b7c88fc6eb025544760f287190e19446e3758128a23301e405a809d0daf405c36b5117822e43468688128a22b0a9c01346f981ee05a409486ef0df1444e2958372a223049c0b080b1031d1a4e7898f3f0d251d563aa87530e8e3c4c349510f8c3a1844174510d8cba442c3d5874b10321a4a885c5fb0c023e64884cf210615021e043910781d202a2882c3d30979440e10881da9f433e8433551018426076287fc13b21e603dc87ed0f10db13f7e01b8fde9d6f1e9432849fb8c6618d431389fa9d5b3adc75684e71c2143ee32d865916c1) (ReplayFast.packedGroup 6 0x166c00b8f070d552dae64d8c5b0a36328c21e8c6b193217a429f819f16d5005e2e385a3037a09a466c860b0d0a1a2c28c851d098a13cc1ba801707762d94109803505fe01d406e859b214d005e00b8059015143ee1618b6499b33dac66c50dba432047a863c6ab0c22166c3504fdb833e10f27c0ccd309d2336a52bca57184230148888bce94af18742d1831d0a3210f452b8c9718263124291816516913dae28d851d1aef0ea41c54cd98a3614741c7859b0b423f4a656cc9b09d232725edcc9b07460e8466d497d8bd20a2a4bcc807186a30ec2718c32900f201c66684e519a1201e27484e719b11fde5f484e917cd143e35086aa837b166c2d085a30a32146c28e85c7064e1fdc270850f037a25e40af897d0cfa13f47ed8b5b21ce0c0402e806503e6085c10691e723f6201c1c4843106e6020c1fe80a8900f337c2d0859b08562f6c662880719c128967ee87090341201e21e8c790732289461985e9100d289601f802b0282289406b8c619fba03cc62cc6f10251201e207802b0a3631846138c590282201a5edc51b17de2f9c5ee8bdb0bd22f94630c40f0a7e2b6a4bec50f12f2057c1938b650fee166c2d085a30a32146c28e860b0b8e1a0c83784f121ae0dd47ed8b5b21ce0c0402e806523ce02a40418431071225f2629c177183d2de661781771829261e6198177183125f65f8859b0b4210ac28c8c57197e33b46658ceb19aa148c207897c92f325e40de8c3f064e143c8738fdb0fee25e48fd860b20de2fc44c38b67887a33b24c3c17d130e44945d849798a1e0c9c28d851d12f20e2c5adc07116b52d462f48c78944b289408e91f100620214601804302023eaa512cc1d180605dc7a28bea92f30c943fb86a3064e143c7ed81bd0cfa335c283843712f22d945128c25187a30c40168201074a00fc531853f184e0b641068bf3032a43d409f812d04de2f5c3788c29218e0a247ee4a638a32146c5958b370aca2cd2512c50f064e19f40de91f304b231e419b8cac92f314644b2895f124e25a44b183310b56463221ec5190a3625e20dec50f0fee1384193859b0b42146c28e860b0b8e056c4bd8a2516a219f47ed830100e6085c106838b085606f46668cd919b631dc6308cc30bd2103c56d41bd82b60c0428e80730b42146486d859b0b42147428d815b060201cc1c5842b16ca3dac8fd8ccf14c606f421e8cc496a3171c30587f7144a0c9c287815b12f62d9427086110b36168428c851d0d0641bc260837523f61a6c66e8b6708562d446688cb517ce11ec5738af509b22aba5b3c51b0a3a0e2c5adc07306012d4628c851d06ea166c2d0842b14c606f4665843d881e2aba0dec5190a3a0dd46bb8bed198e314c0a2803f074229dc4fb8aeb155e06f421e86c694c72d445318cbb08f62fb2531c40f14c52d465f2847b1965298e28c89ef14d624ec5b38abe92fb27c455881151281143e3fb860b0b8e25f42878a258a0213d4341497b8a0613e4341450f92f625f43fb8325064e182c2e38a250d06130466e859b0c221a6c0cc92090a1e33b2512c97b12fa1fdc19283270b42186c33e86a3096a289466b4a61830e0b9a512c51b0a3215c40cc850f19c127ee0aa81248a1f143c28d92150c9a2c2453089fb144a298c5108b8516aa0a540b2811506622996186817f0dfe1d32512d0fb0aae2d6c5128a65170e11a414a83310c8a1fac7c04a61a1f6143c28c851b14c22de450d8b5116fe0a540b2863708d20cc43228f4706192c2628c851b1612443e57f85571609260e09f8129204a12424bec98312f7487c64a497992fa25ec2ae856512f1260e907910f13060c9c913867d242a47a48f8522797e2357490a825902fa2ec2912c5571449443e887920ea44303247ee510f864e260c0a3910f0cfa48549108c1d244703ec091522182f247a45d45215a42a25f2887c3270fee1384305823920de04940918069003603ec0548c23176205e4068807b01361b3636681a09f07147c16b81db00de3e0c887520fa41e30fa90fc67d191d48761d78820a41f19f461b4fdb8a32146c10d857700e20c025b2c5190a3e3f6a4c1d209241d1fde90487f71306486c9074b6396ca2d8a90dc51924362d962ac855d16c9486e28c851b16c72d8c2b28b6aa433006c05452178a4630ba90ac2f31235484e09d8128a4231d9c3784bfd807e00ec5fe520f99c2296633e8cec930f05dc61149818a32146c576855915d51fde4c183270a32146c2e3898114b2261c3fb903d034e01c40378577241e19f4905520f99c2483666b864d191d482e6768cdd0c9a32524c0c983241630fc28d85190ae22604676520b930619f461b920919c22606905819f12f7146428d89810ab225ea905c5190a3615742b2819f12f1482628c851b0ae1481e66784e919ad4816188858f0959480e28c851f042a076a8feccbf08f633725b3c11506be2f8a410c5190a3a0dca40fc81f104201d24c1c9830cfa2d9c8fe520199ba33542748c3ea3ff0fc41d78370a3fb146428d857112fa33b25b3c5c7064e2d9c4c1867d033e47f461f50118c2218748084d51806635428feca59130e1fdc8f5c1a7029e354e308861d05cd260e2e38b67064e146428d851f0a3a15c44c18a59130e1fdc0d3807100de05540ed837323d6288450d8d53144947ae28d85190ae247f44be8c5117d6146408a82b323d6))) (q (q (ReplayFast.packedGroup 6 0x494c8c4529f81f24a7c08182d10c7a4a8c73382ad1afe07cc950857aa53f4a8c733929f03e631ac63782d90c92392c89781f51c714a7e94f8e67254707ec1038e4b05b2395294fc2ad01f235fc02a805303e603c400d8c6b18de4a8c8c4863d253e15da951c0f90206181c16e82d0a543015402980f100364a7e03683ad076e0ee41d98e5d1cbe398472d847b02361b943b38433253b0f6c1ef929b81523432897c1050042462415d912ea53311ec94bc36f1cb54a5614d90a4a5270d1c1d3836ea52301ec04e528f872a0df280cc13b20314a3610d8074a51704e4891528980f2448606480b4a09703cc890811b055a439c825528781060374054528589fa39a2941c2151eb54a062808e68a4ff0e6c225527d84360c0293dc0fb2491452601f9148a4f3004c00c8074858b3ddc08f42bb858a0aec3105277872a103c225527580d201b42515273876a03b422f527186920dc2937c3f906dd49b601f834320d549ae1db84f708cd49a62ed8550a0b70afc82d516f828245ba08ec2bf023943c607990f0a4cf14bc1b85265882602d2894c3b32251478e10491e2a4c7104405a4137805604da930c02b028a0e8409b437f868614fc1bf525f81ba1c3a212c03101ca01d220fc41f084a169a92ec6250cd51a4e198821f0d25450e1939142a4b70d2c1ba4273884e10a42d3426d84da09cc2d35259872201b43b0843307b602a292bc0f50566045a92ac23f013d44b61d9912ca4a714b416b52518e3e0792862c02d027e00ec1d290c4a49f04ec07b9019a03204a2926c1190f221242925c4fb0cfa1a9a924c159023d48f60fa81a9038948de10d82130a693dee0d08f7b02313d260778f48a1330edc230857507b64262919c02f073a3f72893c3af224d48c604080b2a3f30b1c8fd4cfd99fa33c28f4c63b0c72076a8f3c26504d6039c054518d99b6139467450e981163eaa7b4c0cb21fd32169198c8498c7032c5e44c5b8bd230ca621c47b23f12c260a68bf295fb157457e4b03827204aa554c6110c3a062c1764aa38a362a8c584835f15522a962ab8aa4954715942ac8aa306be2c0a50dc5190a36285c50d855d14312f6e8f48cbd0736334a287cc4318c631520dec14902822fa209bcfdd0dca046200bc1bd002e143c9218bdb0c3a06f409b851d0a32182c87483732412143c00b8255059e492486d8c8521ae328c6248c97193a148c5fcc64d165d2f6e09b850f037a49245b5cc1302f22e7209bc1bd0b46171c09b8b6b04d608441344b6b8b8e168c0de81371ed207cc037806b00ba147428c860b0d1643a41b992090a1e146c8928d5107b613141fa91e7094646341088c9b18b62f6c65680d9007a2f840a086c50f0a112c204838916d504de2e3860b037a1a2c874850f0332005c09b805900b648c489284c507ea128c5fc523180b600642e3860b037a168c30e85190a3e09ac91e81da97f325e446141378a32171c30581bd002e168c30e851f246e04dc03480e7249904de2e381bd002e48dc28e85190c161a2c87483732412143c2d1924100ea04dc91880851f56040489283f504aa483c6a88c8519462f8464b8bf91936081c1cf803b01b23182918c1370b8e06f400b851d0a32182c87483732412143c2d192410c3a147c13581db055a0b4407d81591f56022c6428ca3192e2e7464e8bc3074a081c01780d10c9a00e49185241806a00c413550e9a412143c00b85c70c1606f434585a30c3a146428f805f00ce01b403880730722490491b90e92496493613581db22560b42925c2551aa2187430582cf1237328c6429233123543a691b82391946321410381472496095404291251aa231247d583f907ea479c9198101192e326c5fc852301b200ec874524ba256326291bc5a30c3a146428f860b04d209946a89236a483143c00b81bd190a49040de850f2492436c03880170c1618746098179173a09541678124a49306f49049110a48f0344922c07b0135490e6429241867231aa881c5190a3e440a91fc159094548f608f82d0a2c301c48b0523b81b603345e45239a2aa0b4291bc2d103b545560a682e6a29f146428d8b3d22aa2cba0a6c14d229d143e2e3860b037a1a14287868aa46b03ac912c155034d143e61686110b3613ec2874a21a44a2882919cbe105663122918cfdd245f1cfc17d522d89f6055407281a6a45701bc0e88124a45313dc8b25227826a3eaa00bd209002d1d761a1875ca43f0fd405452158a3214748f84c43840207ec62150e9a1d2071a907c02f005a312a8f4c3a3073e32d2804c1a92011436e5f081771825295e0ab912a802f171c30581bd0d0a168c3458a57002d3f6e06880d91749295e0ad84fb034e03ac0728268802f171c30581bd0d1618442d1861d0a32147400b826504d6085c8f4815723e2436c26284c3023e03ec07c82ed04de30b452b8fdb1945436e2e3860b037a1a2c2d1801704d6099410b91e902ae039c86d51f38036047a8f8c3f906e947a630e85190a3a182c16a8b5b0602057c8c683f906e1463628c918d17de2f8c5ec852314c62cbc2ae8b2ca31b328c64b8c9d08f626064c08af0802f33642e3860b037a1a14345859b0b422d94161801709ee46341fa80e908ba02a40418434a3cf00ac0178be2802f2d9416181bd002e09548c6cc2d1932444621e8ca299332e740be8be0802f171c30581bd0d0a) (ReplayFast.packedGroup 6 0x10746dd90991c0605dc0be8dd71a1a398c8258e61214a45641d0839d1cbe396c1f89106a2b304e4899c03b225300ac02592c0a14b031c06c912507ea397a825c13901e2412c935815f0dda395437082b30235412e09c9279094613cc82550999afe0b8420e8dbb026238e4731909924f244a48528e60a25303b472f80c7027200ec015804b01e20e847ee86e502360ab415991d11ca942666bf813105c210746dd81391c7203c40ad8e550566434408d441d803204046eb817702f6380c686814f08490b860368391075a0edc1dc83b31cba397c7308e5b028a014c6dd810105c24a8c6eb4053877239840a283ad1cba0e44078911b00a50b86015804b003604046eb817b1a1a062c0548d4907b644ca098cd7f0056012c00d801905c236ec0808dd7083a04c4701814f0ec244a484c817b1a1a398c21280e5031602a41fa92ad075a35241ed8e5f1cb63974899c0cf24d944a60a780232252396c23d8e611cc60ee4852c4f5094542666bf82e11b761d8429681311c06053c20e804b01e2006c00c801323ca04dc72d80c700ea3d6c1db8e5d1cbe456406a83db25351d860a281431cc2153e94f8e548a5b008c01f803d1cba14b4725413180464ac41708dbb0032004c2a787611cbe0edc09880748ec30b846dd81011bae35fc3b08e6102a64a823b0c0d902ee050407887608a9f35fc1708dbb0202375c0bb8141083a03c40368069018e153c72f849f1cc21d8623d84e91ef5153e063806900da04046eb81770282012c07880e31a9200e409b842188f639848998e62883b0b846dd80230722426472e91e51cb60e741cd8e611cbe054c93c838708ae126a170cd7f0096008c09c82e11cba0eb48f28e5b0ec20e6c72f926b0de61c7c20e8d4908460e2429e854f03ce392a20ec139073a398407880230736397c1d6912f1c0649ac37886db0dda45d4028801b004231ac63791711a1a098495f8409083a108487985a71bae093c084810703ae42940ec52bf875a008c1c3517180f205f402890170dc202741ac9170a25f057407692788ec30b8472e8d7f027200ec015804b0ec24afc89752c18d6e1bac935512f827200ec015804b0026008c7ad926b0de244bc7ee526b81e204a2897c15d1c060eb406c80cb1cbe352421183868ec3479472d8d7f1cc244bc960852108f604e4078926b0ec20d9a935c01b07b602a468683df1cc6397c9358e68a58304e401d802b00964afe07892bd818e4122897d1e51cb635fc09c80f10042076c156912ea577035472f4365827203c4010834308f643448bf82ad03b614841b28761a2361d82868c0f121a10b8617090998726479472d42e19afe04e401582e11cc2479484c8e5aa37f0fd4731509986860ee401d804b01e200640098129237e1bb4378853d0ebe1dc47ee837d018e102403a815d1c06036484c8e5ea4b31cbc1c051e5804644a2170c02100464ac48a086ed0dc204e4908917f0a420ab40ed4053827200ec025801b076e0ecc72f8e5b22ee4964686404b85c236ec0258e55040e399c8f283ad1cba0ecc72d8343076e397c02a805301e204a4378877106fa4ae62078e64a3cb012c72a82071cce07cc8f28578a42311ec1a1914124220d928f2c023009639540ff8e39040e399c8948e5b03f2392c2a78e5d068614f48f2527d82ee493a8f2c2e11b76015402980f1237f0e043b186f5025145f60ae8424a2db093c8be80a8854f47940d0404b8046012c71c81f50402392c73382a70a5b153c296453182be49f2153c04b1c720804733929f1cba398407882e11b76014c09486ed0ebe1b8480b804b1c7207d472582db0402399c15391bf2572396c1a1853100aa014c8bf847b22d94ae6027802318d631bc1d9837306de14ac1ed8f770c4235fc0848dd71cc64ade1fc8d0d256b05ec94851bf809638e40fa8e4b05b6080473382e11b76014c0118c6b18de0ab48df863d058e35fc8bf8e5b23d30ecc1b9404b85c236ec02980f10046012c32482db1c9607ec733929f1cc214b472e81290dda1b843af91e9055a0b0c6bf917f256344a472d51e980aa07cc01081db0a4214bc72d834306ca11ec298d1fb1afd14b61d6838a809731bc63582a70a5a012c31081f305760b846dd805301e23e247308129004207cc0ed85311cb614848f48e630dea1e24376875f00aa014c8fc8d7f08f60d9c1ed84d109c21242025c2e11b76014c0f980f10042183407f81091afe375c09486ed0dc2012c73092b125660ab408b849902ee4a0470152b383ae0b7c0ed52b182be4abe1d8849e8097014c1708dbb01e204a437686e10036012c156917f022e396c0bb8e03255a398a025c05305c236ec07881290dd61c0c3769017009e07cc00d802103ae076c11c85c30a66398c0258e0302ee4aae0d084e51cc9012e956804b25554ab60bd92aba54e3432954cd0d1cc64a9e072913187f202a2296d1310a594a7e0af92a0a26331ac63791311afe008c15682ff2252396c94f8e6125430ee424f529f85c236ec02980f1225f43448bf452d98d631bc8988d7f054e0b846dd81f301e200840ed852d0a5e188472d81091bae44bc0af815b1cc2380c23d8177251544be0f9830085c307cc6358c6f05c2395416c82dd1c9607ec0fa8e67225e38e2170d29f18d631bc0fc81ff040e392c71c8e6705c24a82952c0e501514a8e0bb8e02a543)) (q (ReplayFast.packedGroup 6 0x343472f80d109d245dc8a48fdd0eda1b3c3c28795013a114424a80090aba0e021adce63074a00ec02580f1004639741d3929320960fc4686835b1cbd093e1ed844a826f006c09b92a883cb44c47314137849e39741d3812b1b7600ec0298e67017a39841d281311afe00ac02580f1004611f472a815b24f2031c06f86c1026e352480b81e488fb39741d383a5009603c4011864d06ca4a6423e8e5f09270fc4731447d80760d6a1b2c1190f22124a127c12b1b7600ec0298e67017a39841d281311afe012c078801b0046093c8a086ed0dd61b8408c8e63226234348bb8e5f075e0fc494c424f874a00ac02580f1004601b406380e501be452409b8d0d1a921b3c0f2d29900f20f6c04e412b9b7600ec0298e67017a39841d281311afe00ac02580f1025639740f28e0306ca396c95e824e86cb02f473080531cce0e946bf83651c72148c908424f849e397c1d78e6309f20fc423343bb87e602a2127c0531cce02f47308131049e35fa1add11b22ed093e01d83a50096006c73191311a1a447c8bb41e59cce39841d2801b02fa11dc0f28d0d1cc60eec0369130825736ec0298e67017a39841d281311afe04ac1d483a71cbe396c23d8e6509c6124488f878e83cb00ac025801b004605dc0be84771bae34347318e5f214a412c27486c6825736ec0958023070e00ec0298e67017a39841d281311afe00ac025801b0032004c37886f51fba1e2406380751cca079472f84231a92032468691bf015107961d280d909c6380c24a815b0c9a3952095cdbb026249aa05ec0531cce093c72f83a303ca380c06c812b1cba0eac0988d7f0056012c011838708120d6c6dd810102a6375c93c80bd1a9200e484490f286b703648994275809603c4130c03b2091093e9428498825704c40298e671afe00ac025812b1cbe0ed41278dbb0202054c6eb9279018e038c8a48d490db243cc20b8e64849f006c6bf81e51c0604ac72f8477076a04c40298e67009603c400c8013004231ac637847d018e034406580751a1a04a46a4815f0de61bb472a871f0dc2045c15682b31c7209840eb824f083e14ac13a835a8a570ed41fb846088fb35fc0298e67073200fc098912888ef05f46868e63086703a490f435b9c9614fc0f3412b83ca380c095815306b636ea095cd7f005600fc0298e670732012c09881e51c060364360875f1fba1b94078801b004204ac93c83b11cb60d0c94e83630a42148c1ad8e391b76076c08082ad1bae05dc08b435b807e012c0298e67073204c46bf802b01b24b02095c03f0096014c7338399026235fc01581e51c06036435b86eb22921c1c036849b06b604ac6dd441d82ee06821adc4e103ca380c0988d7f083a06820f2ce65086639741ad8dbb00a6399c0f28e5f074605740988d7f081e11dc1d88e5b06860df43b186f5025511de207803b00960064009842500ea343406380df22ee00046a486d524c510ce1ad8dbb0076014c73381e51cbe0e8c0ae81310096006400983ab084a01d468680c701be45dc6a486d500f24994732435b82ba0064009835b1cba0eac03a81a509350d6e0298e6703ca397c0988d7f048304046eb802b00964ae40c58d49019e452436c90f2826335fc0a081451c0604c473041e5876a44ba098ce6300ff13d424c40539afe006403f80530282051470191071cc1014e02981311c7235fc0f28e610772127c0a9815f1b76395415980f1222d079603f80531afe012c07880230226046436f86e50e321d9c12083db22b2396c1ce843306ce0d8472e8521001a0eb443285771c9614f40f242419afe014c296807f0046044c90c804b01e2031c07492611cbd044e23d8e5b1cc60ecc937407f9afe014c2968d0d00fe09040898e61028a14ac07881190dca012c23e847724f23984068835b1c0514ae02580f107220edc95d813688fb03c40a281190dca14b402580c708ef48cc72d852b0af5044e07880230772444c72d84771b7604e40894477877214b402580f10032004c0a98075018e11dc09b839317a2397223bc1430a9d09066bf87611a1a01fc0298d7f01e2006400981190482031c06880d51c06397c1db912f00ea39841adc14f1b761b7c3759140848335fc0298d0d00fe09041ed852d01e2012c09b839102321b7c3758023252e0e440118c6b18de0e4c72e9175231249ac6dd42e187b60e44290835b06e2396a120c0f102321b94368809d00f6375c0808dbb01e2044e868811880ff14b402981311c7235fc015804b01e200640118c6d18d231ac63781131cc2051423d847d08ee396c73183b306e60dbc29583db07e2397c06a83a11fba1b0436288010dca405c3c28241047a045c04e82b3056201ec03c807f1caa375c6a48109020e45cc3108e030c7e13a438584510ba6112a089c053026238e46bf83b9022636ec0a9849e822704e407890d1022e0ab415985311ca9014e0988d7f05c2044c84c91711a1a05ec6eb8e63020236ec02991d11cc249b627a9156a3a3014c01d802b0096008c23d92991cb60fc472f80d507423f743789140a2e3006c00c80e50152441c730847b1cb645661fc8e62a20f0ee48be5099822600ac02580f10036008c701817702fa375c6868e63020242946dd803b00a649bc72d80871cbe0e6c7ee86f12425021e07483f5010e1f82825c47b25320fe472d42e1826238e46bf801b05c2) (ReplayFast.packedGroup 6 0x3e46bf8053041a082472a8e39059a19341598a08817300340438e5c815703f46dd8103020a014c037807300460d6c72f80ab1cce0e941cf8e612276396a055c02301fa36ec082810306b6397c028842901f235fc0808dd700a601ac02580f10036083c10a821b1c9638e472a82b3010e39841bf811b0dca1b4438990df247a08e417092b5073a343472d83f30155021e07e8bd11b750036029806f00e600341cb8420801b10a407e8dbb01f235fc0808dd700a6006c05c8e4b0412083c733800d02ee05ec7018e631a1a021c1208e5e801b03f46dd80f91afe014c05c8e4b041a39541048e390566083c73384290202375c02592570dbe1b94373876d0e261d04732800d007e105c1638d48801b0e0c1be800d227902e605c8d49007e0b1e21480fd1b7603e46bf802b0202375c029806f00e6012c0c58e651c0605dc73182c71fba1c240d084e109ca126c73042c79c06014c035801b01b203441638e5e817303f46dd81011bae0204732841708ee02e4006918488ef00fc21480fd1b7603e46bf802b0202375c029806b0096006c249838306fa14fc1a18e671cb6085410d8e391caa11dc7ee86c30dca1c5492b86cd02f6343223bc05300d6006c06780c908ed124e07e8dbb0202375c040803f085203e46bf802b00a601ac02580f100361dbc3b686b30d6e0d0c06780c91cb611de72f83bb1a1910a607e8dbb01f235fc029806f00e60514210c49f1cc109d61c392690715041e084913881ff01e407f40fd81fa041c70182750a0639a21bfc05300e6008c23d92990926396a163d21f1a1909d6029813180de353207fc0c9013903f672f80fd027235fc09e8e55020e380c07f80f1025d03fe029821b1cce084c71c820d1c9601cc01186f30e2a03fc72d8523247a0ab44fd40ff93f60dbc1b982c70b8214d207ec03b00a601ac02580f10036008c13a8d7f01fa03fc1ad813102521bc43758fdd22ee00b4686870f245638e2098c02304ea35fc07e80ff06b6014c035804b01e2006c06a80cf1a1a3524387928704720f6c09486f30dda1c543af81311c9608241078e391cce398c8988e5b0a460d8c0f3c00d038504c60788c6f019e352406a8d0d18d609d46bf81290de21dc437987150e3e014c035801b0e1e08e4037804b0262102473191311cb6079c72e842922da38e486f82ad0249079e1a1928e8263014c035801b0e1e01cc0258023044e079c3f0853d042a0e240984275820e380c0298073009603c4011827506fe04a473286f30de21c7c3a0877108ee392c0f381e30a7a00341c48e5d081e4a3a1bfc275007649ac378802b0096038c7ee8e5b00a601cc01183a3072a399c72e83890ade47a213ac02b0076014c025802308421c4c13a80e31fba396c1d18e67041e085410d8e4b1c7239540d482b3038a14848f44275819e352406a8d0d00a210843898771020e380c029806b01e2006c09486f30e82398c8988e5b04ea11dc725427580a601ac00d870f047210246358c6f04ea38e410a916d1cce10a41bf8e5c84eb014c035804b003606a436681c31caa148c13a46cd8566437c11c870e88ef014c039820d0412083c72a8e391cce0acc89f8e6124da398a210c6f124d509d610d8e66820f00ec02580f1004604ec3668dd70212041c07d8d7f005609d472f80d906b6412213ac6cd1bae03ec6bf813b01e2006c23b92130dda1b8408c827500a601bc03984208e17124c1b746cd82c21b3213ac2751cb51b360cc854f824e06420f2c1a903c504c672e853f1ccd038e017839b1fb9014e0988e0300a603ec6eb81e51cbe153c730870b01d234340bc80e31a9203e46dd80f11cca0204065813b21fe1be426990188a9f04c470180e31a92032c02980f91b7604ec01d804b01e204a437892330a9e396a071c1e51cbe038c3668d0d237e4a1a366c05303ca397c3858e6101f236ec0988e03027603ec6eb80d102f21b34955470b8032004c0ac83b500e91b362a78e5b005e014c07c8dbb0262380c09d803b00961c1c38486c524660e44730815924f1153e0f28e5f04eb008c8938e6283cb04c4701805301f236ec07f80fd009603c400d802306b614ac6868275005e396c2a780dd03c9153e02981311c06036407c8dbb027603ec6eb80f11a92153c72e90fd0a59153e13a802f1cb6008c1d3836f04ea00bc72d80f10096014c07c8dbb0262380c01180fd01fe0d6c29591591a1909d6011805301fa03fc1ad81311c06036407c8dbb027609d2298c3ab00e914b6040926286b70e441d183951cce0d6c72e452b8052036409d826086b731ac637839b0a5a396a098c05301fe03f400c802318d631bc0aa81311cbe0d6c93c84251a1a14ac1d1839b072a399c72d8e5d0a5b444c8ba86208a57031c07c8dbb005200ec02580f10a56398409f90488a57398c23ec4f5247d0d6e036805302aa069c1ad92811cc10d6e1c881311cbe014c07c8dbb027e00ec02580f102521bac8bb8d0d1cc648b4734413783ca3432098c05302aa03b48038e6282571b3404e4053826a014a05ec47b1cb6398c1d3929320960fc495d8d0c80a702f473081311afe03c46dd812b00a6396c23d912280a704ac6dd80531cce02f473081311afe03c409b8e0322460e94295803b08fa0d6a295c03b0056012c07883af1cbe0364824447d9cc60e94015804b00464a6482583db07e2)))) (q (q (q (ReplayFast.packedGroup 6 0x141c7c58437216e0a0c6a691e101de451c148807300ca07a4108835b05ca0b8c8ac84610c7e06341e5840505020d4c2e685f0a16f495c4e14a278c9242da2dbca2713be2df45c085590b6d46e69158a2313ba2dec2b285b6a32f0f7c0be89388be3465c3ee85f10bde15942d889d6a32f1e5c3d290a10ca2457e2ae8b7aa08f42844bf408f811e021420140bba3a202ec78c4fb388d212b27c5c0431b7701040ca41c9a52614cc1d691dc81771a8c2df86390cca19f4191832504620a8c7d4816b02de02ec09181c9168215be6dd856f145136ee92a855d1b7628344b48b5b20be04546d64dbb941a465c4e1456f93c249344c641c98b7e18e48f0856f2422478c6dd81c9237115be2df86391f1609c43b08025036a47741b781c922bd15360778290817714642ee85a7208e15bc148806100b202ec140854d03da3eca2b7c56f042214d2823c5190bba169c823827923c615340f6853b0c4200dc1a85257850a395a92acb81130a2774511924d822a0a146c05247970227745119197850a0bcc72b515f852203bc8af454da3c6153429a4f8b8c7216fc8cb8f291b763e2a800c045200148b61b791dda3ba15e42995197a32e01cc1d981d70a6948ae32185cf0aba150c3c38650a45316c412247e98cb611a43f44fc59f8a14d478f853aa43f170c12992118a6a14ec1d98f28a3f32d6c82f51d19a8e1a928dfd1b70c9d46e6140919f81c20a428cdc0c50325465e29d91dd03ad46163208af09fa7178c7e94591878216443d58ff10f3e1fba8bfcd1f1bca45e604280ac8f9b3ec43e687d898db13146365175875a15ea8b9c29b039645628b8c1f10c92451c172855505de19428b6c2311ee9456611781eb03693fbe81b88031e7e3c4c31685b31fde0c3c2ff85871f3129e64aa8a79013226ca8a8c3cd097145060bc833ea27b12dc25c847107b2009a89dc1ef036944e623783d709693d4e22d8f52a26f1594899ceb71a7d44be10d857a9e4717442d58d3f0aca466a34fc69f0b3e3c8a7f6c5dd228e07c42aa8feca25b3c248a39059875a0e1a3efc3c120b11a2634485970fbd442e8dc85ec9fcf171c1158fe6a1e3438469f4f7b852a467a57ec56515f9158609c90f08abf15842af466f82823dea31ac4d30cdd16de31a85b6a09f011c82746d387361b4a368c3a10da10b1e2d682c6915f0e5c90840fd8c8203f2295c0f70a55107609d841c8b1b22bc52043098b1a0c222c1c583221544a609f90f6841f130c10751278286495a296c0cf0a59448e0699254a23f033c93251198a324a52889c13f0251441e0649118a0c304fc8bf451783f645e228ac64320c106be28b81ae868b14541a24e3981ce38e287fc3b71e5104de1918136a1bf085489650dd8766499a868c3b124dd42ae27f9272a14b07d486f50a18b56465a84cc179248d425e10890dca10316b485047d58c8a1f523e9c6450fa51eee10b87baa0f3020c92f504b82aa44aa165c03905952f4e1d38bd2a06318f48404f7f874e3dfa7b7c0351edd0d6e2f180c505010a86150835aa0330c9479150078f4212b27fec62b20613e7e34686aa9e9305149264e6582ca12aa730c3272155397e169814d05d139761928fb69cb70f3426184b89cab0cc40b29079061d392e10b8ffc9c73084412a82909b7708440eb4d4d876e08642bd4c6982ae31a26a4c3a101b61ada6a0c0e9015d31be1da849e98db171434546d381aa0f7c1b386d3014131a68fc82c48f2300ec09f86c48ecf075c84b81d88ec301cc0368290838707ec29181a903851c4e1be8009801202d2385c413016d1b9e2cb84308da3138c209844a8d9b039c081453d8b3e169421a453981da069a249c0e907ea449223bc34906dd10a6076903c884308647a4408d811e02342d343bb87b64a4a1bfc0ed08cd0d9607483ba86b70a7c01342e1877e0f82163c28520a609fe7cf85ee84ef0ea41c4424184fe167c13b422d8a26173c3e6420f879a171425a820d8c1a1a2a104c5bf1a8104de7ba863b022716643454105839a06d2081c0850e1d03f63129072817b08b404840b981e64a2a055c39b0686103c1be4087827244da029cfdd0f2a1252025c42d1e2a4a4c7b685db0861003621480fd1b7603e46bf802b00a601cc02580f1001a397405580b91cce083c10a821b010e392c71c8e551cc200f415980bd02361b943748fdd0f12124473284e109c639a472f8e632452454468684230192352205ec0530172399c1078e4b007a003472e80871cc202ac21480fd1b7603e46bf802b0202375c039804b004602f408992990d8234341ed9017256902e60068e5d015610a407e8dbb01f235fc01581011bae014c039804b01e2008c05c8e610206396c08281370426082472a8e4b0c9a00f41b280bd25321b041ed8e63202e4ada09bc1031cb6041405c8e61001a3974055842901fa36ec07c8d7f005604046eb805300e6012c0118e39026e02f494c83db1cc60fe468692b50d9e1b8c3629257007a39541068e4a826f040c72d8105017239840068e5d015610a407e8dbb01f235fc029807301e2008c08c86e90f12124473284e30e16397a082c0fd1b7603e46bf81011bae014c035801b02f604da081c0b91cc203f46dd80f91afe11ec1a98555001a397402980730046040c13a860715e2193472a82131c7214e42918aea820702e473080fd1b76) (ReplayFast.packedGroup 6 0x343c70b87dd0fb61e947dd87471d4e273489c9297059214bc6c08e6f02f611ec954864e9c2f268c2d785ed0be6173c1ef89dd1cde38369498f088d6702bc86980ad00d2006c042811f21c90d5e6c5829b0c76197c2b78e17138616c410f835712fe2a8412287230e561cb43cc8f3f0efe1f943f78fa30bda2d4c56c85cf1fae2dec309835d83e20b921abc56f053618a46e081b9037638340db802d0ae6495c16992c5023e44ac965814d05f2008c07882a906ea15c476e8df71b920d7c1ae835700f600ec49c86b3012a1b0270bc2fd057e23d42b88e7d1b5a1eec1488d3700da03bc07583771de238c48cb8edc9c1b0a6c2b28dc1259206dc1694d8b853618ec1048d8b059e15bc73182111d7a0a44036857a9b8315949634d8b841215bc68ec8f50ae23af247ad12f228d07468e291b70a29066e14d86a50c76197c2e3801722860c9c27984c5098213ec27b88f51b160b44167814d03a21e34425856f1cce3ac470b8eb91b823a1c71c819b091200ec09682f71a3a1bac8bb4d8b91ea0a6c17782ff044e212c2b78fe1036e0b0c8cc8a9316a616bc94591ab06be17342d383491c1a05f46c551998c5211a40b291991542499c2d7879f0f3a1e8c3d487a51fe217b432885870bfe0c428ccc5ab0a4e46643dc85ff23cf1e6479f92049fc30b548f991e68adf15548a3856e909724e44bf896f253649344a581612335211e2d58511121a211c425865d1fc24b5c4d789cd0ba60f0c2348165095a1e7c3d1902d0f521eac38090a10bd60884111818102fe0d5c1ae9177021e1aba966d2db1d32323c96f85711fc219247848621069e44b2047c08f25994b7e1a989d717a64284784902d13ba1fec28a52dd87fa0ffc2d2859d20f209f296dc5550aba451c4ee52a98bfe190c18889dd043a17c215dc2851a8e4afc15d89c29d9f3a641998ece9b2745ac16989df86a6043424142e9939a277c0b2890c85770a0c14d86a50c76197c2e3801722860c9c26284c109f623d496d81b705760744168810d029a1e346c9856505d20ce470b4d93a552451c19c856f1c2d1e362b8857b0c9201c416242e98b5618a42b28527205a1fec8cc85150bfa18fc3c682e903e22a9a15dc63b0506171c1939143098a130432f88f525b606dc00b862905de0b0c95491991b2618fc92d82baa5530a0c314897f16a62a841138165078216bc134926901261e7c3ce81830efa1e941f283e70bd24aa26c9c2ef0c5216ac2b28527205a1fec32a8d930ae244be89783ad1e113a9e0b292689b27364c23d8ea6a5b7089c13252d98bc610aa96bc3cd080a0ff4074810323ad4a7e1e682fd05fe0af47a9916b0a6a100c1b6929f084a141a96ac53b0a6638e421083fea5a7036492752d18a6a14ec10c92931e123c7a967c17d1c610d4631485331cfa0d4c8d840a381461eec3e8915919ea100c68383512075028e687842501464394966c10702e94b1664792c51d314b2e5d48d37258b4b1416252c998f239f42b88649058a01c4037857a9a9b344c72b8e9901ce3532963c5b10a4e1f0c3cb872d0fba090c2c385eca58b19242b851aba51616148d543699b02495c67a434b857a4a5c8b5853506d20d2c82f8649223146ae1af91ab21414b0e8eb91391e811efe2d881bf0aca466429385ff0f7d060e93486fd03054b0673192571a314afe6a380bb149d4af65ad91fb225e36b23c6c62906be42843c68482a57710ec2f5529b8ba615942d5835f087642843dbc7b70bd548de74291fb1b1d23d614d903111ea4a6c82a92370c923c7a7c7c7230e5a1e643f284ad077a16147c78402a57337749118d84a56f075494c801f23cd4ac60f092ad85de0b923f4c5130c861fa2402d1d71eae05c40b68804a5571f3c3ed85ec862719743ce87a30fd63fc42c58312a37718a48dd52a988f61952951c3b106dd4a8623483c309594a76142833ea27708bc89d43dd87ba17ba94bd16b252e14d294dd03111ea44641a5929688b311641b95299a06223d494bc3b306dd4a5622983c908054a3e3a387c4a13718f484d528b86be498a300c6010f554a161978f18a50306341714245813216f412252799b1e34640be8e12a4e708ac14e8321063941de19090769f1b174c7c6526f8aba17b2936c4b70972187c2d2831ca4d736046ec817b1a1d49a62349264a33316ac8cc526796a62a84932c3c1095909ae8f3808504d5498e2d5856521421edc2f6526187923f4a92fc29d1e65495e07380ae86930d241ba52558b8a3f824efc9d713be27844e689a3249b18cc2d5856508d20d7c1e08525235a12b2923cb5b0af5044e089831ca423073c01351b9923e0bcc4c6519f955a0bcc4f5518194220bcc5b050e59c0a36040bb8dd8a15f36146ee817b1a2502ee05d8f188adf15948af40bb9a8e02ea18bc5e11f9909e67b78279050208448cf40bb81761a920efc5ab0aae47143db90ae817702ec19283230cfa1a8c18b8a29170e27845bf898d050a06fc08a856f0ae604940ef8d788adf360471d81230042077218bc6a306460c9433e867b062e47ec7f282310be215bc92a45f183e2460218bc3170be116de19a8e04862f42dc86b8317248e15be2b786430b6d42de2b98761093d0c5e7848bd1062d17c62f882f31419353610c82908be30a8c79b8b4102de05ac11890e50be2061c173831705c618fc0f091b88be3)) (q (ReplayFast.packedGroup 6 0x2d6222dc5550aba451c5ac4357852a089c1ab84438be226121ffc5550aba451c51143e99f761d1c1b6c4ad0b1e0c3a1abc6290fd10c4e1428d471386351c95f800d05061a9432f86290b8e005c11381d30c720c4c0d7835713d6467c49c8295022a0adc39d87fd06d2194432185f1154d0da62aa855d228e2a9a1abc6290b5e0d541ab8a0d05e60a5408a82b70e6e1ea456485d325750ba631482e90ca10d5e2d785550aba17a429a8533228e06dc1a98a2315be3ff4170877f0e710d562d78629123e46e40e8894b052a174c21d85eb0fba1f6c39a87a50ef60adc32a847b05c10c4e314831313d6467c49c8a93052a0454234835182ca0adc1a2d1e70e610c4e3528639044e171c31482bb12d20bac1798295022a0adc39887991d4e2c72175c5af05120a1c141862910d221ac508846902ca0f04753879f0f3a1e8c3e587a90f4a1c047f882e90ca2193c17c833306721224189830f02fe015c35b82970532161c111847b0ec61c6435785eb03c60d1421d854307050ba632185f114450aee2aa855d03a214d48a381b714462d647fe8ea705531e6439841d3844e351c35280170b8e003495f865f0ade074c89c81af06ea08b44f5919f1272023c08a8677257a361474c812500de1e32116c56f0c5216bc0e3822d143a2b641798295022a174c21d82b70bd61ea439b422d8ade0d7c94d8edd13ea15c417988f51d1d074e2b781d313d6467c49c82431525074e2b781d3045a058c50e8b5305e6090e08a8165257a4ae2116c6290f721f0c3cc873b1d4e28448c0819a83a725fc94d894b0bc63ce20e3c97f2536252a0d7c5e307a6169a0cdc2952195058e1af90a0814714d429d8e0d20bd023e1798d1d1d09003695f8d470d4a18a405d863b05360aec0cd808f098a130427d86790cfa028c0b185b1043e0fa44b4800d05a20b3c0a681b70552090c391872d0f321f947d885cf154e3a9c5ac400d843e0bbc17f800d24ae4b440db82c304861c9c39187290f4a3cfc3ab8651068217fc188816102f233f2006c00d1c06047c6bf800d02ee05f46eb8d0d010a05d20b1c629134624344e685af1d4e05943cf879d0f461ea43d28ff125b617b42c385cf06222774087c5ff22e1028e14d865d0c520ba42d8821f0ade212c05182d1059e05340db82a91b8215c45508b5316f632842e78590814715bc14d82ef05fe23d42b881af02ca46646f181b722560b52047cd47257e0aec0cd86a50c76197432f80bb021e17146368163011e16c410f896901460bac2b981c7006a06dc0e98e3904860a44391805908b64b54201852f077a0f348a3822d16b211a40b28f8e838f45ac1b681c685d7028c10f85190c52395c1a882f71cfa0d54290829b055a45ac1698e3b029a0aa478f81e91c9a48f40d491530e19028e28c829b05fa0bfc15e82bf22d614d401b836d1e3e19247849119008e3d6c94f8f530146024c7b68402811f351c95f82bb021e058c35285c50c7631b40cd865f0176213442492db121a0bac047857325aa0db40e382c903a638e486f8291088636b20e3c519053614d41698f290c920b12047c0bb1a8e1a9432f92bf0c760aec0cd810f0b8a31b40b182eb121a4b6c28c829b1cfa071c16490df1b024b5c73789cd08f6059473b8dd909fa0ee4047864923b9071e72b82f905ee14840e342eb921a2124426851905360bf417f82bd057e4a7c7a9916b0a6a27341b68fdf1e3e05943249119011e028c6ec8d6902fa1f446e741638d4a171431d8c6d0336197432f86290ade0d5c10f816306d215cc31f82eb1c7208440ec8291004a01b422d83fe85d715cc14d82d3029a4b1408f82a905f2006c0788571014e391c6e492cb012a04a485b86f11df61224175463f8b6215bc14d897f0a2237040db82d3029a047c154801b130a029c2e787cd24c60ef48ce41638ade0bf415f88f502c615c473e8dad0f760a44221cd3701d64b3a1abc56f0d4a171431d8c6d03360a6c32f884d10920d5c96682f705f20da42b9844305a638e410881d905223d4c012806d07ff0dcc1ff444393ae24342b7814d023e44ac154801b0ae227740538df70b9e34dc931817906a6211a1b4c29b259239f41698571042a45d478443579092213417782fd05fe4b7c7a992dd0f760ffa1aac1b70592437c1218d8125ae39bc393847b0f4a39dc32784fd0a0218fc04790e486a3087c2aa8535036e0af41218e570e4e1c8c326878b1e7e39dc1a885010c06381419a830a838f0ab471d82d3038e05343868dbd0dd604b21a5c1e905c507462aa855d228e26120d7cb5303a22d620b1c97f05de23d40e88984821f351c95f82bb03361a9431d865f1b1619ec1ab834b0d66087c1f48d931516087c2d8829b0c5202641228d4d0e4e1c8c395872d05ee0be43d28f3f0efe1f947d885f30b0a173c223844307ce0d4c017835522d606dc1648369021e11ec32785ff0c7e0c440b182e503c207c40d788fd1e15364e2d8829b0c52364c7d885cf1c2e26126c9c7dd0fb61e2c3928243036e364c94b8469227225ba1f4c21f0b6215542ae85350a66451c0db835325262614553824301321cac3bf8fa307ce0fa456f83bd086e4b62359c34b0536268c96d890d0b5e1acc96881d3052201b473185ed0fb63eec75389cd2272385c9164e638536173c4ee8e178c920d72359c90d25b6268c3148e7d0d66) (ReplayFast.packedGroup 6 0x2d2e3d29170954f20547cc43099426351c5218aa70612285635587368e931f143a48ff10f4a207450a430986122c8a553c6290536284c1988aa10cda2c9a550c6411012200c3d28f13142b3f248b88b209427351c59449f582da042a4f5ca010b06290a4efcb2720a626e2495c92b0b0624522b7c5d12295116e6bd867d1af10c2632083310b0634fc40c8815103a1ca47dd87470d7a0c2450784690ade2452184c7471f76351c35585c507b618a431d8685064e277c234836d02ca0c24484828524520cfc22d833a93bf25ac2db89c48b070cc4320865905e60a542c191bb0e92205c8de45838b16160a3c3c5590a2a1e1c3ea41c7942a071c4bb49dd9e9e20524ebc5d101f9273e75d8ea908f6365204fc0790192027a4d1c5d720e1266e356901e930b284c265897512ff0bcc49cc115123f3a6c8fd8dae921b38cc6d7817d1a711cde31d8ff8868b1cdc7df41c782ca11a43148295068a071a47ec0f30272445a435c32322d9060e04c8fd5030521a654b8b4b139e296c4b9884d82ca3a9c3cf87a30e521c047f8810e909727542ac89d88f7f0bcc3df48498b8e005c85148478f521eca051c5cf0aba190c051453b806e00d429d47fda4224a5a32ac4d3206514ce314878b0f4a195432985550bfa403c29942a782ee0a9a3f4c22b0d691f3615d81e28f873cbc1af91b08f832ab4753898c8f77144c854478d83aa45ac4ef909a8eff3f04950474f8c220a8c7d4816f203a05ac7d5445988061164202474b8b42188239dc3a500a51ce67d4849d893a1cde115832e8c031804188431b9f7e0c6c14e832e8e630dac72b472d8a460d8a395c17b1a0d1c9e2f184308d6b05cc7d446b38aaa0d4c29946b188a64982357c0cf08961ac43c142c7886e0b1a33cc3bf0f5518fe0b292a08bcb193c23a90a08b6f087c14287c5228248a22b7c16506d914d62aa9146835b0d6401e81ac85f30114023855285ef169413341ad8f4a16b432b85130b9e1574321831306b21fac327914b0bd60bdc17c81ad22a6352226ec5cf24dd116e17c812a88870f041f243ff86be120a1b5c5b71cd50da62d6867286b3173c2ae86430a850d5e2e1853686ab406c0d0412b80f603440bc812a86a30ccc19c8e1a869303d408b42a781ea050415343138aba190c328400d9a8e00345a242eb866a05fa174cf7702450aee38f86b485530a948ac429387a612e2132c43b05c1090e1e98fd2845b0d7c3198511078216bc816877d0f563cbc2f283e083a70a6c1e692c303d6456425c8241057a4a020e8c1770679071e179819a821f087c12280990f8a0cdc0c040bb8f8242fa006cd47001a2d0204bc1651d4e1d3c187408f8aaa15648a38b80801b18a46a386a5257e003404784c50cea130427d84f70cf219f404b80bb05e60a540e3810f022a074415b85810b0e464c39b410f9272043c1aa85a51fa5074614a8629022a0adc3988f3f0622059458e410f9272212c1aa835b018a10b40f881c8817727ac48f810f1421025e32e862905060a1404b82f3052a02ec11381d104d2099422d858b0b1e4a1c0db84691ffa1cc43cc86cb095a190c0b2898503e23d7205dc2951346243405d89cc83a30a54113826904ca4a1c0db8ffd0e623cfc18881610325071e149836881773a9c08a90cf0f39025e14289eb07fe247c4cd822705d5023e00692bf1a8e18a40e88a0d05e60a540e9808f0b02161c2f687dd0e6a0adc08a8968811f02ec6a386a5001a28340e982a9257e07446a386a5001a025c50682f3052a074c32f8017230e18fc047863904120bcc113822d04a6487c1b5912c811f089c352801705e60a5432e865f038e0c44121822d011e0a3433b82bb022a4af474c878d1b090aee2d58511129625bc2e983c32555090e4bf816516a5071e314874b0e9240b439a87a5056e195408a847b208d028e8df8fb0812f00346a386a50176025c0518329041215bc04740a39a8e4afc00681d1012e028c54586a50cbe171c1138017035e0bcc1aa8115246e19dc0e98243038d074e2aa91470a69028e6a386a5257e00340e880970b8e0bcc0e9893906d22a4c08a8165246e4ae433b8b5b23f64af405182531b01074e6a386a5257e00340e880970b8e089c179829303a618e41048243845a094c968422d9cfa395c2f891f883a7351c35292bf001a025c2e382930cbe005c11382f303a60a340e385e30b4e0d24116835f12fe090c5a9422d9dba491c74741c785e6071c1168115234e4af474c42938ade18e415d409783a2003495f8d47017627ac48f809713360ca404c92c0812f043c50885af07fe21ac43486a50cbe13842e38017044e06bc4fa85d3253610ec1df85ed143a1f743ed863904121e943bd82e107ca0d4c1ac80970a76094c17482f705f2015c73d875109b9043e2d783ff0c523a9c0b2879f0f3a1e8c3d487a51fe217b42c385cf0622288c149810e83a3003495f8d470d4a02ec142831303a2266c96d82a98652082404741d18506197c3148017044e461c50682f3052a18fc22d846903a20aa43fa86510c860d5c08a835086af089c22142a9852a0bcc314873321960d5a0e8c469052a18a42aa855d03a2451c56f811502ca0f0c15b82a9095918fe3149139225a14d44b48115056e1cec3fe86510c862cea29ac55d1675116e179862912de045415b873b0ffa116c32886430be2))) (q (q (ReplayFast.packedGroup 6 0xe2a746c0eb05213a1e1db928c9d0b0bcc31586509cef0f4c67e4999850a2662737c0c51fa63d0c22a838a9cd719043484225838208943864e6389b23c0a730c22f035d393626a907489d7190426a84ea9c8f07d480440b380f202ca71dc2590d99041e3108107096205d2070c3b1006e01040708e4a883b032c20e901b246138e673c8d8308f639c270bce1f1c5a11ec6b84e0d866e3a32701c0e7052102ee6c9835f0175378e006906e863b155429b4237815a45e411b831c9baf08c483d4dc9a3e647825b6c4d316d907460e882b69b7b0f043d545e58a321792396c39f0e5906be33181ae8da3033c368470b819e1c2a294c6330a51131e32284c69093197c424474f8b461d3a6c9c6331e5d362e1928fe69aff14048e94d7b807a4122170c5b505c1353681c8e2e93470f342e289a29a4710dc2014d1d8c7640aa686c55d12c1341e31d906e943315742ac8a1896eb2dd481b46bf8b7e14ea170c35f05c1091e35f824688bf01a422f4b758ab22dd267ec0c51e850b8621c82e099c7174c21f85ea9943173c2f54b75a0ca3d325b4c3530aaa4112508c7990ca926662d78f8c9323264494d8998939b273452e8a1096a72bdc26a8afa969302648bf4b2987a62712593c4d105252a9e22285af0bdd2a862e885ea952f198c28d85dd1ebd1ace26b8f3a87c717ac35983e28cf316e433c46878c761a1a38bc7890e2d2a5632e821f0b621eaa546c627232927ae26b8f50938b197c4e249dd93d613644ee4a5d8b8e3982344c4c10d11290e2f180c504f5284e0b29264941f0c0c19449eb8bae136434c4257896e12e430690228493092412b85a693a7121428641c9839210b24e8c4c9026d1ff631e87fc938b178c42449a38986268625a8682930b3e4481b49758ce20c2a49cc5ad0cd523a608a8daa896b183425a488186463dd42cc91ce909b18a482b47498c823f62300c21f0b6218022f2c51b0ae233b22c4c085254912762e2849c855f15942d586410c52206440b8589205a1e9429382af0ca116262b285110c8219643148819102e40b43d285e50fd5120623481150c520a540b28481095a163c2c48f470621192e06281948c0b0534171458b9e263cfc8de45478ab21f52263c5d50a8d120614a86290f3a1e8c3d0878b0e6a3fc424082b70622192c2c58604835b42043354097835a131c3f48096898f351c26389eb16510a961529114898f351c263863b035a0c9c2e386ab0d09131e0d680970fd2351c14d8629164e2ca4521866d06622a8225dc331134506b626381ad06520a8c5888096835b131c04b81ad05361d2419184d10d6a05cc2cc85a5046e12ec056860d0c2611bc238895d203a1ff4786925b006622046f488e88e93131c04b81ad065a284c3a4867d12ba29fc52189b901320cc449c884c92e31a4c391493984863504691474994260a6c49c8a4302c226e419886410c521d2249cc9b91486025c14981ad0662213610f8a7f109a2af248acd2f0cfa34ca426c5bd10991ff629d87fc898f3c6452189b914260cc4263868d0d563d2c59189d3163d242601a803305a921362eb83bf2219131e509868d0d4e06b4263457d86be3a8a263c4d11d7d025e04b857d04564064263457d9272284c32080970c520a8c484897502c249a43ce87a522e215f44ba81ad121224e424c84c9122a26e40b092690f3e1df48bc85bd01322134697847b217d24562be8909127225d40b092690f3a1e94314891512e20bcc189897292eb3cdc04b4939812e06b42be84c9141e2714546896b0132045479b884da44645e467a457d898e284c3468097035a0c8c31d884c898f284c3468097035a18a426386a7121224e423483c116a625d4190857d130925d64848a130d1a1a9c0d684c7012e29744e889a112e9297604b890912720f042348a130d1a1a9c0d684c70c5215f62dc857d2026202c401879924d2058467186591f523b4410e868f0f5524e648481ad098e284c34686a7012e297450782f3127225aa52ecebf064225ac4e289a1813234e4495d1791e6d24260d68a7e90d31aac3434097812e290a426c6ab19411e367da8812838f170c3c64097838e19041988583109a26844348a0f08d2025c495486994ba071c42689a1066219040d683270992242410f85bd1f3e41a44348285234a3c8c1e08b48921327144848469012f059404b83e90b0e2a9a0b1cd3f1022058a52ec1c706623a847cf81c693d3031412049a18b060cc432081ad13d22a342348a5d064e24cc4d08165043e1f1472a874d0b0a401a52ec1ad0b0627a431d83311f3e3d2c3428a950b8e2a5c4d089d3850a3c8a426c1c7035a131c198868d0d4e3b420e3c1ad16ea351c54c8b4d14ba2da40e3832712ee21344e94b69835a2a643558f4b16d20d7c7a58b6916e2159476191a71d513286264868696eb06b4314899b15322d3452e8b750cda200c3cc8ea712ed2d663538ebe96a706b426386ad1d7d2c860729162962305cc79949df89b240ca24ec4c30d150c2635a8173093906b650983090cca06b46a38a011182277c2e2895d022a3cdc118817324461d3c3558b11079241ea588cd651b61277e0d68a0105e60c246a386a712ba045448f8f3509950c2650989eb035b0c244358a13061241dc320829b0c5222fc4ef8b271016202479b87cb0f521e940b9917116222c8423481ad1645) (ReplayFast.packedGroup 6 0x180c23f87c30906121c153833c8a53226405d44bb858e06b41168623060e0b047e3880b205a190442688090f4a02ec3078331162228e2183c35f0c8217442b290a125161ee48168f130ff63e641998650858318ec59f42258c820c1a0d5c9e114dd01f63be902d0b6614441af83bf0cf2364c29483e7035625b42b5807d044902ee11682c1035a16cc05d89d70a8e12ec26c903710121e943208623066219a44f08ac08977151c11682c1035a16cc05d86410c4612ec55d463d866241c22a3c22d05820b1c4eb8641035a151c04b84d516ea182458a4547845a0b0416381ad0c461ac481b880b205a219411681ad150a18244268b34860f43c454642c18176275c31d82c11ff6275c31d86091672175411682c709aa025c32c81ad0a221ac431e854715121e742da83c124d20c1c36449cb8ab24702160c63b163502ee05d8a510c7629548b68321139606b41608b570a8e1f748e28b5c817702ec5288a950c760b0459c40bb94a22a5411682c713ae135404b81ad0c7615647fd916d0d620c8454489c112ce16d404c80ba94a308b40d6862310ca40dc4048a510582151c59a4a51835a40dc404822d0c821e942a38a3993c2291a432c5b30aca40dc3e3c5d10c82202c40488030f521e9478985ed0ca20ccc69f468fa04e3f1a31eca391f910b1e559822d13ae06b431e862314a22a3c34785b30f8e10dc5778565058e17aa3e3c5e3018a16cc7e9842d06f2109c432914715da15643e387d2951f06b455985b3045a190431190710ba22bba4a8d14712a129465288ab30c1e2c4454781ad0b6608b4320862315592ace31d8af2955b40dc83886691012175c55b8ab294a3275c55784d915cd275e1168a51035a16cc4eb8a51035a40dc4018f131f5a182459a4a51845a19045568331217a205c3d289e114a12ab65568a518c76294459c4ab78f4a2782556c63b0582293254ac63b14992a3e1988a3c94cf121c04b4a5f909a2ce2528cfad1473205c2a3c7a50f9208b40d6860f0c0e151c958851493c3188c3079170938f19043a490e1151926a60b284d50f6926361988716930b061c7b8496d8b1e3a6a458c0991a4922663068173097a169435a47179fa21a542c390f8884f1694213828087ff11a41ff42c792da1f6a116c22d058e1c5c0d6863b161a16cc31186690c122c12116c717058e08b457c88ad11623ee41988a3e8e2f08b458c8899158a0b1c59e85d1035a1c5c81b880b0f5216cc12184370bd615542ab9147166d226638b8899058e06b430684d7164a2cf47ab823d150d23d62688f26913318ec116889916be06b44c288f492db1ae481b48f5845a0b1c7d6860916a908f62d5835f047a3f1a44cc2c7167a17440d6863b1132205435c9037168522667e8833111a623447dc8a4a909740dc0d6422d858e08b442584d51649212e5788717058e41d43228609166d1c5e31d8b42845b18ec5a18af1035a40dc38b84e1055a188c3588b3d045a2a1a3e0c511152a212a38bc2c7035a18ec3e082c7035a18ec44c8ae309b21c5c163863b1f5a18245c148998b663ef456247c1961a2adc2d98fbc8e2f20547dd89de8b9717447e8456988d23e1a2b3c5571dad08f67d38264845b20243c5880b0efa40b423485b30cae0d7c11685291b2642fc241847f035615a42b3823d028a070438b8494858f06b431d8eb1170e2e242d582c714ce40dc40587a90f8227842e58609170a225e2ab8ca08c1318f430447c18c763ac45c481ad170e40dc40587a90c7a47145c2860991ea0d722e5c63b171206b481b88030f322c3c306860915ca10ec21f8aad16e63d5c2e58b608c1310dc587860b0c12090c5b091870f810b1e31d8b89161e06b4311860f22da2c44799832116c2058481b89e110061e649508fb315ca0ef42c282c71fa5212e40590368b9718fc4c641ad835a18f4597454390121e9440587cb0c86188c30786070a864ac432841ad8c7a06b457542c19e320b041ae41ad9dba06b42e5884b0c4619b2425c6410c46183c5a58808842b0eb410a857a8b9706b42ec85ca8fdb0f3425e435d8c1e181c1ae45cb8c7a2cca0d6c1ad1c9a025c75c81ad1c9a025c006863d16f63b745be85710aba188c30786071de23b0c0f082c105c906b60d68edd0c7a3c3469f8fc916ed06b631e8b2b0c823b7431e860f035a1fb47858b11162506b62ea86410c7a06b42e583311471172e31e889711323b7431190771f7226a456585bb201a41ca0d6ce4d012e1ac4311863d1dba393404b8f290b9625b44e382270baa33f41bc81ad1016200c3e587d30aba212c3498a5e938f188c31e8edd1e52172c198835b03c23bc452f496d87a60cc452845cb9dba18f431d86230c1e08c483b8f1b1f7e0b048bc81610cda203437f85cb07a6271c547896d099e3c3c04c83351a25172e2f1863d0c76182c30485cb0b4d3ca676e863d0c46183c78582311f7e058433688030f3249a43588a809e1718f41988a449c9b351c2438edd0c7a188c7858efb16fa188c76e84871df6190c31e860f0baa39345a78f1f1622297a78fc3311f323c367c890ac8fab190c83387d49e1718f45954efb8c8616b42ae91c89de316b43e383589dbb18ec31e8b309d7b175c26c86909d73003480f4eb78c823adc3a44afd95fa443a758c60721393a6e11e83e6855f0abc3a44e99902646b42944e8f8756)) (q (ReplayFast.packedGroup 6 0x32fc9048cbd03f6078c0d48c4b0426076400b86a49abf0b645818bfa9a4b00f40fd86c099d300f401d8c5d05b22fea559c1e105de2aca658c03d1896483c0d4905c9943156465e4c9587220e6463bc4971965319630e860b15d60b448814c5ba41232f43268cb70a0232fa5eac25d20f12e2604180a6970f01e428d851d223e448465a8409082e09dc6594b85a09e32ca5c1c339185d1d6e3ad8fc89703032c06b8bbe96ff15642ab8b3c96fb42249184b7b8066147c28e808b01f6009a5bbc17d17292dd628c851d0c1641bc1ba4b5d96ba30c25b9cb73074a0e8c6664b73a1da336a5b0c5190a3a47fa5afc15b1ef92d76613853f18792d5e6768c650a7e332a5aac67d065d2d4615f91fa969733b465f852318ad05be0b5816f1f55287650e8c76961b0ee45824b07829a354a3a1c74302fa05e45ea4a238436288a582c2190aed2b8e28c851f15c52b968b191ea95bf47f45f84aad972630a411f8c249453076415e82688e873e145eb43f387e60dc224bc51b0a3a0e2a1a2d217184906e62e785d315bd028e3a18a290a32125c0068b01155a28a43a184970d4a005c006834501460bbc28d85ab0c4e06e458385cf0c86442a556ca290e86125c0068b0e8e871aac3a14a1d97ba11ec63847c996a233823a1c5190a3615c4514834519d9028e28c851b0ae2028a39ecc57190208fc5d8454598ae32541598bf089fb146428e91e88357146c28e81aa814728a405184978bca0d1628d8b5483730a144da40a3943a1aac00689b50d56003428d8a29155a028c27e8b4b1922336c0a58c5503fe13840df81b9068a2e1417d85cf238a1cf43a187dd0e321e243e481e3092e0e5c2a243458a361aac0068b070d5600345148aad143a182c27e86110c3a146428d91c50fba1f241ac834503c2397a27ec519001a2c02051c6ab143a28a42cd85a10a32121428084fd16ae2c1421880a3161a2b646698ce908262f3a051c59b0b4210c428d8b4b19a633a45e7841315be26bc572862701452d5e28d8a9516ae2d2c8f74b57961a47ba5aacb0d169715942ab8b84961b146428d915f16fd2ade2f48c80943b005c55690110d4a28746a980f90066325455b8b0d187e0cd46584b0d830e062c82682591949287630e860b05a6146428d8ced18ae32545f882b314392ab628c8aad0c22187416b82e4955b184430e860b155a48e2582c6110c3a09bc1724af9a48630b2556caad15d7146428f825315c708440ec4aad955a2ade6ae859b0b46354c0c5827c9567184430e82e4955b184430e85190d4a005c7b782e4952b30f462d8c28945348245148a8f0d5528a628c8b7d0a3628a45c04a8f801a2c2a546c50120792a162d085190b2a14741d7840388060dd2539c10121d128a659e855919d9288e1db8576943b28a450e8559144529be1da8ffe94bf16b47de44c79f5a3ebc2634a55812e2c92528c5bb24b928e60cf817e93c338cc77984e71e050d164fe8b07136a2c2c0ef8b0086330d1418c46e78b261b9a4ebcbb117e205f461f48a3812e228a4c6c5b90c4a15748e3901292eb3bbc6af84111dc925b6229842c9163356c20b8ee29133189477d48659dea3ba42088d6290973eb4523449b80be016c24d47fb8bae39aa3e3cfd31aee33f23e1c5ad0c4a1f1c92e434d8bba07c41a688488f7344e47a0913c85830b0476c474b806a4a0a3a2cb2309aa2c5a393c17304ad1bf6524817323aa23347dc46c986be22c235ac413220d1a6619b8ea08a63011c298468b8b8e1a2a347c6ab1ff119e67528d8f08f63ad2338c3311ef508560e582148c7718dc865462387921c9a307c6630e9612f2304c6450d3117d60b2907c8b0f19c418845778a3614642bb4585843e0cc42a9c7450aa617e488445539f3217d43a245518f42206c3d18ff113190d362a98551069a41622b5cf73014d151e1e084ab0dfa3c3a2a1c1f106b514a631b8115057112ee1909273053a426c52b9054895f0214013447f94ce2d121f3c19101160652187c07d006a00cc1694307a0422c7210ac1cf1ede154c10a8550858f01f4783859b23450b0633e8ea2854f08ac1908f54845b06a488e90a4844b00f472341ad8c0612ba03eceb100f906ae1d68388811f1a3c6c9407d811e01f41168b410356182459d85cf0a8506ae425807d0c762d1a05dce710a4638f2047c22d035a1594047807d845a02ec16389d70c8219640d682ad0c46183c30681ab0bae135c04b8f57044a16cc31e9037101601f45888a2c844b275c11682c709ae025c2eb8409044a0a9c198822d0c823e6440c80bb0c1a12f41eb8f57058e06b431d902d151244b452f42a78c1a02ec11284bd0b4a18ec35a8a4c844b02ec31d8173149a02ec306822d058e275c26b80971eae175c32081ad0c760cc47cc8819102e40b43d28a8913c2297a0d5c0bb0c76183415381ab05822a2405d81730c7608941988a4c844b08b416380bb0c1a3d5c53381ad0c76089459f42c1a20a12f41e68a72835708b405d81ad0c46183443281ab02e6441425e83cd14e106ae0d6903710121e9431181ad045a219452481ad0b6608b405d86410c46183419886691fde058488284bd079a06aa153c22d058e19040d682ad0c4616d41af830705823f1c40588091006203c816877d0f161e947898f3f0d7a213425d8f990b0e16141f083e701aa14a451c830f12ea) (ReplayFast.packedGroup 6 0x22fe28c851d010a0fe484291308383010c08081c08df72d8461b444d8a32146c56e8ad70aae156c22646d7800a06ae07d882100e2047a0b4c413082e3302074c51d000a14641ba409b8dae026a04ac6fb02d1001665c8095035600145f188bf182a03a40028be3037606640938194917f00145f1814d117e32dc04a84e117f603dc65f84f7196a0e844c1800d0d1a325c33e86a4917f02542798cbe8f4f010484a478983f20bea39fc267065d1c6e1fa84d08dcb03e47d544af8b2a182c5a88684892f0ab47a243ad87ea350205bd1f30e1d025665c80b7000a2f8c04a81d9876a48fa04ac095016e32ec0028be3196e1394617812d82aa14e204ac0b7000a2f8c308861b0c3a182c04a84a50c1e124c5d081bb025a2f120ddc04116f504b665d851b0a3a04b455e838f082e32ca096ccbb08122e1c3d384da812b04b465b80b7000a2f8c28c851f029a132c1d68bfb170a005c5d0803b027e002c45f895d163e26e43ca80951fba07cc0dd81d9189504b605b800517c6184430d861d0c16056493d860f025a14e4617412d800a2f8c1d68ba124f6305409680d1249e03a21d6c3f5099104b60bc84c907ea2e8205bc00517c6184430d861d0c1632d41d68497185e03640968c150c1e12bc5fd813b21ee493c37a81790f122e8464b80b7196e49242658b510036005c33e91e11ab912be002814d17c504b624b8c2f075a32d465d800517c600cc07d927b196e052405b878f0daa1bac096804314e63eac5e28077223d04b665b8149025a2fea24bc3ad196a32ec0028be30b3616840aa81a701be2f14218841315790eb665a8cbb000a2f8c308861b0c3a182c27384e3185e32dc93d860f0b4216548bd84cb0992006c00b8401210e1c3a074c14d17f502de65a83a1001712445338494800b02dc64380e918e22e0c7268005174203945724005816e002c002817b182a05f461781c58c22187453041ab9c8e30ba074c00b000a03a45d0817d185e32e40758e4715c903a605b8c870062039c0d58ab318ba011410580e91aa631dc0a78cb500ea3a848b041ab8016001424b8b7881d3039c07480b7190e04346328c4b0566002c0a1802b1952354c0d58fdd0e7e0bec19a8c2f029e316c0d341ab8a36325438d8cbd21fe32d2074c03d0072288a005c0b7190e043410181ff18e231946254005816e354c0748cb5016e321c0a1810d0056187428d860b0e360eb439f86e518ee00145e280390d82000c0d58c4b05a60acc08b800b038a246417d92091941070628f851d006212ba0d5c0e9196a31dc015871b016e321c0a18005178a00e43609017075a1b94021810d0b36168c28c851f0a3a00d463281ab055a045c078800701ea009c60a80851742026c11c8f6f04f506ae05b810d18ca31c401c8c87028600ac28c851f2406077465e823912f900160748cb518ee0eb4372871b008602dc64381430056146428f8cb118e20014625803514e6305407a8117055a0b5c90181dd192e317465e823904ba34945d09017035500161d686e5196231c40748cb518ee1c6c02180b7190e050c01582b3224e045c60a8005001629cc360803100062e8411f81c0996302dc643810d18ca312c893818d182931de06780d9178a062c61743ad81d2357c1d64a23978a09bc62e43ad81d232d438d80b7190e050c0158fdd007e00f401c8cb318ba2f1451183ab075a32dc65e826f0c9a31c42f48b3c944700ac0748cb50e3602dc64381431fba00fc63b471b87220e5463b41ab80f6034c04d40e981d230bc0768ea115c903a605b8c87066a32a205bc0e918e2397c05b80ed1d4503a605b80ef035603a47518c2e81d303a405b817d1742124c65c41ab81d206ac5d084979c76325a0d5c0b70e36405c24b8a23178a01e40d5809a9447125c05b8a23197a03a46c98c4b040206246178141192a09bc6588c5c892f03a406880c9185e06245e241ab847233a2074c1ab1d3630bc38d9017182a03a45d0817b01ea02dc370859b0b42045c0268145256a32dc1ed83b52156125c062843483571c6c80b8c1501d22e840bd81ab1d4a31c20d5c0d303564912752ce9b185e0ab40ad8fe29d3730540748ba1016e1c6c80b9099047206ac6388ce9842e1532074cc1501ea33a405b871b0dc203a46178b790282045c1568b6518963a9474d8201144632f2752c0b71446325465e40e9816e03a4751d1631d4313e465c4e9b982a03d438d86e1185e2de40a08117055a325c74d8c7104b23cdc1944e9b985e050460a802b01ae1b1436c8e9b24622f1274dc02b185e050406b86c50e0e2de401880b7021a186c30e851f0a3a010404180270216054465d81a109c2139465b8e6b876a128a72fcc2f066e32a2726ccb91c8f13ec65f41ab8a32147c11c823f2202312a05bc1ab016e35de2cd85a3050106ae05b8c5d1abe364c0d58d77185e050462581f51961364e6c98b649aef02dc5544d5f996a036c06780d518e22f145d08b89192d02de0d58cb5016e036c0678c7104de2f120d5c3911aed02de05b82d917f604e4674802b18c102de28c851f1abe1bc436d8e4718e209bc5e280b3016e2e842048411212e32cc62581ab040232f2723c51903fa312c16b8d93857a325a38dc6ed1abe1c6a5c2c3910c22187430b851b0c1632dc1cb8b849aef146428d906317b51c6e62e871b0c22166c28c851f0d42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c1fc8ba7174a2e6c32684e901b22e8c01f8ba7119e014a2adc6110c3a156c10282070402319c623915518c9156e648820303fe31fc62a8b0718c903fe0458743000a029c5b08b7301fe06ac04580d1000a146428e882106ea2f4c036807307b6332401f880123de08e414841ab811600140be817917de06ac61040ff8116001407f855b02fa05e45ef81ab1821156e00280a716c203fc645840301160344014874316e62af4644803f22921e1428c851d10420dd4036807307b620042288239050a0a4463340ff8806022c06880290e8600140538b6116e6146428e855b0f0e2fa4410837517a601c41ed8cc32256452460d86cf02f203fa3c3c08b01a200a400285190c9a2f4c029803f17fa05345f246d797ce44ac60c455b811605f421e4403811600140538b61100d0dce55e8004814f001490e80a686cb086c7ef40ff813a03fc03d8bcb0376306a112cb9521f62e6a053c0050a3214742ca80a70b42100a0a1c2070402322c87d8c4c814f022c0028373014e036466740a7828633841128519000a029c5e9808b037a0dcc0a18b73240e335c5f58cc5005600fc28c851b12c20d944af4225800a029c410806d0a322f4c0a18373011633841128c1d02ee2faa112c1c102062ff411243658ab615640294225a40e260411c8ccf19ae06f45b985190a3633945f5802b022a327c12e8e3b18a20d943e48201044a0bbc5918b2d166a014c3c3800c814f1b5c89586d7024a029c15f8c9e8dcb010c37240a793aa022c3a1800506e6050c5b98c1d199e33846478c9f06ca081c16480a718a2020c0168bcd00722df24eac1250daf1b5c002497d8742112c8028490928f035c0688b98928300fc01e8c5e8e8705240a38c8c8857036463143719842334c9698c0486cb48343e48b3c811700141b8808b06ca10ac36b80df0c22166c0d385030d421d0a3c8c26f15511d0e2d085190b2a1474352801720f2100a388d14f14c615742ac8b2c8857022c1b8842b000913f633e86ac892f146c50d897d16fe159450f4365800a0d941b8808b179a10ae27d8742828713f400240e181ee260a045c365000a146428e8bb923d2487461e842b184a08040168041006e30cc1d1808b23da30d40708c291282036c0a187110f222fcc07c8fab01062ab416c8c27092e42920a1c1bb18121b3c61b85190a3a47c41ba8b9307b601ec89140e18a3a30cc07080d5172614648f88c3681c310ac137808b184e00f461e8c3307463094100802d01c21b0c38f8c27187a080428c8bd316ba43aa070d1ed186a04fc584408b987a30cc1d18bd7128e2e4c06a89d50116050c0a28c2b01c230d2045c42b184a09bc613803d187a080401680370a32147436090170116302455992b4811709bc61380410a3e14740458a73004e2fcc0788d7a93ab251c61e842b0b4614642ca851b152a2ab413389d516fe2762559c3db06e92a161378a618c2218741764947a50e0fe461b4941985630f43268940885730f42158c2b243a47b461a864d12822bac6164941952a2cf2215cb65057a30b21b8cc3f000a25041b891ed0b36168428c8bd30856332c66a8cdd19d6103c5594371a3da141436b85190a3a251c1d98371034e16842ca80ed1e55288628f851d0082020c013861b0c3a062c0c4810a92fb146c5108a1a928f33b44be8943a4362c924a0d21d00090d96002851b06ca10247bf8821075e05a23a1d161104116ce66984111991113620484d71ac910be5d1841717590fce5ab88ca86cb0d941f98005243a146428e800523d202c42cd85a1157a10bc66485190a3611321f9c365016200142cd85a10a32146c1bc83f309fa48742178cd3089b250c4a08559128d0fce1b283790b42166c0588437085e24ea1b2c00506ca0fcc2269215186d113601c80b10b36168428c851d172600a43a180c923da30dc6168c3516c22af45a88e21186610bc618837523d230ac20883db187a052c326844c87e70d9405880050b3616841f98a6116c22af42178a8510422b5c27081690b652b5e0369224956f33b455b8cd4950b00140588a61157a2a142d08b610b3610bc56e8ad6963f016c0d34add800a2d848f68b1f02f62e9c5d28add17592c7e0028b6123da2f9c5f68be915bb10445594ad7974605ec5f24abd8a322f4a542c00514c22d8460c80b1182e10445424ab389c616ca542c5a1000a2d842cd842f183247b460d85b309c6307a37dc4e1034d0fce05880050b36168428d837307e610c47bf43f386ca0fca36bc07110410fce002837307e6146428e86d723da47c460e86fb07b603a237dca851982330c37d8f1d0da12a16667852d0dba1ddc3688cd68df7033c87946d78a3214748f88cde87e70dcc28d84091efe05a21b9c5190a3a0ebc1f943658dae1bec1b981c1000a02141b288bf17d6337c6678c0316061bc436d870a86e700141b98a61950a2082214c4ff0851288e7bc8d6486e702c4002859b0b42146c5b084311efe0dcc0b4c16919a2104466343738b66138428c80050a3a45841b9497d99aa33ac2718cdc8b67001455e84fb16ea146428d8abf15822b1c2d9862d0cd6202c8168b7f0a491bee36b8039016200142cd85a10a32146c61d8bd700561bec2188c331efe033c2098f67186e47b461a8979028a2af455f8ac10a1a30b433e8ac70b6618b481b880b205a14942ab855b2051) (ReplayFast.packedGroup 6 0x3c024818e80ef001c00780a700ee30ca053c007019e036c5dc8a85185101de2498c3680a7001c007801b086630da026cc33019e036c5dc8c29009241e484b810b0472014c0038c2504de309c02682ad214a446c3864053a3f6354a024c0310a3e14743d3400f801e034c05380e900923dac0a18c7317ee034c000834301922efc308859b0c36187430581ab0376303c07b805300ee31f20d5c0d301922efc0038c2900020d4c5ee8a1d129a05ec0c48c0e8287354c053800f0192001c0638a6104de458c5dc40e9801e03540748cd501aa001c61980d31afe31d2074c0a7018e40f400780d30192001c5dc8c2901d2001c050826f16ba30f402083b5018e00041a985190a362cac46483451c960844632815914dd029e0078007014e050c27f84f1186d050e06a80071866140466a40a7801e001c05380490356050c0de422589f2300a0decc3509f2335a0d5c00106a616842ca840509f213dc61f414389c2034c0648007009a014400085190a3603fc5dc8c2918620284137834316ba0e045418b2b0eda0d7c3c7849081ff140c27c8ce48093003c06980c901aa001c02440a7801e034c06480d5000e3dac024cc3317921e4463a400f801e33645d1400f971e003c5c680f3175a0124000834306f2001c5c986110b36186c30e860b00a610bc5c5818900ef1a84307844d014501265c680f300020d0c0038b9300a6103c5d284f91751003e0008343171e003c5d280cf171606ec5c880f7175a103c029400f801e2e2c0668b99175a02845d78b8b06f2166c2d085190a36105c21a8abf15821564562400f800e2e4c0008343171e18442cd861b0c3a182c0dd8b9101ee014c5d6860f175213e422686a10145001e028800101a2032c00380a71fb62e2c050826f175e2e5c0748ba3068614fc0078b8f00922e4407b83810e5e484a024c00101d22e8c1a181bb171a4964581400f81a2029c0038fdb01422ebc0658b8b04de2e5c0748ba30a7e01240208a73001d012600085190a3600d447585231729003e00780330dca029c06880cb017e2e2a007c0d1014e2e4400380cb171609bc5cb8fdb01422ebc0748ba30a7e010400085190a362e745758b950a46003c4759226801f029c068800701962e2c1378b97172a06a40008fdb01422ebc5c680f501d22e8c29f8343009201440178077001e1d8c1c040a7800e0364053842b1712326a053c51f000e146484b80cb000202840538bcf1776148c7b580ff1796050c02281ab05b22fe45e041ab97962f1c0cc8001176a22bc5d98d51031d050e0538d7681ff032c0538f6b178e000400380a1179e147c28c90971776148c01880c70a360ed40d58143177a14fc47680fe83570ed400080cb014e3dac5e38343000e02845e7851f0a32425c5dd803100a2031c021815300ea082c5de853f03561dd41c041ab8352013c9284143808a03fa029c04d00a2014a07fce4b1aa503a621180e8814f029c30881c1000e187413782ec81d3146c28e8276814f020c02080311f56066409a819081430edc582405380a604a2045c34306f9014e378877106f9001e06b80d91702251c63a8083086631e2002c0f50cdd000600291ed000a146428e91e9000a029c28c851d23e2022c00380010142080402981f3040a03a421e8c9915d62ddc5ec40e98b4614642ca851f188a28a45b240a1800e00040298005014e2d840458f8117de02845b282bd19450286027808b000a143c62a81fd05b231fc602826f16062f3c378841d0db6308405988bf175d001e0008053000a029c5b0808b0a3214748f890fb02ae143c89582d9000e02847c08baf03560dc2050d0fb0a1e0b64027820102862e545fa8c0b09d202760bc924e800f336c1008c4e8003014c00280a716c22dcc04585190a3a0004666800723e2055c5d3912b183614ac0a68c00800f00041b98cc3000e022c00280a716c2333406c8cdb0a3214740de8be900564524383837507f220045d34007800a14645e9805305de03fc1128001174e022c00280a716c2333406c8b730f0e03a41ed8821000e306c29587c918021b3c362814d0379001e00280a716c22dcc00080ff174e014c17782250f0e03a41ed808b0332480466680d900e244ac0de87f70d8205f480b86e1013a02840038239022e0ab45aa8cac8003100c00040578d82405c3e44001800a146428e8ab3000a029c5b0808b0e86029c0028b6116e6014c2ad837300021e1c045814905de233c4a08225100e1b0402b90170eee1f2436b8be514ae305a36bcb6113aa43ec0ab88210dae44ac036807308a210446058bb70bd2303c148826f0472459c60649d597ce103c5f648078f0e022c0a482ef044a015c3bb88069283485400248cf814e00145b08b7300a60dcc3c3808b0292146428e802b00ae1b143bb8707100247c4403c00516c22e945d1927717592006045817d034100063c3808b02920bbc0028b610a321474410837500e20fe47ed82250d82015c80b8777089633045d287c90dae05f4000809c8f9305e49484225805600b4014822517191e1e4a082d917f91d0e063842b1fb6020c898455b800a14645e9808b000a029c5b08cd301b23e040a48b73199200fc07f8baf005206ac51240ff800a48540534053800a029c28c851d0ab603fc02991f1175d014e00280a70ab603fc045874316c22dcc28c851d06ea)) (q (ReplayFast.packedGroup 6 0x9dc0df8033006a22b4009882d022a116a13bc1e700c60184032806704ee22b44448863031e0c8c416887906620b0447381650f8a1d343d08015213d0b062e28031006e0b0213bc277031e21441878f19109d0c3e0f3864100c6018403280670662005434a88150e8e1f140b08f2d10b6059440f42778c4e079c320806300c2019403383fd10a20c8c4368331002a0a6c34a830f102e0bbc3d286510a2a09da1fec06300c2019403383ff080a0ff440f841d0946228c0d38a67033e4734716441d80ce018403281ab047213142bd829110c210741428e7c87fb0c8c0f3806300c20194033801507fa271c43b440590aa0c8c43743ff8472283c1afc29b061e0bbc0f3833106bd0ff653384c508450d7e032806300c2019c00a862703ce190434a9137102e1e9432885150aaa0d168a388f8863b06ac00881e700c601840328067114a23cc44186290c820c7442e818f064620ac43a801505360cc4187869505de205c40a881d0f4a1d1c35e86530f8a0cf419d8a6702ee13141a2431d835623cc452806300ca0ab41798301035608e40308033006200d4032882b022a33bc6b9823f052235f2160c3cd0986101213bc555228e2212009c8ad006600d40098d7480230c74008889e82e7189c0f3864100ca018c0308067002a08941988695102e1e9432885150aaa09da008c06500c6018403380150356079c32c817300220b04320862908560194031806100ce00540b981e700220b040d58033006e0ffc42d88e1022a0d7c1fe857b1b3d0ffe0d588c500ca018c0308067002a204c3ce878b0f3e40b4314835f0b6a213429283ff0aaa04548a3885e8857018c030806500ce20ac414881f0a220d7c23488131d321e743c587eb0562120a160c1ab11e6218c473863306be11a4409879d0f16120c009c115105900460c783270646004c00881750356018c030806500ce0b0421588e3107a21d423483c102ca087c19887fe885700cc018803706be37a433e8033006200dc6d08d2902f637aa160c82910461544409417388560194031806100ce00540d58033006e1304251842f02e623cc416886306be04546ce4173835600cc018803714ce11341608da91b3233cc33e835f013205cc41e42c1835600dc08a82c110b911360d5803710560b061af82c0885f018c03384c1094600cc01b818f0cfa3b7a215c06500c60184033801500c6019c24f84231df10c76459831d090a0194031806100ce00540f3868d006600dc3528ede884700cc01b8dab08f63b6a18ec42b00ca018c0308067002a22cc48186290846079c3208035006e23fc3a489c7102e23dc3d285c3063a193a211c423108910ae0318067120622cc1ed80310856128c53384d11a5d10ae032806300c2019c00a88b3006600c401b842b19ee11ec693442b80ca018c0308067002a10ac0188d34885700c4698803109e634ea211c099105d107642e856510c1105611885428807135c3fd43fd91ca159447043818b721f7a1b9cb6f09510dc631785ad0ad10d766b7872b1b9d0d160198031006a33d411f8d78855733c46b681791acd09f66a386aa84ef451c453422585de0bcc42a829b061d079e6a388da837b0c940b9409b8fe611e4365407980f2032404d80b281ff189c4e54015802a03fc44f8074837703142f1827d048216940f887c6802b03fc03a81bb037a351c43e80150af6451a00ac8cd118a236c00a838b119217542ba855703ce0f243e341e7919a236c0188037044a224445c84d7079a230425f91d9080a21c42e285c911aa20e43e084151dcd06f60dd80ff00ea00d401b887d0b8214dc2bc85c10a7600d401b916b06020d720ddc0ff00ea00540de81e704ee03141e987c703e206ea13bc0151a8e44b446d8891119223340d588d50bae10ec4c688d083cf351c0f38276844b089446d41e78356351c06288db11aa18bc0f3914703e2155412088cd050615ba0f3c015006a00dc3e385970af214da0dec0ff00ea00540de838b03ce031467e83bd085a10dc46288c906be16d431991a90aae23320f3c1e71a8e03fc03a827791b622e4112c4d91121079e07f8075037a00541c58e77118a0d7c46488c511220f6c01b84610aea233421d8566837b00540f8912d018a06ee1ad8241044e0a420d5c6390d7d063e03e829b121105ce11385c7248103fe6a380ff11bd050e02280410b4a167414040ff808e3c240228041008603fc120819523aa0a0c44a819909b2232c45e817310e60cc43ad40ff808e011402085e30a7a0a02074c52303ce1cb2071c16b05563cca052c0290072488203bc0cf01c5014e86b807d0589013626887ed0995003e0298007009a2fcc00780c700020d4c2d0859500ee2ffc0678bb5250e41e41fe81a702aa029203bc053000e01345f9800f00ee0fd4869801709a101de0268c0280a7001c0268bf3001e00041a985a10b2a08945ff80cf176a4a1c1fe84fb180d0136026805301fe031c572804c80a7013400780c700a603a403b8103032d03a60188a2080ef013400780531aa6056c30e85190a3e182c03b909704b20b547f140a780020d4c56f40a580b61874018861b002e029426589f51f55014e6a9804d20960134029917a80ef48ec5df80cf18e9014e0cb80c7001e168c87d801b16a21f841378aa9009b003c003861b0c3a146428f8077181203dc026807700a6) (ReplayFast.packedGroup 6 0x5ec6d542e3808601141714197a3aa065c0c880df00e9179e2aa91a0890302642d8821f07823a9c0b2879f0f461df43948ff107ca09142f3848088331df47dd86bb08311cb67ac84c88e57115c22a80748e2f165c2c98041008e10d2389ca0109aa27fa372c4d912751b5e8b48ef48d9f111421c89448d9725cc499843b127d1afe68d8d9102fa3852291c523137506ae0d58a3114b506ae0d58a2f087e28aa34acddb1bde17a46fe469189ce13947764029805e00b40148d0a8adf40842b7466f922202644ca456f94460c1c5a64065843e16f403244438e8e3eec0b28e650952163c2b7411380fa0a74191811288330f042d78445088612aa1ccc07d064621a2143c7a90f0210fc6718287083610641cc8b7c86170a5418546518c4e1e5c3d285270ca206dc17782ce8be716bc22285f287bb174410f828506621a4c2e0910d0fb20f7232dc0712105194e3e385a50a4a07ac1ad463b8baa15d2140ca4703e307c4140463786623e6479090c083af0af40eb410584520412319c13f092a409488946198c821354348444389da05e422142eb8c760454175460989aa170c34a8fd10f4242d22edc79f0f463fc4240438585360b3a140c5db21de0e140628281046608bc1528027026a289a300c211059d170e26a881b217a170c4b28b37103613543a68717217a1d640cf833f050600c452545f18c060c322e1c5d50c11170610f85d1050a25c491445b99a8e136459d44279cfa19f473343b7876e119a17cc6490bb60be48a38f0903e20e140dd80c506b6109c218822705810aee01e82bb03c916d632d8dbc8b2302b4057801b216115d61988f99102a1d1c35c866d0bf21fe22b7c603062114fe2e48663079a12fc871853e80230044537416f802205ba298c0110a6115a600887b8854b0044152456780223d022adc0111009150e008874e8a7f0044961453d80223ee20e9c01103a50a8600882a08a77004472544218022108229bc011212114ae00887d08a4b00447e543cb80220f2a28ac0110fcd143e0088f608a0700447ad40278022009a03ac01100e907d611f81f489ff04f4094400b8742002a074c20101d1018e10f8062869b19241a6430789c20c1a116cc43000100160bb800480a7186402940778cca375a01cc03900ed07d60fa822c884f178c21343938c4a3bc20cdc6370335022e1c9808a81870f5406141e583ea0792241c4c524a902ce06480b2859f01f416742d580fa0b52168c07d05a1120632e860088f3170c95b44618c4e370222dca6715cd113632d8480885f18ac3df436b8b6246d21a8c35106d510ae320913288472a8c00042658b5e099220ec0110772086480a4355a23e139c1aa440580fa494a1ffc2550d99091e1ef8246861f04e4079830f18b1002e271800a87fb1d2440890a086e70264682435f864608221abc0470082389c6a184111c450b4e03e82d2868b00045cf83df19550ce60088e86863b13cc35340578052015a002c0cb00090c3e36d87710e2507f60fe81e4858300442b98420856303142f1902e84ef475c943424781a21f22029c15900a5089606d86c683cf36540be8d1e837f007c0118174837b06f470e83331c1506f619c8e0c818708cc06180908357111421d8a36831f39fc92b8d38801705140059025160505ce3178ff31f65026e2aa8356811f1a0c2e3832880cf191c2c9869a80cb196c2c84063837e091c7bd406182f6376a01bc27f127100d62228ef2806717442f64031846217c2009c5d11f610046018823903ce004400986250c82199c346806300c200cc01b806500ce414c40488030f4a3c4c00a87491f5a42f41a285550ca2193c1998225090a1a941488e388063004400981e70062023c3e185550aba00d2047c031108100d68a3883e806305cc008801300ca019c01880350b92170c44388ef0af6023c2ac8344806b00c40f3868d0022199c352817300261894320865900c601840328067006a23bc2bd903710063c4c00a91471f5a23e201ac063006600d401b80650a6e40c42aa830110c20bcc6c4865119263a4472182b1013500c60f380110026018c030806500ce17442d6803082e7004c00881e7006a00dc41a88a90f8615542b28357114900c600a80fc80272cf40f38011115a18bc009884320a6200c789806300c2019403385d1239615548a380151f5a23ea009c011115a18bc59e85ad0cd6004459e85ad03ce1744113806300c20194033880b10061ea478980151f5a3fb447d401183ce00c401a8011002609dc32f8173115a222442182c1044e476c00b81bd11ce0c9c8c3882d10f211a4431889d02ca0cc414a84d906e505ce008801304ee063c18781ab02e606f441a883d063a004c420431d83ce018c030806500ce0054157417384ee06ac0088013031e0c3c0b982f300ca018c180803300ce21d443788770af6208c2b281151b0d05ce0f3858302e62292187c1ab03ce00c401a885d1062214411385c904ce06f44308283061e213a0c7c2770356004c0c78323064e20cc1af883c84ef004c00881e7006200d401b89031116211411391db0b92099c47f828304ee219c818832111ee21ec187c3311e4509de0f3868d0d4a240c031806100ca019c15682f30602005474e401391aa004418e801300ca018c13b82ad060206fc01a830f05e638fa187c03505e6390c33e8e408027))) (q (q (ReplayFast.packedGroup 6 0x11b62368311149511b62d685d108da0da440587a9066216b42e88553043a3fb2236caf1230a18f2188c5350f850aee297846f2259088e2ae86430a26197431582f3052a3a14255922b0fea11ac23687470e660c4415a822304420aea255c62b235d12a67fb84a886db17c41b644a982ca12a42bf84aa895319ac401879902ca12ac254858f0c06161a46ac1150ade23a46c888d18cfa36c2467c9990fc63e8a1c0c6310701233619191c28fcb0f2403b43d987b20f5c0a180268e4b1f6c3f287470e4a1af42db48c983e2194a462c37925b1230652a8ae8917f07844f44097812e2bea112c14b072e089231ec6250c7922e602684b691670a6c176412181c60482458d0db185921366ca884d1c3122be8208e06851b031414648ad852a0bac860483f866247d47e8428d8bc60a34853429f866227720e5c32b065a0a7c0e582d2906b18bc31e45378c36184429b46bf9a9a19f435f460f8ade3b0229bc61d0a6e183a387ce7b06663a5a1fdc83f1cd9098e1fd8263015d0fee1fd870e8d2b20d434a8838890f2abc2438ac4880300041a984009153187457182d488cb01c4034846490f329dc2438a868d2322a4348887891531a447164477875e11da119cdd109ca37ea048c23301210a462f1806f01de0a448ad865a876f03bc1db48799c6a138c7144117828a045a34cc6991cd1012e7b2804a8d9f0e5c24a425f84be1b3a398c8790e61229e03e91348f831f04381427b83da09ea452c9ff0b062c62451ca7d07ba26da081c10321ce0d4223fc47f15e916162d685d10b09227e43c8b70913b227c44e84e509ce3baa44fce2b1c5e138c712445f80e2117a44eceef09d23be2448c6a71e05222e7198efd09ca3c0a056c9430bc9022683c80ad1a820224218440389ae400c20148899b6234ec0be8e34910f365c6f3817b1a411b3e36789348e632aac21c8ae086a30d443988e089027057c7f1473186a2204c39845f78bee19b440187990faf3c4c3eb460988860cc440a8608910715cc93a8fe9094521e64418879087e29d2442c9c50ae521f643e8b0284ff16b413f91909107111443c487d9e6202ca030c0611b050d560408354909f213c6c1469582f61a5243dc0f724250d5606c835481ff190c07f47a784321e9a04ec0d101390f762d783dc880f04e4203485f81ca217a0ebc21303ad014e309805287c716bc1f141d3897e074a02bc0d100ad21e6569843b153120fe41f8ec68e1f3dcc387441fa0f2094420f4877864e41e216bc26705ae290a424c0ed08c90ace6d882b31d390e260df8388908f06f44238e6c8c4316842cd843082df199418a816f0c41134e42484d31296135449e44d389a6135c4b7484992ee24fc26c896a85670acc724470f90921c3a43acef51e0a3a023dbc7b70a4d21864b486e512b51b2e365886090e32d1458c84d915890a3e7cd8f9d00650a36147828d00e91e3e4b4878f12b921be6c78e1302ee3782436cdf51b5605dc71748679a6a37d40bc8e2e817b0f5405e4865a31e17ba431c5ab0b6226ea430caa5153d217e90c917a90b7216c770482f905e381a3cbc7971162219242ec32d065609741694851819e036c6a54823904638c2291c523137512861da84a09083034c06a8e7483cf079c70c43cf90a20f3a3dfcdcd0f7e21046b5408f811e0caa01bc5ad006d216e20b8d5890ab37e46d7817b1a71214641c817d1069213e0be8d10909b05dc6f248498b9209442d348479c0e0cd472c484582f63462421c17b1a3d21060be8d00907f17a476a482b9056384a41ec1791a5520e66888d3d0bd234b241ac8351b05019e03386828943196c25048359b6617a46d242638152098c7b9483384b2495a408c0bb1d050d76408835c9063261c5f3431b86360cb2417cd8302ee376a416cda31a5605ec6f643cf9c6e381a048c3cf012108de14e8236905734640bc8de090533f3419648239b5a05f469b48219c0a343c0be8d80903f0a6c16842a185420b42409c3371d15092e12d824a902340ec6b4817919e916ce2d98bce8d9715942ae8a9a84bf1b2c367843f12590936126825e900f0a6c16948058f821b7a0dcc5d103710bde2cb82f6900328642b28a168fff211c2f741b3a56606cc3ff438b885a0f441c547ff8a3e188236bc045041601d2348c6910dad1fe66418c810c41091e6ed8d11048e39c23fbc04500e90b36108821705991fce6a5852d1ce51fb602080dd00e91fae108821705a51f9e1dc84a08fbf16b43128fa0874f011c1d380748a4715942ab89da847f08fc29147138e2628323e8c3ab02a612823e4c02f20d51f063758b028cc3138433087c119cd198627086610cbe1a9a3e0c6630cbe132a200c5950b421002208c4110a5a460c0454383a2261cbc1c142ab9a060aaa3dfc17902ee33e2187c417061d1ee61ca840f061d1e9e2e382908f2f2194209840f1aad1e460ff82031c7901860308d108f1f13544ad4467875e119a106cfd7098208323c3c16105250a1e144828680ef150c03b43e18b5e1ea43be83e116d217aa297c07d0a36192489a433982b603b419c43cb8bba2122008c04100210ece1088253052109c607b83a101c2299c3194249836209c402283b30a5e3dbc12483cb24e11dd603e907e8edb386c6cb81771bcd1d664dc89c309aa26da3a7c3e702e91d367058e9509d23a4a3a1cd351bea) (ReplayFast.packedGroup 6 0x346f18a5d055a05cc2e98af5035a059431f83c30bb6270a0d6c9cd1526087c14281f682e72b4455c8a75090226ba032c1cf00ca2b0c2eb8173162d01960e780630ba206b40dc81d100ca131414b40658ba2228c0328469053d074611081b98ba206e20d6c5d100fa089c1938c6d08f2095c0e8827902e606b494d8b1284f305cc53e41d183a205945628a6b249a2afa0e8ca6d0662074212bc221155d073e031807d0982450c13d81cf12022a3c2b490690d0608bc154859304f1073e260914300fa44e40e7800d1bc6095c834868322f20dd42c98599061a270c10f828503ee223415c8568839f2c3c45a89b50ad20a1415481b7039e1184580427b80c613048a1865f06b22cf4320833106b6175c7cc88150e8e26f43e28161096e12e4238827a86b70cc444d89ad0ad20a340108adb04f63f2425c881502c24a3a1acc0630982450c32f85d106b20d6c198837b043e16c414285c10e4a46943aa85ef067e024c2068437033240e4433927b0a0d0dee19884c12286197c4df883b0c5234fc2b4881905520a3481681b7039e218c4dd85230a4d0d6e1988ac5134e0a342d882850e4a137456043598982450c8c283311f36206440a881d0e521d1c35e85b7136107de0fb8244861b29d44d786c915b10c161ee89a685cb26c41ee8a7684531e8c7f887010f3a1cd445642218bae0882031c06316822bbc503809b8b062cf2031c06301362b2457a8b45163a28342e9844d02ca18fc1e186430bb62cec1a689c28137018c2608af5168a2834006897e80c71744031809b044205cc452422182e62b9a04dc063155e27bc56282211575018e2e884c100c60b94194820f041208a41988d3f1032205c40a881d0e521cd43a386bd0b6e026c4c8899485cb13042e882e50c820c1454b8f5723ae187c3098161066218dc69f8817102a1e943a3830d0bf221645028569062607ac95643058ba20cc469f8819102e207439a86bd013627dc4f3929b077e099450142e5898208a61988af11412234c08a85690042048c6cb406389822b1411486410652083c10483311f36018c40c8815103a160c39487470d7a16dc4c9422989822b1411486410ba2475c0b0863713dd08a656286410ba20cc47cd8817103a1cd435e809b13da08a44f2816313e109ee2ce85a504f609e415483d8857309e41544299941a10bc5994297852e05ce0b283c309b205ca14bc5d1136e228c198821f050a16c42e085c50e4a0a3e8d285ef01260ef469141b9934e2aec562821f03710a36784912d069e14ba0d6cb1910e205940d640658bf6190458c8a8700ca26fa13dc2bb07b1099621d83e08453214c2b48225839a0aa2110c6410899018e4f68ab1134a018c53441f79f863e8a0e8cacf02c62b2a04dc3310c820a5431582f303a218da00ac09b0bbe00520f2ce191a3e05e46f24133845e09ea00ac09b0bc6230435880c508120be40fb845708aa1fc405486a50266133c0da8d611e0634e40d19289002a1b6402e81e90e3a0a344f48e5303ca0cb41088e4482671ac422b82f9018a178c22a87f101520f4c73b8e6f008e44e427c864b029a04cc146832d03cd07de460809b05f21ac40628fd3048610b41e884cf1d1e1a9428241ef8ace14520f1c6d706b506d60628f8b032606d40ca41b98c823952080c10102e906d60df81010ca506b61e181738aa206b441f40fd801a2ae204dcd47013603f45a08b47149e236446e8ac9167606e45a285130cae16b4312855d0c8624e43ef880b10121f2c3d487a506b215042f583130c9e07dc1bd84410816052c36187ab0e3e08840f140fd8136230407e8ac7167205cc7fd8a4d1f5a0ae458d4173a0862ce446b8b3f158e05cc2d485b10b5e16ac4e08a8916623d5c2ad81cd0c1a187c1148fc5036905ce5798a4d1686157446b81730ab60cc42c1828f14160a148b989c082e718a42ae85130bae196454483bf08762a843ee87db0fb21e943bd87cf1e26193c1328fc908ea0c143dd40fd813603f429a84ab03de19142ea85130b5a11b45628893111e2aec112855d02ca11a40b987df07260b941e383c503ee0a5c14c87cc88db17542fb848b163108962d686450baa2b14449888f0c4a157449c87df11320e4c405880903ee1f2c3d487a50a822a84112831281fb03f45248a35148e292c0dc848a81fb03f45618b350bae191423640fd894a06e42d685530c8a03f4245883515e1122e2d686250aba24e44018f131f5a202c3d487cb0c8a15042078aa081fb16b45628893111e2abc2ae80fd06d21f7c26d88990726202c390848b03ee1ea46a48aa08aa716b459b86410c7914d65248a3514be2902255cb150bee2b02236cf1f15dd118e322863a85cb195c317908b06d10aee0e782a88337118c3a4409b9182026c0cd8a4f163a059456483c3168e2d042d6823d82e62bd20cdc19b16363fec11e42b9902a3eec31f8af2847b29345638af30aa2277a0cdc19b03df2c5c2fb8ac28337451c2aa819b0bee1f0c58c419ba28e15543e18ac48137198c2368b41168e293c5648b450c4a2bd404d82bb1419026e32485ad0cd6202439a880b0f521df446f8295022a066c15c82ef036e026c5458f570ab6187c0f782e48137174c2d6843b047a09947d185eb16660d4c04d89c288db11b4526866315e62d0c2c182bb141511b62368ac30bae292459e86410ae9)) (q (ReplayFast.packedGroup 6 0x5cc0c189df0f42206c3fd8b3d119e2a1a0c1caef119e29da0b9c9bf133e26c4320878c81df2bd44e18b4101de2a2a081c04b011201dc4608e5d0062063c26281430206038c0914143957626dc58b88cf14f9040e4d38103156a27cc53881150305040e5578a6b050a02644f781151b06495c67c40ef850a3e8c0fb8779043a1e643bf403180963c6404488c1009601dc72e86770cf619f479a819d006206940d18f37062a06240c38103028603bc73d8871039a192412091e305b63f142b88e5705e6200421341039cba3cd40d281a31e6e0c540c481870cfa19ec33b82830286192412091e305b63f140818e9706663b32081c571039a0a142918ece81df3a347f2834a8063012c044867d1cba3cdc0da804b0112230403b8e5d1e6a00c479b92230cfa20847f2817301de2cf41798a0681df3f94171867d02e6040c07782c10d7e0ecc411914710e23e541798800820719f485b85068063012c0448e5d0cfa0a0c79b81030096022403b8e5d1e6a067479b9223050619f481f833302e62d6c018905f1046072435f81cd962e136456141c9850a1afc438855d139216e44d541218ae604820dac6cd020506760e988c082e73614704817d1a2501de025808900ee05ca0a1c2ed05ce2d6c28740779b163c6472e867b1f2601dc0a181328337271411a8524831f1304393417384623e4c2f190010267038c15881e903d6153409940899182012c044810120ee08c40718f930562178c0f481eb200215cc39581338a4a3f4a080c089009608c42f1841520020402082c2f902030a8c18c816b0a863e4c2f18f190ca60cbc1e8825b1ec502266a38101168e012c044810102e6040404484a51ff62b1c505804b1e32041419741018112012c0808133053a3ccc5649077138605841e185bb047904ce02585f720ee19944d387bd10161ea45618013051a2b042ae8ac48203012c04481330462283456488dd11b218c41e18b4521862024401880d101e1cd43d287990dfe1af43bf8fd5020104ce04485f7009612944f78631211a202440187a50f320a8c79b81610f6a21c432091711d0a2b042ae8ac28223058439c4089809604cc025818f0096022479a81110bae199458c828d162a122c58b40898112012c0c7cf351639022602580891e6a4a144ff908d0456175c40587a9162e16b47f6846d16290226044928482e7199456381731d7a0a348214173902a3eec4ef8af282673cd458d41119576225429e41058bae08ac7d4816115e6277c3ce87a30f421cd4380881b1d7a3f442ff82ea82030bcc25685fd0c063a1478b82b5056e0e9410081110d8e06740c080d3068102263f48aba80cb0aa40f582531e7a0902031c00d14f5012e00e85df002b230400a801d00960404082899d02e628b404c865f149201941428a410782063c06285e3011234445d88d1f0cfe1a04099806305f206d408741338b7a169c218821d086e48a47e183e480cb13041e989a10e2e178c26083d31e4e44e40cd85690c3e184c03287c6820b230400a801d00960404527899d1492292c14285d1147a03143588a2d251629142df86390392041409941b5839a0e2a099c4c11e4e06d414941019496040452e89e3147a04540cd82f3123e131451689c507a229242d781328203292c52486b1138a28b41e983d107aa16bc09989e3228613ec080413385e60be408781bb148e066414185cf0aba4512080c64b0202466a025c01d0bbe04cc4608015003a012c5a081d303c605cc4e18a8b050a07420f1c16514ba283457a84690452284c3588a8a83a7003457a41d1843e091439187991e7e1fba0e7c8d904460be459d41cd80e63a32031c45508ae043c031897a826704cc4608015003a012c2348165039a190419883e9102a3f247cd82f9166907360b2833107d220547e482f9166d04ce4608015003a04cc57841739a0e0ca47d2413380962bbc19881651a7e20547dd874706d9023e1728aee8097023c0258b16811f023c2608f2705260f4c4e28105036a066a047c04b15ee13041e98f272272184c30d88ab0ad203142f18e77048639bc73083a908ae04cc0f687a704e9012e047804b020a05cc0dc404b80fa17141e484c508a6120c94a8c6d10ee012c4b641c9821e0be44bd81c8838f49ec6ed4173811e04148a1817314b906fe3c581c68373228c58e41ad837e46ca047c1ad011e229458e408f89823c9c30681b9011e1a220dcc4c11e4e0a4c59481b5a4461304194820f041245e492d92790a0219e20d6caf515ce1744260829302c204144fb91850c6d066e2608f270d121834047417389f6043e17c81b4820b13041e98f27052644e430f861302e2178c67e87c7008e07bc032c2152275018e06285990b2e215c44281e2803b0054460869d003a018c524402189b2277c3d0881b0ff500760318a4f00c6007451a8a3d149613640cd89de803b018c4608015003a171426288731482156c107806500420aec1944065879a475c89c88730ab6116471d82a904ba074c19440219eae187c4d1820f0cee156c28f85c50a7e07340828f950a923f1200ec8c1002a018c51a8873147a28b45258a412536130489c8a450ad216fc104801d00421ff4112832880c70054460869d002a230403181cf00ca05cc5478a5d1a0e2b2457a8b1d02ca18fc3cf87a30e521c047f889c3021e2a2a0b9c07d15ea) (ReplayFast.packedGroup 6 0x383a013cd47004d00c622f8538804f01a45068069006204040cf84e1004e2c745a3908d0c62203435d8035095213b4527809f15162d0421f8ac9020619940519186813f2d1c0888380806b00c40808069168e009c84688031e7e2c74051819f09c20c1c04f832b149e17d410f89c30d5204cc01a409f80d200c40808027060e237c08240359682138435484cd006a2a2a048c3c9031d009e03488df0a7a00c40808069168e423440686ff10063cfc4048735033e1384527829511be2bd408a88ad0a5206140b081b7012622e4154846f08e215a401384d1017e024204dc4e108fd01a603480310202138404d8713141627fc3cd85f71f5a27bc17c8a04813701a401881010136135c4f78a0b13ee027c79a89e2813f42b44018f1310b20cc47e481f11409026e01883090062040419584e101dd01a603480310202138404f84d501361d642b788bd16363c944018f3f020a19c42c6409b9e6a00c4080809f09ae01a4197819f09c2026c8468803101a3cfc37f80a902ca28f433889b082cb198c08a817f02c2441430686130c360ba43548d94815328d433889a6813700c4080819f149a026c5a1409f8062040427086a7006201a41978ec080d300c4080819f02ca01a404f84d514fa138426686a90e8a00d671981d10069027e0b280690062040427084cd112101a60b280690062040427085c9015217241ed80690fca00c408084e10d52067c0b280690456183c71a8fa9047205ac0c4818723be358c6e58db116061bb480b809f1a76097459082b282cb1fa4034c03102021384195806902ca13345ac416580620404270832b0d4e01a43078ca50267329c8c3406980620cac080819f09c21aa470c806902662c9c0b685890312061c8ef8d1f1a9e370c43e8d94826700c4080832b09c21aa40348ca50cc6461a034c031020213843548031065604040cf8e1913f6365408a8ec109ae2aba018c0690061048602c8b1e81c705ec6d3409b8c820bcc14a83310b16402a047c87901324572034c09b1682026c0cf8069011e237c27080e302ca3e4c15881330242082c54589c312563fac746844506e5059658e8307159210fc27687af1f763f545b64121864a066a04dc08f00d2067c270809b0e26281c4ff85d1035e27bc7c982830266279c2d78120826717143f2409b811e138404d874500d23cdc78c8aef2446045446888e88137023c03484e1013613542b788bd1f263974099409b80d2026c0b58161011e06e42e8819f1cba05940d781bb133e269c2d784451f260a0c0ce41bb833e06bc2e882850b62151c0ce887f14d610dc15881f103c207ac54184c70a4a23120b2ca7d02ca26da0dcc09b033e01a42e287e50ba2023c2708e5d037206bc91188d5155d06e655d89b7087e069614285b1033905962de8285024311140ce40a98fca15ba04dcf3700d1023e79a8069833e01a40478a0d1682293c58e81650136073c5a2409b963a0c1c5648443087e3f3a047c06909c207242e880a9011e278c38989e713fe048434b408f833e13840478873148228b42c68121035e3eb41408a34811f17440cf82950662023c04d8a7d037227140d283d10eae0cfc14181ba839313845248b170e8a1822054c06909c2174405489e30e2627fc22188150d2d02a6034819f09c202a44398a410b1a06bc51a83c903e227145238329133a077c52281b58d563d2a0d7c43f09da1ebc3d68fbb0fad02a62e88069033e0a54198808f0792026c45e89c5136e07c4142875b1629026e26a8165107d023e0cf8331052a1744270856f107e3f440b28819102a207445d88b715761d1c35e830b067a06d419f4069833e138405480691516026c1e982431cee27141d483291a82023c4e1409b96822b240cf8a8b088a138457a809b0f6611fc277409b8ba60efc3be826505c22cca034c0a9033e01a450389e313ce174419883dd088a43644cb84d70b8e005c11381af13dd01a6054819f00d22924516809b146a135c35988cf0f5a2674789834d1095026e0cf84e107a6271419483d3145a090c73b89c5075235044ce808f86fe3c42034c0a900d2026c57740698ba2067c19881c921b2135c14a84e10cbe01a40e681d307a6023c08a8a6502c212f430686130c360ba46d281d11ae1074e22e8aaf1c5204544fd8da4839b0a5432f86750cfa07341e9808f022a29940b084bd0c26186c1748d8d1ada074632d8538811f271404741cd88ba2abc707811513f636320e4c4370486060a034c19f0ba20cc414a81c909ae01a41e9829302c218dc5328645022a2bb41e5808e80d3138422e8183155e045403441c98662436441f8787030502a605489a2836b16042c782f1050d06963be85af088a27141de83e501261ea411385c7154e0f8414182d6833b1ffc276418f886e3f4a054c4e10d5501a66d189fb2446048c0928e251bda006c03480a91079060e0c18a6b088a2b0a0c1c43f219105ce0bd8df282873abc2748e148243206440a84191035040e19780ef8d523b0203bc5ab0f6d00c6044803101de41a402588c100ee397408181210286398c5618ac513de10bc55f4143a0d226ec4d889a709b226f44df82af132d04860c789b715ce27fc58b8285022a36bc0908e7e8207012c044803101de41a472e89c316820a645a240ef91820224262804b0062063c03b8e5d0286040c07785d709b2)))) (q (q (q (ReplayFast.packedGroup 6 0x12050c0070931012600085a10c36042a002c001000e0124096800504c10126002804900bf4824000827b0b46165413480da809300040039209001e001428c82310d4e01241648f828093166c00285950b46099c414400f8002001c0568c3f03b233ac6768cdd09ca250a002c0070002186c6a8804c8003001400080070209000600280070002017c00b80a10092001c00780048143005c30e85190a3e03948b182d103ba321400781e880bf000400381c08003001400380a1002e19f40519209014e00041a985950a3e04c43b3805e814719f400b8b21075a453412240a1800a18442cd80a12412028c350924a81472d9c0538bf1176205ec0e28c228143066400386110b36146428d860b164205bc90486ad0d362adc12280a3167a2cd424285d519da486c27585370ab22d3a002c00703ae001405081bb022206cc00b8ae31152246c00b88a90a32146c0be881312f207ac65141c18d5a3292050cb0d014207020b4cceb187e139466e400583ae146428f909702d2482430e82d50a3607dc36683ad20f222c40028c85122e246448e85591945001610b8f89000907de003801702de1ab40564169800e075c12c83ad03ee13f40b441f7961a07020ebc5a30b2a48240dd81d704d2012602480da83af48240dd81d70092005c0d9c1b303db001c35641d7a412075c30e81bb05a232140f4c4971945075e0dd92090366001c0eb8049002e1ab20ebc1bb2412187416a81d7116244420ebc08504c907064bc88c0837706cc003867d0d4e001c4cd41b3a412001c056820f13ae2d9a056c0ad19d633542738c3e82fb005c674416f800e083a082c0eb15c9012630e85190a3e01240ee4005985a32b400240db846a31aa007d161026215da003c00709ee32940078105000e036c007410ba25612f206dc4f7194a13e427b80db021612bc6ae410b8462357206dcca50866006c82d8d5c801f001c27884f701b5001e00085190a36003c27980070802042c0be8b0d02de33b20bec4f309ea32945a88d5c82df33545d8842307be0a020b4c17d16cd042e003800f09e613d44eb8278800f001c00784f31949001e003800e80bf187416981ba800f13cc27a800716a208946ae40078c3a001c4198259098a017c197400789e613d428f800703ae3572003c4f30a3614642b88ab704f213d400390790c4205a40b781c10329001e279851b0a3215c455b800106a62f6c27a8007021505be4188223082607da0b4c51b0a3215c4000835316962b52085c51b0a3215c4000802f06a6184430d861d0c1608e461f8bf10ff233b45a58c5702820804478828a81b700041a98adf13021792053c1b303d1012606d82d0800b00046168c9d17c2304c5e1847b0009003e2ca860b0092005c262800f09f6434c342810b014e041612b8b06814f165430586850b36184434d84e10c3604140b780a7002a2532082c59b0c221a6c051801721a613842d1861d020a029c7df892f124a0cc41a241058b4618747df804a801f012400b84e100020d4c30e85190b2a146c28f81690a1a19f42b881ed029a003c895922314ae01bc3b382ce801f003c28d85190ae2041421e8c3d180a493c61041ed8a3614642b88111045905a626084c5002e07b48bc80af00da01ac2bb850d0cfa22c4116404980920982085c5190a3609142b8823e8093012412d84fb1949012612d84fb09c2168c0b4804903820c6c12c810a82d3039427d815516a202dc12c8244809313840248e3b0217022413a40498c3608a427080010c3a146c28e810b009218841c7828702d22f2c5da8bb3011203cc23d8f48850f00041a98adf155d0a063658a9c84f743ec57c4279a4122d9a13ac0010a32146c2b8843d156e336c5f7847b12a509962d18b6521ce1f82130c4010c1614dc267425b8a1a18442cd86a10d49095e10b90f484630afc11842458a32146c2b88ab724162cf211fc0db03d3168c2ca826700020d4c28c81e8847b0b3c7a28d52836700041a986110c36185c28c860b04260af40d94235800214645ce8c49047e328a118c5a30b2a2d9439f40db80020d4c2ca851f04261d9a003c0071866036c614422d993a328c1168be0845300041cd839d199908960ac80e704b202da111cc3b18a62fb2110c2bf004d087626b8894842b11ec08d420f8e36005c1d641f7976e2ee40bb8bb283e3138404441ef857a099a0f6c591002e133a0ebc25d03ad07ae5b18b248033006402d811e83d32d2c39e89ba80bf1fac701405d80be01742bb417d987e2fc40bb817d184638ec5d841739a6605cc6d441e38a9615c20f0d25f065906160c28e2c83bf0fc426841d384a62d7c16940e39a5e038c6f84097967a42ec04b419b96a62c2a060c19b1dd902f606080bc839f138c74941cd9c16377c0bc8d148393124c0f341bb8bca151424b41b982fa36a20cec4e3033717a4780418f831e39d20c9c691075a222a0c7ce731a9639c42088dda830b37cc0bc8d3282871bbc88940ef9d5a03bc0a1417f81ee09820b6c41321e5027e68c809f1bc105ae0d583310205059683c81928267216c20784131aa90456326873a80c703f4547843b00c5044664c8c2c820b2dac61641038e62227a080c3a1092903be27284e31c1d02fe24c8e2c81532014203409f82f6363a034ca9108722b3201ac035086e227433e8e1509c6384201ace250cfa) (ReplayFast.packedGroup 6 0x36fc0218485002a001c0c38060800f029c000c127000e39fc0008e7509e236ec00a400181d200040038e7f00320052074c0e91a9600040038e0724f63a046ed84131ed103a600080071c0e036473f84e1008203a483c801521ae49ec9398ddb0096493a092c5311ce503a60208001000e39fc09280e9115d049600080071c0e036421b84e10a1a493c0e340e9a4f60052000c0071c0e036409d84e11b06000442780098f820682000cd83000e381c06c84e1001239e493e8ddb000e39fc7408e0701b210dc09d84e119062c0c37886eb0ee61b6c38181a11cd202dc73983ab00021c2c6a54001a0f24a1c06e8bd50b920944285802707de0004153813d0bba0e2205bc7b9048a49da004c007086e274a003c4e1047e39d40048ddb01ee39fc27a8e790742260c88986ed0de2405c37b86db000e360c71c80b71a224a9c1fc808325261fca05bc0f7108201ec0bd924502ce23f411c8303055a0ca473440079cfe13d473c8e810012376c07b91130de21b6c270823f1cea055400c80b71a22210400380df02da352a003c3a1027e00ec88986eb22ee07cc37887730c6603a41ef8e71074e3f7c7398e83081e158c00340e983e649dc2288e730ada140c74140b79cfe13d473c84e10012376c07b8e81047e39d41d08c8302aa049403e811122f6006c88986f10ee21bb43af86f30e2a18cc07292a5254e02dc1ed8e71206208e40558e7303c63a0c82880e9058638f2122cd4b07b64a1a11ed04b1b05002673f904b1b060024738823f1cea13d47408e79074206246a58851061e2c0c73986f125261dcc1ed86d080130d4c82580091c7213d473f4009831208fc73a8245047a0e6c2708d4b10a2112c3c287830eca1b540048360848b06246a584131d0108f61ed83df047908fe27c8e7e847b16246884235a50e352a118c0d9019639d40088d4a82370b640c68240814f05346df407180e202168b28e7e803f03946c180851bb603d473f8e811642138427c84f51cea39e4013814507420ab400f811b01c21b7c6df86d50316352c428816c803f38e489883f9003e029c05740859cfe06246a58e81092639d42098851010a4a9c2c483db1b062c8427084f51cf238e40a2897c845b086c28142299a7634242728d32844b009c27084fb009643340444223802a142202bc3dd00ad07de1918026837f135c32a87a1035e0cdc2e140578ba216c410f85c1050a1f141b5833b0bde0cfc0ff83a3028e015a084c109037e2a240fb886b13cd083e15680268213042407f41f7855a009c49841bf8cce03fc27080891261058e00a850681ff2a1c6a38a8b01fe24c4013816310d624c4013829d162213320b1c0270732009c14e8a8b14fe1a9c7818b1109aa29f207fca2d14fe24c40878a7d033e058c20180ff14d5058e43c8a7e821f135430440ff860603fc084c4e1009624c207fca7f10f204245448a77150e18a42ef8a8b05f2090c73b8a8306f24a4c2ea80ff150241142aa90ff117e1f52084c87f0cce2c9c26888f5021244e4464406980d2111421f8a6c817b055440f40a18cfa0c7405e86a680430804722401581421a7401080a1002a13044ad402181421a7410781f70446258c05084c1098a07dc4a68163126e0084087892c82c702840fb894d08d2017c493896506620f7431485831f36058c4838913102e257c19381be844707dc4b4420f8142083c33e8f18841f07dc05084c5126222046c58969041e258c02f85d1129a241c4b289130f1a0a1431482f30dca442c17c8d0c841f16bc2de890a83ef02842708027002a1a8c02581f186461a7a00ac1f109c200520f8c02710d602820dfc29b037d07b63f183e48393072442640a1814213dc80f80bd83e202f44b340db8c5e18b457f40bd817a138406d84bf0112256a06dc1f101b6133c4b1805f0ba214f42ba892681b707c44b440bd83e202f44c780a101b6114c4ab89490042262a05ec1f1094a0284267845310c202f44ac898906e2252a000c00104c507ae000829083d3000445341dd8002107a0ebc00104950716000824c8383000412440538002014a0ddc0010ad5041e0008106811b000404641b38002461a0bec00118d105be0008f7282d30004136415780020b1209ec00104e5048e0009188822300048c5410b80020fda082c0010b4d036e25284ce817b258c52f893a815b3eb44b040a7a5320dd2012c01f004a0f5c28a40a382460494011807106dd02868e8850c80bf19044b2405d87a602f428a4049801a256200bc13d0f11003e1f58476800f0e5c1c14005833e2552000c0010a3614642b8871119c100060028007000201648b19010800f0004002805d008e011428c851b0936234c46188c7119615648c68b5c800b000402e8047008a146c00284f707e500162cd800100821684023843500ba146428d88d3118e232c44a85590b65000600780050002187402f801715c6001c0be823c800f001402f801715c6003c000861d047a001402f80170002001c0ab80491b921004264405f83da3294007c0050002001c91a80050002095c90480a1000e017c33e800e80bf1ab4007d20b02d22c92002c005001e16543058685000e431a007c001001e028400280070cfa04b4122813121e9003e002800f0cfa005c05183ad00bd003e904800e81470284904800712f2250c6518007241202844bc894314b2)) (q (ReplayFast.packedGroup 6 0x740b140a1803a028200ac01d0029009600e802480bb007402e40c3803a0ce205dc01d054102de00e8364816b007420e40b3803a15a204ac01d0549022e00e8566810f007429d4075803a109202dc01d0841016600e8fde808f00742954043803a01d2020c13122c215e200ec0430082011c02c842d11be00740458827118201040238059085a22540908094803b209c0138041008e0164216808709c221ac00e4043904e010c0134059810e209c02d80590166009c270804b110213dc09b4087810e138404488268167069c7c540b183923afa04ec4f11d7d02560cf83568117087446040458ba22192021c0450086191c45940138d261f64009408782423e2a039c13312e901c63a7819080df299c4b2406b8ba60efc21d841a80c310fc2e981a480af17442d88285043e1a4c2e087d9051d00661fc885e8023080c10385ec801705bc06140078ba20cc402b8fb080070b0c8f14001800639e4740800b1c0e139400088c08007002c703800700e6002c00c8d4b000600440af8846800f00646a58003000e39d4008815f1cb2002c70383351cd9001e0058e07000e36fc09d80191a96000c06c80611b063a0473683351cb2057c58186f10dd61dcc38181a1109e037405b812480c33a040e381590016381c0038dbf00c202746884061800e36fc00c8d4b0016381c00180dd0fda14c41d88e731ce202ac397887a800f001c740800b1c0e0004030806b1cf21394460406b8016381c00181530461018603080191a9606346ed800b1c0e05dc0a08e810006068442384e509ce054473c80111ce901860058e070282043400c8d4b1d0206346ed80010e0a1c1c370879322de018473c8e3909ca299c73f86cf1ce64a4c1ed83f902563442030c0191a9606346ed800b1c0e1b848b78e81000600040a980111cea139c52a4019801602c400c8194805b0fc426440198032002c16c8846803302c4120400b9d0200646df8003001639e40ae80611bb603dc0168d4b0082037c008853100ea39d473983b11ce202ac3b186f5025d00b60588061001639e401683b507620eac0c7402d803236fc0308ddb001639e40ae8003000200b403a8429018e39d420990f30db21bbc5818094805b018400c8dbf1bb603dc000804700b239cc20b806b0de200b48b18e5880d71b6c3b892890a5a022c6888e7501f239c2030c23d0312352c0308e75082621440058e79003236fc001813901e61ee47398047075645f468890fd251101860c4800b1cf2057400180ed076a01aa005c0191b7e00040308ddb0312352c03781551b062c0c00586f11cea1b6c05980711a2101be0308ddb209601ba030c0191b7e00040408e75003236fc07b91130dda1b840768161090a00048b0812d00c2360c0438e7f1c7202be1f884668103138c138406f8312352c00c8dbf000600046c180f3001639d4076808100d71fdc1204003800201ac03781a70005021615680a880e7046c73a402d803213fc6df400380060bbc423400380de01ac0398e590a1e084c10d8e4f1c7a3a0c0d480b51c0e03940748085000639cc01683db1cfe0fe4738881106860d8c3b4871f0a2d00b673a821b01d2084c71e806b00e601bc2878e4f03e601ac8928ddb005a04ec0a080071b7d00b606c802d007a1adc36a852d0469000e72c80b51c0e021473a80d90436039407482131c7a00b4035807300de143c727803d03e60404360800301764a4c7418e3d1ce2070c11c80ae81773964109821b01ca39fc741811d07f202ea08ece590436039407482131c7a00b4035807300de143c727803d016a381c0428e7501b207cc08086c1000648f41568027144a046e2738e808203000409d814902010216072807300020212080cdbf0fa239e207cc00123ed03a6741800107460e7c73a91f71ce1039672c80b501d2039474040e99c0e213c457811d1cd1039672c80b51c0e344406882131c7a00b4035807300de143c727803d04363a0c0f980e901ca39e2074c149074a139451240e580e601bc00084a2816b00040984095a47e360a030c001010a0182040cd8307220ed41d783a91cf239c471c8e73028a0d0c20b837d0ede1b8408c820f04290066000818b1a96053c0d3801f1b06061c6ed80f51d02000407280ed1a22018473a80190d6a129473f83db0991007e07c917a8033062c6a588510102104c04a80b4800f05346c140019cfe001c73c84f509e239d40008dbf029a360c00c8d4b031a20bc2708e0701b205040d08705202e03a438487731d02040404180dd003e102480f8860820300046df80071cf213d42788e75029a360c00c8d4b031a20bc2708e0701b205040d08705202e054c957824681d313c473a84f51c0e00046df8043004a09dc25f92a3048d007e943913107b649fc73840199c0e3a0400c801f1bb5029e02580891102009a00fc0011b7e046c4234019828205dc1aa4007800236fc0218485002a061c6ed8019000236fc0218485002a13e473a83a11d0213840c582cb1a96214420980810d5e02d436c86dd0dc61e4c3bb8751089e137c2d785d1000e360c01581450d8a040424883490c5219042b682f5221500660008dbf0086121400a84f91cea0e8474084e1003203940c582cb1a96214420981871bb6020435780b507b61b6495280af003645ec6c1801f0056051472c8e6904ba1e4436240198002) (ReplayFast.packedGroup 6 0x32e06880cb1a3d02d605a8e88803f061c6f280eb1d763b040c5801f1b2a3afc07a80f91d66017c421802707ea0eb403e90b309a102be05789ce81f3138c46040f59d7e13e42708de51b2a03d475d8d4f1d66033c20990f30db21b8c07c8105804e017a07cc2ad211e012c08b40eb81d613d475f40eb826a061c075917b1b2903ae8a68de51086017a02dce8903f2080c10381ff017639447348ec31c8a016c75440bb9d1207fc05d8e4481b307fc74440cb994e036406b80cb1d6639a46a7928720f217241f6816881773a2465381f90406081c7288e691d8647940e040b585b23942042c397073a3aac1a38ea880b710141a98211194e02d402d8d95139e02ec744815b05b6048c6e180850601016e075815501f61d2c02d8de51d563acc13784111a9d02ee05a8ebb02960bbc1ce80f10036008c0d883530422365405d89cf23c6076c12a852101f23acc08283db076e042e27c8ebe820b0d9c3b586e9004e046207ccd1f0362076c29091e30472009c36940e989f20052059c4f9025902b610c805880f3067c19890d880d714bc8a38f0905f20d3c82c40498d460122032c0f70c65017e02f896312ca01ac493807900ca244c315833105e610aa032c06500d701ac009890680bf351c4b4401392ca174402f80ad12ce01e40098fb1124e1f7443587a51d0a244a056c2850b62294440587a909ba0c444b0406b92ca39744b3806b12d21f0c03cc5550aba451c4b0406b8c4a41dc489909305e620243d283130bb22582032c04512ce16b44938585120e089c19885d1129a18bc1b48669101625843d48fec808b249c022803312b9011609e890707ba04242e284c500ad00ce03288150d72206402289670b5a00ca032c06b00ca017c7ec40658d1a1384032406b8b963f2426b896105f224ea032c78f1e6a0cc4493404580d625843d485d10d1a138405985550aae257c8228f15008a0424032890700f202b47cb40b38f521f2c2e8868d09c246843e9810906f2019448385b100f217ac056c93b086e0f2496c406b8f5201ac8a385e7021101e62e8843f1f2d01ae2e2865f0bba01ac1e684c3020a08bc059406b8f02174434684e112b61e3c17c8f0912760de483640458f5217442d784451f2e241c1138fed120e171c3d491a10aaa11142d787810efa17444b0889712be18e407c82df12b63c5473b893b09ae0efc035807907c500ce339894c800b397400281210216001c1ed89d080230f6c0034005802202b400880270ba200144aa89110b5e049c32082f30c5604bc885401180222b9c01989bb1602001457f864106460a142d88045118203a40b0813707b6253c0728b4881d343340728112808b1354222804480670c8c07481b48023004401988c1023602b403e832318da29ec4da8959046e026468c80e51a3d046e019811a82171a8c0f840ad804e2562019c01100662c3c4da842f10d627f2019cae7136216ac142886b000e0f6c019812514f210bc33740338a42176457e401195ce00442e8810b0c32159440c87a9234202b2008c5d10b562b9c08586410c4e1594008910b00661f740958323053a1942008c10b0c4e0a0c0028285002213647c989a4821721ac08e40118aca16ac28885d10e92271c1fe8eb710320e740a5902d0f5216d424885270bd600cc0088795088e08ec41b9232815b13542d585110ba2196430c86270aca271c1fe8819102a3adc247848d205a1ea47dd80110a4e17ac0198449015a0f1445087c8815b1eac253823b08d620dc3e440958c5218ac31389f881170944085406582920f6c0a8813b1cba022c03284d3069a02b440a8fbb06620572045c3db0276052403284d30d563b4a032c4c3079a053c72d808b22720192045c6070d1d01960b8808b012a01920aec929124640cc492415192d20404013413b8cbe06cc09d406f80de253209dc13b09c203fa0a7c4b50d1504ee09d88c082931aac52e8026827704ec09e8027121d04f652e80e5228504ee72e8a8b0276083c49b413b841e24842c18a7680ef174c03b4125878211140f685f2812313843a28b40800f001400380270121046e34e88c0800f001453b80070123351c4ac4007800e01f4048832318da1aac7e6859f1ee90246003813304f9001e03e906f14ba23040cf901f136a0a14000857311063df404d8e2c800b29dc2e2868d0ba2049446086ab000a046c52e91cf0e6e2b9c26a86191032205440d881d0e521ea43a386bb0d7a001c0cf810f035e13b40488a32800f241441280071249046e002868d0d5604ec08d89a315cd046e320868d0d5623042e88619102e1cd43d2811b004e244474285550aca253c31c8f95217206dc7fe892482770014320868d0d56230411c85b1050a00042b988831fca3df444584c315ce135402284370e9a04ae1798148800b1a3435588c1000a26cc52e811c800b17440958a3f06621a4c3a98005253904ae2e291cf0239049653b84c5024a04ac09e813b228605260138910827b131427085c500ae012c492413b920a04ce270804a825704ac156811c825704ac156802705e618ac215812f8aba15544a8412b855a0cc40138924824f0a1408d4125898a17143ba8121804e253208ec02712a9046e0138904802717440094101a286297407286aa81f30f0422283e081d30c8c1af8f4b01cb13dc27d84f301c9007600e822281cb))) (q (q (ReplayFast.packedGroup 6 0x2c044fe8095000a1594217926d136a171c115820d04d603f400b81b700ed0116009804e803b004c0068d47161d004e0728013003a0cc474f401d81ca004c00e91431f6e009c493401d80263c6400e4013820a039433d8775027a004c27080450096242a022c10501ca19ec3ba8133020a039433d8775008900764ce8013803a004c435802712c5004e02884e10096004a028c86b004e004a027cd47151d01362cf859303de09a2021c15f0fcd00fe029804c8077299c0dc8e168073064c3df401f87b6132400f403584be2302005c5e3001500be265888b118100b610b860080573a540e78e9c8047009c489402183ee012a00fc01b004d0076270804b00bd006e02f801b09c21a1c191804a8037230402f8d1d0036138444584a113c1006e00d807d0d061a1c1918d1d09c207447688ef3001e1b9c0b5400f8312003a00dc07d00cd002e046800a803313c407440178d46018a00ac0350d21003e0079079002e096400c818b0036005461c833718f5005600792870032454483c8017004e062c8a185c9029a21b400a84e11a8e15bc35381dd13c1006e007801920f2005c013818b04b21db415f83508033003c83c8017250e45440c880c50032379c6578dc51d9a0054270801b0ade3b142f0808a803303140c8800f250e454483c8017004e41dc8a1825901ba00640d3916302aa217430a909d0ade1c3a00dd14d01023b2200bc017031605344374017801e03740c880270032069c8b180bc801f005c00d8dcf001e009c41582bf1bba0cd46f3401b8036003a00bc00f002e006e0aa80df0032069a00bc54f002e0534007401989c2005200bccfb02f236da00ac0270032423c025400f86ba037c42a800f013e2a340718d970e86006427084e322c6458441690af066649ac0628d44801f0d740c5801702f633ec00b817b06ba037c42a8845151a038c5d591290dda1b840138743055a41846cd801909c2138c0d3916322c220b400a800f03d6351200cc027009604dc93981e0802f0d7406f8cff1ad2062c6da80170032038a00bc10d01260d7406f817b004e2c0c44382ad0de61d04054801b02b6068c8578a670666005c6ec826f1ba9006e0868093055a2c0c37686e120c2366c37987410de200ec0a2809f06ba05ec01581a709c2006c85782bd016e374c6fb82fd218a010c06a83af1bd9006e1998dd9015a37dc103913f022900665468854802b343c69083331a25002639684ca8007005400180cb1c31000e00a80191a9e033473480c91a3e033c75980c70012007c6e180031b2a3afc1d684f904aa2d7c05790350151006600a8051018e002475d801f1b86000c00c818901064a1c6f28ec11d7e0fd48988eb3139e138c0704019802a002400f8dc30006365409c8d1f01aa3acc08581891bca210c03d8ebf01721be44e784a50059005600a80091d7600640178eb28033005427080091d76007c6e180031b2a3b042728e191d7e03b405780b9041e02a200ac05f00123aec00f8dc300063654079801b1306017c00d80190f0a002475d801f1b86000c6ca80f3139e3afc3198a67002a13e47608eb3003a353c0c48224803b002475d80031b2a007c6e1830f0da20eec755401b80123aec00f8dc300063654079813900aa0e841ce83a5010a3acc7548ec30162030c74481290de61bb43a086e1003640d4203848905f5006e86e83f11d7d006600f8dc3000615846ca4009803e370c0018d950272126427080191c32032c004801b003a3aaa00dc4990032000c76080b11d66079c00d80551c32032c270801f1b8636540798139081e1ee40948d4f0de24a1c3b9824e803b000c00c884d03ce006c1d5801d07fe039c04380d91c89007600c86991c31006e24c801b003a0274759401d8932006470c80cb09c2007c6e180031b2a04e41ca839b1d563aa41a380090032000c0f390d11d7d006e00c8e190196007c6e180031b2a04e4015803b18c1000e00d80031d6602cc75f4003803600746f28003018e037c6a780210de21b6c9184021803a37940108ebb003e44a46e140218036000c036847d1d7d000e00d8003003301fc75f40039d760e8400f8dc30076000c09f80191a3e45dc375801d21ee379200cc00300363afc75d801f1b8604fc00e8de501ee006475480211a9e00e462c40219d76007483c90d51d82017c271804a80073afc75d801b02aa07cc02780211a3e0064754802307b6000c76185031d561d747604003840e000c744402390be006a010c1f30036055401183db07be3aa405180bb00b20b0c0108ec28047013c75d83a1003e370c00e8de501ee008c01f845102861e1201fc01b02aa1bea011cebb004600be2718ec08047013c75d83a1003e370c00e8de501ee006c0aa8ec100ca444c2b686f122f63b0c3b9805b045a49dc755401da096006a001c205040207ec7348e451ca20954001401b9c323b0400d84e109ce139475981d91d75006e70c80cb003a3b040ac801f1b86386408f927b0046006c0788de508e63aac92781e524263afc21986f121a23acc3b880ab1d51007e00f8e191d8200bc27384e501d63aca017c0d11d762f440688ebb01ea3acc7558395007e007c70c80cb014e054c653849f255e0ee47548ec3005e02d4512814702823a246ca82dd02f902d610381fb016903d606880eb9d76054c63740d1803e121400ec01d1181) (ReplayFast.packedGroup 6 0x366ff90a50e1a1c640fe400b80062304004901f000e00448c8880b0f5216b4002801b0472009c14d807d055a22243df890d0016003c40382ff002a075c0178025002e1a440068229086e38b46b88dff028a0074700803d03ea06a42e7855f0bd5007616c82db07ce041a00bc0431cd600c200ac2ef2322203c35e85cd009a0a0c13f84e70681003e00380090006006c80f88c1000a1efc486800b0022464440587a90b5a009c15e81c50b9a1264348800d086e38b470585eb0c9a005a005c4b3005900160028161021a001c004901f118200448c8880d0dfe28e2002c003004e0afc16480070012407c00d88c1000a10dc0ec888b001e40c4005801107ea08a40c281cd005208cc0a581791c3e37fc1ce81ff029a026c00a801d0ba200dc144817e80672c8400f402d893200b2000c00700020ccc1fd40058d2200144f04031879e001a00ac62501b50046008819f001200541988e1c804b034c06b8d08803b36e46e584e51b8d00661d083a51ded003e00c8024800f2bbc0198007003a2d0400780330c5e19b44018f13066227ac7e48b3505f22b0a00ec6fd003a003c019862f0062294c2ef866d147628444014031803a00c40b0831e803b1bf4019809109c20072018c6fd162e11a400780330c5e19b44018799213e3ecc2bf8091006613842ef80308067008c4b14031801e2b0c5918635162d0036114800d111100be0048000803b00740098f02800f138400340038012000a00bc9650046009c00b829d16222c6418b8b4509aa00ba00bc04b002e351c01740179496005c0258d47168a135c56282f908c62cda017c017168a009c0188a4b005e200c3cc8f1313523eb458c8b370cc601aa018c027002e00c440a86b9206e1ef459784bb137d00c63328b451f5a01ac59b402f802e42b45784005a4f6001401f402d800a00ba012c00503bd008e0028088804300140e5401f800a217200ec0050d51006e002832c802f00145a14015800a2932009c005099500460028b46801f001459f400b800a1342004c00523a1001e4cd80058046009480f8017000a00248b091571182002c09880151d1a003c009856f1dea3bfc0088007012e007404d81bf090d005e002800b020a003c2ef86ab0036031431184c8800f00141ed8006801700140048131002a3a348b0810503a22124214812d07b6177c00986ab00360fc4460800b1dfe3b7c003c007012d002600284990011003627281b88017005400780050eb20a140484009820a00146a386ab0036017c00a800f1182132434883ad07e208a400b8b3d0012222401d819a801300146a386ab11820024082801b0d22003c340800d0cbe03ec89581750016119200bcd47001e003400b80fb029a01c200bc0050d56017c460810500361a4400784c907e2005c0cf8e16802f0014355800f00be007c003400980120034082800f002d0026007810500fa0014355800910d10036018800d000a23040198021002a15cc082807d0cbe48fc0ab8615005a15340774033820a017c00a82ab059a380a006c00d00620054002805f006600d433e8883007100d6002810500be197c00d835d0cf61aac2f081ba8067351c08282bf0062008400a80050d5648fc348854d04161812018c0311a8e004a018c01502ca0094082805f0f7e079415f81bc804b351c024402390d60412009c0050025008600a8760803b003c002845b1631005e0d682c6802b017c0138d470201004600281ab001e00140348103021e00d2007c01d004e2334010801d002a00340078011002e1714261819f004628d44ce84d700c1008e2e88057134e135c21f8078802f008400e800f002a17440068011000a03fc0c18017119e135c03c899c80430074013800f0d1a040200ec015001a00cc0074017860a28d200ac00f002a0cc44b1802700fa00340cf868d0022001456184d71ea2206c35d86b30d1e042200ac963004e2334524400f800a230402f8d47002e08e40cf802700fa001424c809b001e127470890d31a2e0264084400f8136001424c8017033e009c008800f142a08e453a8099122a434c6a08014801f001404d8499033e0074007867d017e067c002849901360074007867d004e005c008865f22c200c4010838d1fea14ba010c23921a6001409891610f2e06240c5819702aa05ca007c011000a44e471591610062003c1c38072803b001450a8026802f009c00e84c3002d00760848011004e026c0028499033e007401089af053638448b080232532426c825802480472ae456c83770af90086013809b003a067c03e843909de1ecc3d8877d168a2bd44e182e10b8e2ccc0ea853305de0e1200ec3271385005e8a189c28023004401080230986001446080170332007433e832709321a447f58001033e0cdc0378eca803b00840028011004601f4261801d14ba01143424049800a1aaa022c243018a3fac42b4017808a012401085df002e0284002849900de384200bc0450092001400b40498042130c1e9800500910116010800509860f4c022804983a23f4a022c0050bbe1aac59480211182130c02286911c5a0eb40478d08808b001424c40218022008c00d801d800a177c355401780de02fa009c6ab000100461568104801b2304002c05f000a13840108002800b004c0248133002601240fb80e5026e351c009800d008a00440728209003a)) (q (ReplayFast.packedGroup 3 0x8840aa812d034e3df403a802b10ea20e406f802f0f2206740608d5b1dee052c00c80a50c9a48ba006c00b000a009c03e8111004e002c0f488c1000a04c48b080070012000c00d829b0066003400782d30042094c0ea857b130a458434a884900ba004a007d16122ae0af4023916305ee013407680df002610c42588ff502e61e5c243400d804e0a6c001800500664584004801b10aa061c0c48f71008e0134853400b8cc22302002c009118200140cf8c40800b230400280070012407c001801b004e0a6c0089191101a1bfc005809304b2097400f802f033e009c0048003003608e4156818102c2003470082d90321) (q (ReplayFast.packedGroup 2 0x248b081311e6a3a340358f93008215bc424887480030014001801b004e0a6c00781d3004e0a6c0018005001e00cc00d800d0c9201048b091571182002c0048011057a00040e881b310910006000802a8023201c8b1804d01be429a007c007000a0034324804122c2455c46081310012000c01382ad0592) (ReplayFast.packedGroup 1 0x5f0002138401140018002000c0048f350059000e00380011a8e009c00183210cca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29875 : (runProg 6 (evenMask 217) (s29875,get4 s29875 0) p29875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h87 h91 h96 h106 h107 h111 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29875 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R (R Z5383 u43 43) u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨(R u57 Z2927 57),(R Z7422 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4486,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z5674 u43 43) u107 107),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R Z2159 u46 46),(R Z6490 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3204,(R (R Z7686 u64 64) u111 111),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z424 65),(R Z4720 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5778 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2499,(R Z6778 u64 64),Z2499,Z2499⟩,⟨Z3458,(R Z7848 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4894 u78 78) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1789 u43 43),(R Z5865 u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2725 53),(R Z7114 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3988 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),(R Z5409 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2009,Z6286,Z2009,Z2009⟩,⟨(R u121 Z2945 121),Z7468,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z254,(R (R (R Z4555 u43 43) u106 106) u107 107),Z254,Z254⟩,⟨(R u121 Z1271 121),Z5697,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2293 u107 107) u124 124),(R Z6561 u30 30),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R (R Z3263 u95 95) u111 111),(R (R (R Z7740 u30 30) u64 64) u95 95),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4814 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1531,(R (R Z5797 u43 43) u107 107),Z1531,Z1531⟩,⟨Z2560,(R (R Z6852 u46 46) u95 95),Z2560,Z2560⟩,Z3517⟩,⟨⟨(R Z780 u15 15),Z5131,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1836 4),Z5998,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z7151 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4174 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1095,(R (R Z5551 u43 43) u107 107),Z1095,Z1095⟩,⟨Z2040,(R Z6348 u64 64),Z2040,Z2040⟩,⟨(R u57 Z3000 57),(R Z7518 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4594 u43 43) u107 107),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1327,(R (R Z5720 u43 43) u107 107),Z1327,Z1327⟩,⟨Z2377,Z6630,Z2377,Z2377⟩,⟨Z3351,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z557 4),(R Z4853 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R (R Z5813 u43 43) u107 107) u120 120),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2634,(R Z6916 u64 64),Z2634,Z2634⟩,Z3586⟩,⟨⟨Z885,(R (R Z5163 u43 43) u107 107),Z885,Z885⟩,⟨(R u53 Z1879 53),Z6058,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z7255 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4298 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,(R Z5574 u124 124),Z1121,Z1121⟩,⟨(R Z2079 u120 120),Z6430,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7647 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4626,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1387 91),(R Z5749 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2454,(R Z6694 u46 46),Z2454,Z2454⟩,⟨Z3413,(R Z7819 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R (R Z4871 u43 43) u78 78) u107 107),Z599,Z599⟩,⟨Z1734,(R Z5836 u124 124),Z1734,Z1734⟩,⟨Z2673,(R (R Z7033 u46 46) u64 64),Z2673,Z2673⟩,Z3632⟩,⟨⟨Z917,(R Z5191 u124 124),Z917,Z917⟩,⟨(R Z1945 u46 46),(R Z6130 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7358 u30 30) u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5387 u43 43) u107 107) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,Z6234,Z1977,Z1977⟩,⟨(R u121 Z2931 121),(R Z7440 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4502 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1202 32),(R (R Z5678 u43 43) u107 107),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2256,Z6506,Z2256,Z2256⟩,⟨Z3208,(R (R Z7696 u30 30) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z431 65),(R Z4761 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R (R (R Z5783 u106 106) u120 120) u124 124),Z1464,Z1464⟩,⟨(R Z2503 u111 111),(R Z6792 u64 64),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3472⟩,⟨⟨(R u79 Z733 79),(R (R Z4900 u78 78) u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1814,(R Z5872 u124 124),Z1814,Z1814⟩,⟨(R u53 Z2731 53),(R Z7127 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4018 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5416 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2022,Z6302,Z2022,Z2022⟩,⟨(R u57 Z2949 57),(R Z7478 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4574 u106 106) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z5702 u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),(R Z6570 u95 95),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7747 u30 30) u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4818 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5801 u43 43) u107 107),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2585,(R Z6862 u64 64),Z2585,Z2585⟩,Z3531⟩,⟨⟨(R u1 Z814 1),Z5142,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R Z6014 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R Z7166 u64 64),Z2753,Z2753⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4186,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1103,(R (R (R Z5555 u43 43) u107 107) u120 120),Z1103,Z1103⟩,⟨Z2050,(R Z6362 u30 30),Z2050,Z2050⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7565 u64 64) u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4602 u43 43) u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1331,(R (R Z5724 u43 43) u107 107),Z1331,Z1331⟩,⟨(R (R Z2396 u78 78) u106 106),Z6646,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3357,(R (R Z7787 u46 46) u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z564 4),(R Z4857 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1692 65),Z5817,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z6972 u30 30),Z2646,Z2646⟩,Z3593⟩,⟨⟨Z894,Z5167,Z894,Z894⟩,⟨(R u117 Z1900 117),Z6078,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),(R Z7288 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4309,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R Z5653 u106 106),Z1126,Z1126⟩,⟨(R u57 Z2089 57),(R Z6453 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7651 u30 30) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4650,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1391 91),(R (R (R Z5754 u43 43) u106 106) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2472,(R Z6702 u111 111),Z2472,Z2472⟩,⟨Z3420,(R (R Z7831 u64 64) u111 111),Z3420,Z3420⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4875 u43 43) u78 78) u107 107),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1741,Z5842,Z1741,Z1741⟩,⟨Z2679,(R Z7064 u46 46),Z2679,Z2679⟩,Z3639⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z5356,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨(R Z1950 u46 46),Z6150,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2878,(R Z7373 u46 46),Z2878,Z2878⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z5396,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,Z6250,Z1984,Z1984⟩,⟨(R u121 Z2936 121),(R Z7448 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z225,(R (R Z4518 u43 43) u107 107),Z225,Z225⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5683 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2264 u43 43),Z6526,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3232 u64 64),(R Z7711 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z452,(R (R Z4789 u78 78) u106 106),Z452,Z452⟩,⟨(R Z1472 u30 30),(R (R Z5789 u43 43) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3491⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z5076,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R (R Z7134 u30 30) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4126,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5528 u120 120),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2027 u111 111),Z6322,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2953 57),(R Z7484 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z281,(R (R Z4580 u106 106) u124 124),Z281,Z281⟩,⟨Z1296,(R Z5711 u106 106),Z1296,Z1296⟩,⟨Z2328,(R (R Z6598 u64 64) u95 95),Z2328,Z2328⟩,⟨Z3318,(R Z7757 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u91 Z522 91),(R (R (R Z4840 u43 43) u78 78) u107 107),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u32 Z1557 32),(R (R Z5805 u43 43) u107 107),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2606,(R Z6875 u111 111),Z2606,Z2606⟩,Z3563⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5148 u43 43) u106 106) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),(R Z6026 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R (R Z7171 u64 64) u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4266,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1110,Z5560,Z1110,Z1110⟩,⟨Z2056,(R Z6386 u46 46),Z2056,Z2056⟩,⟨(R Z3074 u64 64),(R (R Z7596 u30 30) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4610 u43 43) u107 107) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1337,Z5731,Z1337,Z1337⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6662 u111 111),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3376,(R (R (R Z7793 u46 46) u64 64) u95 95),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4863 u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1703 65),(R Z5825 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,(R (R Z7008 u64 64) u95 95),Z2661,Z2661⟩,Z3613⟩,⟨⟨Z901,Z5176,Z901,Z901⟩,⟨(R u117 Z1909 117),(R Z6098 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2808 53),(R Z7306 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4386 u43 43) u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1162 87),(R Z5659 u120 120),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u121 Z2128 121),Z6462,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7666 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z387,(R Z4679 u120 120),Z387,Z387⟩,⟨(R u32 Z1406 32),(R (R (R (R Z5758 u43 43) u106 106) u107 107) u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2491,(R Z6738 u30 30),Z2491,Z2491⟩,⟨Z3427,(R Z7838 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z640 79),(R Z4884 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1761,(R Z5849 u120 120),Z1761,Z1761⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7081 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3645⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z5367,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1961,(R Z6166 u64 64),Z1961,Z1961⟩,⟨(R Z2884 u64 64),(R Z7388 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z5404 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,Z6270,Z1998,Z1998⟩,⟨(R u121 Z2940 121),(R (R Z7452 u30 30) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z248,Z4532,Z248,Z248⟩,⟨(R u57 Z1254 57),Z5692,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R Z6542 u30 30),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨Z3237,(R Z7728 u46 46),Z3237,Z3237⟩⟩,⟨⟨Z462,(R Z4794 u78 78),Z462,Z462⟩,⟨(R Z1496 u95 95),(R (R (R Z5793 u43 43) u107 107) u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6844 u30 30) u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3498⟩,⟨⟨Z758,Z5082,Z758,Z758⟩,⟨(R u4 Z1828 4),Z5982,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z7147,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4154 u43 43) u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z5536,Z1076,Z1076⟩,⟨Z2032,(R Z6336 u46 46),Z2032,Z2032⟩,⟨(R u121 Z2977 121),(R Z7502 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R (R Z4590 u43 43) u107 107),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R Z1313 u30 30),(R Z5716 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2345 u111 111),(R Z6614 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3331,(R Z7761 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z548 4),(R Z4848 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1623 32),(R (R Z5809 u43 43) u107 107),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2610,(R (R Z6880 u46 46) u64 64),Z2610,Z2610⟩,Z3569⟩,⟨⟨Z871,(R (R Z5158 u43 43) u107 107),Z871,Z871⟩,⟨(R u68 Z1864 68),Z6042,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z7201 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4280 u43 43) u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,Z5567,Z1116,Z1116⟩,⟨Z2067,Z6402,Z2067,Z2067⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4617 u43 43) u107 107),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1375 91),Z5742,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2415,(R Z6678 u111 111),Z2415,Z2415⟩,⟨Z3385,(R Z7811 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4867 u78 78) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1723,Z5831,Z1723,Z1723⟩,⟨Z2668,(R Z7023 u46 46),Z2668,Z2668⟩,Z3618⟩,⟨⟨Z913,(R Z5183 u120 120),Z913,Z913⟩,⟨(R u117 Z1917 117),Z6114,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),(R Z7339 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4410 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u87 Z1177 87) u95 95),(R (R Z5669 u106 106) u124 124),(R (R u87 Z1177 87) u95 95),(R (R u87 Z1177 87) u95 95)⟩,⟨Z2145,(R Z6478 u46 46),Z2145,Z2145⟩,⟨Z3198,(R Z7681 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z415 65),(R Z4694 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1413 32),(R (R Z5765 u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2495,(R Z6747 u64 64),Z2495,Z2495⟩,⟨Z3445,(R (R Z7843 u46 46) u111 111),Z3445,Z3445⟩⟩,⟨⟨Z654,(R Z4889 u78 78),Z654,Z654⟩,⟨Z1765,(R Z5854 u124 124),Z1765,Z1765⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7091 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3671⟩,⟨⟨(R u4 Z978 4),(R Z5376 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,(R Z6194 u30 30),Z1968,Z1968⟩,⟨(R u57 Z2918 57),(R (R Z7394 u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R Z5384 u43 43) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,(R Z6218 u46 46),Z1974,Z1974⟩,⟨(R u57 Z2928 57),(R Z7424 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4490,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z5675 u43 43) u107 107),Z1182,Z1182⟩,⟨(R Z2161 u46 46),(R Z6492 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3205,(R Z7687 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z427 65),(R Z4722 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5779 u106 106) u120 120),Z1447,Z1447⟩,⟨Z2500,(R Z6783 u30 30),Z2500,Z2500⟩,⟨Z3469,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4895 u78 78) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1790 u43 43),(R Z5866 u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u53 Z2726 53),(R Z7117 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3994 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),Z5411,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2010,(R Z6290 u64 64),Z2010,Z2010⟩,⟨Z2946,(R Z7471 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z258,(R Z4562 u106 106),Z258,Z258⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5698 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6562 u30 30),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3293,(R Z7743 u30 30),Z3293,Z3293⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4815 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1533,(R (R (R Z5798 u43 43) u107 107) u120 120),Z1533,Z1533⟩,⟨Z2576,(R (R Z6855 u64 64) u95 95),Z2576,Z2576⟩,Z3527⟩,⟨⟨(R u79 Z791 79),Z5137,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1837 4),Z6002,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z7159 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4178 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1098 u30 30),(R (R Z5552 u43 43) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2042,Z6350,Z2042,Z2042⟩,⟨(R u57 Z3001 57),(R Z7521 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u87 Z323 87),(R (R Z4596 u43 43) u107 107),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1328,(R (R (R Z5721 u43 43) u107 107) u120 120),Z1328,Z1328⟩,⟨Z2382,Z6634,Z2382,Z2382⟩,⟨Z3352,(R (R Z7768 u30 30) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z560 4),(R Z4854 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u1 Z1663 1),(R (R (R Z5814 u43 43) u107 107) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6943 u111 111),Z2635,Z2635⟩,Z3587⟩,⟨⟨Z887,(R (R Z5164 u43 43) u107 107),Z887,Z887⟩,⟨(R u53 Z1885 53),(R Z6062 u30 30),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),(R (R Z7256 u30 30) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4302 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1122,(R Z5578 u124 124),Z1122,Z1122⟩,⟨(R Z2080 u120 120),Z6442,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7648 u30 30) u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4628,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5750 u124 124),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2459,(R (R Z6697 u46 46) u64 64),Z2459,Z2459⟩,⟨Z3415,(R Z7822 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z607,(R (R (R (R Z4872 u43 43) u78 78) u107 107) u120 120),Z607,Z607⟩,⟨Z1735,Z5838,Z1735,Z1735⟩,⟨Z2675,(R (R Z7035 u64 64) u111 111),Z2675,Z2675⟩,Z3633⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R (R Z5331 u43 43) u107 107),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1947,Z6138,Z1947,Z1947⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7360 u30 30),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5388 u43 43) u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1978,Z6238,Z1978,Z1978⟩,⟨(R u121 Z2932 121),(R Z7443 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4506,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1205 u23 23),(R (R Z5679 u43 43) u107 107),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2258,Z6510,Z2258,Z2258⟩,⟨Z3209,(R (R Z7701 u46 46) u95 95),Z3209,Z3209⟩⟩,⟨⟨Z436,(R (R Z4764 u78 78) u120 120),Z436,Z436⟩,⟨(R Z1469 u30 30),(R (R Z5785 u106 106) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2504 u111 111),Z6798,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3477⟩,⟨⟨(R u79 Z736 79),(R (R Z4901 u78 78) u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1815 u107 107),Z5954,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2732 53),(R Z7129 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),Z5521,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2024 u111 111),Z6306,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2950 57),(R Z7479 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z277,(R (R Z4576 u106 106) u120 120),Z277,Z277⟩,⟨(R u121 Z1280 121),(R Z5704 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u46 46),(R Z6578 u95 95),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z7753 u30 30) u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z4819 u78 78),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5802 u43 43) u107 107),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2600,(R Z6870 u46 46),Z2600,Z2600⟩,Z3533⟩,⟨⟨(R u1 Z817 1),Z5143,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),(R Z6016 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R (R Z7167 u46 46) u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3757⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4187,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1104,(R (R (R Z5556 u43 43) u107 107) u124 124),Z1104,Z1104⟩,⟨Z2052,Z6370,Z2052,Z2052⟩,⟨Z3062,(R Z7568 u30 30),Z3062,Z3062⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4604 u43 43) u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1334,Z5726,Z1334,Z1334⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6650 u64 64),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3359,(R (R Z7790 u64 64) u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z566 4),(R Z4858 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1694 65),(R Z5819 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,(R Z6981 u64 64),Z2647,Z2647⟩,Z3594⟩,⟨⟨Z895,Z5170,Z895,Z895⟩,⟨(R u117 Z1903 117),Z6082,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2805 u120 120),(R (R Z7291 u64 64) u111 111),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4311,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,(R (R Z5654 u43 43) u107 107),Z1127,Z1127⟩,⟨(R u57 Z2100 57),(R Z6454 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7656 u46 46) u95 95),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4674,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R (R Z5755 u43 43) u106 106) u107 107),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6706 u64 64) u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3422,(R Z7833 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z637 79),(R Z4876 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1744,(R Z5843 u120 120),Z1744,Z1744⟩,⟨Z2681,(R Z7067 u64 64),Z2681,Z2681⟩,Z3641⟩,⟨⟨(R u91 (R u87 Z954 87) 91),Z5362,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1951,(R Z6154 u46 46),Z1951,Z1951⟩,⟨(R Z2880 u64 64),(R Z7376 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z5401,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1986,(R Z6254 u30 30),Z1986,Z1986⟩,⟨(R u121 Z2937 121),(R (R Z7449 u30 30) u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z228,(R (R Z4519 u43 43) u107 107),Z228,Z228⟩,⟨Z1235,Z5686,Z1235,Z1235⟩,⟨(R Z2266 u43 43),(R Z6529 u64 64),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R Z3233 u64 64),(R Z7722 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z453,(R (R (R Z4790 u43 43) u78 78) u107 107),Z453,Z453⟩,⟨Z1473,(R (R Z5790 u43 43) u107 107),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6835 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3493⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z5077,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u4 Z1822 4),Z5970,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R Z7135 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4134,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5532 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z2028 u111 111),Z6326,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2954 57),(R (R Z7485 u46 46) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4582 u106 106),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1302,(R Z5712 u106 106),Z1302,Z1302⟩,⟨Z2330,Z6602,Z2330,Z2330⟩,⟨Z3319,(R (R Z7758 u30 30) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4842 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u32 Z1611 32),(R (R Z5806 u43 43) u107 107),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2607,(R Z6877 u64 64),Z2607,Z2607⟩,Z3564⟩,⟨⟨(R u65 Z845 65),(R (R Z5154 u106 106) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),Z6030,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R Z7172 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4272,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1113,(R Z5562 u120 120),Z1113,Z1113⟩,⟨Z2058,(R Z6390 u111 111),Z2058,Z2058⟩,⟨(R Z3075 u64 64),(R (R Z7629 u46 46) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4612 u43 43) u107 107) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,Z5737,Z1338,Z1338⟩,⟨Z2403,Z6666,Z2403,Z2403⟩,⟨Z3380,(R (R (R Z7795 u64 64) u95 95) u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,Z5827,Z1712,Z1712⟩,⟨Z2665,(R Z7015 u64 64),Z2665,Z2665⟩,Z3614⟩,⟨⟨Z905,Z5177,Z905,Z905⟩,⟨(R u117 Z1911 117),(R Z6100 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2809 53),(R Z7316 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4388 u43 43) u107 107),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1165 87),Z5661,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6466,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7672 u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4682 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1407 32),(R (R (R Z5759 u43 43) u106 106) u107 107),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2492,Z6743,Z2492,Z2492⟩,⟨Z3428,(R (R Z7839 u46 46) u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4885 u78 78) u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1762 u106 106),(R Z5851 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7084,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3647⟩,⟨⟨Z970,(R Z5369 u120 120),Z970,Z970⟩,⟨Z1963,Z6174,Z1963,Z1963⟩,⟨(R Z2885 u64 64),(R Z7391 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z5405 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2001,Z6274,Z2001,Z2001⟩,⟨(R u121 Z2942 121),(R (R Z7457 u46 46) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z249,(R Z4540 u120 120),Z249,Z249⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5693,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z6546 u30 30),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R Z3258 u111 111),(R (R Z7729 u46 46) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z464,(R (R Z4795 u78 78) u120 120),Z464,Z464⟩,⟨(R Z1497 u95 95),(R (R Z5794 u43 43) u107 107),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6845 u30 30) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3500⟩,⟨⟨(R u32 Z770 32),Z5087,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1831 4),Z5986,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),(R Z7148 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4156 u43 43) u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,(R Z5538 u120 120),Z1077,Z1077⟩,⟨Z2033,(R Z6338 u111 111),Z2033,Z2033⟩,⟨(R u121 Z2979 121),(R Z7508 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R (R Z4591 u43 43) u107 107),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1316,(R (R Z5717 u43 43) u107 107),Z1316,Z1316⟩,⟨Z2346,(R Z6618 u111 111),Z2346,Z2346⟩,⟨Z3337,(R (R Z7762 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4850 u43 43) u78 78) u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5810 u43 43) u107 107),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2611,(R (R Z6882 u64 64) u111 111),Z2611,Z2611⟩,Z3570⟩,⟨⟨Z877,(R (R Z5159 u43 43) u107 107),Z877,Z877⟩,⟨Z1865,Z6046,Z1865,Z1865⟩,⟨(R u53 Z2762 53),(R Z7228 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4282,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1117,(R Z5568 u120 120),Z1117,Z1117⟩,⟨Z2071,(R Z6410 u30 30),Z2071,Z2071⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7644 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4618 u43 43) u107 107),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1376 91),(R Z5743 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2423 u15 15) u43 43),Z6682,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3386,(R (R Z7812 u46 46) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4868 u43 43) u78 78) u107 107),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1724,(R (R Z5832 u120 120) u124 124),Z1724,Z1724⟩,⟨Z2670,(R Z7026 u64 64),Z2670,Z2670⟩,Z3619⟩,⟨⟨Z914,(R Z5184 u124 124),Z914,Z914⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨(R u117 Z2844 117),(R Z7342 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4414,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1178 87),(R Z5671 u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2151,(R Z6480 u46 46),Z2151,Z2151⟩,⟨Z3199,(R (R Z7682 u46 46) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z418 65),(R Z4698 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u27 27),(R (R Z5770 u106 106) u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2496,(R Z6760 u46 46),Z2496,Z2496⟩,⟨Z3446,(R Z7844 u46 46),Z3446,Z3446⟩⟩,⟨⟨Z657,(R (R Z4890 u78 78) u120 120),Z657,Z657⟩,⟨Z1771,Z5856,Z1771,Z1771⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7094 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3672⟩,⟨⟨(R u4 Z980 4),(R (R Z5379 u106 106) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,Z6202,Z1970,Z1970⟩,⟨(R u57 Z2920 57),(R (R Z7396 u64 64) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R (R Z5385 u43 43) u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z6226,Z1975,Z1975⟩,⟨(R u57 Z2929 57),(R Z7430 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4494,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1197 32),(R (R (R Z5676 u43 43) u107 107) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2242,(R Z6494 u30 30),Z2242,Z2242⟩,⟨Z3206,(R (R Z7693 u30 30) u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4758 u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1458,(R (R Z5780 u106 106) u124 124),Z1458,Z1458⟩,⟨(R Z2501 u111 111),Z6787,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3470,(R (R Z7852 u64 64) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4897 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1803,(R Z5867 u124 124),Z1803,Z1803⟩,⟨(R u53 Z2728 53),(R Z7124 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4011 u78 78) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u23 23),(R (R Z5412 u120 120) u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2013,Z6294,Z2013,Z2013⟩,⟨(R u57 Z2947 57),(R Z7475 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z264,(R Z4566 u106 106),Z264,Z264⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5699 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2295,(R (R Z6566 u30 30) u64 64),Z2295,Z2295⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7744 u30 30) u46 46),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4816 u78 78) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1535,(R (R (R Z5799 u43 43) u107 107) u124 124),Z1535,Z1535⟩,⟨Z2581,(R Z6859 u46 46),Z2581,Z2581⟩,Z3528⟩,⟨⟨(R u79 Z793 79),(R Z5138 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1838 4),Z6006,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z7162 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4182,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1100 u30 30),(R (R Z5553 u43 43) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2044,Z6354,Z2044,Z2044⟩,⟨(R u57 Z3010 57),(R (R Z7530 u30 30) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R (R Z4598 u43 43) u107 107),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1329,(R (R (R Z5722 u43 43) u107 107) u124 124),Z1329,Z1329⟩,⟨Z2388,(R Z6638 u46 46),Z2388,Z2388⟩,⟨Z3353,(R (R Z7783 u46 46) u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4855 u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1680,(R (R (R Z5815 u43 43) u107 107) u124 124),Z1680,Z1680⟩,⟨Z2636,(R Z6958 u64 64),Z2636,Z2636⟩,Z3589⟩,⟨⟨Z888,Z5165,Z888,Z888⟩,⟨(R u53 Z1888 53),Z6070,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2787 117),(R (R Z7261 u46 46) u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4303 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R (R Z5581 u120 120) u124 124),Z1124,Z1124⟩,⟨(R Z2081 u120 120),(R Z6446 u64 64),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7649 u30 30) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4634 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5751 u124 124),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2461,(R (R Z6698 u46 46) u64 64),Z2461,Z2461⟩,⟨Z3417,(R (R Z7827 u46 46) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z609,(R (R (R (R Z4873 u43 43) u78 78) u107 107) u124 124),Z609,Z609⟩,⟨Z1736,(R Z5839 u120 120),Z1736,Z1736⟩,⟨Z2677,(R Z7036 u64 64),Z2677,Z2677⟩,Z3635⟩,⟨⟨(R Z941 u27 27),Z5352,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1948 u46 46),Z6142,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2865,(R (R Z7361 u30 30) u64 64),Z2865,Z2865⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),(R (R Z5389 u43 43) u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1979,Z6242,Z1979,Z1979⟩,⟨(R u121 Z2933 121),(R Z7445 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4512,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1209 87),Z5680,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2259,Z6514,Z2259,Z2259⟩,⟨Z3211,(R (R Z7704 u64 64) u95 95),Z3211,Z3211⟩⟩,⟨⟨Z440,(R Z4767 u78 78),Z440,Z440⟩,⟨(R Z1470 u30 30),(R (R Z5786 u106 106) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2505 u111 111),(R Z6819 u30 30),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3488⟩,⟨⟨(R u79 Z742 79),(R (R Z4902 u78 78) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1816 u107 107),Z5958,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2734 53),(R Z7131 u30 30),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4038 u78 78) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5523 u43 43) u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2025 u111 111),(R Z6310 u30 30),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2951 57),(R Z7482 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4578 u106 106) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1288,(R Z5706 u124 124),Z1288,Z1288⟩,⟨(R Z2320 u46 46),(R (R Z6586 u46 46) u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7754 u30 30),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),(R Z4838 u78 78),(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5803 u43 43) u107 107) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2601,(R Z6873 u64 64),Z2601,Z2601⟩,Z3534⟩,⟨⟨(R u1 Z825 1),(R Z5144 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1854 68),(R Z6018 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z7168 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4188,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1107,(R (R Z5557 u43 43) u107 107),Z1107,Z1107⟩,⟨Z2053,Z6378,Z2053,Z2053⟩,⟨Z3072,(R Z7574 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4606 u43 43) u107 107) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1335,(R Z5728 u120 120),Z1335,Z1335⟩,⟨(R Z2398 u78 78),Z6654,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3373,(R (R (R Z7791 u46 46) u95 95) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z4859 u43 43) u78 78) u106 106) u107 107),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),Z5822,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6991 u64 64),Z2648,Z2648⟩,Z3595⟩,⟨⟨Z897,Z5171,Z897,Z897⟩,⟨(R u117 Z1905 117),(R Z6086 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2806,(R Z7297 u30 30),Z2806,Z2806⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4374,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1158 87),Z5655,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u57 Z2102 57),(R Z6455 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7659 u64 64) u95 95),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4676,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R (R Z5756 u43 43) u106 106) u107 107),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6710 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3424,(R Z7836 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z638 79),(R Z4877 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1750,(R Z5844 u124 124),Z1750,Z1750⟩,⟨Z2684,(R Z7072 u30 30),Z2684,Z2684⟩,Z3642⟩,⟨⟨(R u87 Z956 87),(R Z5363 u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1954,(R Z6158 u111 111),Z1954,Z1954⟩,⟨(R Z2881 u64 64),(R Z7384 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z5402,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1988,Z6262,Z1988,Z1988⟩,⟨(R u121 Z2938 121),(R (R Z7450 u30 30) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z242,(R (R Z4520 u43 43) u107 107),Z242,Z242⟩,⟨(R u57 Z1242 57),Z5687,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u43 43),(R Z6530 u64 64),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3234 u64 64),(R Z7726 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z459,(R Z4792 u78 78),Z459,Z459⟩,⟨Z1479,(R (R Z5791 u43 43) u107 107),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6838 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3495⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R Z5078 u106 106),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u4 Z1825 4),Z5974,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4150 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5533 u43 43) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2029 u111 111),Z6330,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2955 57),(R (R Z7487 u64 64) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4588 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1310 u30 30),(R (R Z5713 u106 106) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2342 u111 111),Z6606,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3325,(R (R Z7759 u30 30) u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4845 u78 78) u120 120),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u32 Z1612 32),(R (R (R Z5807 u43 43) u107 107) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2608,(R (R Z6878 u46 46) u111 111),Z2608,Z2608⟩,Z3566⟩,⟨⟨Z859,(R Z5156 u106 106),Z859,Z859⟩,⟨(R u68 Z1862 68),Z6034,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R Z7184 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4274 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,Z5564,Z1114,Z1114⟩,⟨Z2061,Z6394,Z2061,Z2061⟩,⟨(R Z3078 u64 64),(R Z7633 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4614 u43 43) u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1339,(R Z5739 u120 120),Z1339,Z1339⟩,⟨Z2404,(R Z6670 u64 64),Z2404,Z2404⟩,⟨Z3382,(R (R Z7796 u64 64) u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1717,(R Z5829 u124 124),Z1717,Z1717⟩,⟨Z2666,(R Z7018 u46 46),Z2666,Z2666⟩,Z3615⟩,⟨⟨Z908,(R Z5179 u120 120),Z908,Z908⟩,⟨(R u117 Z1913 117),Z6106,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),(R Z7328 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4398,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1174 87),Z5662,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2138,Z6470,Z2138,Z2138⟩,⟨Z3196,(R Z7677 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z392 1),(R Z4683 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1409,(R (R (R Z5760 u43 43) u106 106) u107 107),Z1409,Z1409⟩,⟨Z2493,(R Z6744 u46 46),Z2493,Z2493⟩,⟨Z3430,(R (R Z7841 u64 64) u111 111),Z3430,Z3430⟩⟩,⟨⟨(R Z650 u78 78),(R Z4887 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1763 u106 106),Z5852,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2715 u120 120),(R Z7085 u30 30),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3649⟩,⟨⟨(R u4 Z973 4),Z5372,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,Z6178,Z1965,Z1965⟩,⟨(R u57 Z2914 57),(R (R Z7392 u46 46) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5407,Z1023,Z1023⟩,⟨Z2004,(R Z6278 u46 46),Z2004,Z2004⟩,⟨(R u121 Z2943 121),(R (R Z7460 u64 64) u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z250,(R Z4542 u124 124),Z250,Z250⟩,⟨(R u121 Z1268 121),(R Z5694 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R Z6550 u30 30),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨(R Z3259 u95 95),(R (R Z7731 u64 64) u111 111),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4796 u78 78) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1498,(R (R Z5795 u43 43) u107 107),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6846 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3501⟩,⟨⟨(R u32 Z772 32),(R (R Z5106 u43 43) u107 107),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u4 Z1833 4),(R Z5990 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R Z7149 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4166,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R (R (R Z5542 u43 43) u106 106) u107 107),Z1082,Z1082⟩,⟨Z2034,Z6342,Z2034,Z2034⟩,⟨(R u121 Z2981 121),(R Z7511 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4592 u43 43) u107 107),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1325,(R (R Z5718 u43 43) u107 107),Z1325,Z1325⟩,⟨(R Z2347 u111 111),Z6622,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3339,(R (R Z7764 u30 30) u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z554 4),(R Z4851 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R (R (R Z5811 u43 43) u107 107) u120 120) u124 124),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2613,(R Z6883 u64 64),Z2613,Z2613⟩,Z3581⟩,⟨⟨Z879,(R (R (R Z5161 u43 43) u107 107) u120 120),Z879,Z879⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R Z7234 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4290,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,Z5571,Z1119,Z1119⟩,⟨(R Z2077 u120 120),Z6418,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7645 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4619 u43 43) u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1377 91),(R Z5744 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2424 u15 15) u43 43),(R Z6686 u64 64),(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,⟨Z3390,(R Z7813 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4869 u43 43) u78 78) u107 107),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1726,(R Z5833 u120 120),Z1726,Z1726⟩,⟨Z2671,(R Z7030 u64 64),Z2671,Z2671⟩,Z3620⟩,⟨⟨Z915,Z5186,Z915,Z915⟩,⟨Z1928,Z6122,Z1928,Z1928⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7349 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4478 u43 43) u107 107),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R u87 Z1179 87) u95 95),(R (R Z5672 u43 43) u107 107),(R (R u87 Z1179 87) u95 95),(R (R u87 Z1179 87) u95 95)⟩,⟨Z2152,(R Z6482 u111 111),Z2152,Z2152⟩,⟨Z3200,(R Z7683 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z421 65),Z4707,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1422 91),(R Z5774 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2497,(R Z6769 u30 30),Z2497,Z2497⟩,⟨Z3451,(R (R Z7845 u46 46) u64 64),Z3451,Z3451⟩⟩,⟨⟨Z663,(R (R Z4891 u78 78) u124 124),Z663,Z663⟩,⟨(R Z1787 u43 43),(R Z5859 u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u53 Z2721 53),Z7107,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3675⟩,⟨⟨(R u4 Z982 4),(R Z5381 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z6206,Z1971,Z1971⟩,⟨(R u57 Z2921 57),(R Z7397 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5386 u43 43) u107 107) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,(R Z6230 u64 64),Z1976,Z1976⟩,⟨(R u121 Z2930 121),(R Z7433 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4498 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1200 32),(R (R (R Z5677 u43 43) u107 107) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2254,Z6502,Z2254,Z2254⟩,⟨Z3207,(R Z7695 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4759 u43 43) u78 78) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5782 u106 106),Z1461,Z1461⟩,⟨(R Z2502 u111 111),(R Z6789 u46 46),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3471⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1813 u107 107),(R (R Z5870 u120 120) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2729 53),Z7126,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4016 u43 43) u78 78) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5414 u120 120),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2016,Z6298,Z2016,Z2016⟩,⟨(R u57 Z2948 57),(R Z7476 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4570 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5701,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2316 u46 46),(R (R Z6568 u30 30) u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7746 u30 30),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z493,(R (R (R Z4817 u43 43) u78 78) u107 107),Z493,Z493⟩,⟨Z1544,(R (R Z5800 u43 43) u107 107),Z1544,Z1544⟩,⟨Z2582,(R Z6860 u111 111),Z2582,Z2582⟩,Z3530⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5139 u43 43) u107 107),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1848 68),Z6010,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z7163 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4185,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z5554 u43 43) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2046,Z6358,Z2046,Z2046⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7562 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z334,(R (R Z4600 u43 43) u107 107),Z334,Z334⟩,⟨Z1330,(R (R Z5723 u43 43) u107 107),Z1330,Z1330⟩,⟨(R Z2395 u106 106),(R Z6642 u111 111),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3355,(R (R Z7786 u64 64) u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4856 u78 78) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R (R Z5816 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R Z6970 u64 64),Z2639,Z2639⟩,Z3591⟩,⟨⟨Z890,Z5166,Z890,Z890⟩,⟨(R u53 Z1891 53),Z6074,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2788 117),(R Z7286 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4306,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R Z5585 u124 124),Z1125,Z1125⟩,⟨(R Z2082 u120 120),Z6450,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3158,(R Z7650 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z372 68),(R Z4638 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R (R Z5753 u43 43) u106 106) u107 107),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2463,(R (R Z6700 u46 46) u64 64),Z2463,Z2463⟩,⟨Z3418,(R Z7828 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4874 u43 43) u78 78) u107 107),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1738,(R Z5840 u124 124),Z1738,Z1738⟩,⟨Z2678,(R Z7058 u30 30),Z2678,Z2678⟩,Z3637⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R (R Z5354 u43 43) u107 107),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R Z1949 u46 46),Z6146,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2869,(R (R Z7366 u46 46) u95 95),Z2869,Z2869⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z5390,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1982,Z6246,Z1982,Z1982⟩,⟨(R u121 Z2934 121),(R Z7447 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4517 u43 43) u107 107),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1211 87),Z5681,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2261,(R Z6518 u46 46),Z2261,Z2261⟩,⟨Z3231,(R Z7708 u46 46),Z3231,Z3231⟩⟩,⟨⟨Z447,(R Z4787 u78 78),Z447,Z447⟩,⟨(R Z1471 u30 30),(R (R Z5787 u106 106) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2507,(R Z6825 u46 46),Z2507,Z2507⟩,Z3489⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4903 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R Z1817 u107 107),Z5962,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2735 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5525,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2026,Z6318,Z2026,Z2026⟩,⟨(R u57 Z2952 57),(R (R Z7483 u46 46) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4579 u106 106) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1290,(R (R (R Z5708 u43 43) u106 106) u107 107),Z1290,Z1290⟩,⟨Z2321,(R (R Z6588 u46 46) u95 95),Z2321,Z2321⟩,⟨Z3317,(R (R Z7756 u30 30) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),(R (R Z4839 u78 78) u106 106),(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5804 u43 43) u107 107) u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2602,(R Z6874 u46 46),Z2602,Z2602⟩,Z3550⟩,⟨⟨Z833,Z5147,Z833,Z833⟩,⟨(R u68 Z1857 68),Z6022,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4258,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1108,(R (R Z5558 u43 43) u107 107),Z1108,Z1108⟩,⟨Z2055,Z6382,Z2055,Z2055⟩,⟨(R Z3073 u64 64),(R Z7577 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4609 u43 43) u107 107) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,(R Z5729 u124 124),Z1336,Z1336⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6658 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3375,(R (R Z7792 u46 46) u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4862 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1700 65),(R Z5824 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z7000 u30 30) u64 64),Z2649,Z2649⟩,Z3596⟩,⟨⟨Z899,(R Z5174 u120 120),Z899,Z899⟩,⟨(R u117 Z1907 117),Z6094,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2807 53),(R Z7303 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4382 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1161 87),Z5658,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u121 Z2126 121),(R Z6456 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7663 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4678 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,(R (R (R (R Z5757 u43 43) u106 106) u107 107) u120 120),Z1394,Z1394⟩,⟨(R (R Z2480 u46 46) u64 64),Z6737,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3425,(R (R Z7837 u46 46) u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z639 79),(R Z4882 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1760 u106 106),(R (R Z5847 u120 120) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2696,(R Z7078 u46 46),Z2696,Z2696⟩,Z3644⟩,⟨⟨(R u91 Z958 91),(R (R Z5364 u43 43) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1959,Z6162,Z1959,Z1959⟩,⟨(R Z2883 u64 64),(R Z7387 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z5403,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1995,Z6266,Z1995,Z1995⟩,⟨(R u121 Z2939 121),(R Z7451 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z243,Z4530,Z243,Z243⟩,⟨(R u57 Z1253 57),(R Z5689 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2268,(R Z6538 u30 30),Z2268,Z2268⟩,⟨(R Z3235 u64 64),(R (R Z7727 u46 46) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z461,(R Z4793 u78 78),Z461,Z461⟩,⟨(R Z1495 u95 95),(R (R (R Z5792 u43 43) u107 107) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6843 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3496⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5079 u43 43) u107 107),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u4 Z1827 4),Z5978,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R (R Z7141 u46 46) u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4151 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z5535,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z6334 u46 46),Z2030,Z2030⟩,⟨(R u57 Z2956 57),(R Z7488 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4589 u43 43) u107 107),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1311 u30 30),(R (R Z5714 u106 106) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2344 u111 111),Z6610,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3327,(R (R Z7760 u30 30) u111 111),Z3327,Z3327⟩⟩,⟨⟨Z546,(R (R Z4846 u78 78) u124 124),Z546,Z546⟩,⟨(R u32 Z1614 32),(R (R (R Z5808 u43 43) u107 107) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2609,(R Z6879 u46 46),Z2609,Z2609⟩,Z3568⟩,⟨⟨Z864,(R (R Z5157 u43 43) u107 107),Z864,Z864⟩,⟨(R u68 Z1863 68),Z6038,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R Z7198 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4275 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,Z5566,Z1115,Z1115⟩,⟨Z2065,(R Z6398 u64 64),Z2065,Z2065⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7639 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4616 u43 43) u107 107),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1340,(R Z5740 u124 124),Z1340,Z1340⟩,⟨Z2409,(R Z6674 u46 46),Z2409,Z2409⟩,⟨Z3384,Z7806,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4866 u78 78) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1720,Z5830,Z1720,Z1720⟩,⟨Z2667,(R Z7021 u64 64),Z2667,Z2667⟩,Z3617⟩,⟨⟨Z911,Z5182,Z911,Z911⟩,⟨(R u117 Z1914 117),Z6110,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),(R Z7333 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3823⟩⟩,⟨⟨⟨Z175,(R Z4406 u120 120),Z175,Z175⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R (R Z5663 u43 43) u106 106) u107 107),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨Z2140,Z6474,Z2140,Z2140⟩,⟨Z3197,(R Z7678 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1412 32),(R (R Z5764 u106 106) u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2494,(R Z6745 u111 111),Z2494,Z2494⟩,⟨Z3443,(R Z7842 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z653,(R Z4888 u78 78),Z653,Z653⟩,⟨(R Z1764 u106 106),(R Z5853 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2716 u124 124),Z7087,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3651⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5373 u43 43) u106 106) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,Z6186,Z1966,Z1966⟩,⟨(R u57 Z2917 57),(R Z7393 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3986 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z5408 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,(R Z6282 u111 111),Z2007,Z2007⟩,⟨(R u121 Z2944 121),(R Z7467 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z251,(R (R (R Z4554 u43 43) u106 106) u107 107),Z251,Z251⟩,⟨(R u121 Z1270 121),(R Z5695 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R Z6554 u30 30) u46 46),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R (R Z3261 u95 95) u111 111),(R (R (R Z7737 u30 30) u46 46) u95 95),(R (R Z3261 u95 95) u111 111),(R (R Z3261 u95 95) u111 111)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4798 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1499 u95 95),(R (R Z5796 u43 43) u107 107),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6847 u30 30) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩,⟨⟨(R u32 Z774 32),(R (R Z5129 u43 43) u107 107),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u4 Z1834 4),(R Z5994 u95 95),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),Z7150,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4170,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R (R Z5548 u106 106) u124 124),Z1088,Z1088⟩,⟨Z2038,(R Z6346 u64 64),Z2038,Z2038⟩,⟨Z2999,(R Z7512 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R Z4593 u43 43) u107 107),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1326,(R (R Z5719 u43 43) u107 107),Z1326,Z1326⟩,⟨Z2376,(R Z6626 u64 64),Z2376,Z2376⟩,⟨Z3341,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z555 4),(R Z4852 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z5812 u43 43) u107 107) u120 120),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2623,(R Z6900 u64 64),Z2623,Z2623⟩,Z3585⟩,⟨⟨Z882,(R (R (R Z5162 u43 43) u107 107) u124 124),Z882,Z882⟩,⟨(R u53 Z1874 53),Z6054,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),(R Z7237 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4294,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1120,(R Z5573 u120 120),Z1120,Z1120⟩,⟨Z2078,Z6422,Z2078,Z2078⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7646 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4620 u43 43) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1381 91),Z5746,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2426 u15 15) u43 43),(R (R Z6690 u46 46) u111 111),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3412,(R (R Z7816 u64 64) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4870 u43 43) u78 78) u107 107),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1729,(R Z5835 u124 124),Z1729,Z1729⟩,⟨Z2672,(R (R Z7031 u46 46) u111 111),Z2672,Z2672⟩,Z3625⟩,⟨⟨Z916,(R Z5189 u120 120),Z916,Z916⟩,⟨Z1937,Z6126,Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R Z7352 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4480 u43 43) u107 107),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R u87 Z1180 87) u95 95),(R (R Z5673 u43 43) u107 107),(R (R u87 Z1180 87) u95 95),(R (R u87 Z1180 87) u95 95)⟩,⟨(R Z2157 u46 46),Z6486,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3203,(R (R Z7684 u46 46) u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z422 65),(R Z4714 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1423 91),(R (R Z5776 u106 106) u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2498,(R Z6775 u46 46),Z2498,Z2498⟩,⟨Z3456,(R (R Z7847 u64 64) u111 111),Z3456,Z3456⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4893 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1788,(R Z5861 u124 124),Z1788,Z1788⟩,⟨(R u53 Z2724 53),(R Z7108 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3677⟩,⟨⟨(R u4 Z984 4),(R (R Z5382 u43 43) u107 107),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R u57 Z2922 57),(R Z7410 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29875 ok29875)
